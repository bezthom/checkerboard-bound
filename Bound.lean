import Std
namespace Board
set_option maxHeartbeats 1500000

def cap (s : List Int) := ∀ i : Int, s.count i ≤ 2
def mono (s : List Int) (e : Int) := ∀ i ∈ s, i % 2 = e % 2
def sq (s : List Int) := (s.map (fun x => x*x)).sum
@[simp] theorem sc (a : Int) (s : List Int) : sq (a::s) = a*a + sq s := by simp [sq]
theorem permSq {s t : List Int} (p : s.Perm t) : sq s = sq t := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [sc]; omega
  | trans _ _ i j => exact i.trans j

-- Two copies of each label, starting at a and stepping by two.
def slots : Nat → Int → List Int
  | 0, _ => []
  | n+1, a => a :: a :: slots n (a+2)

@[simp] theorem size (n : Nat) (a : Int) : (slots n a).length = 2*n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [slots, ih]; omega

theorem inside (n : Nat) (a i : Int) (h : i ∈ slots n a) :
    a ≤ i ∧ i < a+2*n ∧ i%2=a%2 := by
  induction n generalizing a with
  | zero => simp [slots] at h
  | succ n ih =>
    simp [slots] at h
    rcases h with rfl|h
    · omega
    · have := ih _ h; omega

theorem copies (n : Nat) (a i : Int) (h : a ≤ i) (j : i < a+2*n) (p : i%2=a%2) :
    (slots n a).count i = 2 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    by_cases q : a = i
    · subst i
      have z : a ∉ slots n (a+2) := fun h => by have := inside _ _ _ h; omega
      simp [slots,List.count_eq_zero_of_not_mem z]
    · simp [slots,q,ih (a+2) (by omega) (by omega) (by omega)]

theorem fullCap (n : Nat) (a : Int) : cap (slots n a) := by
  intro i
  by_cases h : i ∈ slots n a
  · obtain ⟨l,u,p⟩ := inside _ _ _ h
    rw [copies n a i l u p]; omega
  · simp [List.count_eq_zero_of_not_mem h]

theorem fill (s t : List Int) (h : ∀ i, s.count i ≤ t.count i) :
    ∃ r, t.Perm (s ++ r) := by
  induction s generalizing t with
  | nil => exact ⟨t,by simp⟩
  | cons a s ih =>
    have ha : a ∈ t := List.count_pos_iff.mp (by have := h a; simp at this; omega)
    have g : ∀ i, s.count i ≤ (t.erase a).count i := by
      intro i
      have := h i
      rw [List.count_cons] at this
      rw [List.count_erase]
      omega
    obtain ⟨r,p⟩ := ih _ g
    exact ⟨r,(List.perm_cons_erase ha).trans (.cons a p)⟩

theorem fits (s : List Int) (n : Nat) (a : Int) (c : cap s)
    (b : ∀ i ∈ s, a ≤ i ∧ i < a+2*n ∧ i%2=a%2) :
    ∃ r, (slots n a).Perm (s ++ r) := by
  apply fill
  intro i
  by_cases h : i ∈ s
  · obtain ⟨l,u,p⟩ := b i h
    rw [copies n a i l u p]
    exact c i
  · simp [List.count_eq_zero_of_not_mem h]

local instance : Std.LawfulOrderMax Int where
  max_eq_or a b := by rw [Int.max_def]; split <;> simp
  max_le_iff _ _ _ := Int.max_le

def single (s : List Int) := ∀ i : Int, s.count i ≤ 1

theorem ends (s : List Int) (h : 2 ≤ s.length) (c : single s) (e : Int) (p : mono s e) :
    ∃ a b r, s.Perm (a :: b :: r) ∧ 2*((r.length : Int)+1) ≤ b-a := by
  let a := s.min (by intro eq; simp [eq] at h)
  have ha : a ∈ s := List.min_mem _
  have f := List.perm_cons_erase ha
  have l := f.length_eq
  simp only [List.length_cons] at l
  have ne : s.erase a ≠ [] := by intro eq; rw [eq] at l; simp at l; omega
  let b := (s.erase a).max ne
  have hb : b ∈ s.erase a := List.max_mem ne
  have g := f.trans (.cons a (List.perm_cons_erase hb))
  refine ⟨a,b,_,g,?_⟩
  have ab : a ≤ b := List.min_le_of_mem (List.mem_of_mem_erase hb)
  have hpa := p a ha
  have hpb := p b (List.mem_of_mem_erase hb)
  have cc : cap (s++s) := by
    intro i
    rw [List.count_append]
    have := c i
    omega
  obtain ⟨r,q⟩ := fits (s++s) ((b-a).toNat/2+1) a cc (by
    intro i hi
    simp at hi
    have low : a ≤ i := List.min_le_of_mem hi
    have up : i ≤ b := by
      have hh := f.mem_iff.mp hi
      rcases List.mem_cons.mp hh with eq|hin
      · omega
      · exact List.le_max_of_mem hin
    have := p i hi
    omega)
  have z := q.length_eq
  have y := g.length_eq
  simp only [size,List.length_append,List.length_cons] at z y
  omega

def F (m : Int) := m^3-4*m
def G (m : Int) := m^3-m
theorem posSq (a : Int) : 0 ≤ a*a := by
  by_cases t : 0 ≤ a
  · exact Int.mul_nonneg t t
  · have := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a by omega)
    grind

theorem pairStep (a b m : Int) (hm : 0 ≤ m) (h : 2*(m+1) ≤ b-a) :
    G (m+2) ≤ 3*(a*a+b*b) + G m := by
  have g := Int.mul_nonneg (show 0 ≤ b-a-2*(m+1) by omega) (show 0 ≤ b-a+2*(m+1) by omega)
  have w := posSq (a+b)
  have id : 2*(3*(a*a+b*b) + G m - G (m+2)) =
      3*((b-a-2*(m+1))*(b-a+2*(m+1))+(a+b)*(a+b)) := by unfold G; grind
  omega

theorem distinctLower (s : List Int) (c : single s) (e : Int) (p : mono s e) :
    G s.length ≤ 3 * sq s := by
  by_cases h : 2 ≤ s.length
  · obtain ⟨a,b,r,q,d⟩ := ends s h c e p
    have l := q.length_eq
    simp only [List.length_cons] at l
    have cr : single r := by
      intro i
      have t := c i
      rw [q.count_eq i,List.count_cons,List.count_cons] at t
      omega
    have pr : mono r e := fun i hi => p i (q.mem_iff.mpr (by simp [hi]))
    have ih := distinctLower r cr e pr
    have u := pairStep a b r.length (by omega) d
    rw [permSq q,sc,sc,show (s.length : Int) = r.length + (2:Int) by omega]
    omega
  · match s with
    | [] => decide
    | [a] => have := posSq a; simp [G,sq]; omega
    | _::_::_ => simp at h
termination_by s.length
decreasing_by simp_all only [List.length_cons]; omega

theorem splitTwo (s : List Int) (c : cap s) :
    ∃ a b, s.Perm (a++b) ∧ single a ∧ single b := by
  induction s with
  | nil => exact ⟨[],[],.nil,by simp [single]⟩
  | cons i s ih =>
    obtain ⟨a,b,q,ca,cb⟩ := ih (fun j => Nat.le_trans List.count_le_count_cons (c j))
    have push (t : List Int) (ct : single t) (z : t.count i = 0) : single (i::t) := by
      intro j
      by_cases eq : i = j
      · subst j; simp [z]
      · simp [eq,ct j]
    by_cases h : a.count i = 0
    · exact ⟨i::a,b,.cons _ q,push _ ca h,cb⟩
    · have t := c i
      simp [q.count_eq i] at t
      exact ⟨i::b,a,.cons _ (q.trans List.perm_append_comm),push _ cb (by omega),ca⟩

theorem addSq (u v : List Int) : sq (u++v) = sq u + sq v := by
  induction u with
  | nil => simp [sq]
  | cons a t ih => simp only [List.cons_append,sc,ih]; omega

theorem lower (s : List Int) (c : cap s) (e : Int) (p : mono s e) :
    F s.length ≤ 12 * sq s := by
  obtain ⟨a,b,q,ca,cb⟩ := splitTwo s c
  have ha := distinctLower a ca e (fun i hi => p i (q.mem_iff.mpr (by simp [hi])))
  have hb := distinctLower b cb e (fun i hi => p i (q.mem_iff.mpr (by simp [hi])))
  have mix (x y : Int) (h : 0 ≤ x+y) : F (x+y) ≤ 4*(G x+G y) := by
    have := Int.mul_nonneg h (posSq (x-y))
    have id : 4*(G x+G y)-F (x+y)=3*((x+y)*((x-y)*(x-y))) := by unfold F G; grind
    omega
  have k := mix a.length b.length (by omega)
  rw [permSq q,q.length_eq,List.length_append,Int.natCast_add,
      addSq a b]
  omega

theorem total (n : Nat) (a : Int) :
    12*sq (slots n a) = 8*((n:Int)^3-n)+24*n*(a+n-1)^2 := by
  induction n generalizing a with
  | zero => simp [slots,sq]
  | succ n ih =>
    have := ih (a+2)
    simp only [slots,sc,Int.natCast_succ]
    grind

theorem upper (s : List Int) (n : Nat) (c : cap s)
    (b : ∀ i ∈ s, 1-(n:Int) ≤ i ∧ i < 1+(n:Int) ∧ i%2=(1-(n:Int))%2) :
    12*sq s + F (2*(n:Int)-s.length) ≤ 8*((n:Int)^3-n) := by
  obtain ⟨r,q⟩ := fits s n (1-n) c (by intro i hi; have := b i hi; omega)
  have cr : cap r := by
    intro i
    have h := fullCap n (1-n) i
    rw [q.count_eq i,List.count_append] at h
    omega
  have pr : mono r (1-n) := by
    intro i hi
    exact (inside n (1-n) i (q.mem_iff.mpr (by simp [hi]))).2.2
  have lo := lower r cr _ pr
  have l := q.length_eq
  rw [size,List.length_append] at l
  have t := total n (1-n)
  rw [show 1-(n:Int)+n-1 = 0 by omega,permSq q,
    addSq s r] at t
  simp at t
  rw [show 2*(n:Int)-s.length = r.length by omega]
  omega

abbrev Pt := Int × Int
def X (n : Int) (p : Pt) := 2*p.1+1-n
def Y (n : Int) (p : Pt) := 2*p.2+1-n
def U (p : Pt) := p.1-p.2
def V (n : Int) (p : Pt) := p.1+p.2+1-n

theorem balance (s : List Pt) (n : Int) :
    sq (s.map (X n)) + sq (s.map (Y n)) =
    2*(sq (s.map U)+sq (s.map (V n))) := by
  induction s with
  | nil => simp [sq]
  | cons a s ih =>
    simp only [List.map_cons,sc]
    have t : X n a * X n a + Y n a * Y n a =
        2*(U a * U a + V n a * V n a) := by unfold X Y U V; grind
    omega

theorem finish (n m : Int) (hm : 0 ≤ m)
    (h : 4*F m + 2*F (2*n-m) ≤ 16*(n^3-n)) :
    (m+3*n)^2 ≤ 21*n^2+4 := by
  by_cases z : m = 0
  · have := posSq n
    have eq : 21*n^2+4-(m+3*n)^2 = 12*(n*n)+4 := by rw [z]; grind
    omega
  have eq : 4*F m+2*F (2*n-m)-16*(n^3-n) =
      2*m*((m+3*n)^2-(21*n^2+4)) := by unfold F; grind
  apply Classical.byContradiction
  intro bad
  have := Int.mul_pos (show 0 < 2*m by omega) (show 0 < (m+3*n)^2-(21*n^2+4) by omega)
  omega

-- Centered labels are injective relabelings of the four line families.
theorem checkerboard (n : Nat) (s : List Pt) (e : Int)
    (board : ∀ p ∈ s, 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n ∧ (p.1+p.2)%2=e%2)
    (cols : cap (s.map (X n))) (rows : cap (s.map (Y n)))
    (diff : cap (s.map U)) (sum : cap (s.map (V n))) :
    ((s.length : Int)+3*n)^2 ≤ 21*(n:Int)^2+4 := by
  have a := upper _ n cols (by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    have := board p hp
    unfold X; omega)
  have b := upper _ n rows (by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    have := board p hp
    unfold Y; omega)
  have d := lower _ diff e (by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    have := board p hp
    unfold U; omega)
  have f := lower _ sum (e+1-n) (by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    have := board p hp
    unfold V; omega)
  simp only [List.length_map] at a b d f
  have := balance s n
  apply finish _ _ (by omega)
  omega

#print axioms Board.checkerboard
end Board

namespace Board
def eight : List Pt := [(0,1),(0,3),(1,0),(1,4),(3,0),(3,4),(4,1),(4,3)]

def testCap (l : List Int) : Bool := l.all (fun i => l.count i ≤ 2)
theorem sound (l : List Int) (ok : testCap l = true) : cap l := by
  intro i
  by_cases h : i ∈ l
  · exact of_decide_eq_true (List.all_eq_true.mp ok i h)
  · simp [List.count_eq_zero_of_not_mem h]

theorem tight :
    eight.Nodup ∧ (∀ p ∈ eight, 0 ≤ p.1 ∧ p.1 < 5 ∧ 0 ≤ p.2 ∧ p.2 < 5 ∧ (p.1+p.2)%2=1) ∧
    cap (eight.map (X 5)) ∧ cap (eight.map (Y 5)) ∧ cap (eight.map U) ∧ cap (eight.map (V 5)) ∧
    ((eight.length : Int)+3*5)^2 = 21*5^2+4 := by
  refine ⟨by decide, ?_, sound _ (by decide), sound _ (by decide),
    sound _ (by decide), sound _ (by decide), by decide⟩
  simp [eight]
#print axioms Board.tight
end Board

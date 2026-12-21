# A sharp correction to a checkerboard bound

Project initiated by **Thomas Bezabeh** on 21 December 2026. ChatGPT developed the refinement, wrote this note, the Lean proof and the independent tests, drew the diagram and ran the checks. No independent human review. Priority is uncertain.

Choose squares of one colour on an $n$ by $n$ checkerboard. Each row, column and diagonal of slope $+1$ or $-1$ can contain at most two marks. How many marks can fit?

**Result.** For either colour and every positive integer $n$, the number $m$ of marks satisfies

$$ (m+3n)^2 \le 21n^2+4. $$

The 4 is the smallest possible uniform constant in this squared inequality. The eight marks below give $(8+15)^2=529=21\cdot25+4$. The placement size was already known. Its role here is to certify sharpness.

![A five by five board with eight marks on one colour, two per outer row and column and none in the middle row or column](five.svg)

## What changes

[Aujla, Prellberg and Sandhu, arXiv:2609.12340v2](https://arxiv.org/abs/2609.12340v2), Definition 2.1, Proposition 4.1, Theorem 4.5 and §6, give a discrete bound of $(\sqrt{21}-3)n+8$ for $n\ge4$ and suggest improving its additive constant. This refinement uses their moment identity and applies the same estimate to occupied diagonal slots and **unused** coordinate slots. Taking square roots replaces the 8 by

$$ \frac{4}{\sqrt{21n^2+4}+\sqrt{21}n}. $$

For example, at $n=100$ the old discrete estimate gives at most 166 after rounding down and the new one gives 158. Other estimates can do better. The stronger asymptotic coefficient near 1.576823 from the authors' continuum method and [Prellberg's certificate](https://arxiv.org/abs/2605.09215) remains unchanged. See also Table 1 of the latter for the known five-by-five value.

This bounds the four-direction maximum and therefore also the one-colour maximum when **all** collinear triples are forbidden. It does not settle the limiting density, prove optimality for every size or cover mixed colours.

## Proof

Write $F(t)=t^3-4t$. For any list of $t$ integers of one parity with each value used at most twice, its sum of squares is at least $F(t)/12$.

To see this, first take $j$ distinct integers of one parity. Their sum of squares is at least $(j^3-j)/3$. This is immediate for zero or one term. For $j\ge2$ the extremes differ by at least $2(j-1)$, so their two squares sum to at least $2(j-1)^2$. This is exactly the difference between the claimed bounds for $j$ and $j-2$, proving the assertion by induction. Now split the original list into two lists of distinct values of sizes $a,b$ by putting repeated copies in different lists. The desired bound follows from

$$4(a^3-a+b^3-b)-F(a+b)=3(a+b)(a-b)^2\ge0.$$

Use coordinates from zero to $n-1$. For a marked square $(x,y)$ put

$$X=2x+1-n,\quad Y=2y+1-n,\quad U=x-y,\quad V=x+y+1-n.$$

Each family separately has constant parity. This uses the colour condition for the two diagonals. Each label occurs at most twice. Pointwise,

$$X^2+Y^2=2(U^2+V^2).$$

Summed over marks, the right side is at least $4F(m)/12$. Each coordinate family has two slots for every label $1-n,3-n,\ldots,n-1$, with total squared weight $2(n^3-n)/3$. The $2n-m$ unused slots in each family have weight at least $F(2n-m)/12$. Thus

$$4F(m)+2F(2n-m)\le16(n^3-n).$$

Subtracting the right side from the left gives $2m((m+3n)^2-21n^2-4)$. For positive $m$ divide by $2m$. The empty case is immediate.

## Verification

[Bound.lean](Bound.lean) uses Lean 4.28.0 and its bundled Std only. With elan and Python 3.9 or later, from this directory run

```sh
lean --version
lean -o Bound.olean Bound.lean
python3 check.py
```

* `Board.checkerboard` proves the squared inequality for lists of integer points on the board of any single parity, with counts at most two for each of the four displayed labels. These relabelings preserve line membership. Even repeated points are allowed if counted against capacity, so listing a set once suffices. The audit reports only propext, Classical.choice and Quot.sound.
* `Board.tight` checks distinctness, the board and colour restrictions, all four capacities and equality for the eight points shown. The audit reports only propext and Quot.sound.
* The square-root reformulation, comparisons to the literature and interpretation for other problems are outside the formal statements. Neither proof depends on an external search.
* [check.py](check.py) independently enumerates every subset of each colour through side five. It also sorts actual diagonal capacities, accounting for singleton diagonals, and takes the largest coordinate squares directly. It compares the largest size passing this necessary moment test with the formula for both colours through side 1000. This second check does not enumerate placements or establish exact maxima.

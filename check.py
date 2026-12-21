"""Independent finite tests. Run with Python 3.9+ and assertions on."""
from collections import Counter
from itertools import combinations, product
from math import isqrt

def limit(n):
    return isqrt(21*n*n + 4) - 3*n

def legal(s):
    return all(max(Counter(line).values(), default=0) <= 2
               for line in zip(*[(x,y,x-y,x+y) for x,y in s]))

def brute(n,e):
    cells = [(x,y) for x,y in product(range(n),repeat=2) if (x+y)%2 == e]
    return max(k for k in range(len(cells)+1)
               if any(legal(s) for s in combinations(cells,k)))

def capacity(n,e):
    # Work directly with original line capacities, including singleton diagonals.
    axes = sorted([(2*x-n+1)**2 for x in range(n)]*2, reverse=True)
    def diag(parity):
        return sorted(d*d for d in range(1-n,n) if d%2==parity
                      for _ in range(min(2,n-abs(d))))
    a,b = diag(e),diag((e-n+1)%2)
    slack = best = 0
    for m,(x,u,v) in enumerate(zip(axes,a,b),1):
        slack += x-u-v
        if slack >= 0:
            best = m
    return best

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in range(1,6):
        result = [brute(n,e) for e in range(2)]
        print(n,result,limit(n))
        assert max(result) <= limit(n)
    witness = [(x,y) for x in range(5) for y in range(5)
               if (x+y)%2 and 2 not in (x,y)]
    assert len(witness)==8 and legal(witness) and (len(witness)+15)**2==21*25+4
    for n in range(1,1001):
        for e in range(2):
            assert capacity(n,e) <= limit(n), (n,e)
    print('Passed for both colours through 1000 by sorted capacities.')

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Rect

/-!
# Finite factorization identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor

open SharedCat

universe r
variable {I : Type} {R : Type r} [Ring R] {σ : Supports I R}
variable {S : Series σ} {a b c : Block I}

structure Frame (m : ℤ) (p : Set I) (T : S.Move a b) where
  positive : S.Positive
  pos : 0 < m
  countable : p.Countable
  infinite : p.Infinite
  disj : Disjoint a.s (p ∪ b.s)
  past : Disjoint p b.s
  suppT (i) : Supp σ (a.s ∪ (p ∪ b.s)) (T.tensor i)

  L : Mat R
  w : L → ℤ
  D : Matrix L L R
  e (i : ℤ) : Matrix (S.col a i) L R
  c (i : ℤ) : Matrix L (S.col b i) R
  hom (i j : ℤ) : Matrix (S.col a i) (S.col b j) R

  range_w (l) : w l ∈ Set.Ico 0 m
  gradeD (l t) : D l t ≠ 0 → w l + 1 = w t
  gradeE (i x l) : e i x l ≠ 0 → i = w l
  gradeC (i l x) : c i l x ≠ 0 → w l = i
  suppD : Supp σ p D
  suppE (i) : Supp σ (a.s ∪ p) (e i)
  suppC (i) : Supp σ (p ∪ b.s) (c i)
  suppH (i j) : Supp σ (a.s ∪ (p ∪ b.s)) (hom i j)

  sq : D * D = 0
  evaluation (i j) (h : i+1=j) : pre (S.md a i j) (e j) = e i * D
  coev (i j) (h : i+1=j) (hj : j<m) : post (S.md b i j) (c i) = D * c j
  lift (i j k : ℤ) (hi : i+1=j) (hk : j+1=k) (hj : j<m) :
    T.tensor j = e j * c j + (post (S.md b i j) (hom j i) + pre (S.md a j k) (hom k j))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor

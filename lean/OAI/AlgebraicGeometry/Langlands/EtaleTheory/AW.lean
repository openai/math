module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cosimp

/-! # Alexander–Whitney product -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace CoAb

open Finset

private lemma leibniz_sum {M : Type*} [AddCommGroup M]
    (i j : ℕ) (a b c : ℕ → M)
    (h₁ : ∀ n, n ≤ i → c n = a n)
    (h₂ : ∀ n, c (i + (n+1)) = b (n+1))
    (h₃ : a (i+1) = b 0) :
    ∑ n ∈ range (i+j+2), sgn n • c n =
      (∑ n ∈ range (i+2), sgn n • a n) +
      sgn i • (∑ n ∈ range (j+2), sgn n • b n) := by
  rw [show i+j+2 = i+1+(j+1) by omega, sum_range_add,
    sum_range_succ (fun n => sgn n • a n), h₃,
    sum_range_succ' (fun n => sgn n • b n),
    sgn_succ, neg_smul, sgn_zero, one_smul, smul_add]
  rw [add_assoc, add_comm _ (sgn i • b 0), ← add_assoc (-_), neg_add_cancel, zero_add]
  congr 1
  · exact sum_congr rfl (fun n hn => by rw [h₁ n (Nat.lt_succ_iff.mp (mem_range.mp hn))])
  · rw [smul_sum]
    apply sum_congr rfl
    intro n _
    rw [show i+1+n = i+(n+1) by omega, h₂, sgn_add, smul_smul]

@[ext]
structure Pair (A B C : CoAb) where
  mul (n : ℕ) : A.X n →+ B.X n →+ C.X n
  natural {m n} (α : Δ m n) (x y) :
    C.map α (mul m x y) = mul n (A.map α x) (B.map α y)

namespace Pair

variable {A B C : CoAb} (p : Pair A B C)

def cx : Cx.Pair A.cx B.cx C.cx where
  cup {i j k} e := bi (fun x y => p.mul (k+1)
    (A.map (.front (by omega)) x) (B.map (.back (by omega)) y)) (by simp) (by simp)
  d_cup {i j k} e x y := by
    subst k
    simp only [CoAb.cx, alt_apply, bi_apply_apply, natural,
      map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply, ← map_comp]
    apply leibniz_sum i j
    · intro n h
      rw [Δ.δ_front, Δ.δ_back_of_le _ _ (by omega)]
    · intro n
      rw [Δ.δ_front_of_le _ _ (by omega), Δ.δ_back _ _ (n+1) (by omega)]
    · rw [Δ.δ_last, Δ.front_comp, Δ.δ_zero, Δ.back_comp]

end Pair
end CoAb

namespace CoCx

@[ext]
structure Pair (A B C : CoCx) where
  pair (n : ℕ) : (A.c n).Pair (B.c n) (C.c n)
  natural {m n} (α : Δ m n) : (pair m).Comm (pair n) (A.map α) (B.map α) (C.map α)

namespace Pair

variable {A B C A' B' C' : CoCx} (p : Pair A B C)

def row {j l v : ℕ} (e : j+l=v) : CoAb.Pair (A.row j) (B.row l) (C.row v) where
  mul n := (p.pair n).cup e
  natural α := p.natural α e

def bix : Bix.Pair A.bix B.bix C.bix where
  col {i k u} e := (p.pair (u+1)).pre
    (A.map (.front (by omega))) (B.map (.back (by omega)))
  d_cup e e' := (p.row e').cx.d_cup e

lemma formula {i k u j l v : ℕ} (e : i+k=u) (e' : j+l=v) (x y) :
    (p.bix.col e).cup e' x y = (p.pair (u+1)).cup e'
      ((A.map (.front (by omega))).f j x)
      ((B.map (.back (by omega))).f l y) := rfl

abbrev total := p.bix.total

lemma total_aug : (p.pair 0).Comm p.total A.aug B.aug C.aug := by
  apply p.bix.total_aug
  intro i j k e x y
  rw [formula, Δ.front_self, Δ.back_self, map_id, map_id]
  exact p.natural (.empty 1) e x y

lemma total_comm (p' : Pair A' B' C') (f : A.Hom A') (g : B.Hom B') (h : C.Hom C')
    (hc : ∀ n, (p.pair n).Comm (p'.pair n) (f.hom n) (g.hom n) (h.hom n)) :
    p.total.Comm p'.total f.total g.total h.total := by
  apply p.bix.total_comm
  intro i k u e j l v e' x y
  rw [formula, formula]
  simp only [Hom.bix, f.comm, g.comm]
  exact hc _ e' _ _

end Pair
end CoCx
end OAI.AlgebraicGeometry.Langlands.EtaleTheory

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Pricing the kernel of an evaluation

TP ACT Eval inequality: product-kernel costs bound the loss of degree
when restricting, independently of evaluated images.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith}

/-- Price of kernel for an integral morphism, at slope `x`. -/
def kerCost (A : R.Bundle) {X : R.C} (f : Mor A.obj X) (x : ℝ) : ℝ :=
  (Bundle.of f.ker.obj).dPlus x

section

variable [Coherent R] (A B : R.Bundle) {X Y : R.C}

theorem kerCost_eq_of_exact (i : Mor B.obj A.obj) (f : Mor A.obj Y)
    (hi : i.Monic) (he : ExactA i f) (x : ℝ) :
    A.kerCost f x = B.dPlus x := by
  unfold kerCost
  exact dPlus_iso _ _ (f.ker.incl_monic.iso hi (by rw [Sb.range_incl, he.range])) x

theorem le_kerCost (f : Mor A.obj Y)
    {i : Mor X A.obj} (hi : i.Monic) (h : i ≫ₐ f = 0) (x : ℝ) :
    R.deg X - x * R.rk X ≤ A.kerCost f x := by
  let j := f.ker.lift i (Mor.range_le_ker_iff.mpr h)
  have hj : (j ≫ₐ f.ker.incl).Monic := by
    dsimp [j]
    rwa [Sb.lift_incl]
  exact (Bundle.of f.ker.obj).monic_le_dPlus hj.of_seq x

theorem le_range_add_kerCost (f : Mor A.obj Y)
    {i : Mor X A.obj} (hi : i.Monic) (x : ℝ) :
    R.deg X - x * R.rk X ≤
      R.deg (i ≫ₐ f).range.obj - x * R.rk (i ≫ₐ f).range.obj + A.kerCost f x := by
  have h := A.le_kerCost f ((i ≫ₐ f).ker.incl_monic.seq hi)
    (by rw [Mor.seq_assoc, Mor.ker_incl_seq]) x
  rw [R.deg_exact (i ≫ₐ f).short_factor, R.rk_exact (i ≫ₐ f).short_factor, mul_add]
  linarith only [h]

theorem kerCost_seq (f : Mor A.obj B.obj) (g : Mor B.obj Y) (x : ℝ) :
    A.kerCost (f ≫ₐ g) x ≤ A.kerCost f x + B.kerCost g x := by
  let k := (f ≫ₐ g).ker
  rw [add_comm]
  apply (Bundle.of k.obj).dPlus_le_of_monic
  intro X j hj
  let i := j ≫ₐ k.incl
  have hi : i.Monic := hj.seq k.incl_monic
  refine (A.le_range_add_kerCost f hi x).trans (add_le_add_left ?_ _)
  refine B.le_kerCost g (i ≫ₐ f).range.incl_monic ?_ x
  rw [← Mor.range_le_ker_iff, Sb.range_incl, Mor.range_le_ker_iff]
  dsimp only [i,k]
  rw [Mor.seq_assoc, Mor.seq_assoc, Mor.ker_incl_seq, Mor.seq_zero]


theorem kerCost_bip (f : Mor A.obj X) (g : Mor B.obj Y) (x : ℝ) :
    (A.bip B).kerCost (bip.map f g) x = A.kerCost f x + B.kerCost g x :=
  ((A.bip B).kerCost_eq_of_exact ((Bundle.of f.ker.obj).bip (Bundle.of g.ker.obj)) _ _
    (bip.monic_map f.ker.incl_monic g.ker.incl_monic)
    (bip.exact_map f.exact_ker g.exact_ker) x).trans (dPlus_bip _ _ _)

theorem kerCost_right (f : Mor A.obj X) (x : ℝ) :
    (A.tensor B).kerCost (f ⊗ₐ aid B.obj) x = ((Bundle.of f.ker.obj).tensor B).dPlus x := by
  have he := R.exact_right B.obj
  exact kerCost_eq_of_exact _ _ _ _ (he.map_monic f.ker.incl_monic)
    (he.map_exact f.exact_ker) x

theorem kerCost_left (g : Mor B.obj Y) (x : ℝ) :
    (A.tensor B).kerCost (aid A.obj ⊗ₐ g) x = (A.tensor (Bundle.of g.ker.obj)).dPlus x := by
  have he := R.exact_left A.obj
  exact kerCost_eq_of_exact _ _ _ _ (he.map_monic g.ker.incl_monic)
    (he.map_exact g.exact_ker) x

end

variable [Compatible R] [DeviationAPI] (A B B' : R.Bundle) {X : R.C}

/-- Restricting two axes. At slope `x` where the second restriction is free, the
kernel price of the pair evaluation is bounded by just the kernel price of the
first (at any slope `y`) times the size of `B'`, plus payment for upper slope
deviation on `B'` past `x-y`. -/
theorem kerCost_tensor (f : Mor A.obj X) (g : Mor B.obj B'.obj) {x : ℝ}
    (ha : A.Neutral) (hg : B.kerCost g x = 0) (y : ℝ) :
    (A.tensor B).kerCost (f ⊗ₐ g) x ≤
      B'.rank * A.kerCost f y + (R.rk f.ker.obj) * B'.dPlus (x - y) := by
  have he : aid A.obj ⊗ₐ g ≫ₐ f ⊗ₐ aid B'.obj = f ⊗ₐ g := by
    rw [← tMap_seq, Mor.aid_seq, Mor.seq_aid]
  rw [← he]
  refine ((A.tensor B).kerCost_seq (A.tensor B') _ _ _).trans ?_
  rw [kerCost_left, kerCost_right]
  refine (add_le_add ?_ ?_).trans (zero_add _).le
  · have h := dPlus_tensor_le A (Bundle.of g.ker.obj) 0 x
    have hz := le_antisymm
      ((A.dPlus_le_dAbs 0).trans (A.neutral_iff_dAbs.mp ha).le) (A.dPlus_nonneg 0)
    unfold kerCost at hg
    rwa [zero_add, hz, hg, mul_zero, mul_zero, zero_add] at h
  · have h := dPlus_tensor_le (Bundle.of f.ker.obj) B' y (x-y)
    rwa [add_sub_cancel] at h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

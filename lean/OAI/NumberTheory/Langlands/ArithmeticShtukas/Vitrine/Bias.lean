module

public import OAI.NumberTheory.Langlands.RibbonAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.TensorOp
public import OAI.NumberTheory.Langlands.Valid
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Ribbons at the backdrop

Pick any P1 ribbon. On neutral bundles it is still a ribbon.
Thus **any** positive-rank spectator pad on global wires has
an expression as a genuine ribbon times a rank-one battery. Same
on extra wires if the global ribbon is present through a tensor
functor preserving ranks.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} [NeutralTensor R]

structure Bias (R : Arith) [NeutralTensor R] extends Ribbon R.N where
  rank (x : ℝ) : len R.N (obj x) = Real.exp (-x)

def cutIso {X Y : R.N} (i : IsoA (R.nIncl X) (R.nIncl Y)) : IsoA X Y :=
  ⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩

def biasOfValid {I : Ribbon R.B} (h : I.Valid) : Bias R where
  obj x := (h.neutral x).inN
  mul x y := cutIso (I.mul x y)
  unit := cutIso I.unit
  change x y := I.change x y
  change_self x := I.change_self x
  change_ne n := I.change_ne n
  assoc x y z := I.assoc x y z
  braid x y := I.braid x y
  lunit x := I.lunit x
  runit x := I.runit x
  rank x := h.rank x

theorem exists_bias [Ribbon.API] {Λ : Cardinal} (h : R.EC Λ) : Nonempty (Bias R) := by
  obtain ⟨_,i⟩ := h.ribbon
  exact ⟨biasOfValid i⟩

theorem valid_bias [Ribbon.API] (B : Base) [B.Valid] [NeutralTensor B.R] :
    Nonempty (Bias B.R) :=
  exists_bias B.exists_ec.choose_spec

namespace Bias

variable (i : Bias R) {r : ℝ}

/-- Section-side ribbon of positive rank r. -/
abbrev atRank (r : ℝ) : R.N.op := (i.obj (-Real.log r)).op

abbrev unscale (r : ℝ) : R.N.op := (i.obj (-(-Real.log r))).op

def compensation (r : ℝ) :
    IsoA (i.atRank r ⊗ₒ i.unscale r) (tUnit _) :=
  (i.toRibbon.cancelIso (-Real.log r)).op.symm

theorem calibrated (hr : 0 < r) : len R.N (i.atRank r).unop = r :=
  (i.rank _).trans (by rw [neg_neg, Real.exp_log hr])

theorem inverse_rank (hr : 0 < r) : len R.N (i.unscale r).unop = r⁻¹ :=
  (i.rank _).trans (by rw [neg_neg, Real.exp_neg, Real.exp_log hr])

theorem splits_after {C : Ac.{0}} [Tensor C] (F : TFun R.N.op C)
    (size : C → ℝ)
    (mul : ∀ X Y, size (X ⊗ₒ Y) = size X * size Y)
    (sizes : ∀ Z : R.N.op, size (F Z) = len R.N Z.unop)
    (hr : 0 < r) (X : C) (h : size X = r) :
    ∃ B, size B = 1 ∧ Nonempty (IsoA (F (i.atRank r) ⊗ₒ B) X) := by
  refine ⟨F (i.unscale r) ⊗ₒ X, ?_, ⟨?_⟩⟩
  · rw [mul, sizes, inverse_rank _ hr, h, inv_mul_cancel₀ hr.ne']
  · let e := (F.mul _ _).trans ((F.iso (i.compensation r)).trans F.unit.symm)
    exact (tAssoc ..).symm.trans ((e.tensor (.refl _)).trans (tLUnit _))

theorem splits (hr : 0 < r) (X : R.N.op) (h : len R.N X.unop = r) :
    ∃ B : R.N.op, len R.N B.unop = 1 ∧ Nonempty (IsoA (i.atRank r ⊗ₒ B) X) :=
  i.splits_after (.id _) (fun Z => len R.N Z.unop) (fun Z T => len_tObj Z.unop T.unop)
    (fun _ => rfl) hr X h

end Bias

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

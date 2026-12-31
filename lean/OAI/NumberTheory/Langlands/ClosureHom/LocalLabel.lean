module

public import OAI.ArithmeticGeometry.Langlands.PClosure
public import OAI.NumberTheory.Langlands.FRep
public import OAI.NumberTheory.Langlands.ClosureHom.Open

import Mathlib.FieldTheory.Galois.Infinite

/-!
# Transport of p-adic embeddings to the fixed base
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands

open IntermediateField

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {p : ℕ} [Fact p.Prime]
  (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base)

include hc

namespace ClosureHom

open Analysis.Langlands ArithmeticGeometry.Langlands

theorem finite_of_padic : c.base.Finite := by
  let := normedAlgebraOfIsometry _ hc
  exact LocalFld.finiteDimensional _ _

lemma image_eq_fixedBase :
    c.image (c.finite_of_padic hc) = fixedBase c.galMap.toMonoidHom := by
  change _ = fixedField c.range
  rw [← c.fixingSubgroup_image (c.finite_of_padic hc), InfiniteGalois.fixedField_fixingSubgroup]

/-- The identification with the fixed base. -/
def fixedBaseEquiv : K ≃+* fixedBase c.galMap.toMonoidHom :=
  letI := normedAlgebraOfIsometry _ hc
  ((c.imageEquiv (c.finite_of_padic hc)).trans (equivOfEq (c.image_eq_fixedBase hc))).toRingEquiv

lemma coe_fixedBaseEquiv (x : K) :
    (c.fixedBaseEquiv hc x : QpBar p) = c.emb (c.finite_of_padic hc) x := rfl

lemma fixedBaseEquiv_base (x : ℚ_[p]) :
    c.fixedBaseEquiv hc (c.base x) = algebraMap _ _ x :=
  Subtype.ext (c.emb_base (c.finite_of_padic hc) x)

lemma isometry_fixedBaseEquiv : Isometry (c.fixedBaseEquiv hc) := by
  let := normedAlgebraOfIsometry _ hc
  have := LocalFld.finiteDimensional ℚ_[p] K
  exact isometry_of_isAlgebraic (c.algEmb (c.finite_of_padic hc))

omit [LocalFld K] in
lemma pEmbedding_base (τ : PEmbedding p K) (x : ℚ_[p]) :
    τ.1 (c.base x) = algebraMap _ _ x :=
  DFunLike.congr_fun (ringHom_eq_of_rat_dense (Padic.denseRange_ratCast p)
    (τ.1.comp c.base) (algebraMap ℚ_[p] (QpBar p)) (τ.2.comp hc).continuous
    (isometry_algebraMap _ _).continuous) x

/-- Re-express local labels using the embedded copy in `QpBar`. -/
def labelEquiv :
    PEmbedding p K ≃ (fixedBase c.galMap.toMonoidHom →ₐ[ℚ_[p]] QpBar p) where
  toFun τ := {
    τ.1.comp (c.fixedBaseEquiv hc).symm.toRingHom with
    commutes' := fun x => by
      rw [← c.fixedBaseEquiv_base hc]
      exact (congrArg τ.1 ((c.fixedBaseEquiv hc).symm_apply_apply _)).trans (c.pEmbedding_base hc τ x)
  }
  invFun φ := ⟨φ.toRingHom.comp (c.fixedBaseEquiv hc).toRingHom,
    (isometry_of_isAlgebraic φ).comp (c.isometry_fixedBaseEquiv hc)⟩
  left_inv τ := Subtype.ext (RingHom.ext fun _ =>
    congrArg τ.1 ((c.fixedBaseEquiv hc).symm_apply_apply _))
  right_inv φ := AlgHom.ext fun _ =>
    congrArg φ ((c.fixedBaseEquiv hc).apply_symm_apply _)

lemma labelEquiv_fixedBaseEquiv (τ : PEmbedding p K) (x : K) :
    c.labelEquiv hc τ (c.fixedBaseEquiv hc x) = τ.1 x :=
  congrArg τ.1 ((c.fixedBaseEquiv hc).symm_apply_apply x)

end ClosureHom

end OAI.NumberTheory.Langlands

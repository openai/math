module

public import OAI.NumberTheory.Langlands.BlochKato.Equivariant
public import OAI.NumberTheory.Langlands.Representation.Stationary
public import OAI.NumberTheory.Langlands.BaseExtend

import OAI.NumberTheory.Langlands.ArtinEvaluationModes

/-!
# Harmonic comparison from twisted multiplicities

Formal part of bk:harmonic given harmonic multiplicities for
Artin twists and our equivariant orders. No canonical choice of
isomorphism; via smooth decomposition we choose it once for the
entire tower. Then taking fixed spaces even over a non-Galois
extension gives the comparison there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Langlands

variable [PeriodRings] [LocalWDData]
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {Z H : Type*} [Group Z] [AddCommGroup H] [Module ℂ H]
  (π : Z →* AbsGal F) (hπ : Function.Surjective π) (σ : Representation ℂ Z H)
  (X : FRep (QpBar p) (AbsGal F)) (ι : QpBar p ≃+* ℂ)
  (R : FRep ℂ Z)

/-- Twisting the parameter by τ gives harmonic multiplicity
equal to order for X twisted by τ-dual. -/
def HarmonicInput : Prop :=
  ∀ τ : FRep (QpBar p) (AbsGal F), τ.OpenKer →
    let B := R.tensor ((τ.map ι.toRingHom).comp π)
    FiniteDimensional ℂ (B.ρ.IntertwiningMap σ) ∧
    (B.multIn σ : ℤ) = (X.tensor τ.dual).ordL ι ∅

/-- Selmer tower with coefficients extended to ℂ via ι. -/
abbrev complexTower :=
  letI := ι.toRingHom.toAlgebra
  (X.selmerTower p ∅).extendScalars ℂ

/-- The comparison (includes admissibility). -/
def HarmonicComparison : Prop :=
  (R.ρ.stationary σ π hπ).Admissible ∧
  Nonempty ((complexTower X ι).Equiv (R.ρ.stationary σ π hπ))

section Comparison

variable {π σ X ι R}

theorem HarmonicInput.comparison
    (hm : HarmonicInput π σ X ι R) (hX : X.Geometric) (hw : X.HasWeight ι (-1))
    (ha : (X.selmerTower p ∅).Admissible) (hg : Genuine)
    (he : ∀ τ : FRep ℂ (AbsGal F), τ.OpenKer →
      ∃ A : FRep (QpBar p) (AbsGal F), A.OpenKer ∧ τ.Iso (A.map ι.toRingHom)) :
    HarmonicComparison π hπ σ X ι R := by
  let := ι.toRingHom.toAlgebra
  let S := R.ρ.stationary σ π hπ
  have hh (τ : FRep ℂ (AbsGal F)) (hτ : τ.OpenKer) :
      FiniteDimensional ℂ (τ.ρ.IntertwiningMap S) ∧
      τ.multIn (complexTower X ι) = τ.multIn S := by
    obtain ⟨A,hA,⟨e⟩⟩ := he τ hτ
    let B := R.tensor ((A.map ι.toRingHom).comp π)
    have : FiniteDimensional ℂ (B.ρ.IntertwiningMap σ) := (hm A hA).1
    let es : τ.ρ.IntertwiningMap S ≃ₗ[ℂ] B.ρ.IntertwiningMap σ :=
      (S.homFromCongr e).trans
        (R.ρ.stationaryHom σ π hπ (hA.map ι.toRingHom).smooth)
    refine ⟨es.symm.finiteDimensional, ?_⟩
    calc
      _ = (A.map ι.toRingHom).multIn (complexTower X ι) :=
        ((complexTower X ι).homFromCongr e).finrank_eq
      _ = A.multIn (X.selmerTower p ∅) := A.multIn_extendScalars ℂ _
      _ = B.multIn σ :=
        Int.ofNat_inj.mp ((hg.base hX hw hA).trans (hm A hA).2.symm)
      _ = _ := es.symm.finrank_eq
  have hS : S.Admissible :=
    Representation.admissible_of_artin (fun τ hτ => (hh τ hτ).1)
  exact ⟨hS, ((X.smooth_selmerTower p ∅).extendScalars ℂ).equiv_of_mult
    (ha.extendScalars ℂ) (R.ρ.smooth_stationary σ π hπ)
    hS (fun τ _ hτ => (hh τ hτ).2)⟩

end Comparison

section Levels

open scoped TensorProduct
open Langlands.FinPlace

variable {π σ X R hπ}
  [Algebra (QpBar p) ℂ]
  (e : ((X.selmerTower p ∅).extendScalars ℂ).Equiv (R.ρ.stationary σ π hπ))
  {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  (i : ClosureHom F K) (j : ClosureHom F L)
omit [LocalWDData]

/-- Comparison restricted to K-level. Here `above i.base ∅`
is just ∅ (`FinPlace.above_empty`). Use with algebra structure
given by ι. -/
def levelComparison :
    ℂ ⊗[QpBar p] (X.galRes i).selmer (above i.base ∅) ≃ₗ[ℂ]
      (R.ρ.linHom σ).fixed (i.range.comap π) :=
  let d : (((X.selmerTower p ∅).extendScalars ℂ).along i.range.subtype).Equiv
      ((R.ρ.stationary σ π hπ).along i.range.subtype) :=
    .mk e.toLinearEquiv fun g => e.isIntertwining' g
  ((X.selmerFixedEquiv p ∅ i).baseChange _ _ _ _) ≪≫ₗ
    (X.selmerTower p ∅).extendFixed ℂ i.range ≪≫ₗ
    d.restrictToInvariants ≪≫ₗ
    R.ρ.stationary_fixed σ π hπ i.range (i.isOpenEmbedding_galMap i.finite).isOpen_range

lemma levelComparison_tmul (a x) :
    (levelComparison e i (a ⊗ₜ[QpBar p] x)).val =
      R.ρ.stationaryInc σ π hπ (e (a ⊗ₜ[QpBar p] (X.selmerFixedEquiv p ∅ i x).val)) := rfl

/-- Naturality for all trace relations in the tower (restrict,
conjugate or corestrict). -/
lemma levelComparison_trace {I : Type*} [Fintype I] (z : I → Z)
    (x : (X.galRes i).selmer (above i.base ∅))
    (y : (X.galRes j).selmer (above j.base ∅))
    (h : X.galAtGerm j y = ∑ r, X.germRep (π (z r)) (X.galAtGerm i x))
    (a : ℂ) :
    (levelComparison e j (a ⊗ₜ[QpBar p] y)).val =
      ∑ r, R.ρ.linHom σ (z r) (levelComparison e i (a ⊗ₜ[QpBar p] x)).val := by
  have h' : (X.selmerFixedEquiv p ∅ j y).val =
      ∑ r, X.selmerTower p ∅ (π (z r)) (X.selmerFixedEquiv p ∅ i x).val := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact h
  simp_rw [levelComparison_tmul]
  rw [h',TensorProduct.tmul_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  have he (g) (v) :
      e (((X.selmerTower p ∅).extendScalars ℂ) g v) =
        R.ρ.stationary σ π hπ g (e v) := DFunLike.congr_fun (e.isIntertwining' g) v
  rw [← Representation.extendScalars_tmul, he, Representation.stationaryInc_apply]

/-- Galois equivariance. On the right the stationary action is
expressed via an arbitrary lift z, which thus depends only on its
image in `i.base.Gal`. -/
lemma levelComparison_gal (h : i.base.IsGalois) (z u) :
    (levelComparison e i
        ((X.selmerGal p ∅ i h).extendScalars ℂ (i.res i.finite h (π z)) u)).val =
      R.ρ.linHom σ z (levelComparison e i u).val := by
  induction u using TensorProduct.inductionOn with
  | add _ _ ih jh => rw [map_add,map_add,map_add,Submodule.coe_add,Submodule.coe_add,ih,jh,map_add]
  | tmul a x =>
    rw [Representation.extendScalars_tmul]
    have h' := levelComparison_trace e i i (fun _ : Unit => z)
      x (X.selmerGal p ∅ i h (i.res i.finite h (π z)) x) (by
        rw [Fintype.sum_unique]
        exact X.galAtGerm_selmerGal ..) a
    rwa [Fintype.sum_unique] at h'

end Levels

end OAI.NumberTheory.Langlands.BlochKato

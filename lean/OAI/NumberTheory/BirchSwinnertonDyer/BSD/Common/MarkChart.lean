module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.MarkCris
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TangentExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults

/-!
# Tangent identification with marks present

Adding marks does not change the de Rham tangent: the quotient consists
of trivial representations of weight zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix

namespace BSD.Common

open P4 Hodge

variable {Y : GS ℚ} [Y.IsSemiAV] {a : Shape} (M : OneMotive Y a) (p : Nat.Primes)

variable (Y) in
theorem GS.cof_weights : Weights (base p) (Y.cof.localRep p).V 0 1 :=
  (lieComparison (base p) _).weights.iso (Y.vpCofIsoAt p p).symm

namespace OneMotive

private lemma triv_weights : Weights (base p) ((Coeff.triv a).localRep p).V 0 0 := by
  have h : ∀ g, ((Coeff.triv a).localRep p).V.ρ g = 1 := by
    intro g
    refine LinearMap.ext fun v => ?_
    rw [MatRep.toCRep_ρ_apply, MatRep.rational_act]
    change (1 : Matrix a a ℤ_[p]).map _ *ᵥ v = v
    rw [Matrix.map_one, Matrix.one_mulVec] <;> simp
  exact (artin_isPotST_weights
    ((Set.finite_singleton 1).subset (Set.range_subset_iff.mpr h))).2

theorem cof_weights : Weights (base p) (M.cof.localRep p).V 0 1 :=
  Weights.extension (M.cof_isDR p)
    (M.injective_ι_atPrimeV p p) (M.exact_atPrimeV p p) (M.surjective_π_atPrimeV p p)
    (Y.cof_weights p) ⟨top_unique ((triv_weights p).1.ge.trans (DR.fil_anti _ _ (by decide))),
      (triv_weights p).2⟩

theorem tangent_bijective : Function.Bijective (Tangent.map (base p) (M.ι.localV p)) :=
  Tangent.map_bijective (M.cof_isDR p)
    (M.injective_ι_atPrimeV p p) (M.exact_atPrimeV p p) (M.surjective_π_atPrimeV p p)
    (triv_weights p)

def cofLieChart :
    Tangent (base p) (M.cof.localRep p).V ≃ₗ[ℚ_[p]] Y.LieOver ℚ_[p] :=
  (LinearEquiv.ofBijective _ (M.tangent_bijective p)).symm.trans (Y.cofLieChart p)

lemma cofLieChart_symm (x : Y.LieOver ℚ_[p]) :
    (M.cofLieChart p).symm x =
      Tangent.map (base p) (M.ι.localV p) ((Y.cofLieChart p).symm x) :=
  rfl

lemma cofLieChart_map_ι (t : Tangent (base p) (Y.cof.localRep p).V) :
    M.cofLieChart p (Tangent.map (base p) (M.ι.localV p) t) = Y.cofLieChart p t := by
  apply (M.cofLieChart p).symm.injective
  rw [LinearEquiv.symm_apply_apply, M.cofLieChart_symm, LinearEquiv.symm_apply_apply]

def tangentBasis {I : Type*} (b : Module.Basis I ℚ Y.Lie) :
    Module.Basis I ℚ_[p] (Tangent (base p) (M.cof.localRep p).V) :=
  (Y.lieBasisOver ℚ_[p] b).map (M.cofLieChart p).symm

lemma tangentBasis_apply {I : Type*} (b : Module.Basis I ℚ Y.Lie) (i : I) :
    M.tangentBasis p b i = (M.cofLieChart p).symm (Y.lieBasisOver ℚ_[p] b i) := by
  rw [tangentBasis, Module.Basis.map_apply]

lemma cofLieChart_primCris {i : a} (hi : M.point i ∈ Y.boundedAt p) :
    M.cofLieChart p (Tangent.mk (base p) _ (Cris.toDR (base p) _ (M.primCris p i))) =
      Y.padicLogOver ℚ_[p] ⟨Y.extend ℚ ℚ_[p] (M.point i), hi⟩ := by
  rw [tangent_primCris M p hi, cofLieChart_map_ι, LinearEquiv.apply_symm_apply]

lemma cofLieChart_empty : Y.emptyMotive.cofLieChart p = Y.cofLieChart p := by
  have h (x) := Y.emptyMotive.cofLieChart_map_ι p x
  rw [ι_empty, Coeff.id_localV, Tangent.map_id] at h
  exact LinearEquiv.ext h

end OneMotive
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC
public import Mathlib.RingTheory.Noetherian.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.PerfectDual

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
Finiteness and coefficient change on finite-type spaces.
-/

open Function DG

variable {X : Type} [TopologicalSpace X]

namespace FiniteType
variable (h : FiniteType X)
include h

theorem homology : Module.Finite ℤ (Ch X).H := h

/-- Cohomology with finite module coefficients is finite over a Noetherian ring. -/
theorem finite (R M : Type) [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : Module.Finite R (Betti X M) := by
  have := h.homology
  have : Module.Finite R (Raw X M).H := dualOver.finite_H_module _ _ _ _
  exact Module.Finite.of_surjective (bQ_linear X M R).map (bQ_bijective X M).2

theorem finite_self (R : Type) [CommRing R] [IsNoetherianRing R] : Module.Finite R (Betti X R) :=
  h.finite _ _

theorem finite_type (M : Type) [AddCommGroup M] [Finite M] : Finite (Betti X M) := by
  have := h.homology
  have : Finite (Raw X M).H := dualOver.finite_H _ _ _
  exact Finite.of_surjective _ (bQ_bijective X M).2

/-- Only finitely many degrees of cohomology, uniformly in coefficients. -/
theorem finite_vanish :
    ∃ s : Finset ℤ, ∀ (M : Type) [AddCommGroup M] (i : ℤ), i ∉ s → (Betti X M).Vanishes i := by
  have := h.homology
  obtain ⟨s,hs⟩ := dualOver.finite_H_vanish (Ch X) ℤ
  exact ⟨s,fun M _ i hi => (hs M i hi).of_surjective (bQ X M) (bQ_bijective X M).2⟩

theorem bddAbove (M : Type) [AddCommGroup M] : (Betti X M).BddAbove := by
  obtain ⟨s,hs⟩ := h.finite_vanish
  obtain ⟨j,hj⟩ := s.bddAbove
  exact ⟨j,fun i hi => hs M i (fun he => hi.not_ge (hj he))⟩

theorem free_iff : Module.Free ℤ (Betti X ℤ) ↔ Module.Free ℤ (Ch X).H := by
  have := h.homology
  exact ((q_qi X ℤ).free_iff (q_linear X ℤ ℤ)).symm.trans (dualOver.free_H_iff _ _)

variable {R S : Type} [CommRing R] [CommRing S]
  {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]

omit h in
private theorem of_raw (σ : R →+* S) (u : M →+ N) (hu : IsBC σ u)
    (h' : ((Ch X).dualCoeff u).QBC σ) : (coeff X u).QBC σ :=
  h'.transport (coeff_semilinear X u σ hu.map_smul)
    (q_linear X M R) (q_linear X N S) (q_qi X M) (q_qi X N)
    (fun a => (coeff_q u a).symm)

/-- Flat base change for Betti. -/
theorem qbc (σ : R →+* S) (u : M →+ N) (hu : IsBC σ u) (hσ : σ.Flat) :
    (coeff X u).QBC σ := by
  have := h.homology
  exact of_raw _ _ hu (dualOver.qbc _ _ u.toIntLinearMap hu hσ)

theorem qbc_ring (σ : R →+* S) (hσ : σ.Flat) :
    (coeff X σ.toAddMonoidHom).QBC σ :=
  h.qbc σ _ (.ring σ) hσ

variable [Module.Free ℤ (Betti X ℤ)]

/-- Unrestricted base change in the integral-free case. -/
theorem qbc_of_free (σ : R →+* S) (u : M →+ N) (hu : IsBC σ u) :
    (coeff X u).QBC σ := by
  have := h.homology
  have := h.free_iff.mp inferInstance
  exact of_raw _ _ hu (dualOver.qbc_of_free _ _ u.toIntLinearMap hu)

theorem qbc_ring_of_free (σ : R →+* S) : (coeff X σ.toAddMonoidHom).QBC σ :=
  h.qbc_of_free _ _ (.ring σ)

section
variable (R)

theorem free (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M] :
    Module.Free R (Betti X M) := by
  have := h.homology
  have := h.free_iff.mp inferInstance
  exact ((q_qi X M).free_iff (q_linear X M R)).mp (dualOver.free_H _ _ _ _)

theorem free_self : Module.Free R (Betti X R) := h.free R R

theorem finite_of_free (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite R (Betti X M) := by
  have := h.homology
  have := h.free_iff.mp inferInstance
  have := dualOver.finite_module (Ch X).H ℤ M R
  exact Module.Finite.equiv
    (LinearEquiv.ofBijective (bEval_linear X M R).map (bEval_bijective X M)).symm

theorem finite_self_of_free : Module.Finite R (Betti X R) := h.finite_of_free R R

theorem finrank_eq [Nontrivial R] :
    Module.finrank R (Betti X R) = Module.finrank ℤ (Betti X ℤ) := by
  have := h.finite_self ℤ
  exact (h.qbc_ring_of_free (Int.castRingHom R)).bc.finrank_eq

theorem eval_bijective (M : Type) [AddCommGroup M] :
    Bijective (fun a : Betti X M => (bEval X M a).val : Betti X M → ((Ch X).H →ₗ[ℤ] M)) := by
  have := h.homology
  have := h.free_iff.mp inferInstance
  exact (dualOver.toAll _ _ _ ℤ).bijective.comp (bEval_bijective X M)

theorem eval_basis_bijective {ι : Type} (b : Module.Basis ι ℤ (Ch X).H)
    (M : Type) [AddCommGroup M] :
    Bijective (fun a i => bEval X M a (b i)) :=
  (b.constr ℤ).symm.bijective.comp (h.eval_bijective M)

end
end FiniteType
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

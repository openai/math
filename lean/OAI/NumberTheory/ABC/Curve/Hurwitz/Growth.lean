module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.PolynomialModule
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# The growth filtration on the dual

Degree here means growth relative to the original filtration, regardless
of any choice of basis.
-/

@[expose] public section
namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}

/-- Dual form of degree ≤ d. -/
def Growth (V : ℕ → Submodule k A) (f : Dual k[X] A) (d : ℕ) : Prop :=
  ∀ i, ∀ x ∈ V i, (f x).natDegree ≤ i + d

variable [IsScalarTower k k[X] A]

/-- A single high enough step of the filtration detects growth. -/
lemma DegreeFiltration.growth_test (h : DegreeFiltration V N g) :
    ∀ᶠ s in atTop, ∀ (f : Dual k[X] A) (d : ℕ),
      (∀ x ∈ V s, (f x).natDegree ≤ s + d) → Growth V f d := by
  filter_upwards [eventually_forall_ge_atTop.mpr h.generation] with s hs
  intro f d hf i
  rcases le_total s i with hi | hi
  · induction i, hi using Nat.le_induction with
    | base => exact hf
    | succ i hi ih =>
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hs i hi x hx
      rw [parameter, ← Algebra.smul_def, map_add, map_smul, smul_eq_mul]
      refine natDegree_add_le_of_degree_le ((ih y hy).trans (by omega)) ?_
      exact (natDegree_mul_le_of_le natDegree_X_le (ih z hz)).trans (by omega)
  · intro x hx
    by_cases H : f x = 0
    · simp [H]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have E := hf _ (h.of_smul (natDegree_X_pow_le n) hx)
    rw [map_smul, smul_eq_mul, natDegree_X_pow_mul _ H] at E
    omega

/-- Every dual form has bounded growth. -/
lemma DegreeFiltration.growth (h : DegreeFiltration V N g) (f : Dual k[X] A) :
    ∀ᶠ d in atTop, Growth V f d := by
  obtain ⟨s, hs⟩ := h.growth_test.exists
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.mp (h.finite s)
  have hev : ∀ᶠ d in atTop, ∀ x ∈ S, (f x).natDegree ≤ d :=
    (eventually_all_finite S.finite_toSet).mpr fun _ _ ↦ eventually_ge_atTop _
  filter_upwards [hev] with d hd
  suffices H : V s ≤ (degreeLE k d).comap (f.restrictScalars k) by
    refine hs f d fun x hx ↦ le_trans ?_ (Nat.le_add_left d s)
    exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (H hx))
  rw [← hS, Submodule.span_le]
  exact fun x hx ↦ mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (hd x hx))

end OAI.NumberTheory.ABC.Curve.Hurwitz

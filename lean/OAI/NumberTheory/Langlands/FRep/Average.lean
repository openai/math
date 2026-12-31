module

public import OAI.NumberTheory.Langlands.FRep.Fixed
public import OAI.NumberTheory.Langlands.FRep.Continuous
public import OAI.MeasureTheory.Langlands.HaarProb
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Compact averaging

Averaging as an endomorphism, and a trace formula for restriction to invariants.
We use scalar integrals (no topology on the representation space needed).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open MeasureTheory.Langlands

open _root_.MeasureTheory Module

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {X : FRep ℂ K}

theorem IsContinuous.coeff_integrable (h : X.IsContinuous) (x : X) (ℓ : X →ₗ[ℂ] ℂ) :
    Integrable (fun g => ℓ (X.ρ g x)) (haarProb K) :=
  (h x ℓ).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [TopologicalSpace K] in
private theorem eq_of_dual {x y : X} (h : ∀ ℓ : X →ₗ[ℂ] ℂ, ℓ x = ℓ y) : x = y :=
  (Module.evalEquiv ℂ X).injective (LinearMap.ext h)

private theorem exists_average (h : X.IsContinuous) :
    ∃ A : Module.End ℂ X, ∀ x (ℓ : X →ₗ[ℂ] ℂ),
      ℓ (A x) = ∫ g, ℓ (X.ρ g x) ∂haarProb K := by
  let d (x : X) : Module.Dual ℂ (Module.Dual ℂ X) := {
    toFun ℓ := ∫ g, ℓ (X.ρ g x) ∂haarProb K
    map_add' ℓ m := integral_add (h.coeff_integrable x ℓ) (h.coeff_integrable x m)
    map_smul' a ℓ := integral_smul a _
  }
  let a (x : X) := (Module.evalEquiv ℂ X).symm (d x)
  have ha (x) (ℓ : X →ₗ[ℂ] ℂ) :
      ℓ (a x) = ∫ g, ℓ (X.ρ g x) ∂haarProb K :=
    LinearMap.congr_fun ((Module.evalEquiv ℂ X).apply_symm_apply (d x)) ℓ
  let A : Module.End ℂ X := {
    toFun := a
    map_add' x y := by
      apply eq_of_dual
      intro ℓ
      simp only [ha, map_add]
      exact integral_add (h.coeff_integrable x ℓ) (h.coeff_integrable y ℓ)
    map_smul' c x := by
      apply eq_of_dual
      intro ℓ
      simp only [ha, map_smul, integral_smul, RingHom.id_apply]
  }
  exact ⟨A, ha⟩

variable (X)

/-- Averaging endomorphism. -/
@[no_expose] def average (h : X.IsContinuous) : Module.End ℂ X :=
  (exists_average h).choose

theorem apply_average (h : X.IsContinuous) (x : X) (ℓ : X →ₗ[ℂ] ℂ) :
    ℓ (X.average h x) = ∫ g, ℓ (X.ρ g x) ∂haarProb K :=
  (exists_average h).choose_spec x ℓ

theorem ρ_average (h : X.IsContinuous) (x : X) (g : K) :
    X.ρ g (X.average h x) = X.average h x := by
  apply eq_of_dual
  intro ℓ
  rw [← LinearMap.comp_apply, apply_average, apply_average]
  simp only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul]
  exact integral_mul_left_eq_self (fun y => ℓ (X.ρ y x)) g

theorem average_eq (h : X.IsContinuous) {x : X} (hx : ∀ g, X.ρ g x = x) :
    X.average h x = x := by
  apply eq_of_dual
  intro ℓ
  rw [apply_average]
  simp [hx]

theorem average_ρ (h : X.IsContinuous) (x : X) (g : K) :
    X.average h (X.ρ g x) = X.average h x := by
  apply eq_of_dual
  intro ℓ
  rw [apply_average, apply_average]
  simp only [← Module.End.mul_apply, ← map_mul]
  exact integral_mul_right_eq_self (fun y => ℓ (X.ρ y x)) g

theorem trace_comp_average (h : X.IsContinuous) (T : Module.End ℂ X) :
    LinearMap.trace ℂ X (T ∘ₗ X.average h) =
      ∫ g, LinearMap.trace ℂ X (T ∘ₗ X.ρ g) ∂haarProb K := by
  let b := Module.finBasis ℂ X
  have htr (U : Module.End ℂ X) :
      LinearMap.trace ℂ X (T ∘ₗ U) =
        ∑ i, (b.coord i ∘ₗ T) (U (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
    rfl
  simp only [htr, apply_average]
  rw [integral_finsetSum]
  exact fun i _ => h.coeff_integrable (b i) _

theorem trace_on_invariants (h : X.IsContinuous) (p : Submodule ℂ X)
    (hp : ∀ x, x ∈ p ↔ ∀ g, X.ρ g x = x)
    (T : Module.End ℂ X) (t : Module.End ℂ p)
    (ht : ∀ x, (t x : X) = T x) :
    LinearMap.trace ℂ p t =
      ∫ g, LinearMap.trace ℂ X (T ∘ₗ X.ρ g) ∂haarProb K := by
  let a : X →ₗ[ℂ] p := (X.average h).codRestrict p
    (fun x => (hp _).mpr (X.ρ_average h x))
  have et : t = a ∘ₗ (T ∘ₗ p.subtype) := by
    ext x
    change (t x : X) = X.average h (T x)
    rw [← ht, X.average_eq h ((hp _).mp (t x).2)]
  rw [← trace_comp_average X h, et, LinearMap.trace_comp_comm']
  rfl

theorem integral_char (h : X.IsContinuous) :
    ∫ g, X.char g ∂haarProb K = X.fixedDim ⊤ := by
  simpa [char, fixedDim] using
    (X.trace_on_invariants h (X.fixedSubmodule ⊤) (by simp) LinearMap.id 1 (fun _ => rfl)).symm

section Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Y : FRep ℂ G) (S : Subgroup G)
  [CompactSpace S] [MeasurableSpace S] [BorelSpace S]

theorem fixedDim_eq_integral (h : Y.IsContinuous) :
    (Y.fixedDim S : ℂ) = ∫ x : S, Y.char x ∂haarProb S := by
  have e := (Y.comp S.subtype).integral_char (h.comp _ continuous_subtype_val)
  rw [fixedDim_comp, ← MonoidHom.range_eq_map, S.range_subtype] at e
  exact e.symm

theorem char_fixed_eq_integral [S.Normal] (h : Y.IsContinuous) (g : G) :
    (Y.fixed S).char g = ∫ x : S, Y.char (g * x) ∂haarProb S := by
  rw [char]
  refine ((Y.comp S.subtype).trace_on_invariants
    (h.comp _ continuous_subtype_val) (Y.fixedSubmodule S) (fun _ => Iff.rfl)
    (Y.ρ g) ((Y.fixed S).ρ g) (fun _ => rfl)).trans ?_
  simp only [char, map_mul]
  rfl

end Subgroup

end OAI.NumberTheory.Langlands.FRep

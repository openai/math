module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PriceTail
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Weights in the disk and narrow formulas
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open _root_.NumberField InfinitePlace

variable {K : Type} [Field K] [NumberField K]

lemma favg_places {f : (K →+* ℂ) → ℝ} (g : InfinitePlace K → ℝ) (h : ∀ σ, f σ = g (mk σ)) :
    favg f = ∑ v, ((v.mult : ℝ) / Module.finrank ℚ K) * g v := by
  classical
  rw [favg_eq,Embeddings.card, ← Finset.sum_fiberwise _ mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g v)
    (fun σ hσ => by rw [h σ,(Finset.mem_filter.mp hσ).2]),
    Finset.sum_const,nsmul_eq_mul,card_filter_mk_eq]
  ring

open Polynomial
open scoped ComplexConjugate

omit [NumberField K] in
/-- Invariance of the set under disk max. -/
lemma evals_conj (Q : K[X]) (x : K) (s : ℝ) (σ τ : K →+* ℂ)
    (h : mk σ = mk τ) :
    (fun z => ‖(Q.map σ).eval z‖) '' Metric.closedBall (σ x) s =
      (fun z => ‖(Q.map τ).eval z‖) '' Metric.closedBall (τ x) s := by
  suffices ∀ σ τ : K →+* ℂ, mk σ = mk τ →
      (fun z => ‖(Q.map σ).eval z‖) '' Metric.closedBall (σ x) s ⊆
      (fun z => ‖(Q.map τ).eval z‖) '' Metric.closedBall (τ x) s from
    (this σ τ h).antisymm (this τ σ h.symm)

  intro σ τ h
  rcases mk_eq_iff.mp h with rfl|rfl
  · exact subset_rfl
  rintro _ ⟨z,hz,rfl⟩
  let c := (starRingEnd ℂ)
  refine ⟨c z, ?_, ?_⟩
  · change c z ∈ Metric.closedBall (c (σ x)) _
    simpa [c,Metric.mem_closedBall] using hz
  · change ‖(Q.map (c.comp σ)).eval (c z)‖ = _
    rw [← map_map, eval_map_apply]
    simp [c]


lemma diskZ_conj (r : Reading) {K : GField} (inc : r.F ≤ K) (Q : K[X])
    (c : ℝ) (D : InfinitePlace K → ℝ) (σ τ : K →+* ℂ) (h : mk σ = mk τ) :
    r.diskZ inc Q c (D ∘ mk) σ = r.diskZ inc Q c (D ∘ mk) τ := by
  ext
  simp only [Reading.diskZ,Function.comp_apply,h]
  rw [evals_conj _ _ _ _ _ h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

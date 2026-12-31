module

public import OAI.Analysis.AsymptoticField.DifferentiatedBounds
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

public section
namespace AsymptoticField

open AsymptoticField MovingDomain
open scoped FastCol

variable [Scale]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [ModelVectorSpace E E₀] [ColFD E]

variable {f : 𝓡 → E} {A : ℝ}

section

/-- On the unit valuation disc, Tate gives slit continuation
by approximating with interpolation polynomials. -/
theorem IsTate.fare (h : IsTate f) (hb : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ A) :
    Fare f A := by
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have hA := (norm_nonneg _).trans (hb 0 (by simp))
  apply LineExtensionBound.of_approx
  intro ε hε
  obtain ⟨n, hn⟩ := h ε hε
  obtain ⟨u, hu⟩ := InfResidue.fin 𝓡 n
  refine ⟨fun x => ∑ i, Tate.cardinal u i x • f (u i), ?_,
    fun _ hx => hn.interpolate hu (norm_le_of_slit hx)⟩
  apply LineExtensionBound.mono _ (le_add_of_nonneg_right hε.le)
  refine LineExtensionBound.sum hA fun i _ => ?_
  have hc : Fare (Tate.cardinal u i) 1 := by
    refine LineExtensionBound.sum zero_le_one fun j _ => ?_
    exact ((LineExtensionBound.fare_id.pow j.val).mul (.const _ _)).mono
      (by simpa using hu.norm_vandermonde_inv_le j i)
  exact (hc.smul (.const _ _)).mono (by simpa using hb _ (hu.norm_le i))

theorem BDisc.fare (h : BDisc f A) {r : 𝓡} (hr : ‖r‖ < 1) :
    Fare (fun t => f (r * t)) A :=
  IsTate.fare (h.tate hr) (h.norm_le_rescale hr)

theorem BDisc.fare_sub (h : BDisc f A) {r : 𝓡} (hr : ‖r‖ < 1) :
    Fare (fun t => f (r * t) - f 0) (‖r‖ * A) := by
  have : CompleteSpace E := ModelVectorSpace.complete
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  refine IsTate.fare ((h.tate hr).sub (.const _)) (fun t ht => ?_)
  refine (h.norm_sub_le (BDisc.norm_rescale hr ht) (y := 0) (by simp)).trans ?_
  rw [sub_zero, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) ht) h.nonneg

end

namespace MovingDomain

/-- Restrict slit prices to valuation discs via derivative bounds. -/
theorem LineExtensionBound.bdisc (h : Fare f A) : BDisc f A := by
  simpa using BDisc.of_cjet_line isOpen_slit h.reg_slit
    (fun _ hx => h.cjet_slit hx) (x := 0) (v := 1) (by simp)
    (fun t ht => by simpa using slit_of_norm_lt ht)

theorem bdisc_iff_fare :
    BDisc f A ↔ ∀ r : 𝓡, ‖r‖ < 1 → Fare (fun t => f (r * t)) A := by
  refine ⟨fun h _ hr => BDisc.fare h hr, fun h => ?_⟩
  have key (r : 𝓡) (hr : ‖r‖ < 1) : IsTate (fun t => f (r * t)) ∧ ‖f r‖ ≤ A := by
    obtain ⟨s, h1, ne, hs⟩ := BDisc.exists_larger hr
    have k := (h s h1).bdisc
    have es : s * (r / s) = r := mul_div_cancel₀ _ ne
    exact ⟨by simpa only [← mul_assoc, es] using k.tate hs, by simpa [es] using k.norm_le hs⟩
  exact ⟨fun hr => (key _ hr).1, fun hr => (key _ hr).2⟩

end MovingDomain
end AsymptoticField

end

end OAI.Analysis

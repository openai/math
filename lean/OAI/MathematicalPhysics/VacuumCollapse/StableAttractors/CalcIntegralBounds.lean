module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrating a constant bound on a region

No measurability assumptions needed here. (Other applications often
want integrability too: for an absolute-integral Dom calculus see
`Gauge.MassDom`.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Gauge} {K : Scale} {r : ℋ ℝ} {m b : ℝ}

section
variable {α : Type*} [MeasurableSpace α]
  {μ : ℋ (Measure α)} {s : ℋ (Set α)} {f : ℋ (α → E)}

theorem Gauge.Dom.setIntegral (hs : Ev (μ s < ⊤))
    (hf : ∀ x : ℋ α, Ev (x ∈ s) → G.Dom (f x) r) :
    G.Dom (∫ x in s, f x ∂μ) (μ.real s * r) := by
  rcases isEmpty_or_nonempty α with empty | _
  · exact zero.congr (Ev.all (by intro; rw [Subsingleton.elim s ∅, setIntegral_empty]))
  obtain ⟨c, hc, h⟩ := uniform (a := fun _ => r) hf
  apply hc.apply
  evt [hs, h]
  rw [abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm (μ.real s), ← mul_assoc]
  exact norm_setIntegral_le_of_norm_le_const hs h.2

theorem Scale.Bd.setIntegral (hs : Ev (μ s < ⊤)) (hv : K.Bd m (μ.real s))
    (hf : ∀ x : ℋ α, Ev (x ∈ s) → K.Bd b (f x)) :
    K.Bd (m+b) (∫ x in s, f x ∂μ) :=
  of_dom_bd (.setIntegral hs fun x hx => (hf x hx).dom) (hv.mul (K.pow_mag _).bd)

theorem Scale.Negl.setIntegral (hs : Ev (μ s < ⊤)) (hv : K.Modt (μ.real s))
    (hf : ∀ x : ℋ α, Ev (x ∈ s) → K.Negl (f x)) :
    K.Negl (∫ x in s, f x ∂μ) := by
  obtain ⟨a, ha⟩ := hv
  exact fun b => (ha.setIntegral hs fun x hx => hf x hx (b-a)).mono (add_sub_cancel ..).le

end

variable {s t : ℋ ℝ} {f : ℋ (ℝ → E)}

theorem Gauge.Dom.intervalIntegral
    (hf : ∀ x : ℋ ℝ, Ev (x ∈ uIcc s t) → G.Dom (f x) r) :
    G.Dom (∫ x in s..t, f x) ((t-s) * r) := by
  obtain ⟨c, hc, h⟩ := uniform (a := fun _ => r) hf
  apply hc.apply
  evt [h]
  rw [abs_mul, mul_comm |t-s|, ← mul_assoc]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
    h.2 x (uIoc_subset_uIcc hx)

theorem Scale.Bd.intervalIntegral (hv : K.Bd m (t-s))
    (hf : ∀ x : ℋ ℝ, Ev (x ∈ uIcc s t) → K.Bd b (f x)) :
    K.Bd (m+b) (∫ x in s..t, f x) :=
  of_dom_bd (.intervalIntegral fun x hx => (hf x hx).dom) (hv.mul (K.pow_mag _).bd)

theorem Scale.Negl.intervalIntegral (hv : K.Modt (t-s))
    (hf : ∀ x : ℋ ℝ, Ev (x ∈ uIcc s t) → K.Negl (f x)) :
    K.Negl (∫ x in s..t, f x) := by
  obtain ⟨a, ha⟩ := hv
  exact fun b => (ha.intervalIntegral fun x hx => hf x hx (b-a)).mono (add_sub_cancel ..).le

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

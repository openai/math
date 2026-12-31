module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tab

An allowance for a nonnegative error.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c : ℝ} {e f : Ω → ℝ}

structure Tab (μ : Measure Ω) (c : ℝ) (e : Ω → ℝ) : Prop where
  val : ∀ w, 0 ≤ e w
  integrable : Integrable e μ
  pay : ∫ w, e w ∂μ ≤ c

lemma Tab.nonneg (h : Tab μ a e) : 0 ≤ a :=
  (integral_nonneg h.val).trans h.pay

lemma Tab.weaken (h : Tab μ a e) (hab : a ≤ b) : Tab μ b e :=
  ⟨h.val,h.integrable,h.pay.trans hab⟩

lemma Tab.zero (μ : Measure Ω) : Tab μ 0 (fun _ => 0) :=
  ⟨fun _ => le_rfl, integrable_zero .., by simp⟩

lemma Tab.const [IsProbabilityMeasure μ] (ha : 0 ≤ a) : Tab μ a (fun _ => a) :=
  ⟨fun _ => ha, integrable_const _, by simp⟩

lemma Tab.add (he : Tab μ a e) (hf : Tab μ b f) : Tab μ (a+b) (fun w => e w + f w) where
  val w := add_nonneg (he.val w) (hf.val w)
  integrable := he.integrable.add hf.integrable
  pay := by rw [integral_add he.integrable hf.integrable]; exact add_le_add he.pay hf.pay

lemma Tab.mul (he : Tab μ a e) (hc : 0 ≤ c) : Tab μ (c*a) (fun w => c * e w) where
  val w := mul_nonneg hc (he.val w)
  integrable := he.integrable.const_mul _
  pay := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left he.pay hc

end OAI.NumberTheory.Langlands.BlochKato.Cal

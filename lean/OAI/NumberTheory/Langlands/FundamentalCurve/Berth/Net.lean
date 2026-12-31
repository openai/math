module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Far
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Mass

/-!
Numerical comparison with the far probes. Charges `Paid` use outer bounds;
no measurability assumption on the approximations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Berth

open _root_.MeasureTheory Filter TimeGroup
open scoped Topology

variable {G : Ground} [G.Places]

/-- Match generic length to a far reading past the two aggregations, ultralimit and
integration against Haar-type measure. Input far values use absolute lengths (the
local duration divides them here). -/
def Net (γ : Ultrafilter G.Far) (x : ℝ) (f : G.Z → G.Far → ℝ) : Prop :=
  ∃ l : G.Z → ℝ, (∀ a, Tendsto (fun i => f a i / i.duration a) γ (𝓝 (l a))) ∧
    Integrable l (kappa G.K) ∧ x = ∫ a, l a ∂(kappa G.K)

/-- Bounded above by a far value matching at most the given budget. -/
def Paid (γ : Ultrafilter G.Far) (f : G.Z → G.Far → ℝ) (b : ℝ) : Prop :=
  ∃ g c, (∀ a, ∀ᶠ i in γ, f a i ≤ g a i) ∧ Net γ c g ∧ c ≤ b

variable {γ : Ultrafilter G.Far} {f g : G.Z → G.Far → ℝ} {x y : ℝ}

namespace Net

theorem of_zero_limit (h : ∀ a, Tendsto (fun i => f a i / i.duration a) γ (𝓝 0)) :
    Net γ 0 f :=
  ⟨0, h, integrable_zero .., by simp⟩

theorem zero : Net γ 0 (fun _ _ => 0) :=
  of_zero_limit (fun _ => by simp)

theorem add (h : Net γ x f) (k : Net γ y g) :
    Net γ (x + y) (fun a i => f a i + g a i) := by
  obtain ⟨l, hf, hl, rfl⟩ := h
  obtain ⟨m, hg, hm, rfl⟩ := k
  exact ⟨_, fun a => by simpa only [add_div] using! (hf a).add (hg a),
    hl.add hm, (integral_add hl hm).symm⟩

theorem sub (h : Net γ x f) (k : Net γ y g) :
    Net γ (x - y) (fun a i => f a i - g a i) := by
  obtain ⟨l, hf, hl, rfl⟩ := h
  obtain ⟨m, hg, hm, rfl⟩ := k
  exact ⟨_, fun a => by simpa only [sub_div] using! (hf a).sub (hg a),
    hl.sub hm, (integral_sub hl hm).symm⟩

theorem le (h : Net γ x f) (k : Net γ y g)
    (hfg : ∀ a, ∀ᶠ i in γ, f a i ≤ g a i) : x ≤ y := by
  obtain ⟨l, hf, hl, rfl⟩ := h
  obtain ⟨m, hg, hm, rfl⟩ := k
  exact integral_mono hl hm fun a => le_of_tendsto_of_tendsto (hf a) (hg a) <|
    (hfg a).mono fun i h => div_le_div_of_nonneg_right h (i.duration_pos a).le

theorem pattern (H : Pattern G.Z) (b : ℝ) :
    Net γ (H.mass * b) (fun a i => i.duration a * H a * b) := by
  refine ⟨fun a => H a * b, fun a => ?_, H.integrable.mul_const b, (integral_mul_const ..).symm⟩
  apply tendsto_const_nhds.congr'
  filter_upwards with i
  rw [mul_assoc, mul_div_cancel_left₀ _ (i.duration_pos _).ne']

theorem paid (h : Net γ x f) : Paid γ f x :=
  ⟨f, x, fun _ => .of_forall fun _ => le_rfl, h, le_rfl⟩

theorem paid_le (h : Net γ x f) (k : Paid γ f y) : x ≤ y := by
  obtain ⟨_, _, he, hN, hl⟩ := k
  exact (h.le hN he).trans hl

end Net

namespace Paid

theorem mono (h : Paid γ f x) (hle : x ≤ y) : Paid γ f y := by
  obtain ⟨_, _, he, hN, hl⟩ := h
  exact ⟨_, _, he, hN, hl.trans hle⟩

theorem of_le (h : Paid γ g x) (he : ∀ a, ∀ᶠ i in γ, f a i ≤ g a i) :
    Paid γ f x := by
  obtain ⟨_, _, hc, hN, hl⟩ := h
  exact ⟨_, _, fun a => ((he a).and (hc a)).mono (fun _ p => p.1.trans p.2), hN, hl⟩

theorem add (h : Paid γ f x) (k : Paid γ g y) :
    Paid γ (fun a i => f a i + g a i) (x + y) := by
  obtain ⟨_, _, he, hN, hl⟩ := h
  obtain ⟨_, _, ke, kN, kl⟩ := k
  refine ⟨_, _, fun a => ?_, hN.add kN, add_le_add hl kl⟩
  exact ((he a).and (ke a)).mono fun _ p => add_le_add p.1 p.2

end Paid

end OAI.NumberTheory.Langlands.FundamentalCurve.Berth

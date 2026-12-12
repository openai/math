module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Tariff
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Approx

/-!
# Mask implementations of probe lists

Costs defined using increments in dummy-normalized pressure.

We take the supremum over all scales and implementations. Our notion
of implementation does not have to cover every request (cost is
controlled by the case where it does). Requests can also be repeated.
The mask profile must fall uniformly short of its target; the margin
can be arbitrarily small. This is easy to ensure and useful in
establishing exact bounds despite the errors in realizing depth.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {E α : Type}

def Implements (X : Batch q E) (m : α → Mask) (x : α → E → ZMod q) : Prop :=
  ∀ i, ∃ f : PL, (x i, f) ∈ X ∧ ∃ δ > 0, ∀ P, (m i).profile P ≤ f P - δ

variable {X : Batch q E} {m : α → Mask} {x : α → E → ZMod q}

theorem Implements.mono (h : Implements X m x) {Y : Batch q E}
    (hXY : X ⊆ Y) : Implements Y m x := by
  intro i
  obtain ⟨f, hf, hδ⟩ := h i
  exact ⟨f, hXY hf, hδ⟩

theorem Implements.neg (h : Implements X m x) (hX : Good X) (i : α) :
    (m i).profile 0 < 0 := by
  obtain ⟨f, hf, δ, hδ, hb⟩ := h i
  exact (hb 0).trans_lt ((sub_lt_self _ hδ).trans_eq (hX.probes _ hf).zero)

open Filter Topology in
/-- Extract a common margin for the whole implementation. -/
theorem Implements.margin [Finite α] (h : Implements X m x) :
    ∃ δ > 0, ∀ i, ∃ f : PL, (x i, f) ∈ X ∧ ∀ P, (m i).profile P ≤ f P - δ := by
  refine ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from eventually_mem_nhdsWithin).and
    (eventually_all.mpr ?_)).exists
  intro i
  obtain ⟨f, hf, δ, hδ, hb⟩ := h i
  filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
  exact ⟨f, hf, fun P ↦ (hb P).trans (sub_le_sub_left hε.2 _)⟩

/-- Arbitrarily close realizations of a profile with a positive margin. -/
theorem exists_mask (f : PL) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : Mask, (∀ P, f P - ε ≤ m.profile P) ∧ ∃ δ > 0, ∀ P, m.profile P ≤ f P - δ := by
  obtain ⟨m, hlo, hhi⟩ := Mask.exists_profile (f - PL.const (ε / 2)) (half_pos hε)
  refine ⟨m, fun P ↦ ?_, ε / 2, half_pos hε, fun P ↦ (hhi P).le⟩
  simpa only [PL.sub_apply, PL.const_apply, sub_sub, add_halves] using hlo P

variable [Fact q.Prime] [Finite E]

/-- Rates achieved by individual implementations. -/
def rates (J : ColdPrice (ZMod q)) (T : View Plane E) (X : Batch q E) : Set ℝ :=
  {v | ∃ t > 0, ∃ α : Type, ∃ _ : Finite α, ∃ m : α → Mask, ∃ x : α → E → ZMod q,
    Implements X m x ∧ v = J.pricing.maskPrice t T m x - J.center T}

variable {J : ColdPrice (ZMod q)} {T : View Plane E}

theorem rate_mem [Finite α] (J : ColdPrice (ZMod q)) (T : View Plane E)
    {t : ℝ} (ht : 0 < t) (h : Implements X m x) :
    J.pricing.maskPrice t T m x - J.center T ∈ rates J T X :=
  ⟨t, ht, α, inferInstance, m, x, h, rfl⟩

theorem rates_mono : Monotone (rates J T) := by
  rintro X Y hXY _ ⟨t, ht, α, _, m, x, h, rfl⟩
  exact rate_mem J T ht (h.mono hXY)

/-- The tariff realizes the supremum-of-rates formula for costs. -/
def Tariff.Realizes (D : Tariff q T) (J : ColdPrice (ZMod q)) : Prop :=
  ∀ X, Good X → IsLUB (rates J T X) (D.cost X)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

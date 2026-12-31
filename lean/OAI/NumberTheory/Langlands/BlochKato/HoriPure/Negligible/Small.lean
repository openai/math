module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomIndex

/-!
# Negligible losses at thin scale

Convenience for showing nonnegative errors are little-oh of the seam mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open ArithmeticIntersections.Packet

open Filter
open scoped Topology

def Negligible (e : ZIdx → ℝ) : Prop :=
  Tendsto (fun k => e k / zMass k) thinU.f (𝓝 0)

namespace Negligible

variable {e f : ZIdx → ℝ}

theorem zero : Negligible (fun _ => 0) := by
  simp only [Negligible, zero_div]
  exact tendsto_const_nhds

theorem add (he : Negligible e) (hf : Negligible f) :
    Negligible (fun k => e k + f k) := by
  unfold Negligible at *
  simpa only [add_div, add_zero] using he.add hf

theorem mul (he : Negligible e) (c : ℝ) :
    Negligible (fun k => e k * c) := by
  unfold Negligible at *
  simpa only [← div_mul_eq_mul_div, zero_mul] using he.mul_const c

theorem mono (he : Negligible e) (hf : ∀ k, 0 ≤ f k) (hle : ∀ k, f k ≤ e k) :
    Negligible f :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun k => div_nonneg (hf k) (zMass_pos k).le)
    (fun k => div_le_div_of_nonneg_right (hle k) (zMass_pos k).le)

theorem compare (he : Negligible e) (hf : Tendsto (fun k => f k / zMass k) thinU.f (𝓝 1))
    {a b : ℝ} (h : ∀ k, a * f k ≤ b * zMass k + e k) :
    a ≤ b := by
  unfold Negligible at he
  rw [← mul_one a, ← add_zero b]
  refine le_of_tendsto_of_tendsto' (hf.const_mul a) (he.const_add b) fun k => ?_
  simpa only [mul_div_assoc, add_div, div_self (zMass_pos k).ne', mul_one] using
    div_le_div_of_nonneg_right (h k) (zMass_pos k).le

end Negligible

end OAI.NumberTheory.Langlands.BlochKato.HoriPure

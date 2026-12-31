module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Numeric scales for annular placements

For each year there are four aligned tiers (including the lip where
applicable). Their diameter scales for H; O, L; lip have strictly
increasing prices. Even at the H tier, a motion of the order of the
chord length is within the slack between angular threshold tests.
Cf. ADS `dann`. We give basic strict inequalities, grouped as a
ladder with plenty of room to insert constants. Both stages of a pair
of years can use this, even if at startup.

* `Slip.ladder`, `Slip.nextLadder`: economics at each year.
* `Dial.Scale`: catalog of lengths in the zoom (positivity and valuation).
  See `Slip.scale`, `Slip.nextScale`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc D

namespace D.Dial

/-- Strict price ladder for an annular dial. -/
structure Ladder (p : Dial ℝ) : Prop where
  χ_pos : 0 < p.χ
  χ_Δ : 1e12 * p.χ ≤ p.Δ
  Δ_pi : 1e12 * p.Δ ≤ p.pi
  pi_W : 20 * p.pi ≤ p.W
  W_δ : 1e12 * p.W ≤ p.δ
  δ_a : 1e12 * p.δ ≤ p.a

namespace Ladder
variable {p : Dial ℝ}

theorem Δ_pos (h : p.Ladder) : 0 < p.Δ :=
  (mul_pos (by norm_num) h.χ_pos).trans_le h.χ_Δ

theorem pi_pos (h : p.Ladder) : 0 < p.pi :=
  (mul_pos (by norm_num) h.Δ_pos).trans_le h.Δ_pi

theorem W_pos (h : p.Ladder) : 0 < p.W :=
  (mul_pos (by norm_num) h.pi_pos).trans_le h.pi_W

theorem δ_pos (h : p.Ladder) : 0 < p.δ :=
  (mul_pos (by norm_num) h.W_pos).trans_le h.W_δ

theorem a_pos (h : p.Ladder) : 0 < p.a :=
  (mul_pos (by norm_num) h.δ_pos).trans_le h.δ_a

end Ladder

variable [Request] [Design] [Forecast]

/-- Same ladder with connections to the menu and log-frequency. -/
structure Refined (m : Menu) (x : ℝ) (p : Dial ℝ) : Prop extends Ladder p where
  floor : 1e12 * (x / m.v 245) ≤ p.χ
  emission : p.δ ≤ x / m.v 232.4
  fine : p.a = x * 10

theorem refined_start (m : Menu) {x : ℝ} (hx : 0 < x) (old : ℝ) :
    Refined m x (fees true m old x) := by
  simp only [fees, ↓reduceIte]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, rfl⟩ <;> simp only <;> eprice [hx]

theorem refined_next (m : Menu) {old : ℝ} (hx : 0 < old) :
    Refined m (old*m.ratio) (fees false m old (old*m.ratio)) := by
  simp only [fees, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, rfl⟩ <;> simp only <;> eprice [hx]

end D.Dial

namespace Slip

variable [Request] [Design] [Forecast] [Zoom] (s : Slip)

theorem refined (hs : s.age = 0 ∨ s.x = s.old * s.oldPage.ratio) :
    Dial.Refined s.oldPage s.x s.dialPrices := by
  rw [dialPrices]
  by_cases h : s.age = 0
  · rw [beq_iff_eq.mpr h]
    exact Dial.refined_start _ s.pos _
  rw [show (s.age == 0) = false by simpa using h, hs.resolve_left h]
  apply Dial.refined_next
  have p := s.pos
  rw [hs.resolve_left h] at p
  exact pos_of_mul_pos_left p (Nat.cast_nonneg _)

theorem ladder (hs : s.age = 0 ∨ s.x = s.old * s.oldPage.ratio) :
    s.dialPrices.Ladder := (s.refined hs).toLadder

theorem nextRefined : Dial.Refined s.page s.f s.nextDialPrices :=
  Dial.refined_next _ s.pos

theorem nextLadder : s.nextDialPrices.Ladder := s.nextRefined.toLadder

end Slip

namespace D.Dial

variable [Request] [Design] [Zoom]

/-- Catalog the zoom dial against its numeric prices. -/
structure Scale (p : Dial ℝ) (d : Dial K) : Prop where
  χ_pos : 0 < d.χ
  χ : ExactPrice p.χ d.χ
  Δ_pos : 0 < d.Δ
  Δ : ExactPrice p.Δ d.Δ
  pi_pos : 0 < d.pi
  pi : ExactPrice p.pi d.pi
  W_pos : 0 < d.W
  W : ExactPrice p.W d.W
  δ_pos : 0 < d.δ
  δ : ExactPrice p.δ d.δ
  a_pos : 0 < d.a
  a : ExactPrice p.a d.a
  Hdiam_pos : 0 < d.Hdiam
  Hdiam : ExactPrice p.W d.Hdiam
  Odiam_pos : 0 < d.Odiam
  Odiam : ExactPrice (2 * p.δ) d.Odiam
  Ldiam_pos : 0 < d.Ldiam
  Ldiam : ExactPrice (2 * p.δ) d.Ldiam
  lipDiam_pos : 0 < d.lipDiam
  lipDiam : ExactPrice p.a d.lipDiam

theorem scale_atPrices (p : Dial ℝ) : Scale p p.atPrices := by
  constructor <;> simp only [atPrices, Hdiam, Odiam, Ldiam, lipDiam] <;>
    ezprice +sign []

end D.Dial

namespace Slip

variable [Request] [Design] [Forecast] [Zoom] (s : Slip)

theorem scale : Dial.Scale s.dialPrices s.dial := s.dialPrices.scale_atPrices
theorem nextScale : Dial.Scale s.nextDialPrices s.nextDial := s.nextDialPrices.scale_atPrices

end Slip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

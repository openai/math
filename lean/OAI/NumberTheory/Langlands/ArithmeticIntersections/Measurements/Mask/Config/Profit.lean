module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Savings
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Station
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Wedge

/-!
Gain expected from center upgrade.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Config

open Vertical Run Filter _root_.MeasureTheory Topology
variable {I J W : Type} (r : Config I J W)

/-- Condition allowing central improvement. -/
def Tall (B : ℝ) (n : ℕ) : Prop :=
  ∀ i s j, 0 < r.d i s j - B + r.span n * r.near

lemma Valid.tall [Finite I] [Finite J] {r : Config I J W} (h : r.Valid) (B : ℝ) :
    ∀ᶠ n in atTop, r.Tall B n := by
  have k := (tendsto_span h).atTop_mul_const h.near_pos
  simp only [Tall,eventually_all]
  exact fun _ _ _ => (tendsto_atTop_add_const_left _ _ k).eventually (eventually_gt_atTop _)

variable [Fintype I] [Fintype J]

def profit (B : ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∑ s, ∑ j, let d := r.d i s j - B
    wedge (r.lo s) (r.hi s) d (r.span n) 0 - wedge (r.lo s) (r.hi s) d (r.span n) d

lemma Valid.profit {r : Config I J W} (h : r.Valid) (B : ℝ) :
    Tendsto (r.profit B) atTop (𝓝 (r.base B)) := by
  unfold Config.profit base
  refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun s _ => tendsto_finsetSum _
    (fun j _ => ?_)))
  have a : 0 < r.lo s ∨ r.hi s < 0 := by cases s <;> simp [lo,hi,h.near_pos]
  rw [mul_comm,← zero_sub_sub (r.d i s j) B]
  exact (tendsto_wedge a _ _).comp (tendsto_span h)

end Config

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

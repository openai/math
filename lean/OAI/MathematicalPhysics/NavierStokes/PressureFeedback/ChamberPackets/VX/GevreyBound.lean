module

public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.FieldOps
import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Spatial Gevrey bounds on a scheduled time interval

The pressure construction produces winds with a common Gevrey bound at every time in
the interval. To test a wind at a smaller radius, use `GevreyBound.shrink`. For a
bound at unit radius through finite order, apply `JetBoundOn.lower_unit` from
`OAI.Analysis.Calculus.JetBounds.Taylor` at any time in the interval.
-/

open Set OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open scoped FastNormed FastVector

namespace OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.VX

@[expose] public noncomputable section

abbrev Field := FieldOps.Film R3

/-- The ambient velocity `H` and nominal carried vorticity `w` on the time interval
`[a, b]`. The model hypotheses impose periodicity with spatial period `L`. -/
structure Schedule where
  L : ℝ
  a : ℝ
  b : ℝ
  H : Field
  w : Field

abbrev Schedule.I (s : Schedule) := Icc s.a s.b

/-- The spatial jets of every order have Gevrey-2 norm at most `D` at radius
`b⁻¹`, uniformly over the times in `s.I`. -/
def GevreyBound (b : ℝ) (s : Schedule) (h : Field) (D : ℝ) : Prop :=
  ∀ t ∈ s.I, ∀ k, JetBoundOn k 2 b⁻¹ (h t) univ D

namespace GevreyBound

variable {s : Schedule} {h : Field} {D b : ℝ}

theorem zero (hd : 0 ≤ D) : GevreyBound b s 0 D :=
  fun _ _ _ _ _ => JetBoundAt.zero.weaken hd

theorem weaken (hh : GevreyBound b s h D) {D'} (hD : D ≤ D') : GevreyBound b s h D' :=
  fun t ht k => (hh t ht k).weaken hD

/-- Restrict the radius while keeping the same bound at every order. -/
theorem shrink (hh : GevreyBound b s h D) {b' : ℝ} (hr : b'⁻¹ ≤ b⁻¹) :
    GevreyBound b' s h D :=
  fun t ht k => (hh t ht k).shrink hr

end GevreyBound

end

end OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.VX

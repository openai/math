module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationSetup

/-!
# High packet step

ADS qpre. One step of the iteration on a packet: we gain on residual
by expending a little room on each of two buffers (long-short
overlap, and the short-body expansion zone). We give the result for
the bare operator; the omitted terms will be very small in comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab

variable [Request] [Design] [Block] [Loom] [Tidy] [Solo]

/-- High parts of a solution. We reserve a common thin collar for
exact radial gauge, and here neither wall observable is active. -/
structure Radio.Fixed (R : Radio) (h : Kin.Burden) : Prop where
  tangent : R.Tangent h
  radial : radialVar h.1 (1 - mon (s 840))
  mom : dmom R.σ R.g h.1 = 0
  drive : dDrive R.σ h.1 = 0

/-- A compatible-to-leading-order high packet can be removed up to
a much smaller source. -/
class Shuttle : Prop where
  solve {R : Radio} {T : BandSpec} {v : ℝ} {f : Kin.Burden} :
    R.OK → T.OK → T.lower → Boxed R.stage T f → Size T v f →
    R.Compat T (v + s 451) f →
    ∀ j β : ℝ, T.j < j → T.β < β → (T.widen j β).OK →
    ∃ h, R.Fixed h ∧ Boxed R.stage (T.widen j β) h ∧
      Weak (v - 10*life) h ∧
      Size T (v + s 440) (R.bare h - f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

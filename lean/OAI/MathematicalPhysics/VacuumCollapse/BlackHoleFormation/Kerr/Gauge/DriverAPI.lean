module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.GaugeMoreValid
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local.API

/-!
# Driver contract for the continuation argument

Given a small initial Kerr parameter `p₀`, there is a delayed,
compatible gauge prescription. If imposed on a candidate, setting
the parameter curve according to the same policy yields `MoreValid`,
provided the parameter remains small. (Size continuation outside
this API.)
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section

open SmoothBranching
open SmoothBranching.CEFE Kerr.Thread SmoothBranching.CEFE.Thread
open Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

/-- Device: from solution fields to a gauge prescription and parameter curve. -/
structure Device where
  drive : Local.Drive
  curve : (V 4 → Raw) → ℝ → V 4

@[expose] def Device.hist (d : Device) (f : V 4 → Raw) : Hist :=
  ⟨f, d.curve f⟩

structure Device.OK [Ctrl] (d : Device) (p₀ : V 4) : Prop where
  feedback (u : Tube) (T : ℝ) : u.Good T →
    Local.Feedback Model.I d.drive (1/2) u T
  start (f) (t) : t ≤ 1 → d.curve f t = p₀
  smooth (f) : ContDiff ℝ ∞ (d.curve f)
  drive_start (f) (z : V 4) : z 0 ≤ 1 →
    d.drive f z = applyT (Local.vel z) (Model.raw p₀ z).A
  more (f : V 4 → Raw) (u : Tube) (T : ℝ) :
    (∀ᶠ z in 𝓝ˢ (u.dom T), applyT (Local.vel z) (f z).A = d.drive f z) →
    (∀ t ∈ Icc 0 T, ‖d.curve f t‖ < 1/1000) →
    (d.hist f).MoreValid (u.dom T)

class DriverAPI [Ctrl] : Prop where
  existsDevice (p₀ : V 4) : ‖p₀‖ < 1/1000 → ∃ d : Device, d.OK p₀

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

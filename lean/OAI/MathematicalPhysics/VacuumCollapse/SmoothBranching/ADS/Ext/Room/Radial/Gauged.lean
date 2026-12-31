module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DeT

/-!
# Radial correction and gauge

An additional output of the correction from `Core`: it also targets the
normal derivative of a DeTurck gauge covector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial

set_option autoImplicit false

@[expose] public section

open ZoomCalc

class Gauged : Prop where
  /-- Accurate change to the normal derivative of the gauge covector. -/
  gauge [Zoom] {s : Strip} (hs : s.Short)
      {g F k : Point → Mat} {b : Point → Point}
      {p : ℝ} (hp : 1000 * s.fee ≤ p)
      (hg : s.Sound g) (ht : s.Target p F b)
      (hk : s.Primitive p (s.impulse g F b) k)
      {bg : Point → Mat} (hb : s.Sound bg) :
      s.Pays (p + s.fee) (s.N (DeT.w (g+k) bg - DeT.w g bg) - b)

export Gauged (gauge)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial

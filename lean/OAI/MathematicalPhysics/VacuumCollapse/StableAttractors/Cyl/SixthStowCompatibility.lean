module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings

/-!
# Reduced equation settings on the cylinders (V E1)

Each cylinder can carry its own scale feedback prescription, channel
lists and stress settings. Compatibility pertains to connection, damping
and prescribed gauge.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open ER

/-- Compatibility of prescribed gauge, damping and connection. Says
nothing about effective settings from channels, log scales, cap stresses. -/
structure Compatible (i e : Settings) : Prop where
  conn : ∀ x ∈ over, e.conn x = pullConn (cross .outer) i.conn x
  T : ∀ x ∈ over, e.T x = pullVec (cross .outer) i.T x
  b : ∀ x ∈ over, e.b x = pullCov (cross .outer) i.b x

/-- Some fixed compatible connection. Zero inside, and cut off outside
at both ends of the cross-map's domain. -/
def fixConn : Side → ConnF
  | .inner => 0
  | .outer => fun x =>
      Real.smoothTransition ((rad x - 0.2) * 10) •
      Real.smoothTransition ((1.3 - rad x) * 10) • pullConn (cross .outer) 0 x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

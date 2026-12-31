module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerGlint

/-!
# Helmet contract

Inserting the ordinary pen in the grammar of the exterior expansion
(ADS bchirp and breact). This supplies the faster grammar for the
score, and the glint property for compiling the pen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false

public section

open ZoomCalc

class HelmetTheory : Prop where
  helmet [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ] {s : Staff}
      {r : Rig t σ β ρ s} {a B J} : r.Slow a B J →
    ∃ G : B.Page, B.Theory (Set.Iio r.seat.packet) G ∧ B.Step r.seat.packet r.room G J ∧
      r.Perk a B G J ∧ r.Glint a B.D (B.read G)

namespace Rig.Slow
export HelmetTheory (helmet)
end Rig.Slow

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

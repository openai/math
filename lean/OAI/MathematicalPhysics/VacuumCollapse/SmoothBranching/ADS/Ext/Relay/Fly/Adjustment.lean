module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportPortfolio

/-!
# Clock adjustment for the glider connector wings

For repeated moves we need a conditioning token (`Toll.Token`). The
original chart may not have sufficiently good conditioning: our
speed modulation along unit pencils varies on fine scales.
The trick is to replace the ruling with one timed like the unit
geodesics. Doing so helps both with the forward and the inverse rate!
It needn't be the clock used for actual wing rendering.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false

public section

open Silo ZoomCalc

variable [Request] [Design] [Forecast] [PiecerAll]
variable [Block] [Aperture] [Vista] [Bell] [Rider]

/-- Replacing after breeze. -/
class Adjustment : Prop where
  token [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} {a : Take}
    {t : Toll} :
    p.OK → s.OK p → a.role = .fly → a.At s t →
    ∀ e, Passport.Token t (Passport.ruling (Passport.stave a.stave) e)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

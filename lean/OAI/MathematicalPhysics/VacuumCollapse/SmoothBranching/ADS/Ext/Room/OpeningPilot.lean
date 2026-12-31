module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.OpeningBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen

/-!
# Pilot comparison

After opening surgery (ADS rattach; see `Harbor.Morn`).
The metric compared against is the preliminary stationary solution raw
within the belt (without outside taper). A vertical strip clear of
sources gives agreement there through a high price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Relay Harbor Silo Station

variable [Request] [Design] [Forecast] [Block]
  [Beacon] [Grain] [Vista] [Backdrop] [DawnStock] [Ell.KRespond] [Morn]

class Pilot : Prop where
  height : Morn.height = Beacon.height
  heightR [UIdx] : Morn.heightR = Beacon.heightR
  toll : Morn.toll = openingYear.f * openingYear.menu.v 234.21
  large : (s 799 : ℝ) ≤ Morn.toll
  early : Set.EqOn Morn.early dawnVenueK (shell 0.38)
  gauge : ∀ x ∈ outer 4.5, DeT.w Morn.lit kerr x = 0
  compare : ∀ x ∈ outer 4.5, x ∈ shell 0.38 →
    (x ∈ bandOf.layer 0 → ∀ y ∈ bandOf.layer 0, bandOf.cone x y →
      Price opening.goal (dawnS y)) →
    Price (10^6 * openingYear.farPay) (Morn.lit x - dawnGroundK.kcr 0 dawnS x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

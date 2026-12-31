module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Tender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Buyer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat.Pre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerClasp

/-!
# How we tie the two cases of the entering coat together

The `Starter` contract concerns just the start-up year. For the other
years we take a coat `Later` with only carryover ink. A key property
common to both cases is that some of the packets are blank.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

public section
noncomputable section

section

open ZoomCalc Stage Silo

open Stage.Scenario D.Coat Silo.Coat

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast] [Tender]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

section
variable [CoatStore] [Later]

class Cravat [Relay.Press] [T.Disk.Engine] [TrayCoat] : Prop where
  f_pb [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (y).age = 0 → TrayCoat.f = Tender.f
  f_later [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (y).age ≠ 0 → TrayCoat.f = fun _ => Later.f
  blank [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v a) (ha : a ∈ cells hall.lane .full) :
    Geo.isLip a ∨ a.rank = 4 → TrayCoat.f v a = 0

@[instance_reducible, expose] def makeTrayCoat : TrayCoat where
  f := if (y).age = 0 then Tender.f else fun _ => Later.f

end

variable [Plate.Rules] [T.Glide.Early] [RSky.Lamp] [NomNow]
variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]

class Starter : Prop where
  buyer [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (y).age = 0 → Buyer Tender.g Tender.p Tender.f

variable [Starter] [CoatStore] [Later]

attribute [local instance] makeTrayCoat in
theorem makeCravat : Cravat where
  f_pb h := ite_eq_left h
  f_later h := ite_eq_right h
  blank v a ha w := by
    by_cases h : (y).age = 0
    · have f : TrayCoat.f = Tender.f := ite_eq_left h
      rw [f]
      exact (Starter.buyer h).blank v a ha
        (w.imp_left fun l => (of_decide_eq_true l).1)
    · have f : TrayCoat.f = fun _ => Later.f := ite_eq_right h
      rw [f]
      apply Later.silk.sparse.cell
      rcases w with l | l
      · exact Or.inr l
      · left; rw [l]; decide

variable [TrayCoat] [Cravat]

theorem makeClaspTray : ClaspTray where
  pre := by
    by_cases h : (y).age = 0
    · rw [Cravat.f_pb h]; exact (Starter.buyer h).coat
    · rw [Cravat.f_later h]; exact Later.silk.pre id
  static h v := by rw [Cravat.f_later h]
  ink h v i _ := by rw [Cravat.f_later h]; exact Later.renders i

theorem makeClaspDrive : ClaspDrive where
  pre := by
    by_cases h : (y).age = 0
    · rw [Cravat.f_pb h]; exact (Starter.buyer h).drive
    · rw [Cravat.f_later h]; exact Later.silk.sparse.pre

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Tail.makeTrayCoat
  SmoothBranching.ADS.Ext.D.Tail.makeCravat
  SmoothBranching.ADS.Ext.D.Tail.makeClaspTray
  SmoothBranching.ADS.Ext.D.Tail.makeClaspDrive

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

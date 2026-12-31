module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.RunnerTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysLoadLoaderTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadArmor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.TrainerTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Wheel

/-!
# Core low-tier station operation

ADS jbelt + dstations. Given the result of training, put through
the station the required data. This is through tuning and recovery;
we achieve the first precision target (`Sleep`). The output has a
width certificate (`Cargo`), enabling subsequent rescue.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

public section

open ZoomCalc

variable [Request] [Design] [Forecast]

class StationCore [Trainer.Neutral] : Prop where
  solve [Zoom] {c : Chamber} {s : Stage} {G en j} :
    c.Ticket s G en j → Trainer.Neutral.legal s G en .tanner j → c.LoaderTicket s →
    ∃ (b : Book) (_ : b.Valid s) (_ : ∀ t, Ray.Wheel s b t)
      (v : Speed b) (_ : v.Valid s s.lastBand) (g : MF),
    c.Doze s G g ∧ c.Sleep s g ∧
    c.Cargo s v (s.m.v 241.26) (0.343 * s.w) s.lastBand (g - c.lead.g 0)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

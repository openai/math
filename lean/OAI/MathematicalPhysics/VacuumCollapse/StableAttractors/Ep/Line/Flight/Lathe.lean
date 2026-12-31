module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.SealDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Clip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Blank

-- internal

/-!
# Principal matching in the geometric comparison

At the early slice, compare branch data of a perturbed incoming beam with
those of the nominal beam. After adding back advection in the spatial pose,
this calculation works to principal order only, hence the matching test
using columns on the axis suffices. The result involves just the low frame
action at this precision.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false

public section
noncomputable section

open Packet Fifth ER PS
open scoped Matrix.Norms.Elementwise

def LatheExtras [Epoch] : Prop := /-impl-/ Blank.Tools

/-- Hypotheses for matching, available generically. -/
class Lathe [Epoch] : Prop extends Fitted where
  toolset : LatheExtras

theorem lathe : Usually Lathe := /-impl-/
  (fitted.and Blank.tools).mono fun h => { toFitted := h.1, toolset := h.2 }

variable [Epoch] [Lathe]

/-- Agreement of physical data; smallness of the constraint contribution. -/
theorem principal {i : ℋ BID} (hi : Born i)
    {l : ℋ LF} {F : ℋ FVec} (hs : SetUp (birth i) l F)
    {du : ℋ CLight} (hu : OnBoard (birth i) du (5*p))
    {s ds : ℋ Face.Slots} {a : ℋ ℝ} {msg : ℋ CMsg}
    (hm : Face.Marked i l F du s ds a msg)
    (hp : Packed (birth i).parcel (home i) (K.val ^ (2*nine)))
    (hc : Margin i (-10*b) (test (home i))) :
    let b' : ℋ Birth := birth i
    let q : ℋ State := record b' (tiny • l) (baseBeam i + tiny • du)
    let h : ℋ Script := berth b'.early q - home i
    Margin i (-b + 100*p) h ∧
    Margin i (-b - 20*nine) (test h) ∧
    Margin i (-b - 20*nine)
      (phy h - tiny • cpOp b' b'.early (frame F) (phy (home i))) := /-impl-/
  letI : Blank.Tools := Lathe.toolset
  Blank.finish (w := ⟨i, l, F, du, s, ds, a, msg⟩) ⟨hi, hs, hu, hm, hp, hc⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

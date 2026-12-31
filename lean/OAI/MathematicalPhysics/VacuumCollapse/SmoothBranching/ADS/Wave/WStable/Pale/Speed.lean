module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Prime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Menu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow

/-!
# Speed scale

The scalar portion of the primary ground delay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack Mem WGeo

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

def bowl (i : Side) : Bowl := ⟨Prime.pose.T i.1, Pose.beta i, fun _ => Pose.f i⟩

def delay (i j : Side) : K :=
  flatDelay plume (bowl i) (bowl j) (fun _ => 1) 0

variable [Through]

/-- Direct leading delay constant (scalar part). -/
def drift (i : Side) : K :=
  Prime.stem.pot (KS2.longitude 0 0) +
    ∑ j, Prime.pose.energy j * delay i j

class Speed : Prop where
  major (i : Chamber) : Shadows (drift (Pose.major i))
    (book.factor * book.R i * book.wind i)
  minor (i : Chamber) : Shadows (drift (Pose.minor i) / Pose.logPlume)
    (book.factor * book.m i)
  major_ne (i : Chamber) : book.factor * book.R i * book.wind i ≠ 0
  minor_pos (i : Chamber) : 0 < book.factor * book.m i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

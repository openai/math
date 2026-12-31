module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CoreAnchored
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CorePlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Sphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DeskPaint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Finish
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DressingPrime
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import Mathlib.Tactic.ScopedNS

/-!
# Building the heart of the hardware

This bootstraps the stabilized station construction from scratch (raw
station, mirror, playback, stabilization). The setting for this entire
construction is at finite but nonstandard parameters; within that,
ordinary theorems.

The construction maps the plan and numerical parameters to an environment
on which this run of calibration can take place. So if the inputs are
standard at some level, the environment can be taken standard there as
well. Nothing here depends on the CPU script: we need to be able to set
the firmware before depending on that script.

Cf. Xa, Xm–o, and the order of choices as in Section 5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
noncomputable section

section

open Ultra Stab

public section

/-- Additional criterion in selecting the farm (e.g. asking for pinning). -/
class Criterion where
  accepts : Farm → Prop

/-- The raw calibration: strict crossings and anchored access. -/
class CriterionOK [Criterion] [Fork] [SiteCore] : Prop where
  raw : Ev (∃ φ : Farm, φ.θ = Param.turf ∧ φ.crease = Fork.crease ∧
    Criterion.accepts φ ∧ Sphere.Crossing (giant 500) φ ∧ Attach.Anchored φ.zone φ.anchor)

class CoreAccepted [Criterion] [CoreSeed] : Prop where
  ev : Ev (Criterion.accepts CoreSeed.env.farm)

section

@[expose, instance_reducible]
def pinCriterion : Criterion := ⟨fun φ => φ.pinned = true⟩

attribute [local instance] pinCriterion

theorem pinCriterionOK [Fork] [SiteCore] [Sphere.RawAPI] : CriterionOK :=
  ⟨Sphere.exists_raw Fork.crease⟩

theorem makeCorePinned [CoreSeed] [CoreAccepted] : CorePinned :=
  ⟨CoreAccepted.ev⟩

end
end

variable [SiteCore] [SiteData] [Fork] [Criterion]

structure Workshop (θ : Turf) (π : Plan) (e : Env) : Prop where
  turf : e.θ = θ
  crease : e.crease = Fork.crease
  ok : Criterion.accepts e.farm
  anchor : Attach.Anchored e.zone e.farm.anchor
  plan : e.plan = π
  legit : Legit e
  mirror : ∃ s, SiteGood e false s ∧
    Rig.Disk e.farm (cap false) (97 * e.θ.S / 100) (e.job s.P) s

public def workshop (θ : Turf) (π : Plan) : Env :=
  Classical.epsilon (Workshop θ π)

variable [BootPlan]

@[expose, instance_reducible]
public def makeCoreSeed : CoreSeed := ⟨workshop Param.turf BootPlan.plan⟩

variable [BootPlanOK] [CriterionOK] [Rig.MirrorAPI]

theorem origin : Ev (Workshop Param.turf BootPlan.plan makeCoreSeed.env) := by
  filter_upwards [BootPlanOK.good, BootPlanOK.J, CriterionOK.raw,
    Rig.MirrorAPI.install] with i hg hj hr hm
  obtain ⟨φ, hθ, hc, hp, hr, ha⟩ := hr
  have hg' : BootPlan.plan.design.Good BootPlan.plan.circuit φ.θ.Λ := hθ.symm ▸ hg
  have hj' : BootPlan.plan.design.J = φ.θ.J := hθ.symm ▸ hj
  obtain ⟨b, s, hm, hd⟩ := hm φ hθ hr _ hj' hg'
  exact Classical.epsilon_spec ⟨⟨φ, BootPlan.plan, b⟩, hθ, hc, hp, ha, rfl,
    ⟨hm.header.farm, hg', hj'⟩, s, hm, hd⟩

attribute [local instance] makeCoreSeed

public theorem makeCoreSeedOK : @CoreSeedOK makeCoreSeed _ where
  std := (Param.std_turf.mono (by decide)).map₂ BootPlanOK.std workshop
  turf := origin.mono fun h => h.turf
  crease := origin.mono fun h => h.crease

public theorem makeCoreAccepted : @CoreAccepted _ makeCoreSeed :=
  ⟨origin.mono fun h => h.ok⟩

public theorem makeCorePlan : @CorePlan makeCoreSeed _ :=
  ⟨origin.mono fun h => h.plan⟩

public theorem makeCoreAnchored : @CoreAnchored makeCoreSeed :=
  ⟨origin.mono fun h => h.anchor⟩

public theorem makePrimedBoot [Stab.Stage] [PaintAPI] [Tracks]
    [Laser.Requested] [Laser.Requested.API] [Laser.Finish] [Costumer] [Primer] :
    @PrimedBoot makeCoreSeed _ where
  exists_primed := by
    filter_upwards [origin] with i h
    rw [← h.turf, Env.adapt_same]
    obtain ⟨_, hm, hd⟩ := h.mirror
    obtain ⟨_, hr, hs⟩ := Laser.Finish.stable
      ((Laser.Requested.API.iff _).mpr (PaintAPI.paint h.legit hm hd))
    exact Primer.prime hr hs

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Cal.makeCoreSeed SmoothBranching.Cal.makeCoreSeedOK SmoothBranching.Cal.makeCorePlan
  SmoothBranching.Cal.pinCriterion SmoothBranching.Cal.pinCriterionOK SmoothBranching.Cal.makeCorePinned
  SmoothBranching.Cal.makeCoreAccepted
  SmoothBranching.Cal.makeCoreAnchored SmoothBranching.Cal.makePrimedBoot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

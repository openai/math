module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.CropBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI

-- internal

/-!
# Dynamics on restrictions

See `CropBasic` for the basic setup.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

open Set

variable {c : Source.Config} {p : Play c} {D : Set (X 4)} {k : ℕ}

lemma Host.mon_project [c.Ready] (hp : p.Host) (hk : Working c k) {x : State c} (hx : x.Has k) :
    p.mon (p.project 0 x) = p.mon x := /-impl-/
  hp.prop_project hk (hp.window false) hp.stage.pos.le .zero hx

namespace Crop

variable (h : D ⊆ p.D)
include h

/-- Restriction does not increase the monitored distance. -/
lemma delta (hv : p.Valid) (hv' : (p.crop D).Valid) {p' : Play c} (hp : p.Solves)
    (hp' : p'.Solves) (he : p'.toStage = p.toStage) :
    (p.crop D).delta (p'.crop D) ≤ p.delta p' := /-impl-/ by
  have h' : D ⊆ p'.D := by rw [he]; exact h
  obtain ⟨a, b⟩ := (hp.delta_le_iff hv hp' he dist_nonneg).mp le_rfl
  exact ((solves h hp).delta_le_iff hv' (solves h' hp') (stage D he) dist_nonneg).mpr
    ⟨fun w hw x hx => a w hw x (h hx), b⟩

variable [c.Ready]

/-- Restriction carries the one-step response to the one-step response
on the smaller play, even on identical input (since evolution on the smaller
play needs only the projected datum). -/
lemma step (hp : p.Host) (hq : (p.crop D).Host)
    (hk : Working c k) {u} (hu : p.AdmitsC k u) (hu' : (p.crop D).AdmitsC k u)
    {x : State c} (hx : x.Has k) :
    (p.crop D).project 0 (p.step u x) = (p.crop D).step u x := /-impl-/ by
  obtain ⟨hl, ha, _⟩ := hp.response hk (hp.window false) hp.stage.pos hu hx
  have full := hp.holdsC hk (hp.window false) hp.stage.pos hu hx hl ha (right_mem_Icc.mpr hp.stage.pos.le)
  have res := hq.holdsC hk (hq.window false) hq.stage.pos hu' hx (x := p.response _ 0 p.L u x)
    ⟨Crop.lin h hl.1, Crop.lin h hl.2⟩ (ha.mono (slice h _)) (right_mem_Icc.mpr hq.stage.pos.le)
  have h5 := hk.five
  refine Eq.trans ?_ ((holds h hq.stage h5 full).unique hq.stage h5 res)
  simpa using! (seam_proj hq.stage 1 (p.step u x)).symm

lemma mon (hp : p.Host) (hq : (p.crop D).Host) (hk : Working c k)
    {x : State c} (hx : x.Has k) :
    (p.crop D).project 0 (p.mon x) = (p.crop D).mon x := /-impl-/
  Crop.step h hp hq hk .zero .zero hx

end Crop

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

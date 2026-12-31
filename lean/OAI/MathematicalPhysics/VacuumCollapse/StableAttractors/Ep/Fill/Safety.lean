module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.SlotLink

-- internal

/-!
# Safe macroscopic locations and the uncut region
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

open Cyl ER Filter Topology

/-- Interior safety with inverse-subpower margin keeps us away
from the axis (inverse-subpower separation), on the uncut part. -/
theorem safe_macro : Usually (
    ∀ (δ : ℋ ℝ), Fourth.Margin δ →
      ∀ x : ℋ (X 4), Ev (Region.interior.safeAt δ x) →
        EuMacro tuned x ∧ Ev (x ∈ uncut)) := /-impl-/ by
  refine Usually.mono wedges fun w δ hδ x hx => ?_
  have pos := hδ.1.mono fun h => h.1
  have l : 58 ∈ levels := by norm_num [levels]
  have m : 60 ∈ levels := by norm_num [levels]
  have lo : K.Lo 0 ((drum 95).rel (chartInv x)) :=
    (w.off_actual x).mp (w.off_of_ball (.all l) pos hδ.2 hx)
  have inside : Ev (x ∈ wedge 60) := by
    obtain ⟨_, hw⟩ := w.geom
    evt [hw, hx, pos] with w hx hp
    have here := hx (Metric.mem_closedBall_self hp.le)
    exact w.mono l m (by norm_num) (((w.level _ l).punct x).mp here).1
  have far : Ev (K.val ^ (-α * p / 10) ≤ ‖(drum 95).rel (chartInv x)‖) := by
    apply lo
    have ha : 0 < α := inv_pos.mpr (add_pos (Epoch.big_pos _) (by norm_num))
    have hp : 0 < p := Epoch.tiny_pos _
    linarith only [mul_pos ha hp]
  exact ⟨⟨w.to_uncut m (by norm_num [levels]) (by norm_num) inside, lo.norm⟩,
    inside.and far⟩

/-- Vacuum quality for the frozen equation throughout uncut. -/
theorem climate_vac : Usually (
    (View.of K uncut).Null (Region.interior.frozen.F gStar) ∧
    (View.of K uncut).Null (Region.interior.frozen.C gStar)) := /-impl-/ by
  generic e =>
    have w := demand% wedges
    have c := demand% climate
    have n := demand% nominal
    have vac := demand% vacuum_local
    let f : ℋ Frozen := ⟨((station.law .inner).freeze gStar).a, 0, 0⟩
    have link : Ev (FrozenLink uncut 0 f Region.interior.frozen) := by
      obtain ⟨_, hw⟩ := w.geom
      evt [hw, c.aux_i] with w eq
      refine ⟨Match.at0_iff.mpr fun x hx => ?_, .zero, .zero⟩
      have l : 60 ∈ levels := by norm_num [levels]
      have small : rad x ≤ 0.3 := (w.work _ l).small ((w.level _ l).subset hx.1)
      have near : ∀ᶠ y in 𝓝 x, rad y ≤ 1 :=
        continuous_rad.continuousAt (ge_mem_nhds (small.trans_lt (by norm_num)))
      exact near.mono fun _ hy => (eq hy).symm
    constructor
    · refine vac.germ fun x hx => ?_
      evt [link, hx]
      exact (link.F (.refl gStar)).at0 hx
    · refine n.vacc.germ fun x hx => ?_
      evt [link, hx]
      exact (link.C (.refl gStar)).at0 hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

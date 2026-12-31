module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level.Level
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum.TubeDrum
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetCalculus

/-!
# Level weight on the drum
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff

variable (d : Drum) (l : Level)

def weight : Jet d.zone ℝ :=
  Jet.of _ (fun y => l.weight (y 0)) fun z =>
    (l.cd_weight z.2.1.1).comp (f := fun y : V 4 => y 0) z.val
      (contDiff_apply ℝ ℝ 0).contDiffAt

variable [UIdx] (z : d.zone.Loc)

lemma weight_apply : d.weight l z = l.weight (z.val 0) := rfl

lemma P_weight (i : Fin 4) :
    Jet.P i (d.weight l) z =
      if i = 0 then (l.expo / 2 / (1 + z.val 0)) * d.weight l z else 0 := by
  have rep : Zone.Represents (d.weight l).run (fun y => l.weight (y 0)) :=
    Jet.represents_of _
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have ht : 0 ≤ L z.val := z.2.1.1
  rw [← (rep.P i).eq z]
  change fderiv ℝ (l.weight ∘ L) z.val (Pi.single i 1) = _
  rw [fderiv_comp _ ((l.cd_weight ht).differentiableAt (by simp)) L.differentiableAt,
    L.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ l.weight (z.val 0) ((Pi.single i (1:ℝ) : V 4) 0) = _
  split
  · subst i
    rw [Pi.single_eq_same]
    change deriv l.weight (z.val 0) = _
    rw [l.deriv_weight z.2.1.1, weight_apply]
    ring
  · rename_i h
    rw [Pi.single_eq_of_ne (Ne.symm h), map_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum

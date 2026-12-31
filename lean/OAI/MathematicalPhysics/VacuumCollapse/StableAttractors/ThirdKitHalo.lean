module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.KitSpacing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorld
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpacious

-- internal

/-!
# Clearance via kit geometry

Links between the interior clearance sets, wedge geometry and the kit
interface for ruling lines. In particular, to prove clearance one can
test possible contacts with individual casts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open Ep Kit

variable [Epoch]

lemma Kit.Spacing.live_rule_iff (sp : Spacing) {l : ℋ Lens} {t : ℋ ℝ}
    (h : Cast.Here (.rule l) t) :
    Cast.Live (.rule l) t ↔ OffAxis ((Cast.rule l).pt t) := /-impl-/
  sp.depth.axis h rule_not_printing

lemma Ep.Wedges.move_off (w : Wedges) {x y : ℋ (X 4)} (h : OffAxis x) (hc : Close x y) :
    OffAxis y := /-impl-/
  (w.axis_clear_iff y).mp (HaloFree.move ((w.axis_clear_iff x).mpr h) hc)

/-- To stay clear of the interior rulings, it suffices to rule out a power-close
contact with a single one (using the kit interface). -/
lemma Ep.clear_of_avoid {x : ℋ (X 4)} (axis : AxisClear x)
    (avoid : ∀ l : ℋ Lens, ∀ t : ℋ ℝ, Cast.Here (.rule l) t → ¬ Close x ((Cast.rule l).pt t)) :
    Clear x := /-impl-/ by
  refine clear_iff.mpr ⟨axis, haloFree_iff.mpr fun y hy => ?_⟩
  obtain ⟨r, h⟩ := Ev.exists_iff.mp hy
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp (h.mono And.right)
  obtain ⟨l, hl⟩ := Ev.exists_iff.mp (h.mono fun hr => Region.mem_rulings.mp hr.1)
  have eq := hl.mono And.right
  have here := rule_here (t := t) (hl.mono And.left) (by evt [ht, eq]; rw [← eq]; exact ht.1)
  intro c hc
  evt [(not_not.mp (avoid l t here)) c hc, ht, eq] with lo ht eq
  rw [← ht.2, eq]
  exact lo

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

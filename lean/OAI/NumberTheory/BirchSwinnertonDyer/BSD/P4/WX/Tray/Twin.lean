module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guards.Separate

/-!
# Guard and regularity for a pair
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat QSlot LegTwist
open scoped Cut

variable {C : Context} {W : WX C} {v : W.Tray}

/-- Cut q has a twin already on the tray such that the pair is regular and g
is a guard on it. -/
def Tray.Twin (v : W.Tray) (q g : Cut W.T) : Prop :=
  W.Valid v.w ∧ ∃ p ∈ v.ps,
    Regular (W.XG (.clear _) v.w) [p,q] ∧
    IsGuard (RΓ (W.XG (.clear _) v.w)) [p,q] g

lemma Tray.twin_rule (hok : W.Valid v.w) {p q g : Cut (Twist W.I W.P W.S)}
    (h : FrameRule p q g) (hp : plainCut p ∈ v.ps) :
    v.Twin (plainCut q) (plainCut g) := by
  have sf := (W.frameG (.clear _) hok).sliced
  have sh := (W.isPMatG (.clear _) hok).toIsSheaf
  have hr := sh.regular (sf.clean_guard h)
  exact ⟨hok, _, hp, hr, (sf.guarded h).2⟩

lemma Tray.twin_parallel (hok : W.Valid v.w) {i j : W.I} (ne : i ≠ j)
    (r s : Cut W.S) (g : Cut W.P)
    (er : edge r.val) (es : edge s.val)
    (h : ∀ k, Guards (Rx.ofSeam (r.val k)) (Rx.ofSeam (s.val k)) (g.val k))
    (hp : edgeCut i j r ∈ v.ps) :
    v.Twin (edgeCut i j s) (pinCut j g) := by
  have ha : apart r.val s.val := by
    intro k z
    refine or_iff_not_imp_left.mpr fun e => by_contra fun d => ?_
    exact (h k).no_overlap z (lt_of_le_of_ne (r.2 k z) (Ne.symm e))
      (lt_of_le_of_ne (s.2 k z) (Ne.symm d))
  exact Tray.twin_rule hok (.costEdges ne er es ha
    ((Ctrl.costEdges_iff ..).mpr fun k => (Seam.costEdges_pole ..).mpr (h k))) hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

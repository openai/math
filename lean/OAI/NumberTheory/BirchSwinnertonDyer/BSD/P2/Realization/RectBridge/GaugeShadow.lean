module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shadow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps

/-!
# The anchor criterion for slice gauges

In the integral case, we test at all reductions. This is sufficient
because we are detecting the vanishing of arrows between representables:
both endpoints come from integral matrices, so reductions are jointly
faithful on arrows.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P2.Realization.RectBridge
open Log Rect Probe P3 Extend
attribute [local instance 2000] Preorder.smallCategory

namespace Root

variable {R : Realization} [R.World] {I : Type} [Finite I] {B : AxBlock ℝ I}
  {A : Sys I (Base R B)}

private theorem finite_gauge (h : Root R B A) (U : R.sat.C) (m : ℕ) [NeZero m] :
    Checked (post A (RawOver.forget _ ⋙ R.gauge U m)) :=
  Checked.of_faithful (SliceR.toAb U) (h.healthy.post _)
    ((h.all_at m).map_complete (h.healthy.post _) (R.sat.slice U)).checked

open Functor

theorem checked_gauge (h : Root R B A) (U : R.sat.C) (m : ℕ) :
    Checked (post A (RawOver.forget _ ⋙ R.gauge U m)) := by
  rcases eq_or_ne m 0 with rfl | mne
  swap
  · have : NeZero m := ⟨mne⟩
    exact h.finite_gauge U m
  refine Checked.reflect (fun n => SliceR.modulo U (n+1)) (h.healthy.post _)
    (fun _ _ _ _ _ _ => (R.sep_gauge U (·+1) (fun k => ⟨k,Nat.lt_succ_self _⟩) _).map)
    fun n => Checked.iso ?_ (h.finite_gauge U (n+1))
  exact isoWhiskerLeft A ((whiskeringRight _ _ _).mapIso
    (isoWhiskerLeft (RawOver.forget _) (R.gaugeMod U (dvd_zero _))))

end Root

variable (R : Realization) [R.World] {I : Type} [Finite I] (B : AxBlock ℝ I)

variable {D : Type*} [Category* D] [Abelian D]

theorem rect_faithful (B' : AxBlock ℝ I)
    (L : Obj (RawOver (R.palette B.s)) ⥤ D)
    (L' : Obj (RawOver (R.palette B'.s)) ⥤ D)
    [PreservesFiniteLimits L] [PreservesFiniteLimits L'] :
    RectFaithful (P2.Γ (R.frame.mat B) ⋙ L) (P2.Γ (R.frame.mat B') ⋙ L') := by
  have := L.additive_of_preserves_binary_products
  have := L'.additive_of_preserves_binary_products
  intro J u v; exact ((shadow_frame_Z R B).map L).faithful ((shadow_frame_Z R B').map L')

theorem rect_full_gauge (U : R.sat.C) (m : ℕ) :
    RectFull (P2.Γ (R.frame.mat B) ⋙ Obj.change (RawOver.forget _ ⋙ R.gauge U m))
      (P2.Γ (R.frame.mat B) ⋙ Obj.change (RawOver.forget _ ⋙ R.gauge U m)) := by
  intro J u v
  exact ((shadow_frame_Z R B).map
    (Obj.change (RawOver.forget _ ⋙ R.gauge U m))).full fun _ h =>
    (h.checked_gauge U m).map_full (reps _)


end BSD.P2.Realization.RectBridge

end OAI.NumberTheory.BirchSwinnertonDyer

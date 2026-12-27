module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Billing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Knot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gap


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection] [Neutral X]

namespace Booth

lemma exact_base (i : Booth A F) : i.ExactCast (i.base T X) (i.d.down X) where
  lower _ := le_rfl
  local_le := le_rfl
  move hp _ _ _ h := i.slides hp h
  passes _ := (T.silent_mute _ i.hs _).cyl X
  tight ha := by
    rw [i.codim_base ha, dgap_eq, top_inf_eq, Depth.subdeg_down, subdeg_top]
    ring

end Booth

namespace Knot

variable (k : Knot F X)

omit [Shifts A] [H.Good A] [Neutral X] in
def venue : Booth A F := ⟨k.v,k.s,k.pos.le⟩

lemma reads (a) : T.Reads F (k.pin T a) (k.place 1) := by
  rw [place, wind_one]
  exact ((T.silent_mute k.v k.pos.le a).cyl k.Y).pull k.f

omit [Neutral X] in
lemma slides {p} (hp : k.venue.Allowed p) : Slides (k.pin T) p := by
  intro a b h
  rw [pin, pin, ← pullCut_comp, noiseRadix, ← whisker_exchange, pullCut_comp]
  exact congrArg _ (k.venue.slides hp h)

lemma judged : T.Judged F (k.pin T) (k.place 1) :=
  ⟨k.venue.allowed.mono (fun _ hp => k.slides T hp), k.reads T⟩

lemma exactCast (i : Booth A F) (hv : k.v = i.v) (hs : k.s ≤ i.s) :
    i.ExactCast (k.pin T) (k.place 1) := by
  have d : A.shiftAt F k.v k.s ≤ i.d := by rw [hv]; exact (A.shiftAt F i.v).monotone hs
  refine ⟨⟨?_, ?_, ?_, fun _ => k.reads T _⟩, ?_⟩
  · intro a _
    rw [pin, ← pushCut_le_iff, Booth.base, cylL, pushCut_whiskerLeft]
    exact tensorCut_mono (by
      change T.mute i.v i.s _ ≤ T.mute k.v k.s _
      rw [hv]; exact T.mute_antitone _ a k.pos.le hs) le_top
  · intro p hp a b _ h
    exact k.slides T (show k.v.below ℚ ≠ .finite p from hv.symm ▸ hp) h
  · rw [place, wind_one, Depth.redMap_pull _ _ (saturated_image k.f)]
    exact (Depth.down_mono d _).trans le_sup_right
  · intro a ha
    have da := (Depth.cost_mono d).trans ha
    rw [pin, place, wind_one, ← dgap_push, Subobject.push_top,
      Depth.dgap_down, Depth.size_push_π_sat _ (saturated_image k.f),
      ← dirDist_pushCut, ← tensorCut_top_top, pushCut_whiskerLeft,
      pushCut_top, dirDist, cylL, ← tensorCut_inf_inf, top_inf_eq, inf_top_eq,
      size_tensorCut, size_tensorCut, size_cut_top, size_liftCut,
      T.mass_obj, posPart_of_nonneg (i.d.cost_nonneg.trans ha)]
    rw [show size (T.cut _ _) = _ from T.size_mute k.v k.pos.le a,
      posPart_of_nonneg (sub_nonneg.mpr da)]
    ring

end Knot

lemma judged_braid (K : Finset (Knot F X)) : T.Judged F (T.braid K) (patch K 1) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    rw [patch_empty, show T.braid _ = _ from funext (T.braid_empty (X := X) (F := F))]
    exact ⟨Eventually.of_forall fun _ _ _ _ => pullCut_top _, fun _ => Reads.top (clear_top _)⟩
  | @insert k K _ ih =>
    rw [patch_insert, show T.braid _ = _ from funext (fun w => T.braid_insert K k w)]
    refine ⟨?_, fun a => (k.reads T _).inf (ih.reads a)⟩
    filter_upwards [(k.judged T).slides, ih.slides] with p hp hq a b h
    rw [pullCut_inf, hp h, hq h]

lemma Booth.exact_braid (i : Booth A F) (K : Finset (Knot F X))
    (h : ∀ k ∈ K, k.v = i.v ∧ k.s ≤ i.s) :
    i.ExactCast (T.braid K) (patch K 1) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    rw [patch_empty, show T.braid _ = _ from funext (T.braid_empty (X := X) (F := F))]
    exact ⟨⟨fun _ => le_top, fun _ _ _ _ _ => pullCut_top _, le_top,
      fun _ => Reads.top (clear_top _)⟩, by simp [dgap]⟩
  | @insert k K _ ih =>
    rw [Finset.forall_mem_insert] at h
    rw [patch_insert, show T.braid _ = _ from funext (fun w => T.braid_insert K k w)]
    exact ((k.exactCast T i h.1.1 h.1.2).both (ih h.2)).1

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer

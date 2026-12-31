module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedPrepared
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Fix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Threshold
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.World -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondRobustBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds

-- internal

/-!
# Pinning [V M]

From the spectral exclusion (see `World.pin` in `Attack`) and the
polynomial correction machinery (`Aug.PolyHost.correct`), we get a
stable play with **zero** prescribed acceleration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Presented

set_option autoImplicit false

public section

open Aug
variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)}
  (h : Presented v K p) (hsize : j.order = 1 → Robust.required ≤ c.r)
include h hsize

/-- Uniform exclusion on the unit disk. -/
theorem pin : Pin K p := /-impl-/
  Pinned.World.pin (v := v) ⟨h, hsize⟩

section
omit [c.Ready] hsize

theorem box : Box j.box := /-impl-/
  Box.of_axis h.guard.compact fun x hx => (h.guard.packed x hx).1

/-- Retuning to zero force; may also replace the profile by `φ`. -/
theorem retune {r : ℋ (Feed ℝ)} {φ : ℋ Source.Profile}
    (hr : Ev (r = (j.root.v, φ, 0))) (hv : Ev (Source.Valid φ))
    (hs : Ev (tsupport φ ⊆ j.box))
    (hb : ∀ a : ℝ, Ev (CBd (profileReg c) (φ - p.profile) (K.val^a))) :
    Retune K p r := /-impl-/ by
  let z : ℋ (Psy c j.box) := Psy.pack c j.box (φ - p.profile)
  have hd : Ev (Source.Valid (φ - p.profile) ∧ tsupport (φ - p.profile) ⊆ j.box) := by
    evt [hv, hs, h.approx.feed, h.approx.profile] with hv hs hp hq
    exact ⟨hv.sub hp.profile, (tsupport_sub ..).trans (Set.union_subset hs hq)⟩
  have hz : K.Negl ‖z‖ := by
    intro a b _
    evt [hd, hb b] with hd hb
    simpa using Psy.norm_pack (c := c) hd.1 hd.2 hb
  obtain ⟨s, ht, hf⟩ := h.approx.force
  refine ⟨?_, ?_, ?_, _, _, h.box, hz.add ht, ?_⟩
  · evt [hr, hv]; rw [hr]; exact hv
  · evt [hr]; rw [hr]; intro; rfl
  · evt [hr, h.approx.fixed] with hr he; rw [hr]; exact he.2.symm
  evt [hr, h.approx.fixed, hd, hf] with hr he hd hf
  rw [hr]
  have hz : CBd (profileReg c) (φ - p.profile) ‖z‖ := by
    simpa only [z, Psy.fun_pack hd.1 hd.2] using Psy.cBd z
  refine ⟨?_, hd.2, hz.mono (le_add_of_nonneg_right hf.nonneg), ?_⟩
  · change ‖j.base.rates - p.rates‖ ≤ _
    simpa [he.2] using add_nonneg hz.nonneg hf.nonneg
  · change CBd _ (0 - p.force) _
    rw [zero_sub]
    exact (hf.neg.lower (by unfold forceReg; omega)).mono (le_add_of_nonneg_left hz.nonneg)

end

/-- Correct the play to a stable solution with its force set to zero,
keeping the profile. -/
theorem correct_zero :
    ∃ q : ℋ (Play c),
      Ev (q.force = 0 ∧ q.profile = p.profile ∧ tsupport q.profile ⊆ j.box) ∧
      Retune K p q.feed ∧ Corrected K j.base.toStage p q.feed q := /-impl-/ by
  let u : ℋ (Feed ℝ) := (j.root.v, p.profile, 0)
  have hu {w : ℋ (Feed ℝ)} (hw : Ev (w = u)) : Retune K p w := by
    refine h.retune hw (h.approx.feed.mono (·.profile)) h.approx.profile fun a => Ev.all ?_
    intro
    rw [sub_self]
    exact CBd.zero.mono (Real.rpow_nonneg K.pos.le _)
  obtain ⟨q, hq⟩ := (h.polyHost hsize).correct (h.pin hsize) (hu (Ev.all rfl))
  refine ⟨q, ?_, hu hq.feed, { hq with feed := Ev.all rfl }⟩
  evt [hq.feed, h.approx.profile] with hq hp
  unfold Play.force Play.profile
  rw [hq]
  exact ⟨rfl, rfl, hp⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Presented

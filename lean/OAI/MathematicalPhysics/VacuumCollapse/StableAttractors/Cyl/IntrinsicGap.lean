module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IntrinsicGapMotion
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IntrinsicGapMotion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.IntrinsicTrappedShadow -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthResult

-- internal

/-!
# Gap on a local model

Strengthen Sixth.Result's local attraction by requiring the gap in
redshift. Use its extraction with an extra condition: we must show
`AwayGap` on the same continued candidate with the same mark, and
hence after stowing (agreement suffices).

* `h : Ep.Course.Base ...`: all the Epoch-usual inputs originally
  used on that candidate. This includes estimates for frequency,
  axis clearance, etc.; here, add only `TrappedShadow`.
* Use `CourseGap`. Its shadow hypothesis holds on trapped rays:
  they're confined to work level 4 (`Trapped.in_hat`), exactly where
  `h.near` applies, so we have relative shadowing by the installed
  station.
* `AwayGap.agree`: transfer the conclusion, as the stowed model
  keeps the interior metric on the tube.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Filter Set

/-- As in `LocalResult`, with gap. -/
@[expose] public def GapLocalResult (M J : ℕ) : Prop :=
  ∃ a b : ℝ, a < b ∧ ∀ κ ∈ Ioo a b,
    κ ∈ Ioo (0 : ℝ) 0.001 ∧ |1/2 + 1/κ - 0.8 * J| < 2 ∧
    ∀ δ > 0, ∃ m p, LocalModel m p M J κ δ ∧ Stable m M J ∧ AwayGap (m.g .inner) p

-- begin internal

open Ray

theorem AwayGap.agree {g g' : GField} {m : Orbit} (h : AwayGap g m)
    (good : GoodSide 2 .inner g) (eq : EqOn g' g (tube 1)) : AwayGap g' m := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨u, hu, fun ρ p => ?_⟩
  obtain ⟨T, pos, h⟩ := h ρ p
  refine ⟨T, pos, fun a b z dur seg off => ?_⟩
  have agree {t} (s : Segment g' a t z (tube 1)) :=
    s.congr (tube_uniqueDiffOn zero_lt_one) good.good eq
  obtain ⟨s, e, -⟩ := agree seg
  unfold factor
  rw [e]
  apply h a b z dur s
  intro t ht
  rw [dflow, ← (agree (seg.mono (Icc_subset_uIcc ht))).2.1]
  exact off t ht

-- end internal

/-- Strengthened local attraction. -/
public theorem gap_attraction :
    ∀ᶠ M in atTop, ∀ᶠ J in atTop, GapLocalResult M J := /-impl-/ by
  apply Ep.Course.attraction (fun M J κ δ m q =>
    LocalModel m q M J κ δ ∧ Stable m M J ∧ AwayGap (m.g .inner) q)
  refine Scan.trappedShadow.mono ?_
  intro _ shadow pad c h q tr
  have big : 100 ≤ Ep.preM := le_trans (by decide) h.size.Mbig
  have gap : Ev (AwayGap (c.metric .inner) q) := by
    refine CourseGap (m := Ep.station.mark) h.fixed.toStationOpt big
      (h.mobile.mono fun s => s.mark.orbit (s.markDomain big))
      (h.mobile.mono fun s => (s.cycle big .inner).g2)
      (fun k => MetCmp.of_le (h.met_tile .inner k) (by decide))
      h.tile h.nominal tr ?_
    intro a b z trapped bd
    refine shadow (fun _ hx => h.near hx) ?_ bd
    evt [trapped, h.nominal.per, h.period_pos, h.nominal.good, h.exit] with t p pos g hat
    exact ⟨t.1, t.in_hat p pos g hat⟩
  evt [gap, h.nominal.good] with gap good
  exact fun _ lm st e => ⟨lm, st, gap.agree good e⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

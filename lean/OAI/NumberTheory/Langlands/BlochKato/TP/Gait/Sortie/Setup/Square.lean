module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie.Setup
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.EntryDay

/-!
# The comparison square; pricing the x pairing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Scale Studio Wing Echo
open scoped Low

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {J : Type}

namespace Setup
variable (s : Setup K I J)

/-! ### The square -/

lemma fare_stamps : s.fare = mark s.x (HP.stamp s.d.S (N I ^ 5)) := by
  rw [fare, s.stamps]
  rfl

lemma fare_nonneg : 0 ≤ s.fare := by
  rw [s.fare_stamps]
  exact mark_nonneg.mpr (HP.stamp_nonneg _ (warm I _))

lemma floor_eq :
    s.floor = s.wall - mark s.x (Glow K (N I ^ 8)) := by
  rw [floor, wall, ← Glow_window K _ s.infinity, map_add, sub_add_eq_sub_sub, sub_right_comm]

lemma chute_eq :
    s.chute = s.fort - mark s.x (Glow K s.depth) :=
  rfl

lemma fort_eq :
    s.fort = s.d.base I + s.fare + mark s.x (s.d.Gleam s.money) + mark s.y (s.d.Gleam s.money) := by
  rw [s.fare_stamps]
  rfl

private lemma gleam (i : ℕ) : (0 : HD I K) ≤ mark i (s.d.Gleam s.money) :=
  mark_nonneg.mpr (HP.tag_nonneg _ s.money_nonneg)

lemma chute_pay : s.chute ≤ s.fort :=
  sub_le_self s.fort (mark_nonneg.mpr (Glow_nonneg K s.depth_nonneg))

lemma square : Wing.Box s.floor s.wall s.chute s.fort := by
  have le : s.wall ≤ s.fort := by
    rw [wall, s.fort_eq]
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (sub_le_self _ ?_) (s.gleam _))
      (s.gleam _)
    exact mark_nonneg.mpr (HP.stamp_nonneg _ (warm I _))
  rw [s.floor_eq]
  refine ⟨sub_le_self _ (mark_nonneg.mpr (Glow_nonneg K (warm I _))), ?_, le, s.chute_pay⟩
  exact sub_le_sub le (mark_le_mark.mpr (Glow_mono K s.depth_le))

abbrev side (i : ℕ) := s.sky i - (s.hill i - s.valley i)

lemma side_eq (i : ℕ) :
    s.side i = s.sky i - mark i (Glow K (reach I)) :=
  congrArg _ (s.d.valley_fee i _)

/-! ### Affording the x square, and the y top corner -/

private lemma sky_cap (i : ℕ) :
    s.sky i + s.fare ≤ s.d.base I + s.fare + mark i (s.d.Gleam s.money) := by
  rw [sky, Desk.Sky, add_right_comm]
  refine add_le_add (add_le_add (sub_le_self _ ?_) le_rfl)
    (mark_le_mark.mpr (HP.tag_mono _ s.money_least))
  exact mark_nonneg.mpr ((map_zero _).ge.trans (REC.hpc_mono (s.valid.header_nonneg i)))

lemma pay_a : s.sky s.x ≤ s.fort := by
  rw [s.fort_eq]
  exact (le_add_of_nonneg_right s.fare_nonneg).trans
    (le_add_of_le_of_nonneg (s.sky_cap s.x) (s.gleam _))

lemma pay_b : s.sky s.y + s.fare ≤ s.fort := by
  rw [s.fort_eq]
  exact (s.sky_cap s.y).trans (add_le_add (le_add_of_nonneg_right (s.gleam _)) le_rfl)

lemma pay_side_x : s.side s.x ≤ s.chute := by
  rw [s.side_eq, s.chute_eq]
  exact sub_le_sub s.pay_a (mark_le_mark.mpr (Glow_mono K (s.depth_le.trans (eight I))))

lemma pay_hill_x : s.hill s.x ≤ s.wall :=
  sub_le_sub (le_add_of_nonneg_right s.fare_nonneg)
    (mark_le_mark.mpr (HP.stamp_mono _ (eight I)))

lemma valley_eq (i : ℕ) :
    s.valley i = s.d.base I - mark i (HP.stamp s.d.S (reach I)) :=
  s.d.valley_reach I s.infinity i

lemma pay_valley_x : s.valley s.x ≤ s.floor := by
  rw [s.valley_eq]
  exact sub_le_sub (le_add_of_nonneg_right s.fare_nonneg)
    (mark_le_mark.mpr (HP.stamp_mono _ (eight I)))

end Setup

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie

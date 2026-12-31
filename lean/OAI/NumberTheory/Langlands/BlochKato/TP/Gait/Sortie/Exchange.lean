module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie.Setup.Square
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie.Setup.Temperature
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.EntryDay
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Slip
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Glacier
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Exchange along the seam to pay for the y pairing
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Scale Studio Wing Echo
open scoped Low

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {J : Type}

/-! ### Leeway in spray fees -/

private lemma room {b : HB I} (bound : b ≤ N I) (c : ℝ) (m : ℕ) :
    100 * (HB.const I c * N I ^ m + b * N I ^ m) ≤ N I ^ (m + 1 + 1) := by
  calc
    _ ≤ 100 * (N I * N I ^ m + N I * N I ^ m) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_right ((hot I).big c) (warm I m))
        (mul_le_mul_of_nonneg_right bound (warm I m))
    _ = 200 * N I ^ (m + 1) := by ring
    _ ≤ _ := (hot I).boost 200 _ _ (Nat.lt_succ_self _)

private lemma glow_stamp (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] (a : HB I) :
    Glow K a = HP.stamp {Place.infinite default} a := by
  rw [HP.stamp, Finset.sum_singleton]; rfl

namespace Setup

variable (s : Setup K I J) (era : Pixel.EraAPI K)
    {R : Type} [Ring R] {P : Panel K} {F : Fabric R (HD I K)}
    (u : P.Use F)

include u

private lemma monic (i : ℕ) (S) {a : HB I} (ha : 0 ≤ a) :
    F.Monic {s.cut} (mark i (HP.stamp S a)) :=
  u.monic (.mark_seam s.ne (HP.stamp_nonneg _ ha) s.dab.nonneg s.dab.short)

include era

/-! ### Paying for a y charge with a larger x charge, to prove vanishing -/

private lemma chill_guard : F.Guard (insert s.chill {s.cut}) s.melt := by
  simp only [chill, melt, glow_stamp]
  obtain ⟨C, h⟩ := spray era u s.ne (s.dab.grow ((hot I).poly 3 (by decide)))
    {Place.infinite default}
  refine h (warm I _) (room ?_ C 3)
  exact le_trans (((HT.draw_const _).back.le (HB.draw_const (Real.exp (-s.l.c)))).mpr
    (.of_forall fun _ _ => le_rfl)) ((hot I).big _)

lemma cold_wall (e : P.b = s.d.b) : (F.slot {s.cut} s.wall).Van 0 := by
  refine Wing.freeze u.loom.pos ?_ ?_ (s.chill_guard era u) ?_
  · rw [melt, glow_stamp]
    exact s.monic u _ _ (warm I _)
  · rw [chill, glow_stamp]
    exact s.monic u _ _ (warm I _)
  · apply Wing.frozen u.loom.toAligned s.ne s.cut_nonneg
    rw [Panel.bed, e]
    exact s.shifted_cold _

/-! ### In the opposite direction, to effect transport -/

private lemma relay (S : Finset (Place ℚ)) {a b : HD I K}
    (pay : b + ((mark s.y (HP.stamp S (reach I)) - mark s.x (HP.stamp S (N I ^ 8)))
      + s.fare) ≤ a) :
    Ready F {s.cut} s.fare a b := by
  have bound : (HT.const I s.l.c).front ≤ N I :=
    le_trans (((HT.draw_const _).front.le (HB.draw_const (Real.exp s.l.c))).mpr
      (.of_forall fun _ _ => le_rfl)) ((hot I).big _)
  have depth : 2 * (HT.const I s.l.c).front * N I ≤ N I ^ 8 :=
    calc
      _ ≤ 2 * N I ^ 2 := by
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bound (hot I).nn) (by norm_num)
      _ ≤ _ := (hot I).two _ _ (by decide)
  obtain ⟨C, h⟩ := spray era u s.ne.symm (s.dab.turn.grow depth) S
  rw [seam_turn, HT.back_neg] at h
  have guard := h (warm I 8)
    (((room bound C 8).trans ((hot I).grow _ 30 (by decide))).trans (large I))
  have op := (s.monic u _ _ (warm I _)).relay_ok guard
  refine ⟨_, _, _, op, ?_, ?_, pay⟩ <;> simp

lemma valley_ready : Ready F {s.cut} s.fare s.floor (s.valley s.y) := by
  apply s.relay era u s.d.S
  rw [s.valley_eq, floor]
  exact le_of_eq (by abel)

lemma hill_ready : Ready F {s.cut} s.fare s.wall (s.hill s.y) := by
  apply s.relay era u (window s.d.S)
  rw [wall, hill, Desk.Hill]
  exact le_of_eq (by abel)

lemma side_ready : Ready F {s.cut} s.fare s.chute (s.side s.y) := by
  apply s.relay era u {Place.infinite default}
  rw [s.side_eq, ← glow_stamp, ← glow_stamp]
  have hm : (mark s.x (Glow K s.depth) : HD I K) ≤ mark s.x (Glow K (N I ^ 8)) :=
    mark_le_mark.mpr (Glow_mono K s.depth_le)
  refine le_trans ?_ (sub_le_sub s.pay_b hm)
  exact le_of_eq (by abel)

end Setup

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie.Setup.Square
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Mild
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Geo
import Mathlib.Tactic.LinearCombination

/-!
# The wide and cold corners at this seam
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

variable (s : Setup K I J) (P : Packets K)

abbrev bed := P.hbed I s.d.b
abbrev load : HB I := s.d.S.card * N I ^ 5
abbrev width (i : ℕ) : HB I := HB.const I (s.d.width i)

private lemma load_nn : 0 ≤ s.load :=
  mul_nonneg (Nat.cast_nonneg _) (warm I _)

private lemma width_nn (i : ℕ) : 0 ≤ s.width i :=
  (draw_zero.le (HB.draw_const _)).mpr (.of_forall fun _ _ => (s.valid.warm i).le)

private lemma base_rect : (s.d.base I).2 = 0 := rfl

lemma cut_nonneg : 0 ≤ s.cut :=
  seam_nonneg s.dab.nonneg

private lemma mild : Mild P s.edge (N I ^ 2) := by
  apply Wing.mild _ _ s.dab.nonneg _ (hot I).big
  intro k
  refine le_trans ?_ ((hot I).big (s.l.e.weight k))
  exact (((HS.draw_const _).weight k).le (HB.draw_const _)).mpr
    (.of_forall fun _ _ => le_refl _)

/-! ### Width at Fort -/

lemma fort_rect : s.fort.2 = 0 := by
  simp [s.fort_eq, s.fare_stamps, s.base_rect]

private lemma fort_width (i : ℕ) :
    (s.bed P).w s.fort i = s.width i + Finsupp.single s.x s.load i +
      Finsupp.single s.x s.money i + Finsupp.single s.y s.money i := by
  rw [s.fort_eq, s.fare_stamps]
  simp [bed, Bed.w_add, Desk.base_width, Desk.Gleam, load, width]

lemma fort_nn (i : ℕ) : 0 ≤ (s.bed P).w s.fort i := by
  rw [s.fort_width]
  exact add_nonneg (add_nonneg (add_nonneg (s.width_nn _)
    (Finsupp.single_nonneg.mpr s.load_nn i))
    (Finsupp.single_nonneg.mpr s.money_nonneg i))
    (Finsupp.single_nonneg.mpr s.money_nonneg i)

lemma fort_x : s.money ≤ (s.bed P).w s.fort s.x := by
  rw [s.fort_width]
  simpa [s.ne.symm] using add_nonneg (s.width_nn s.x) s.load_nn

lemma fort_y : s.money ≤ (s.bed P).w s.fort s.y := by
  rw [s.fort_width]
  simpa [s.ne] using s.width_nn s.y

/-! ### Chute is wide -/

lemma chute_rect : s.chute.2 = 0 := by
  simp [s.chute_eq, s.fort_rect]

private lemma chute_width (i : ℕ) :
    (s.bed P).w s.chute i = (s.bed P).w s.fort i - Finsupp.single s.x s.depth i := by
  simp [s.chute_eq, bed, Bed.w_sub, Glow]

private lemma chute_x : 2 * N I ^ 2 ≤ (s.bed P).w s.chute s.x := by
  rw [s.chute_width, Finsupp.single_eq_same, le_sub_iff_add_le]
  calc
    _ ≤ N I ^ 8 + N I ^ 8 := add_le_add ((hot I).two _ _ (by decide)) s.depth_le
    _ ≤ reach I := by rw [← two_mul]; exact ((hot I).two _ _ (by decide)).trans (large I)
    _ ≤ _ := s.money_least.trans (s.fort_x P)

lemma chute_nn (i : ℕ) : 0 ≤ (s.bed P).w s.chute i := by
  by_cases e : s.x = i
  · rw [← e]
    exact (mul_nonneg (by norm_num) (warm I 2)).trans (s.chute_x P)
  rw [s.chute_width]
  simpa [Finsupp.single_apply, e] using s.fort_nn P i

lemma chute_hot : (s.bed P).Wide (s.chute - s.cut) := by
  apply (s.mild P).wide s.ne s.chute_rect (s.chute_x P) _ (fun i _ _ => s.chute_nn P i)
  rw [s.chute_width]
  simpa [s.ne] using (((hot I).two 2 _ (by decide)).trans (eight I)).trans
    (s.money_least.trans (s.fort_y P))

/-! ### Cold wall (after exchange) -/

abbrev melt : HD I K := mark s.x (Glow K (N I ^ 5))
abbrev chill : HD I K := mark s.y (Glow K (N I ^ 3))

abbrev shifted := s.wall + s.melt - s.chill

private lemma reserve :
    s.width s.x + s.load + N I ^ 5 + N I ^ 2 ≤
      (window s.d.S).card * N I ^ 8 :=
  calc
    _ ≤ N I ^ 7 + N I ^ 7 := by
      rw [add_assoc (_ + _)]
      refine add_le_add ?_ ?_
      · have a : s.width s.x ≤ N I ^ 6 := le_trans ((hot I).big _) ((hot I).poly _ (by decide))
        have b : s.load ≤ N I ^ 6 := (hot I).boost _ _ _ (by decide)
        apply le_trans (add_le_add a b)
        rw [← two_mul]; exact (hot I).two _ _ (by decide)
      · have := (hot I).grow 2 5 (by decide)
        apply le_trans (add_le_add le_rfl this)
        rw [← two_mul]; exact (hot I).two _ _ (by decide)
    _ ≤ N I ^ 8 := by rw [← two_mul]; exact (hot I).two _ _ (by decide)
    _ ≤ _ := by
      apply le_mul_of_one_le_left (warm I _)
      have h : 1 ≤ (window s.d.S).card := Finset.card_pos.mpr s.valid.openWindow
      simpa using Nat.mono_cast (α := HB I) h

lemma shifted_cold :
    (s.bed P).Cold {s.x, s.y} s.shifted ∧
      (s.bed P).Cold {s.x, s.y} (s.shifted - s.cut) := by
  apply (s.mild P).cold s.ne
  · simp [shifted, wall, melt, chill, s.fare_stamps, s.base_rect]
  · simp [shifted, wall, melt, chill, s.fare_stamps, Bed.w_sub, Bed.w_add, Desk.base_width,
      Glow, s.ne.symm]
    linear_combination s.reserve
  · simp [shifted, wall, melt, chill, s.fare_stamps, Bed.w_sub, Bed.w_add, Desk.base_width,
      Glow, s.ne]
    have a : s.width s.y ≤ N I ^ 2 := le_trans ((hot I).big _) ((hot I).poly _ (by decide))
    linear_combination a + (hot I).two 2 3 (by decide)

end Setup

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie

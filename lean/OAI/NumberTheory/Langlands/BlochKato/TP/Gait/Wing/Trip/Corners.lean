module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Speed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Trip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Bill
import Mathlib.Tactic.LinearCombination

/-! Road weather and corner inclusions. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

/-! Speed and stamp maneuvers. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Filter Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {I : Batch}

namespace Trip

variable {t : Trip K I}

abbrev center (t : Trip K I) := dialCenter I t.l

namespace Road

variable (h : t.Road)
include h

lemma dab : t.E.Dab t.center 0.06 t.p := h.drive.dab_path I

lemma hot : Hot t.p := ⟨h.drive.le_pace I⟩
lemma swell (n : ℕ) : 0 ≤ t.p^n := pow_nonneg h.hot.nn _

lemma speedy : Speed t.p t.q t.center.front t.center.back where
  toHot := h.hot
  f0 := t.center.front_nonneg
  bv := h.drive.back I
  inv := t.center.front_back
  gear := h.drive.speed I

lemma swift_x : swift t.k := h.drive.swift
lemma swift_y : swift t.ky := h.drive.following_swift

lemma ten_y : 0 ≤ t.q^10 := (h.swell 9).trans h.speedy.floor_q

lemma headwind (C : ℝ) :
    100 * (HB.const I C * (2*t.center.front*t.p) + t.center.front * (3*t.p^10)) ≤ t.q^10 := by
  have fee : HB.const I C * t.p ≤ t.p^10 :=
    calc
      _ ≤ t.p^2 := (mul_le_mul_of_nonneg_right (h.hot.big C) h.hot.nn).trans_eq (sq _).symm
      _ ≤ _ := h.hot.grow _ _ (by decide)
  have c : (0 : HB I) ≤ 200 := by norm_num
  have hf := t.center.front_nonneg
  calc
    _ ≤ 500 * (t.center.front * t.p^10) := by linear_combination 200 * t.center.front * fee
    _ ≤ 10^8 * t.center.front * t.p^10 := by
      rw [mul_assoc (_ ^ _)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hf (h.swell _))
    _ ≤ _ := h.speedy.gear
end Road

variable (t)

lemma stamp_pos (i) {a} (ha : 0 ≤ a) : 0 ≤ t.stamp i a :=
  mark_nonneg.mpr (HP.stamp_nonneg _ ha)

lemma stamp_add (i) (a b) : t.stamp i (a+b) = t.stamp i a + t.stamp i b := by
  simp only [stamp, HP.stamp_add, map_add]

lemma stamp_mono (i) {a b} (h : a ≤ b) : t.stamp i a ≤ t.stamp i b :=
  mark_le_mark.mpr (HP.stamp_mono _ h)

namespace Road

variable {t} (h : t.Road)
include h

lemma bx_eq : t.bx = t.ix - t.stamp t.x (t.p^10) :=
  t.d.bill_eq I t.x h.swift_x

lemma by_eq : t.by' = t.iy - t.stamp t.y (t.q^10) :=
  t.d.bill_eq I t.y h.swift_y

lemma ix_le : t.ix ≤ t.base :=
  sub_le_self _ (h.valid.nn_head I _)

lemma iy_le : t.iy ≤ t.base :=
  sub_le_self _ (h.valid.nn_head I _)

lemma fare_nn : 0 ≤ t.fare := t.stamp_pos t.x (h.swell 10)

/-- The shipment, after one `fare`, costs at most the departure allowance. -/
lemma allowance :
    t.by' + (t.stamp t.y (t.q^10) - t.stamp t.x (3*t.p^10) + t.fare) ≤ t.bx := by
  have low : t.d.head I t.x + t.stamp t.x (t.p^10) + t.fare ≤ t.stamp t.x (3*t.p^10) :=
    (add_le_add_left (add_le_add_left (h.valid.bound_head I t.x) _) _).trans (by
      have f := t.stamp_mono t.x (h.hot.expense (t.d.width t.x))
      rw [stamp_add, stamp_add] at f
      exact f)
  rw [h.by_eq, h.bx_eq]
  change _ ≤ t.base - t.d.head I t.x - _
  calc
    _ = t.iy - t.stamp t.x (3*t.p^10) + t.fare := by abel
    _ ≤ _ := (add_le_add_left (sub_le_sub h.iy_le low) _).trans_eq (by abel)

end Road

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

/-! Corner inclusions. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Filter Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {I : Batch}

namespace Trip

variable {t : Trip K I}

abbrev dx (t : Trip K I) := t.d.head I t.x

namespace Road

variable (h : t.Road)
include h

lemma card : (1 : HB I) ≤ t.S.card := by
  rw [← Nat.cast_one]
  exact Nat.mono_cast <| Finset.card_pos.mpr (show t.S.Nonempty from ⟨_, h.valid.first⟩)

lemma head_pos : 0 ≤ t.dx := h.valid.nn_head I t.x

omit h in
private lemma spend (k : ℕ → ℕ) (hk : swift k) (i : ℕ) :
    0 ≤ t.d.spend i (t.d.stripe I k) := by
  apply mark_nonneg.mpr
  apply HP.tag_nonneg
  rw [hk.stripe, HP.width_stamp]
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans (hk.one_le_pace I)) _)

lemma ax_pos : 0 ≤ t.ax := spend _ h.swift_x _
lemma ay_pos : 0 ≤ t.ay := spend _ h.swift_y _

lemma ax_le : t.ax ≤ t.lag :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right h.ax_pos) (add_nonneg h.ay_pos h.ay_pos)

lemma ay_le : t.ay ≤ t.lag :=
  le_add_of_nonneg_of_le (add_nonneg h.ax_pos h.ax_pos) (le_add_of_nonneg_right h.ay_pos)

lemma lag_pos : 0 ≤ t.lag := h.ax_pos.trans h.ax_le

lemma bx_ix : t.bx ≤ t.ix := by
  rw [h.bx_eq]
  exact sub_le_self _ (t.stamp_pos _ (h.swell _))

end Road

namespace Run
variable (h : t.Run)
include h

lemma sun_big : t.p^10 ≤ t.sun := le_add_of_nonneg_right h.radius

lemma sun_pos : 0 ≤ t.sun := (h.toRoad.swell _).trans h.sun_big

lemma base_fare : t.base + t.fare ≤ t.g :=
  le_add_of_le_of_nonneg (add_le_add_right (t.stamp_mono _ h.sun_big) _)
    (t.stamp_pos _ h.sun_pos)

lemma ix_g : t.ix ≤ t.g :=
  h.toRoad.ix_le.trans ((le_add_of_nonneg_right h.toRoad.fare_nn).trans h.base_fare)

lemma iy_g : t.iy + t.fare ≤ t.g :=
  (add_le_add_left h.toRoad.iy_le _).trans h.base_fare

lemma a_v : t.a ≤ t.v := add_le_add h.ix_g h.toRoad.ax_le

lemma b_v : t.b + t.fare ≤ t.v := by
  change t.iy + t.ay + _ ≤ _
  rw [add_right_comm]
  exact add_le_add h.iy_g h.toRoad.ay_le

lemma bx_g : t.bx ≤ t.g := h.toRoad.bx_ix.trans h.ix_g

lemma g_v : t.g ≤ t.v := le_add_of_nonneg_right h.toRoad.lag_pos

lemma w_v : t.w ≤ t.v := add_le_add_left h.bx_g _

lemma bx_w : t.bx ≤ t.w := le_add_of_nonneg_right h.toRoad.lag_pos

lemma off_x : t.a - (t.ix - t.bx) ≤ t.w := by
  change t.ix + t.ax - _ ≤ _
  rw [show t.ix + t.ax - (t.ix - t.bx) = t.bx + t.ax by abel]
  exact add_le_add_right h.toRoad.ax_le _

lemma off_y {m} (hm : t.by' + m ≤ t.bx) : t.b - (t.iy - t.by') + m ≤ t.w := by
  change t.iy + t.ay - _ + _ ≤ _
  exact le_trans (by apply le_of_eq; abel) (add_le_add hm h.toRoad.ay_le)

end Run

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Trip.Corners
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Mild

/-! Widths of tracking corners. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Filter Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {I : Batch}

namespace Trip

variable {t : Trip K I}

variable (t)
variable (P : Packets K)

abbrev bed := P.hbed I t.d.b
abbrev width (i : ℕ) := HB.const I (t.d.width i)
abbrev load (a : HB I) := t.S.card * a

lemma base_rect : t.base.2 = 0 := rfl

lemma lag_rect : t.lag.2 = 0 := by simp [lag, ax, ay, Desk.spend]
lemma g_rect : t.g.2 = 0 := by simp [g, stamp, t.base_rect]
lemma bx_rect : t.bx.2 = 0 := by
  simp [bx, Desk.bill, Desk.leaf, Desk.start, Desk.head, Desk.base, REC.charge_snd]
lemma w_rect : t.w.2 = 0 := by simp [w, bx_rect, lag_rect]
lemma v_rect : t.v.2 = 0 := by simp [v, g_rect, lag_rect]

lemma w_base (i) : (t.bed P).w t.base i = t.width i := by
  change (t.bed P).w (rect t.base.1) i = _
  simp [bed, width, base, Desk.base, REC.charge_fst, Desk.width]

lemma shift_stamp (i) (a) : (t.bed P).shift (t.stamp i a) = Finsupp.single i (t.load a) := by
  simp [stamp, load, bed]

lemma shift_spend (i) {k} (hk : swift k) :
    (t.bed P).shift (t.d.spend i (t.d.stripe I k)) =
      Finsupp.single i (t.load (pace I k ^ 10)) := by
  simp [Desk.spend, load, S, bed, hk.stripe]

lemma shift_dx : (t.bed P).shift t.dx = Finsupp.single t.x (t.width t.x) := by
  simp [dx, t.d.head_eq_tag, bed, width]

lemma w_g (i) : (t.bed P).w t.g i =
    t.width i + Finsupp.single t.x (t.load t.sun) i + Finsupp.single t.y (t.load t.sun) i := by
  rw [g, Bed.w_add, Bed.w_add, w_base, shift_stamp, shift_stamp]

namespace Road

variable {t} (h : t.Road)
include h

lemma load_le {a} (ha : 0 ≤ a) : a ≤ t.load a :=
  le_mul_of_one_le_left ha h.card

lemma width_nn (i) : 0 ≤ t.width i := h.valid.window_width I i

lemma mild : Mild P t.E (t.p^2) :=
  Wing.mild _ _ h.dab.nonneg _ h.hot.big (h.drive.weight I)

lemma w_bx (i) : (t.bed P).w t.bx i =
    t.width i - Finsupp.single t.x (t.width t.x) i - Finsupp.single t.x (t.load (t.p^10)) i := by
  rw [h.bx_eq]
  change (t.bed P).w (t.base - t.dx - _) _ = _
  rw [Bed.w_sub, Bed.w_sub, t.w_base, t.shift_dx, t.shift_stamp]

lemma shift_lag :
    (t.bed P).shift t.lag =
      let x := Finsupp.single t.x (t.load (t.p^10))
      let y := Finsupp.single t.y (t.load (t.q^10))
      x + x + (y + y) := by
  rw [lag, map_add, map_add, map_add, ax, ay, t.shift_spend P _ h.swift_x, t.shift_spend P _ h.swift_y]

lemma shift_lag_nn : 0 ≤ (t.bed P).shift t.lag := by
  rw [h.shift_lag]
  have x : 0 ≤ Finsupp.single t.x (t.load _) :=
    Finsupp.single_nonneg.mpr ((h.swell 10).trans (h.load_le (h.swell _)))
  have y : 0 ≤ Finsupp.single t.y (t.load _) :=
    Finsupp.single_nonneg.mpr (h.ten_y.trans (h.load_le h.ten_y))
  exact add_nonneg (add_nonneg x x) (add_nonneg y y)

lemma w_w_x : 2*t.p^2 ≤ (t.bed P).w t.w t.x := by
  rw [w, Bed.w_add, h.w_bx, h.shift_lag]
  refine le_trans ((h.hot.two 2 10 (by decide)).trans (h.load_le (h.swell 10))) ?_
  simp [h.ne.symm]

lemma w_w_y : 2*t.p^2 ≤ (t.bed P).w t.w t.y := by
  rw [w, Bed.w_add, h.w_bx, h.shift_lag]
  have a : 2*t.p^2 ≤ t.load (t.q^10) :=
    (h.hot.two 2 9 (by decide)).trans (h.speedy.floor_q.trans (h.load_le h.ten_y))
  simpa [Finsupp.single_apply, h.ne] using
    le_add_of_nonneg_of_le (h.width_nn t.y)
      (le_add_of_le_of_nonneg a (h.ten_y.trans (h.load_le h.ten_y)))

lemma w_nn (i) : 0 ≤ (t.bed P).w t.w i := by
  by_cases e : t.x = i
  · subst i
    exact (mul_nonneg (by norm_num) (h.swell 2)).trans (h.w_w_x P)
  rw [w, Bed.w_add, h.w_bx]
  apply add_nonneg _ (h.shift_lag_nn P i)
  simpa [Finsupp.single_apply, e] using h.width_nn i

lemma w_hot : (t.bed P).Wide (t.w - t.cut) :=
  (h.mild P).wide h.ne t.w_rect (h.w_w_x P) (h.w_w_y P) (fun i _ _ => h.w_nn P i)

lemma gv (i) : (t.bed P).w t.g i ≤ (t.bed P).w t.v i := by
  rw [v, Bed.w_add]
  exact le_add_of_nonneg_right (h.shift_lag_nn P i)

end Road

namespace Run

variable {t} (h : t.Run)
include h

lemma g_nn (i) : 0 ≤ (t.bed P).w t.g i := by
  rw [t.w_g]
  have k := h.sun_pos.trans (h.toRoad.load_le h.sun_pos)
  exact add_nonneg (add_nonneg (h.toRoad.width_nn _) (Finsupp.single_nonneg.mpr k i))
    (Finsupp.single_nonneg.mpr k i)

lemma g_x : t.sun ≤ (t.bed P).w t.g t.x := by
  rw [t.w_g]
  simpa [h.ne.symm] using
    le_add_of_nonneg_of_le (h.toRoad.width_nn t.x) (h.toRoad.load_le h.sun_pos)

lemma g_y : t.sun ≤ (t.bed P).w t.g t.y := by
  rw [t.w_g]
  simpa [h.ne] using
    le_add_of_nonneg_of_le (h.toRoad.width_nn t.y) (h.toRoad.load_le h.sun_pos)

lemma g_hot : (t.bed P).Wide (t.g - t.cut) :=
  have k := (h.toRoad.hot.two 2 10 (by decide)).trans h.sun_big
  (h.toRoad.mild P).wide h.ne t.g_rect (k.trans (h.g_x P)) (k.trans (h.g_y P))
    (fun i _ _ => h.g_nn P i)

lemma v_nn (i) : 0 ≤ (t.bed P).w t.v i := (h.g_nn P i).trans (h.toRoad.gv P i)

lemma room :
    t.r + 1 ≤ (t.bed P).w t.v t.x ∧ t.r + 1 ≤ (t.bed P).w t.v t.y :=
  have k : t.r + 1 ≤ t.sun := by
    rw [sun, add_comm]
    exact add_le_add_left (one_le_pow₀ h.toRoad.hot.one) _
  ⟨(k.trans (h.g_x P)).trans (h.toRoad.gv P _), (k.trans (h.g_y P)).trans (h.toRoad.gv P _)⟩

end Run

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

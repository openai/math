module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.Local
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.Analysis.AsymptoticField.ElemBasic

/-!
# Ribbon separation principle

Suppose two labels stay close in space on a disk time interval
(norm-length at most one). Their separation multiplied by metric
density is largest at the outer end. For this, use expansion
and triangular structure in ribbon coordinates, propagating
toward the join.

This principle yields isolation of the reference collar, and will
be useful again to bound differences of displacements.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Gap

open AsymptoticField MovingLoop Room Meridian Set
open scoped FastCol
variable [Scale]

namespace Ribbon

theorem advance {f : 𝓡 → 𝓡} {a b : 𝓡} {M k : ℝ} (hf : Regular f)
    (hk : 0 ≤ k) (hab : a ≤ b) (hba : ‖b - a‖ ≤ 1)
    (ha : k * ‖f a‖ < M)
    (h : ∀ t ∈ Icc a b, k * ‖deriv f t‖ < M) :
    k * ‖f b‖ < M := by
  obtain ⟨t, ht, he⟩ := (hf.ni.mono (subset_univ _)).mvt_Icc hab
    fun _ _ => (hf.regAt Filter.univ_mem).diff.hasDerivAt
  rw [sub_eq_iff_eq_add.mp he]
  refine (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max ..) hk).trans_lt ?_
  rw [mul_max_of_nonneg _ _ hk, norm_mul]
  exact max_lt ((mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (norm_nonneg _) hba) hk).trans_lt (h t ht)) ha

variable [Params] [MovingLoop] [Wind] [Room]
variable {d : 𝓡 → Vec} {x x' a b : 𝓡} {M : ℝ}

/-- Propagate an upper bound for any inhomogeneous variation. -/
theorem propagate (hd : Regular d) (hab : a ≤ b) (hb : b ≤ ChargingGeometry.join) (hba : ‖b - a‖ ≤ 1)
    (ha : G x a * ‖d a‖ < M)
    (hf : ∀ t ∈ Icc a b, G x t * ‖forcing x d t‖ < M) :
    G x b * ‖d b‖ < M := by
  rw [split x (hab.trans hb), max_lt_iff] at ha
  have hr : ∀ t ∈ Icc a b, ‖ribbon x d t‖ < M := by
    intro t ht
    rw [← one_mul ‖_‖]
    refine advance (ribbon_reg hd x) zero_le_one ht.1 ?_ (by simpa using ha.2) ?_
    · exact (col_step (Icc_subset_uIcc ht)).trans hba
    intro s hs
    rw [one_mul]
    have hm := hs.2.trans ht.2
    exact (ribbon_rate x (hm.trans hb) (hd.regAt Filter.univ_mem)).trans_lt
      (hf s ⟨hs.1, hm⟩)
  have mono (t z) (ht : t ≤ b) : G x b ^ 2 * ‖z‖ ≤ G x t ^ 2 * ‖(z : 𝓡)‖ :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (expand (.inl ⟨ht, hb⟩) x) _) (norm_nonneg _)
  rw [split x hb]
  refine max_lt (advance (slide_reg hd x) (sq_nonneg _) hab hba
    ((mono _ _ hab).trans_lt ha.1) ?_) (hr b ⟨hab, le_rfl⟩)
  intro t hm
  exact (mono t _ hm.2).trans_lt
    ((slide_rate x (hm.2.trans hb) (hd.regAt Filter.univ_mem)).trans_lt
      (max_lt (hf t hm) (hr t hm)))

/-- Difference in position. -/
def gap (x x' t : 𝓡) := Y x' t - Y x t

omit [Params] [Wind] [Room] in
theorem gap_regular (x x') : Regular (gap x x') := (Y_regular _).sub (Y_regular _)

theorem gap_forcing {t} (h : ‖gap x x' t‖ < 1) :
    ‖forcing x (gap x x') t‖ ≤ ‖gap x x' t‖ ^ 2 := by
  have he : deriv (gap x x') t = U t (Y x' t) - U t (Y x t) :=
    ((Y_dot _ _).sub (Y_dot _ _)).deriv
  rw [forcing, he]
  simpa only [div_one, mul_one, sq, dirDerivWithin_univ, A, gap] using
    short_linear (U_regular _) h (fun _ => near_jet)

/-- Ribbon separation. -/
theorem ribbon_gap (hab : a ≤ b) (hb : b ≤ ChargingGeometry.join) (hba : ‖b - a‖ ≤ 1)
    (h : ∀ t ∈ Icc a b, ‖gap x x' t‖ < 1) :
    ∀ t ∈ Icc a b, G x t * ‖gap x x' t‖ ≤ G x a * ‖gap x x' a‖ := by
  have ni : NearlyInternalOn (fun t => g (t, x) • gap x x' t) (uIcc a b) :=
    ((regular_g.comp (.prod .id (.const x)) (mapsTo_univ ..)).smul
      (gap_regular _ _)).ni.mono (subset_univ _)
  intro t ht
  refine le_of_forall_gt_imp_ge_of_dense fun M hM => ?_
  have mp : 0 < M := lt_of_le_of_lt (by positivity) hM
  apply le_of_lt
  have step := ni.bootstrap (R := M) (by rw [norm_smul]; exact hM.le)
  rw [uIcc_of_le hab] at step
  refine (norm_smul ..).symm.trans_lt (step ?_ t ht)
  intro u hu hs
  rw [norm_smul]
  refine propagate (gap_regular _ _) hu.1 (hu.2.trans hb)
    ((col_step (Icc_subset_uIcc hu)).trans hba) hM ?_
  intro s hm
  have hl := h s ⟨hm.1, hm.2.trans hu.2⟩
  have hn := hs s (Icc_subset_uIcc hm)
  rw [norm_smul] at hn
  refine (mul_le_mul_of_nonneg_left (gap_forcing hl) (norm_nonneg _)).trans_lt ?_
  rw [sq, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_right mp hl)

/-- Stop on reaching a separation threshold or the join. -/
theorem stop (ha : a ≤ ChargingGeometry.join) (hba : ‖ChargingGeometry.join - a‖ ≤ 1)
    {q : ℝ} (hq : q < 1) (h : ‖gap x x' a‖ ≤ q) :
    ∃ b ∈ Icc a ChargingGeometry.join,
      (b = ChargingGeometry.join ∨ ‖gap x x' b‖ = q) ∧
      ∀ t ∈ Icc a b, ‖gap x x' t‖ ≤ q ∧
        G x t * ‖gap x x' t‖ ≤ G x a * ‖gap x x' a‖ := by
  obtain ⟨b, hb, last, small⟩ :
      ∃ b ∈ Icc a ChargingGeometry.join,
        (b = ChargingGeometry.join ∨ ‖gap x x' b‖ = q) ∧ ∀ t ∈ Icc a b, ‖gap x x' t‖ ≤ q := by
    by_cases hh : ∀ t ∈ Icc a ChargingGeometry.join, ‖gap x x' t‖ ≤ q
    · exact ⟨_, ⟨ha, le_rfl⟩, .inl rfl, hh⟩
    push Not at hh
    obtain ⟨u, hu, hl⟩ := hh
    obtain ⟨b, hb, e, s⟩ := ((gap_regular x x').ni.mono (subset_univ _)).norm_hit h hl.le
    rw [uIcc_of_le hu.1] at hb
    rw [uIcc_of_le hb.1] at s
    exact ⟨b, ⟨hb.1, hb.2.trans hu.2⟩, .inr e, s⟩
  refine ⟨b, hb, last, fun t ht => ⟨small t ht, ?_⟩⟩
  exact ribbon_gap hb.1 hb.2 ((col_step (Icc_subset_uIcc hb)).trans hba)
    (fun _ hs => (small _ hs).trans_lt hq) t ht

/-- Keep close all the way back to the join. -/
theorem stay (ha : a ≤ ChargingGeometry.join) (hba : ‖ChargingGeometry.join - a‖ ≤ 1)
    {q : ℝ} (hq : q < 1) (h : G x a * ‖gap x x' a‖ < q) :
    ∀ t ∈ Icc a ChargingGeometry.join, ‖gap x x' t‖ < q := by
  obtain ⟨b, hb, last, small⟩ := stop ha hba hq
    ((le_mul_of_one_le_left (norm_nonneg _) (one_le_g _)).trans h.le)
  have hs (t) (ht : t ∈ Icc a b) : ‖gap x x' t‖ < q :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_g _)).trans_lt ((small t ht).2.trans_lt h)
  rw [← last.resolve_right (hs b ⟨hb.1, le_rfl⟩).ne]
  exact hs

end Ribbon

/-!
## Isolation

The reference meridian stays clear to the inverse-metric scale in
the disk.
-/

section

section Wrap

theorem deck {X X₀} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {f : 𝓡 × 𝓡 → X} (hf : Regular f) (hp : Function.Periodic f (0, 1))
    {x y : 𝓡} (he : x - y ∈ cInt) (t : 𝓡) :
    f (t, x) = f (t, y) :=
  eq_of_periodic zero_lt_one (hf.ni.after ((NearlyInternalOn.const t).prod .id))
    (fun z => by simpa [Prod.mk_add_mk] using hp (t, z)) (by simpa using he)
end Wrap

variable [Params] [MovingLoop] [Wind] [Room]
variable {t x y : 𝓡}

omit [Params] [Wind] [Room] in
theorem deck_Y (he : x - y ∈ cInt) (t) : MovingLoop.Y (t, x) = MovingLoop.Y (t, y) :=
  deck regular_Y period_Y he t

omit [Params] [Wind] [Room] in
theorem near_iff (t x y) :
    ‖y - x‖ < cost (t, x) ↔ ‖g (t, x)‖ * ‖y - x‖ < 1 := by
  rw [cost, ← one_div, lt_div_iff₀' (g_norm_pos _)]

namespace Ribbon

/-- If labels start close at join (already picked representatives),
short chord persists as long as positions stay close. -/
theorem close_label (ht : t ≤ ChargingGeometry.join) {q : ℝ} (hq : q < 1)
    (hy : ‖y - x‖ < cost (ChargingGeometry.join, x))
    (hs : ∀ s ∈ Icc t ChargingGeometry.join, ‖gap x y s‖ < q) :
    ‖y - x‖ < cost (t, x) := by
  have step (s) (h : s ∈ Icc t ChargingGeometry.join) (n : ‖y - x‖ < cost (s, x)) :
      ‖g (s, x) * (y - x)‖ < q := by
    rw [norm_mul, ← chord_rev n]
    exact hs s h
  have hn : NearlyInternalOn (fun s => g (s, x) * (y - x)) (uIcc ChargingGeometry.join t) :=
    (regular_g.ni.after (.prod .id (.const x))).mul (.const _)
  have h : ‖g (t, x) * (y - x)‖ < q := by
    refine hn.bootstrap (step _ ⟨ht, le_rfl⟩ hy).le ?_ _ right_mem_uIcc
    intro s hm n
    rw [uIcc_of_ge ht] at hm
    exact step s hm ((near_iff ..).mpr (by rw [← norm_mul]; exact (n s right_mem_uIcc).trans_lt hq))
  exact (near_iff ..).mpr (by rw [← norm_mul]; exact h.trans hq)

theorem isolated (ht₀ : 0 ≤ t) (ht : t ≤ ChargingGeometry.join)
    (h : ‖MovingLoop.Y (t, x) - MovingLoop.Y (t, y)‖ < cost (t, x)) :
    ∃ k ∈ cInt, ‖x - y - k‖ < cost (t, x) := by
  rw [norm_sub_rev, cost, ← one_div, lt_div_iff₀' (g_norm_pos _)] at h
  obtain ⟨q, he, hq⟩ := exists_between h
  have hs : ∀ s ∈ Icc t ChargingGeometry.join, ‖gap x y s‖ < q :=
    stay ht ((AsymptoticField.norm_mono (sub_nonneg.mpr ht) ((sub_le_self _ ht₀).trans
      (by norm_num [ChargingGeometry.join] : ChargingGeometry.join ≤ 1))).trans_eq norm_one) hq he
  have hj : ‖MovingLoop.Y (ChargingGeometry.join, x) -
    MovingLoop.Y (ChargingGeometry.join, y)‖ < 1 := by
    rw [norm_sub_rev]
    exact (hs ChargingGeometry.join ⟨ht, le_rfl⟩).trans hq
  obtain ⟨k, hk, hkj⟩ := neck_iso le_rfl hj
  refine ⟨k, hk, ?_⟩
  rw [sub_sub, norm_sub_rev] at hkj ⊢
  refine close_label ht hq hkj ?_
  intro s hm
  rw [gap, Y, deck_Y (show _ - y ∈ cInt by simpa using hk)]
  exact hs s hm

end Ribbon

/-- If two meridian points are closer than the isolation weight
then the labels match up to a deck transformation and a **short**
arc. In the disk we stay close toward the join (`stay`); closeness
in label space then propagates outward by continuity + local chords. -/
theorem isolation
    (h : ‖MovingLoop.Y (t, x) - MovingLoop.Y (t, y)‖ < weight (t, x)) :
    ∃ k ∈ cInt, ‖x - y - k‖ < ‖g (t, x)‖⁻¹ := by
  change ∃ k ∈ cInt, ‖x - y - k‖ < cost (t, x)
  rcases le_total ChargingGeometry.join t with ht | ht
  · exact neck_iso ht (h.trans_le (weight_le _))
  have he : weight (t, x) = cost (t, x) := ite_eq_left ht
  rw [he] at h
  rcases le_or_gt 0 t with ht₀ | ht₀
  · exact Ribbon.isolated ht₀ ht h
  have hb : 0 < ChargingGeometry.entry + ChargingGeometry.budget :=
    add_pos_of_pos_of_nonneg (by norm_num [ChargingGeometry.entry]) (cexp_nonneg _)
  have hr := pause_entry (ht₀.trans hb)
  rw [cost, hr.g] at h ⊢
  rw [hr.Y, hr.Y] at h
  exact Ribbon.isolated
    (by norm_num [ChargingGeometry.entry]) (by norm_num [ChargingGeometry.entry, ChargingGeometry.join]) h

theorem align
    (h : ‖MovingLoop.Y (t, y) - MovingLoop.Y (t, x)‖ < weight (t, x)) :
    ∃ z, z - y ∈ cInt ∧ ‖z - x‖ < cost (t, x) := by
  rw [norm_sub_rev] at h
  obtain ⟨k, hk, n⟩ := isolation h
  rw [sub_sub, norm_sub_rev] at n
  exact ⟨_, by simpa using hk, n⟩

end

/-! ## Comparing tangents -/
namespace Ribbon

theorem wedge_sub_left (d e v : Vec) :
    wedge (d - e) v = wedge d v - wedge e v := by simp [wedge]; ring

theorem wedge_sub_right (d e v : Vec) :
    wedge v (d - e) = wedge v d - wedge v e := by simp [wedge]; ring

theorem wedge_bound {u v : Vec} {K L : ℝ} (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ L) :
    ‖wedge u v‖ ≤ K * L :=
  (norm_wedge_le ..).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

variable [Params] [MovingLoop] [Wind] [Room]
variable {t x y : 𝓡}

abbrev τ (x t : 𝓡) := tangent (t, x)

variable {L : ℝ}

/-- Compare tangents without orienting them. -/
theorem turn (hd : t ≤ ChargingGeometry.join) (hg : ‖gap x y t‖ ≤ L)
    {v : Vec} {K : ℝ} (hv : ‖v‖ ≤ K)
    (hy : ‖wedge v (τ y t)‖ ≤ K * L) : ‖wedge v (τ x t)‖ ≤ K * L := by
  unfold gap Y at hg
  rw [norm_sub_rev] at hg
  rcases tangent_disk hd x y with h | h
  · rw [← sub_add_cancel (τ x t) (τ y t), wedge_add_right]
    exact um_add (wedge_bound hv (h.trans hg)) hy
  · rw [← add_sub_cancel_right (τ x t) (τ y t), wedge_sub_right]
    exact um_sub (wedge_bound hv (h.trans hg)) hy

end Ribbon

/-!
## Separation on the full collar

Since offsets are below isolation widths, short chords in the collar
can be computed with local formulas. In particular the collar projects
Lipschitzly onto the reference meridian. We include the boundaries
for convenience in extending displacements.
-/

variable [Params] [MovingLoop] [Wind] [Room]
variable {t x y h k : 𝓡}

theorem deck_meridian (he : y - x ∈ cInt) (t h) :
    MovingLoop.chart ((t, y), h) = MovingLoop.chart ((t, x), h) := by
  simp only [MovingLoop.chart, deck_Y he, deck regular_nu period_nu he]

/-- Offset in the width scale, including closed edges. -/
def Thin (t x h : 𝓡) : Prop := ‖h‖ ≤ ‖width (t, x)‖

theorem Thin.rad (hh : Thin t x h) : ‖h‖ < ‖r (t, x)‖ :=
  lt_of_le_of_lt hh ((norm_width_lt _).trans (broad_lt _))

theorem Thin.small (hh : Thin t x h) : ‖h‖ < weight (t, x) := by
  refine lt_of_le_of_lt hh ?_
  rw [norm_width, mul_right_comm]
  exact mul_lt_of_lt_one_left (weight_pos _)
    ((mul_le_of_le_one_right (Real.exp_nonneg _) (r_upper _)).trans_lt
      (Real.exp_lt_one_iff.mpr (by norm_num)))

private theorem aligned (hk : Thin t y k)
    (n : ‖MovingLoop.Y (t, y) - MovingLoop.Y (t, x)‖ < weight (t, x)) :
    ‖MovingLoop.chart ((t, y), k) - MovingLoop.chart ((t, x), h)‖ =
      max ‖MovingLoop.Y (t, y) - MovingLoop.Y (t, x)‖ ‖k - h‖ := by
  obtain ⟨z, hz, hzx⟩ := align n
  rw [← deck_Y hz, ← deck_meridian hz, chord_rev hzx,
    local_chord hzx _ (hk.small.trans_le (weight_le _))]

theorem separation (hh : Thin t x h) (hk : Thin t y k) :
    ‖MovingLoop.chart ((t, y), k) - MovingLoop.chart ((t, x), h)‖ =
      max ‖MovingLoop.Y (t, y) - MovingLoop.Y (t, x)‖ ‖k - h‖ := by
  rcases lt_or_ge ‖MovingLoop.Y (t, y) - MovingLoop.Y (t, x)‖ (weight (t, x)) with n | n
  · exact aligned hk n
  rcases lt_or_ge ‖MovingLoop.Y (t, x) - MovingLoop.Y (t, y)‖ (weight (t, y)) with m | m
  · rw [norm_sub_rev, aligned hh m, norm_sub_rev, norm_sub_rev h]
  rw [norm_sub_rev] at m
  have a := hh.small.trans_le n
  have b := hk.small.trans_le m
  have hs : ‖k • nu (t, y) - h • nu (t, x)‖ < ‖MovingLoop.Y (t, y) - MovingLoop.Y (t, x)‖ := by
    exact um_sub_lt ((um_smul_right le_rfl (tight _).normal).trans_lt b)
      ((um_smul_right le_rfl (tight _).normal).trans_lt a)
  simp only [MovingLoop.chart]
  rw [add_sub_add_comm, um_add_eq_left hs, max_eq_left (um_sub b.le a.le)]

theorem eq_center : MovingLoop.Y (t, x) = MovingLoop.Y (t, y) ↔ x - y ∈ cInt := by
  refine ⟨fun e => ?_, fun h => deck_Y h t⟩
  obtain ⟨z, hz, n⟩ := align (x := x) (y := y) (t := t) (by
    rw [e, sub_self, norm_zero]; exact weight_pos _)
  have m := chord_rev n
  rw [deck_Y hz, e, sub_self, norm_zero] at m
  have he := sub_eq_zero.mp (norm_eq_zero.mp
    ((mul_eq_zero.mp m.symm).resolve_left (g_norm_pos _).ne'))
  exact he ▸ hz

theorem eq_meridian (hh : Thin t x h) (hk : Thin t y k) :
    MovingLoop.chart ((t, x), h) = MovingLoop.chart ((t, y), k) ↔ x - y ∈ cInt ∧ h = k := by
  rw [← sub_eq_zero, ← norm_le_zero_iff, separation hk hh, max_le_iff,
    norm_le_zero_iff, norm_le_zero_iff, sub_eq_zero, sub_eq_zero, eq_center]

variable {B : Set Panel} {p : Panel}

omit [Params] [Room] in
theorem tube_thin {x : AsymptoticVector3} (hx : (p, x) ∈ (reference B).tube) : Thin p.1 (x 0) (x 2) :=
  norm_le_of_abs_le (tube_iff.mp hx).2.le

theorem eq_chart {x y : AsymptoticVector3} (hx : Thin p.1 (x 0) (x 2)) (hy : Thin p.1 (y 0) (y 2)) :
    chart (p, x) = chart (p, y) ↔ Like 1 (label x) (label y) ∧ x 2 = y 2 := by
  rw [chart, chart, rev_eq_iff (meridian_radial hx.rad).1 (meridian_radial hy.rad).1.le,
    eq_meridian hx hy, Like, div_one]
  rw [and_assoc, and_comm (a := x 2 = y 2), ← and_assoc]
  rfl

theorem regular_width : Regular width :=
  (.div (.const _) (regular_g.mul regular_r) fun q _ => mul_ne_zero (g_pos q).ne' (r_pos q).ne')

omit [Params] [Wind] [Room] in
theorem deck_width (he : x - y ∈ cInt) (t) : width (t, x) = width (t, y) := by
  simp only [width, deck regular_g period_g he, r, deck_Y he]

/-- The reference collar is embedded before the displacement. -/
theorem valid (ho : OpenRep B) : (reference B).Valid where
  open_base := ho
  per_pos := zero_lt_one
  center := {
    ni := .const 0
    per := fun _ _ => rfl
    near := fun _ _ => by rw [sub_self, abs_zero]; exact width_pos _
  }
  width := {
    ni := regular_width.ni.after (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd.fst)
    per := fun _ he => deck_width (by simpa only [reference, div_one] using he.1) _
  }
  reg := regular_chart.mono (subset_univ _)
  nonsing := fun h => nonsing (tube_sub h)
  chart_eq_iff := fun hx hy => eq_chart (tube_thin hx) (tube_thin hy)

end HarmonicTransfer.Gap

end

end OAI.MathematicalPhysics.NavierStokes

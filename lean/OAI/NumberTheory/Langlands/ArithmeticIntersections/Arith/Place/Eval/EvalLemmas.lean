module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalOverlap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberObs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberGradeAPI
public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Obs.Metric
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Basic properties of evaluated overlaps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : Place R} [RankQuotients.{0}] (e : v.Eval)
  (s : Specialization v) (a b t : ℝ) (A : R.Bundle)

/-- Specialization to the chamber. Alias with bundle explicit. -/
def specCut (X : A.Cut) : (e.chamber a b).pred A :=
  e.atSp s a b X

omit [RankQuotients] in
theorem continuous_eval_overlap (X Y : A.Cut) :
    Continuous (fun e : v.Eval => e.overlap s t A X Y) :=
  (continuous_len _ _).sub (continuous_len _ _)

set_option backward.isDefEq.respectTransparency.types false in
theorem overlap_eq (X Y : A.Cut) :
    e.overlap s t A X Y = gap ⊤ (e.specCut s (-t) 0 A X ⊔ e.specCut s (-t) 0 A Y) := by
  rw [gap, top_inf_eq, RankPP.rk_eq, RankPP.rk_eq, specCut, specCut, atSp, atSp,
    ← RawPP.Hom.app_sup, ← (e.Q (-t) 0).toHom.app_top,
    RankQuot.len_app, RankQuot.len_app, redLen_apply, redLen_apply,
    e.len_top_aux (v.isLocal_red ..)]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem overlap_nonneg (X Y : A.Cut) : 0 ≤ e.overlap s t A X Y := by
  rw [overlap_eq]; exact gap_nonneg ..

variable [s.Good]

section Rank

variable [EvalRank]

set_option backward.isDefEq.respectTransparency.types false in
theorem rk_specCut (X : A.Cut) : rk (e.specCut s a b A X) = width a b * rk X :=
  (e.obs s a b).rk_sp (C := R.B) (X := A) X

set_option backward.isDefEq.respectTransparency.types false in
theorem codim_specCut (X : A.Cut) :
    gap ⊤ (e.specCut s a b A X) = width a b * (A.rank - rk X) := by
  rw [gap, top_inf_eq, rk_specCut, RankPP.rk_eq, chamber_top, mul_sub]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem specCut_mono : Monotone (e.specCut s a b A) :=
  (e.obs s a b).mono (C := R.B) (X := A)

set_option backward.isDefEq.respectTransparency.types false in
theorem dist_specCut_le (X Y : A.Cut) :
    dist (e.specCut s a b A X) (e.specCut s a b A Y) ≤ width a b * dist X Y :=
  (e.obs s a b).dist_sp_le (C := R.B) (X := A) X Y

set_option backward.isDefEq.respectTransparency.types false in
theorem continuous_specCut : Continuous (e.specCut s a b A) :=
  (e.obs s a b).continuous (C := R.B) (X := A)

set_option backward.isDefEq.respectTransparency.types false in
theorem overlap_self (X : A.Cut) :
    e.overlap s t A X X = max t 0 * (A.rank - rk X) := by
  rw [overlap_eq, sup_idem, codim_specCut]
  simp [width]

set_option backward.isDefEq.respectTransparency.types false in
theorem overlap_anti {X X' Y Y' : A.Cut} (hx : X ≤ X') (hy : Y ≤ Y') :
    e.overlap s t A X' Y' ≤ e.overlap s t A X Y := by
  rw [overlap_eq, overlap_eq]
  exact gap_anti_right (sup_le_sup (e.specCut_mono _ _ _ _ hx) (e.specCut_mono _ _ _ _ hy)) _

set_option backward.isDefEq.respectTransparency.types false in
theorem overlap_le (X Y : A.Cut) :
    e.overlap s t A X Y ≤ max t 0 * (A.rank - rk X) := by
  rw [overlap_eq, ← overlap_self e s, overlap_eq, sup_idem]
  exact gap_anti_right le_sup_left _

set_option backward.isDefEq.respectTransparency.types false in
theorem continuous_overlap :
    Continuous (fun p : A.Cut × A.Cut => e.overlap s t A p.1 p.2) := by
  simp only [overlap_eq, gap, top_inf_eq]
  apply continuous_const.sub
  have h := e.continuous_specCut s (-t) 0 A
  exact continuous_rk.comp (lipschitz_rk_sup.continuous.comp
    ((h.comp continuous_fst).prodMk (h.comp continuous_snd)))

end Rank

variable [ChamberGrade]

set_option backward.isDefEq.respectTransparency.types false in
/-- Read overlap on a prefix subwindow by adjoining its marker. -/
theorem overlap_prefix (X Y : A.Cut) (ht : t ≤ width a b) :
    e.overlap s t A X Y =
      gap ⊤ ((e.specCut s a b A X ⊔ e.specCut s a b A Y) ⊔ e.mark a b t A) := by
  have hw : width (-t) 0 = max t 0 := by simp [width]
  obtain ⟨T, i, hi⟩ := e.exists_grade le_rfl
    (show 0 + width (-t) 0 ≤ width a b by
      rw [zero_add, hw]; exact max_le ht (le_max_right ..))
  have hi' : T.hi = ⊤ := hi.hi.trans (e.mark_zero ..)
  have hl : T.lo = e.mark a b t := by
    rw [hi.lo, hw, zero_add]
    rcases le_total 0 t with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h, mark_zero, mark_eq_top _ _ _ h]
  rw [overlap_eq, gap, top_inf_eq, RankPP.rk_eq, RankPP.rk_eq,
    ← i.len_app, ← i.len_app, RawPP.Hom.app_top, RawPP.Hom.app_sup,
    specCut, specCut, hi.atSp, hi.atSp, PP.Track.rankPP_len,
    PP.Track.length_val, PP.Track.length_val, sub_sub_sub_cancel_right, PP.Track.val_top,
    PP.Track.val_sup, PP.Track.val_grade, PP.Track.val_grade, hi', PP.Mark.top_apply, hl,
    inf_top_eq, inf_top_eq, sup_sup_sup_comm, sup_idem, gap, top_inf_eq]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem overlap_width (X Y : A.Cut) :
    e.overlap s (width a b) A X Y = gap ⊤ (e.specCut s a b A X ⊔ e.specCut s a b A Y) := by
  rw [e.overlap_prefix _ _ _ _ _ _ _ le_rfl, e.mark_eq_bot a b le_rfl,
    PP.Mark.bot_apply, sup_bot_eq]

set_option backward.isDefEq.respectTransparency.types false in
theorem mono_overlap (X Y : A.Cut) : Monotone (fun t => e.overlap s t A X Y) := by
  intro u z h
  dsimp only
  rw [e.overlap_prefix _ (-z) 0 u _ _ _ (h.trans (by simp [width])), overlap_eq]
  exact gap_anti_right le_sup_left _

omit [ChamberGrade] [RankQuotients] in
private theorem eq_iff_right {L : Type} [Lattice L] [Ranked L] [OrderTop L] (x y : L) :
    gap ⊤ (x ⊔ y) = gap ⊤ x ↔ y ≤ x := by
  rw [gap, gap, top_inf_eq, top_inf_eq, sub_right_inj, ← sup_eq_left]
  exact ⟨fun h => (eq_of_le_of_rk_ge le_sup_left h.le).symm, congrArg rk⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem overlap_prefix_eq_iff (X Y : A.Cut) (ht : t ≤ width a b) :
    e.overlap s t A X Y = e.overlap s (width a b) A X Y ↔
      e.mark a b t A ≤ e.specCut s a b A X ⊔ e.specCut s a b A Y := by
  rw [e.overlap_prefix _ _ _ _ _ _ _ ht, overlap_width, eq_iff_right]

set_option backward.isDefEq.respectTransparency.types false in
theorem overlap_full_iff [EvalRank] (X Y : A.Cut) :
    e.overlap s (width a b) A X Y = width a b * (A.rank - rk X) ↔
      e.specCut s a b A Y ≤ e.specCut s a b A X := by
  rw [overlap_width, ← codim_specCut e s, eq_iff_right]

set_option backward.isDefEq.respectTransparency.types false in
theorem lipschitz_mark : LipschitzWith ⟨A.rank, R.rank_nonneg _⟩ (fun t => e.mark a b t A) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [RankPP.dist_eq, Real.dist_eq, mul_comm]
    exact e.dist_mark_le ..

set_option backward.isDefEq.respectTransparency.types false in
theorem continuous_duration_overlap (X Y : A.Cut) :
    Continuous (fun t => e.overlap s t A X Y) := by
  rw [continuous_iff_continuousAt]
  intro t
  let u := t + 1
  have ht : t < width (-u) 0 := by
    simpa [width] using (lt_add_one t).trans_le (le_max_left u 0)
  let z := e.specCut s (-u) 0 A X ⊔ e.specCut s (-u) 0 A Y
  have h : Continuous (fun t => gap ⊤ (z ⊔ e.mark (-u) 0 t A)) :=
    continuous_gap.comp (continuous_const.prodMk (lipschitz_rk_sup.continuous.comp
      (continuous_const.prodMk (e.lipschitz_mark (-u) 0 A).continuous)))
  refine h.continuousAt.congr ?_
  filter_upwards [gt_mem_nhds ht] with r hr
  exact (e.overlap_prefix _ _ _ _ _ _ _ hr.le).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Overlap on the suffix grade of a chamber. -/
theorem overlap_suffix (X Y : A.Cut) (u : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ width a b) :
    e.overlap s (width a b - u) A X Y =
      gap (e.mark a b u A) ((e.specCut s a b A X ⊓ e.mark a b u A) ⊔
        (e.specCut s a b A Y ⊓ e.mark a b u A)) := by
  have hw : u + width (-(width a b - u)) 0 = width a b := by
    rw [width, zero_sub, neg_neg, max_eq_left (sub_nonneg.mpr hu'), add_sub_cancel]
  obtain ⟨T,i,hi⟩ := e.exists_grade hu hw.le
  have hl : T.lo = ⊥ := by
    rw [hi.lo, hw, e.mark_eq_bot a b le_rfl]
  rw [overlap_eq, gap, top_inf_eq, RankPP.rk_eq, RankPP.rk_eq,
    ← i.len_app, ← i.len_app, RawPP.Hom.app_top, RawPP.Hom.app_sup,
    specCut, specCut, hi.atSp, hi.atSp, PP.Track.rankPP_len,
    PP.Track.length_val, PP.Track.length_val, sub_sub_sub_cancel_right, PP.Track.val_top,
    PP.Track.val_sup, PP.Track.val_grade, PP.Track.val_grade, hi.hi, hl, PP.Mark.bot_apply,
    sup_bot_eq, sup_bot_eq, gap]
  conv_rhs => rw [inf_eq_right.mpr (sup_le inf_le_right inf_le_right)]
  rfl

omit [ChamberGrade] [RankQuotients] in
private theorem gap_right_eq_iff {L : Type} [Lattice L] [Ranked L] {x y z : L}
    (hx : x ≤ z) (hy : y ≤ z) :
    gap z (x ⊔ y) = gap z x ↔ y ≤ x := by
  rw [gap, gap, inf_eq_right.mpr (sup_le hx hy), inf_eq_right.mpr hx, sub_right_inj,
    ← sup_eq_left]
  exact ⟨fun h => (eq_of_le_of_rk_ge le_sup_left h.le).symm, congrArg rk⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem overlap_suffix_full_iff [EvalRank] (X Y : A.Cut)
    (hu : 0 ≤ t) (hu' : t ≤ width a b) :
    e.overlap s (width a b - t) A X Y = (width a b - t) * (A.rank - rk X) ↔
      e.specCut s a b A Y ⊓ e.mark a b t A ≤ e.specCut s a b A X := by
  have h := e.overlap_self s (width a b - t) A X
  rw [max_eq_left (sub_nonneg.mpr hu')] at h
  rw [← h, e.overlap_suffix _ _ _ _ _ _ _ hu hu', e.overlap_suffix _ _ _ _ _ _ _ hu hu', sup_idem,
    gap_right_eq_iff inf_le_right inf_le_right, le_inf_iff,
    and_iff_left inf_le_right]

set_option backward.isDefEq.respectTransparency.types false in
theorem overlap_prefix_full_iff [EvalRank] (X Y : A.Cut)
    (hu : 0 ≤ t) (hu' : t ≤ width a b) :
    e.overlap s t A X Y = t * (A.rank - rk X) ↔
      e.specCut s a b A Y ≤ e.specCut s a b A X ⊔ e.mark a b t A := by
  have h := e.overlap_self s t A X
  rw [max_eq_left hu] at h
  rw [← h, e.overlap_prefix _ _ _ _ _ _ _ hu', e.overlap_prefix _ _ _ _ _ _ _ hu',
    sup_idem, sup_right_comm, eq_iff_right]

omit [ChamberGrade] [RankQuotients] in
private theorem subadd_aux {L : Type} [Lattice L] [Ranked L] [OrderTop L] (x y z : L) :
    gap ⊤ (x ⊔ y) ≤
      gap ⊤ ((x ⊔ y) ⊔ z) + gap z ((x ⊓ z) ⊔ (y ⊓ z)) := by
  refine (gap_triangle ⊤ ((x ⊔ y) ⊔ z) _).trans (add_le_add le_rfl ?_)
  rw [gap_eq, sup_right_comm, sup_idem, sup_comm, ← gap_eq]
  exact gap_anti_right (sup_le_sup inf_le_left inf_le_left) _

set_option backward.isDefEq.respectTransparency.types false in
theorem overlap_subadd (X Y : A.Cut) {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    e.overlap s (t+u) A X Y ≤ e.overlap s t A X Y + e.overlap s u A X Y := by
  have hw : width (-(t+u)) 0 = t+u := by simp [width, add_nonneg ht hu]
  have hle : t ≤ width (-(t+u)) 0 := by rw [hw]; exact le_add_of_nonneg_right hu
  have h := e.overlap_suffix s _ _ A X Y _ ht hle
  rw [hw, add_sub_cancel_left] at h
  rw [overlap_eq, e.overlap_prefix _ _ _ _ _ _ _ hle, h]
  exact subadd_aux ..

open Filter Topology

/-- Overlap is at most duration times its derivative on the right at zero. -/
theorem overlap_le_of_deriv [EvalRank] (X Y : A.Cut) {d : ℝ}
    (h : Tendsto (fun u => e.overlap s u A X Y / u) (𝓝[>] 0) (𝓝 d))
    (ht : 0 ≤ t) :
    e.overlap s t A X Y ≤ t * d := by
  have hz : e.overlap s 0 A X Y ≤ 0 := by simpa using e.overlap_le s 0 A X Y
  rcases ht.eq_or_lt with rfl | hp
  · simpa using hz
  suffices h' : e.overlap s t A X Y / t ≤ d by
    simpa [div_le_iff₀ hp, mul_comm] using h'
  have sub (u : ℝ) (hu : 0 < u) (n : ℕ) :
      e.overlap s (n * u) A X Y ≤ n * e.overlap s u A X Y := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul, add_one_mul]
      exact (e.overlap_subadd _ _ _ _ (by positivity) hu.le).trans (add_le_add ih le_rfl)
  have hs : Tendsto (fun n : ℕ => t / n) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop 0).mono fun _ hn => div_pos hp (Nat.cast_pos.mpr hn)⟩
  apply ge_of_tendsto (h.comp hs)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Function.comp_apply, div_div_eq_mul_div, div_le_div_iff_of_pos_right hp, mul_comm]
  simpa only [mul_div_cancel₀ _ hp'.ne'] using sub _ (div_pos hp hp') n

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

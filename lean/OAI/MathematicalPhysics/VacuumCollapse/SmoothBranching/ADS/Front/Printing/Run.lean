module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsErgoHSum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom.Smoothing

/-!
# Budgeting the print

Order-zero costs of the potential on slices and on the cylinder, and
operator estimates for time tails. Geometry and operator estimates
for the individual tiles are also useful in finer analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction
open Ultra hiding CIdx
open RM Years Micro
open MeasureTheory
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

attribute [local instance] pressData

/-! ## Multiplier prices -/

section
variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [rel : GRel R b] {p : Hy ℝ}
include rel

theorem sandwich.price {I : Hy Type} {A B : [UIdx] → MatOp I I}
    (ha : OMB b 1 1 A 1) (hb : RMB R 1 1 B p) :
    RMB R 1 1 (sandwich A B) p := by
  simpa only [one_mul, mul_one, sandwich] using ha.mul_right (hb.mul ha)

theorem budget_all {X : Hy Type} [∀ [UIdx], Nonempty X]
    (a : [UIdx] → X → ℝ) (h : ∀ x : [UIdx] → X, R (a x) p) :
    ∃ C : Hy ℝ, R C p ∧ Ev (∀ x, a x ≤ C) := by
  obtain ⟨C,hc,_,hu⟩ := GRel.uniform (fun _ => True) a (fun _ => p) (fun x _ => h x)
  exact ⟨_, GRel.scale hc p, hu.mono (fun hu x => (le_abs_self _).trans (hu x trivial))⟩

variable [BaseAPI] {I : Type} [Fintype I]

theorem price_scalar [HPeriod] {f : Hy (ESU → ℂ)} (hc : Ev (Measurable f))
    (h : ∀ x : Hy ESU, R ‖f x‖ p) :
    RMB R 1 1 (scalarOp (I := I) f) p := by
  obtain ⟨C,hC,hu⟩ := budget_all (fun x => ‖f x‖) h
  refine RMB.trans_rel (RMB.of_mbd ?_) hC
  filter_upwards [hc, hu] with i hc hu
  exact mbd_scalarOp hc.aestronglyMeasurable (Filter.Eventually.of_forall hu)

theorem price_sscalar {f : Hy (S3 → ℂ)} (hc : Ev (Measurable f))
    (h : ∀ x : Hy S3, R ‖f x‖ p) :
    RMB R 1 1 (sscalarOp (I := I) f) p := by
  obtain ⟨C,hC,hu⟩ := budget_all (fun x => ‖f x‖) h
  refine RMB.trans_rel (RMB.of_mbd ?_) hC
  filter_upwards [hc, hu] with i hc hu
  exact mbd_sscalarOp hc.aestronglyMeasurable (Filter.Eventually.of_forall hu)

variable [TranslateAPI] [JointAPI]

theorem price_sMove {f : Hy (S3 → ℂ)} (hc : Ev (Measurable f))
    (h : ∀ x : Hy S3, R ‖f x‖ p) (o : Hy Bool) (g : Hy S3) :
    RMB R 1 1 (sMove o g f) p :=
  sandwich.price (.of_mbd (.of_forall (mbd_sFlip _)))
    (sandwich.price (.of_mbd (.of_forall (mbd_leftShift_one _))) (price_sscalar hc h))

theorem price_cMove [HPeriod] {f : Hy (ESU → ℂ)} (hc : Ev (Measurable f))
    (h : ∀ x : Hy ESU, R ‖f x‖ p) (o : Hy Bool) (g : Hy S3) :
    RMB R 1 1 (cMove o g f) p :=
  sandwich.price (.of_mbd (.of_forall (mbd_cFlip _)))
    (sandwich.price (.of_mbd (.of_forall (mbd_drag _))) (price_scalar hc h))

end

/-! ## Scalars and placement -/

def polarDist (x : S3) := ‖imQ x.val‖

def beacon (x : ESU) := |Real.sin x.1| + polarDist x.2

theorem polarDist_lip (x y) : |polarDist x - polarDist y| ≤ dist x y := by
  refine (abs_norm_sub_norm_le ..).trans ((pi_norm_le_iff_of_nonneg dist_nonneg).mpr ?_)
  exact fun i => norm_le_pi_norm (x.val - y.val) i.castSucc

theorem polarDist_turn (o x) : polarDist (turn o x) = polarDist x := by
  simp only [polarDist,turn_im]

theorem beacon_nonneg (x) : 0 ≤ beacon x :=
  add_nonneg (abs_nonneg _) (norm_nonneg _)

theorem beacon_side (o x) : beacon (side o x) = beacon x := by
  simp only [beacon,side,polarDist_turn]

theorem chord (x y : S3) : rad (x.val-y.val) ≤ 2*dist x y :=
  (rad_le _).trans (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num)
    (norm_nonneg _))

theorem left_lip (x y z : S3) : dist (z*x) (z*y) ≤ 2*dist x y :=
  (norm_le_rad _).trans ((S3.chord_left ..).trans_le (chord ..))

theorem right_lip (x y z : S3) : dist (x*z) (y*z) ≤ 2*dist x y :=
  (norm_le_rad _).trans ((S3.chord_right ..).trans_le (chord ..))

theorem exp_small (v) : dist (S3.exp v) 1 ≤ 2*‖v‖ := by
  apply (norm_le_rad _).trans ((S3.chord_exp_le _).trans ((rad_le _).trans ?_))
  gcongr
  rw [Real.sqrt_le_iff]; norm_num

section
variable [Request] [Design] [Scene]

theorem sine_lip [UIdx] (x y) : |Real.sin x - Real.sin y| ≤ arc x y := by
  have per : Function.Periodic Real.sin Period.len := by
    intro t
    rw [len_eq,Yperiod,Yradius, mul_comm (2*π), Real.sin_add_nat_mul_two_pi]
  have e := periodic_fold (f := fun t => Real.sin (t+y))
    (by intro t; dsimp only; rw [add_right_comm, per]) (x-y)
  rw [sub_add_cancel] at e
  rw [← e]
  exact (Real.abs_sin_sub_sin_le ..).trans (by rw [add_sub_cancel_right]; rfl)

theorem beacon_lip [UIdx] (x y) : |beacon x - beacon y| ≤ 2 * cdist x y := by
  rw [beacon, beacon, add_sub_add_comm, two_mul]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_abs_sub_abs_le_abs_sub ..).trans ((sine_lip ..).trans (le_max_left ..)))
    ((polarDist_lip ..).trans (le_max_right ..)))

abbrev Pieces := [UIdx] → Tile

theorem offset_price (i : Pieces) : ‖i.h‖ ≲[faint] N^(0.002:ℝ) :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (Mosaic.offset_norm ..))).trans K_cast

theorem motion_price (p : Hy ℝ) (i : Pieces) :
    ‖motion p i‖ ≲[faint] N^(0.002:ℝ)/p := by
  simp only [motion,norm_smul,Real.norm_eq_abs]
  aprice [offset_price i]

theorem knob_price (p : Hy ℝ) (i : Pieces) :
    dist (knob p i) 1 ≲[faint] N^(0.002:ℝ)/p := by
  unfold knob
  refine (Budget.Bound.of_le (.of_forall dist_nonneg) (.of_forall (exp_small _))).trans ?_
  aprice [motion_price p i]

variable {v : Hy PartVeil}

theorem allow (h : PartVeil.Scale v) : Ev (Allow v.p v.R) := by
  filter_upwards [h.R_pos,h.R_le,h.high] with _ a b c using ⟨a,b,c⟩

theorem active (h : PartVeil.Scale v) : Ev (ratio v.p v.R = coat / (v.R:ℂ)) :=
  (allow h).mono (by intro _ e; rw [ratio, ite_eq_left e])

theorem tint_rate (h : PartVeil.Scale v) : Ev (tintScale v.R = N^(0.02:ℝ)/v.R) := by
  filter_upwards [big,h.R_pos,h.R_le] with _ a b c using tintScale_eq a b c

theorem base_p (h : PartVeil.Scale v) : Ev (1 ≤ v.p) := by
  have := (allow h).mono Allow.top
  aprice [this,vast,big]

theorem inverse_R (h : PartVeil.Scale v) : v.R⁻¹ ≲[coarse] 1 := by
  aprice [h.R_pos,h.high,h.p_poly,big]

theorem near_time (h : PartVeil.Basic v) :
    Ev (∀ x, Nearby v x → arc x.1 v.tc < 2*v.R) := by
  have e : Ev (v.R*N^(-0.015:ℝ) < v.R) := by aprice [h.R_pos,vast,big]
  filter_upwards [h.time,e] with i ht e
  rintro x ⟨y,s,ξ,hd,hn⟩
  rw [two_mul]
  exact (arc_triangle ..).trans_lt
    (add_lt_add_of_lt_of_le ((le_max_left ..).trans_lt (hd.trans_lt e)) (ht _ _ _ _ hn))

theorem near_beacon [Pace] [Span] (h : PartVeil.Scale v) (hp : PartVeil.Placed v)
    {x : Hy ESU} (hx : Ev (Nearby v x)) :
    beacon x ≲[faint] v.R := by
  obtain ⟨y,hy⟩ := ev_exists.mp hx
  obtain ⟨s,hy⟩ := ev_exists.mp hy
  obtain ⟨ξ,hy⟩ := ev_exists.mp hy
  obtain ⟨hd,hn⟩ := ev_and.mp hy
  have cost : beacon y ≲[faint] v.R := hp.mark s _ _ ξ hn
  have l : Ev (beacon x ≤ 2*(v.R*N^(-0.015:ℝ)) + beacon y) :=
    hd.mono (fun d => sub_le_iff_le_add.mp (((le_abs_self _).trans (beacon_lip ..)).trans
      (by gcongr)))
  refine (Budget.Bound.of_le (.of_forall (beacon_nonneg _)) l).trans ?_
  aprice [cost,big,h.R_pos]

/-! ## Costing a full sum -/

theorem ratio_cost (h : PartVeil.Scale v) :
    ‖ratio v.p v.R‖ * Fintype.card Tile ≲[faint] N^(0.006:ℝ)/v.R := by
  have e : Ev (‖ratio v.p v.R‖ = ‖coat‖ / |v.R|) :=
    (active h).mono fun a => by rw [a,norm_div,Complex.norm_real,Real.norm_eq_abs]
  aprice [coat_cost,e]

theorem tile_card_cost :
    ↑(Fintype.card Tile) ≲[coarse] 1 := by
  simp only [card_tile, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  aprice [K_cast.mono fine, moderate, big]

local instance : Nonempty Sense := ⟨.pos⟩

theorem ratio_small (h : PartVeil.Scale v) : ‖ratio v.p v.R‖ ≲[coarse] 1 := by
  have pos : Ev ((1:ℝ) ≤ Fintype.card Tile) :=
    .of_forall (by intro; exact_mod_cast (Fintype.card_pos (α := Tile)))
  aprice [(ratio_cost h).mono fine, moderate, big, inverse_R h, pos]

section
variable {I J : Hy Type} {p : Hy ℝ} {F : [UIdx] → Tile → MatOp I J}

theorem tile_sum (h : PartVeil.Scale v)
    (hf : ∀ i : Pieces, OMB faint 1 1 (F i) p) :
    OMB faint 1 1 (ratio v.p v.R • ∑ i, F i) (N^(0.006:ℝ) * p / v.R) := by
  apply RMB.trans (.smul (.hsum_const fun i _ => hf i) .rfl)
  simp only [Finset.card_univ]
  aprice [ratio_cost h]

abbrev Powder (T : [UIdx] → MatOp I J) := RMB coarse.Little 1 1 T 1

theorem tile_sum_powder (h : PartVeil.Scale v) (hf : ∀ i : Pieces, Powder (F i)) :
    Powder (ratio v.p v.R • ∑ i, F i) :=
  (RMB.smul (RMB.hsum_card (by simpa using tile_card_cost) (fun i _ => hf i))
    (ratio_small h)).trans (by simp only [one_mul]; exact .rfl)

end

/-! ## Crude bounds -/

section
variable [BaseAPI] [TimeAPI] [LocalGeoAPI] [KernelAPI] [RoughAPI] [GlideAPI]
  [TranslateAPI] [JointAPI]

theorem move_cost {A : Hy ℝ} (h : Ev (∀ s t x ξ, ‖v.sym s t x ξ‖ ≤ A)) (i : Pieces) :
    OMB faint 1 1 (cMove i.o (knob v.p i) (tint v.R i v.sym)) A :=
  price_cMove (.of_forall (fun [UIdx] => (low_tint v.R i v.sym).cont.measurable))
    (fun x => (tint_price h i x).head) _ _

theorem tile_cost {A : Hy ℝ} (h : Ev (∀ s t x ξ, ‖v.sym s t x ξ‖ ≤ A)) (i : Pieces) :
    OMB faint 1 1 (cTile v.p v.R i v.sym) A :=
  sandwich.price (.of_mbd (.of_forall (mbd_cSlot _ _))) (move_cost h i)

theorem crude (hv : PartVeil.Scale v) {A : Hy ℝ}
    (h : Ev (∀ s t x ξ, ‖v.sym s t x ξ‖ ≤ A)) :
    Ev (MBd 1 1 v.op (N^(0.009:ℝ) * A / v.R)) := by
  simp only [plate_eq,plate_apply]
  obtain ⟨C,hC,_,hb⟩ := (tile_sum (F := fun i => cTile v.p v.R i v.sym) hv (tile_cost h)).out
  have ha : Ev (0 ≤ A) := h.mono fun h => (norm_nonneg _).trans (h .pos 0 1 0)
  have le : Ev (C * N^(0.006:ℝ) ≤ N^(0.009:ℝ)) := by aprice [hC,big,vast]
  filter_upwards [ha,le,hv.R_pos,hb] with _ ha le hr hb
  apply hb.mono
  have := N_pos
  rw [abs_of_nonneg (by positivity), ← mul_div_assoc, ← mul_assoc]
  gcongr

theorem bound (hv : PartVeil.Basic v) :
    Ev (MBd 1 1 v.op (N^(0.01:ℝ) / v.R)) := by
  have le : Ev (N^(0.009:ℝ) * N^(0.0001:ℝ) / v.R ≤ N^(0.01:ℝ) / v.R) := by
    aprice [hv.R_pos,big,vast]
  filter_upwards [crude hv.toScale hv.bound,le] with _ h l using h.mono l

theorem bound_space (hv : PartVeil.Basic v) :
    Ev (∀ t, MBd 1 1 (v.space t) (N^(0.01:ℝ) / v.R)) :=
  (bound hv).mono (fun h => ((instant_piece v).mbd_one_iff _).mp h)

/-! ## Lost times -/

omit [TranslateAPI] [JointAPI] in
theorem faded (hv : PartVeil.Basic v) (i : Pieces) (x : Hy ESU)
    (hx : Ev (¬Nearby v (side i.o x))) :
    coarse.Little ‖tint v.R i v.sym x‖ 1 :=
  (tiny (fun k => (tint_faded hv i x hx k).head)).little

variable {t : Hy ℝ}

theorem time_tail (hv : PartVeil.Basic v) (h : Ev (∀ x, ¬Nearby v (t,x))) :
    Powder (v.space t) := by
  simp only [sheet_eq, sheet_apply]
  apply tile_sum_powder hv.toScale
  intro i
  exact sandwich.price (.of_mbd (.of_forall (mbd_sSlot _ _)))
    (price_sMove (.of_forall (fun [UIdx] => ((low_tint _ _ _).slice t).measurable))
      (fun x => faded hv i (t,x) (h.mono fun h => h _)) _ _)

theorem tail (hv : PartVeil.Basic v)
    (ht : Ev (∀ t', arc t' t ≤ v.R * N ^ (-0.01 : ℝ) → ∀ s x ξ, v.sym s t' x ξ = 0)) :
    Powder (v.space t) := by
  have e : Ev (v.R * N ^ (-0.015 : ℝ) ≤ v.R * N ^ (-0.01 : ℝ)) := by
    aprice [hv.R_pos,big,vast]
  apply time_tail hv
  filter_upwards [e,ht] with i e ht
  rintro x ⟨y,s,ξ,hd,h⟩
  exact h (ht _ ((arc_comm ..).trans_le ((le_max_left ..).trans (hd.trans e))) _ _ _)

theorem far (hv : PartVeil.Basic v) (ht : Ev (2 * v.R ≤ arc t v.tc)) :
    Powder (v.space t) := by
  apply time_tail hv
  filter_upwards [near_time hv,ht] with _ h ht using fun _ g => (h _ g).not_ge ht

theorem placed_tail [Pace] [Span] (hv : PartVeil.Basic v) (hp : PartVeil.Placed v)
    (ht : ¬ |Real.sin t| ≲[faint] v.R) :
    Powder (v.space t) := by
  apply time_tail hv
  apply ev_forall'.mpr
  intro x
  apply ev_not.mpr
  intro hx
  apply ht
  have le : Ev (|Real.sin t| ≤ beacon (t,x)) :=
    .of_forall (fun [UIdx] => le_add_of_nonneg_right (norm_nonneg (imQ x.val)))
  exact (Budget.Bound.of_le (.of_forall (abs_nonneg _)) le).trans
    (near_beacon hv.toScale hp hx)

end

/-! ## Sobolev shifts -/

theorem Leap.upper [UIdx] {j i q} (h : Leap j i q) : lam j.1 ≤ 2 * (lam i.1 + q) := by
  have l : lam j.1 ≤ |tau j.1.1| + slam j.1.2 := by
    have s := slam_pos j.1.2
    nlinarith [lam_sq j.1, lam_pos j.1, sq_abs (tau j.1.1), abs_nonneg (tau j.1.1)]
  have t : |tau j.1.1| ≤ q + lam i.1 := by
    linarith [(abs_le.mp ((abs_abs_sub_abs_le_abs_sub ..).trans h.2)).2,
      (abs_tau_le _).trans (tlam_le_lam i.1)]
  linarith [(abs_le.mp h.1).2, slam_le_lam i.1]

theorem Leap.symm [UIdx] {j i q} (h : Leap j i q) : Leap i j q :=
  ⟨(abs_sub_comm ..).trans_le h.1, (abs_sub_comm ..).trans_le h.2⟩

theorem leap_lam {j i : Hy Mode} {q : Hy ℝ} (hq : q ≲[coarse] 1)
    (h : Ev (Leap j i q)) :
    lam j.1 ≲[coarse] lam i.1 := by
  refine (Budget.Bound.of_le (.of_forall (lam_pos _).le) (h.mono Leap.upper)).trans ?_
  aprice [hq,show Ev (1 ≤ lam i.1) from .of_forall (one_le_lam _)]

theorem leap_shift {T : Hy InkC} {q : Hy ℝ}
    (hq : q ≲[coarse] 1)
    (hl : Ev (∀ j i, T.get j i ≠ 0 → Leap j i q))
    (ht : OMB coarse 1 1 T 1) :
    Shift coarse 1 0 .F .F T := by
  refine ⟨fun s => ?_⟩
  simp only [add_zero, Lane.wt]
  apply (ht.change (d := 1) ?_).trans (by simp only [one_mul]; exact .rfl)
  intro j i h
  simp only [full_apply, Wt.one_apply, div_one, one_mul]
  have l : Ev (Leap j i q) := by filter_upwards [hl,h] with _ g h using g _ _ h
  have jp : Ev (0 < lam j.1) := .of_forall (lam_pos _)
  have ip : Ev (0 < lam i.1) := .of_forall (lam_pos _)
  aprice [leap_lam hq l, leap_lam hq (l.mono Leap.symm), jp, ip]

def spanVeil (w : Veil) := Finset.range w.length
def entry (w : Veil) (n : ℕ) : PartVeil := w[n]?.getD default

theorem span_card {w : Hy Veil} (h : Veil.Basic w) :
    ↑(spanVeil w).card ≲[faint] 1 := by
  simp only [spanVeil, Finset.card_range]
  exact h.length

omit [Request] [Design] [Scene] in
theorem entry_mem {w : Veil} {n} (h : n ∈ spanVeil w) : entry w n ∈ w := by
  rw [entry, List.getElem?_eq_getElem (Finset.mem_range.mp h)]
  exact List.getElem_mem _

variable [BaseAPI] [LocalGeoAPI]

theorem veil_sum [UIdx] (w : Veil) : w.op = ∑ n ∈ spanVeil w, (entry w n).op := by
  induction w with
  | nil => simp [spanVeil,Veil.op_nil]
  | cons v w ih =>
    rw [Veil.op_cons, ih, spanVeil, spanVeil, List.length_cons, Finset.sum_range_succ', add_comm]
    rfl

variable [TimeAPI] [TranslateAPI] [JointAPI] [RoughAPI] [GlideAPI] [KernelAPI]

theorem shift_piece (hv : PartVeil.Basic v) : Shift coarse 1 0 .F .F v.op := by
  apply leap_shift (q := v.p*N^(-0.8:ℝ))
  · aprice [hv.p_poly,big]
  · filter_upwards [wide] with _ hw
    intro _ _ h
    have e := hw.piece_op v h
    exact ⟨e.jump,e.djump⟩
  · exact (RMB.of_mbd (bound hv)).trans (by aprice [moderate,inverse_R hv.toScale,big])

theorem shift {w : Hy Veil} (hw : Veil.Basic w) : Shift coarse 1 0 .F .F w.op := by
  refine ⟨fun s => ?_⟩
  apply RMB.congr _ (.of_forall (veil_sum w).symm)
  apply RMB.hsum_card ((span_card hw).mono fine)
  intro n hn
  exact (shift_piece (hw.pieces _ (hn.mono entry_mem))).bound s

end

/-! ## Another form of the tile move

Switch back to the base frame for the multiplication.
Each of the two steps is then represented by `slide`, a shift
sandwiched between frame flips. This in turn is close to
a scalar shift (`motor`), the error coming just from a small
change of frame coefficients.
-/

theorem turn_cont (o) : Continuous (turn o) :=
  (isometry_iff_dist_eq.mpr (turn_dist o)).continuous

theorem side_cont (o) : Continuous (side o) :=
  continuous_fst.prodMk ((turn_cont o).comp continuous_snd)

private theorem mirror_poly {n f} (h : SPoly n f) :
    SPoly n (fun x => f (turn true x)) := by
  induction h with
  | const _ => exact .const _
  | coord a =>
    induction a using Fin.lastCases with
    | last =>
      convert (SPoly.coord (Fin.last 3)).neg using 1
      funext x
      exact Complex.ofReal_neg _
    | cast i =>
      convert SPoly.coord i.castSucc using 1
      funext x
      exact congrArg (fun v : V 3 => (v i : ℂ)) (turn_im true x)
  | add _ _ f g => exact f.add g
  | mul _ _ f g => exact f.mul g
  | mono _ h f => exact f.mono h

theorem Low.side [Period] {q f} (h : Low q f) (o) :
    Low q (fun x => f (side o x)) := by
  cases o
  · exact h
  induction h with
  | zero => exact .zero
  | add _ _ f g => exact f.add g
  | wave k a b h => exact .wave k a b (mirror_poly h)

theorem via_cm {k} : Cm S3 k viaWave := by
  change Cm S3 k (fun x j i => viaWave x j i)
  refine cm_pi.mpr fun j => cm_pi.mpr fun i => ?_
  have r (a b) : Cm S3 k (fun x => (Reflection.rotT x a b : ℂ)) := by
    have e (x) : Reflection.rotT x = - S3.rotate x := by
      change (- S3.rotate x⁻¹)ᵀ = _
      rw [S3.rotate_inv, Matrix.transpose_neg, Matrix.transpose_transpose]
    simp only [e, Matrix.neg_apply]
    exact (cm_matrix.mp S3.cm_rotate a b).neg.postcomp Complex.ofRealCLM.contDiff
  by_cases h : j.1 = i.1
  · simp only [viaWave, Matrix.of_apply, ite_eq_left h]
    exact (r _ _).mul (r _ _)
  · simp only [viaWave, Matrix.of_apply, ite_eq_right h]
    exact cm_const

theorem via_lip : ∃ K, LipschitzWith K viaWave := Loom.sph_lip via_cm

theorem via_cont : Continuous viaWave := (via_cm (k := 1)).continuous

def motor : Bool → S3 → InkS
  | false, g => leftShift g
  | true, g => rightShift g⁻¹

def slide (o : Bool) (g : S3) : InkS :=
  sandwich (sFlip o) (leftShift g)

def motorC (o : Bool) (g : S3) : InkC :=
  fiberOp (fun _ => motor o g)

def slideC (o : Bool) (g : S3) : InkC :=
  sandwich (cFlip o) (drag g)

theorem flip_eq : sFlip true = smatrixOp viaWave ⊚ smirrorOp := by
  change sreflectWave _ = _
  rw [sreflectWave,sreflectOp]

section
variable [BaseAPI] [JointAPI]

theorem via_row : (smatrixOp viaWave).RowFin := by
  have e : smatrixOp viaWave = sFlip true ⊚ smirrorOp := by
    rw [flip_eq, colFin_smirrorOp.mul_assoc, smirrorOp_mul_self, MatOp.mul_one]
  rw [e]
  exact (row_sFlip _).mul rowFin_smirrorOp

theorem flip_sscalar {f : S3 → ℂ} (h : Continuous f) (o) :
    sFlip o ⊚ sscalarOp f = sscalarOp (fun x => f (turn o x)) ⊚ sFlip o := by
  cases o
  · simp [sFlip,turn]
  have hc := h.comp (turn_cont true)
  rw [flip_eq, via_row.mul_assoc, smirrorOp_sscalarOp
    (memLp_one_iff_integrable.mp (memLp_area3 h))]
  change smatrixOp viaWave ⊚ (sscalarOp (f ∘ turn true) ⊚ smirrorOp) =
    sscalarOp (f ∘ turn true) ⊚ _
  rw [← via_row.mul_assoc, ← colFin_smirrorOp.mul_assoc,
    sscalarOp_mul_smatrixOp (memLp_area3 hc) (memLp_area3 via_cont),
    smatrixOp_mul_sscalarOp (memLp_area3 via_cont) (memLp_area3 hc)]

end

section
variable [TranslateAPI]

theorem row_motor (o g) : (motor o g).RowFin := by
  cases o; exact rowFin_leftShift _; exact rowFin_rightShift _

theorem col_motor (o g) : (motor o g).ColFin := by
  cases o; exact colFin_leftShift _; exact colFin_rightShift _

theorem instant_motor [Period] [TimeAPI] (o g) :
    LocalTime (motorC o g) (fun _ => motor o g) :=
  .const (row_motor _ _) (col_motor _ _)

theorem mbd_motor (o g) : MBd 1 1 (motor o g) 1 := by
  cases o; exact mbd_leftShift_one _; exact mbd_rightShift_one _

variable [JointAPI]

theorem row_slide (o g) : (slide o g).RowFin :=
  (row_sFlip _).mul ((rowFin_leftShift _).mul (row_sFlip _))

theorem col_slide (o g) : (slide o g).ColFin :=
  (col_sFlip _).mul ((colFin_leftShift _).mul (col_sFlip _))

theorem mbd_slide (o g) : MBd 1 1 (slide o g) 1 :=
  sandwich.mbd (mbd_sFlip _) (mbd_leftShift_one _)

theorem instant_slide [Period] [TimeAPI] (o g) :
    LocalTime (slideC o g) (fun _ => slide o g) :=
  sandwich.instant (instant_flip _) (instant_drag _)

theorem slide_flip (o g) : slide o g ⊚ sFlip o = sFlip o ⊚ leftShift g := by
  rw [slide,sandwich,(row_sFlip _).mul_assoc,(rowFin_leftShift _).mul_assoc,
    sq_sFlip,MatOp.mul_one]

variable [BaseAPI]

theorem move_slide {f : S3 → ℂ} (h : Continuous f) (o g) :
    sMove o g f = sandwich (slide o g) (sscalarOp (fun x => f (turn o x))) := by
  rw [sMove, sandwich, ← (row_sFlip _).mul_assoc,
    sandwich.cross (row_sFlip _) (col_sFlip _) (row_slide _ _) (colFin_leftShift _)
      (slide_flip _ _).symm (flip_sscalar h _), (col_sFlip _).mul_assoc, sq_sFlip, MatOp.mul_one]

theorem move_slideC [Period] [TimeAPI] {q f} (h : Low q f) (o g) :
    cMove o g f = sandwich (slideC o g) (scalarOp (fun x => f (side o x))) :=
  ((instant_move h _ _).iff_eq
    (sandwich.instant (instant_slide _ _) (h.side o).instant)).mpr
      (fun t => move_slide (h.slice t) o g)

/-! ## Scalar shift approximation -/

theorem mbd_slideC (o g) : MBd 1 1 (slideC o g) 1 :=
  sandwich.mbd (mbd_cFlip _) (mbd_drag _)

theorem slide_sub_motor (g : S3) :
    slide true g - motor true g =
    smatrixOp (viaWave - (fun x => viaWave (x*g⁻¹))) ⊚
      rightShift g⁻¹ ⊚ smirrorOp ⊚ sFlip true := by
  have eq : slide true g - motor true g =
      ((slide true g - motor true g) ⊚ sFlip true) ⊚ sFlip true := by
    rw [(col_sFlip _).mul_assoc,sq_sFlip,MatOp.mul_one]
  rw [eq,MatOp.sub_mul,slide_flip,motor,flip_eq,
    via_row.mul_assoc, smirrorOp_leftShift,
    ← (rowFin_rightShift _).mul_assoc,
    rightShift_smatrixOp (memLp_area3 via_cont), colFin_smirrorOp.mul_assoc,
    map_sub, ← MatOp.sub_mul]
  rw [← flip_eq, (col_sFlip _).mul_assoc, (col_sFlip _).mul_assoc]

omit [TranslateAPI] [JointAPI] [BaseAPI] in
theorem cont_left (g : S3) : Continuous (fun x => g*x) :=
  (LipschitzWith.of_dist_le_mul (K := 2) (by simpa using fun x y => left_lip x y g)).continuous

omit [TranslateAPI] [JointAPI] [BaseAPI] in
theorem cont_right (g : S3) : Continuous (fun x => x*g) :=
  (LipschitzWith.of_dist_le_mul (K := 2) (by simpa using fun x y => right_lip x y g)).continuous

theorem slide_error : ∃ C : ℝ, ∀ o g, MBd 1 1 (slide o g - motor o g) (C*dist g 1) := by
  obtain ⟨K,h⟩ := via_lip
  have := dimCost_nonneg WaveIx WaveIx
  refine ⟨dimCost WaveIx WaveIx * (K*2:ℝ), ?_⟩
  rintro (_|_) g
  · have eq : slide false g = motor false g := sandwich.unit
    rw [eq,sub_self]
    exact MBd.zero.mono (by positivity)
  let F := viaWave - (fun x => viaWave (x*g⁻¹))
  have fc : Continuous F :=
    via_cont.sub (via_cont.comp (cont_right _))
  have b : MBd 1 1 (smatrixOp F) (dimCost WaveIx WaveIx * (K*(2*dist g 1))) := by
    refine mbd_smatrixOp fc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro x
    change ‖viaWave x - viaWave (x*g⁻¹)‖ ≤ _
    rw [← dist_eq_norm]
    apply (h.dist_le_mul ..).trans
    gcongr
    simpa using left_lip g 1 (x*g⁻¹)
  rw [slide_sub_motor]
  have e := b.mul ((mbd_rightShift_one g⁻¹).mul ((mbd_smirrorOp .one).mul (mbd_sFlip true)))
  simpa only [F, mul_assoc, mul_one] using e

section
variable [Request] [Design] [Scene]

theorem price_slide (o : Hy Bool) (g : Hy S3) :
    OMB faint 1 1 (slide o g - motor o g) (dist g 1) := by
  obtain ⟨c,h⟩ := slide_error
  exact (RMB.of_mbd (.of_forall (h _ _))).trans (by aprice [])

theorem price_slideC [TimeAPI] (o : Hy Bool) (g : Hy S3) :
    OMB faint 1 1 (slideC o g - motorC o g) (dist g 1) := by
  obtain ⟨c,h⟩ := slide_error
  exact (RMB.of_mbd (.of_forall
    ((((instant_slide o g).sub (instant_motor _ _)).mbd_one_iff _).mpr (fun _ => h _ _))
  )).trans (by aprice [])

end

omit [BaseAPI] in
theorem dag_slide (o g) : (slide o g)† = slide o g⁻¹ := by
  rw [slide,sandwich.dag (col_sFlip _), dag_sFlip, dag_leftShift, slide]

def roll (o : Bool) (g : S3) (x : S3) := turn o (g * turn o x)

omit [TranslateAPI] [JointAPI] [BaseAPI] in
theorem roll_cont (o g) : Continuous (roll o g) :=
  (turn_cont _).comp ((cont_left g).comp (turn_cont _))

omit [TranslateAPI] [JointAPI] [BaseAPI] in
theorem roll_cost (o g x) : dist (roll o g x) x ≤ 2*dist g 1 := by
  calc
    _ = dist (g*turn o x) (turn o x) := by rw [← turn_dist o,roll,turn_turn]
    _ ≤ _ := by simpa using right_lip g 1 (turn o x)

theorem slide_sscalar {f : S3 → ℂ} (h : Continuous f) (o g) :
    slide o g ⊚ sscalarOp f = sscalarOp (f ∘ roll o g) ⊚ slide o g := by
  have hc : Continuous (fun x => f (turn o x)) := h.comp (turn_cont o)
  have hc' : Continuous (fun x => f (turn o (g*x))) := hc.comp (cont_left g)
  rw [slide,sandwich,(row_sFlip _).mul_assoc,(rowFin_leftShift _).mul_assoc,flip_sscalar h,
    ← (rowFin_leftShift _).mul_assoc,
    leftShift_sscalarOp (memLp_area3 hc), (col_sFlip _).mul_assoc,
    ← (row_sFlip _).mul_assoc, flip_sscalar hc',
    ((colFin_leftShift _).mul (col_sFlip _)).mul_assoc]
  rfl

theorem sscalar_slide {f : S3 → ℂ} (h : Continuous f) (o g) :
    sscalarOp f ⊚ slide o g = slide o g ⊚ sscalarOp (f ∘ roll o g⁻¹) := by
  rw [slide_sscalar (h.comp (roll_cont _ _))]
  have : (f ∘ roll o g⁻¹) ∘ roll o g = f := by
    funext x
    simp only [Function.comp_apply,roll,turn_turn,inv_mul_cancel_left]
  rw [this]

end

/-! ## Punching

Shorthand for the middle operation in the coordinates of the original
frame. It has good tails on both sides; here are the bounds against
continuous masks.
-/

section
variable {I : Type} {A B X Y : MatOp I I}

theorem sandwich.mask_right (ha : A.RowFin) (hb : B.RowFin) (e : A ⊚ X = Y ⊚ A) :
    sandwich A B ⊚ X = sandwich A (B ⊚ Y) := by
  rw [sandwich, sandwich, ha.mul_assoc,hb.mul_assoc,e,hb.mul_assoc]

theorem sandwich.mask_left (ha : A.ColFin) (hb : B.ColFin) (e : X ⊚ A = A ⊚ Y) :
    X ⊚ sandwich A B = sandwich A (Y ⊚ B) := by
  rw [sandwich, sandwich, ← (hb.mul ha).mul_assoc,e,(hb.mul ha).mul_assoc,ha.mul_assoc]
end

variable [Request] [Design] [Scene] [BaseAPI] [LocalGeoAPI]

section
variable [UIdx]

def stamp (v : PartVeil) (i : Tile) (x : ESU) :=
  tint v.R i v.sym (side i.o x)

def stampAt (v : PartVeil) (i : Tile) (t : ℝ) (x : S3) := stamp v i (t,x)

theorem stamp_low (v i) : Low (20*tintScale v.R) (stamp v i) :=
  (low_tint ..).side _

def punch (v : PartVeil) (i : Tile) :=
  sandwich (slideC i.o (knob v.p i)) (scalarOp (stamp v i))

def punchAt (v : PartVeil) (i : Tile) (t : ℝ) :=
  sandwich (slide i.o (knob v.p i)) (sscalarOp (stampAt v i t))

variable [TimeAPI]

theorem instant_stamp (v i) :
    LocalTime (scalarOp (I := WaveIx) (stamp v i)) (fun t => sscalarOp (stampAt v i t)) :=
  (stamp_low ..).instant

theorem cont_stamp (v i) : Continuous (stamp v i) := (stamp_low ..).cont

theorem cont_stampAt (v i t) : Continuous (stampAt v i t) := (stamp_low ..).slice t

variable [TranslateAPI] [JointAPI]

theorem instant_punch (v i) : LocalTime (punch v i) (punchAt v i) :=
  sandwich.instant (instant_slide ..) (instant_stamp ..)

theorem punch_eq (v i) :
    punch v i = cMove i.o (knob v.p i) (tint v.R i v.sym) :=
  (move_slideC (low_tint ..) _ _).symm

theorem cTile_eq (v : PartVeil) (i) :
    cTile v.p v.R i v.sym = sandwich (cSlot shelf v.p i) (punch v i) := by
  rw [punch_eq,cTile]

theorem sTile_eq (v : PartVeil) (i t) :
    sTile v.p v.R i v.sym t = sandwich (sSlot shelf v.p i) (punchAt v i t) := by
  rw [sTile, move_slide ((low_tint ..).slice t)]
  rfl

theorem punch_mask {f : ℝ → ℂ} (hp : Function.Periodic f Period.len) (hc : Continuous f) (v i) :
    punch v i ⊚ scalarOp (fun x => f x.1) =
      sandwich (slideC i.o (knob v.p i)) (scalarOp (fun x => stamp v i x * f x.1)) := by
  rw [punch, sandwich.mask_right (instant_slide ..).rowFin (instant_stamp ..).rowFin
    ((instant_slide ..).comm_scalar hp hc),
    scalarOp_mul_scalarOp (memLp_cylVol (cont_stamp ..))
      (memLp_cylVol (show Continuous (fun x : ESU => f x.1) from hc.comp continuous_fst))]

theorem punchAt_mask {f : S3 → ℂ} (hc : Continuous f) (v i t) :
    punchAt v i t ⊚ sscalarOp f =
      sandwich (slide i.o (knob v.p i))
        (sscalarOp (fun x => stampAt v i t x * f (roll i.o (knob v.p i) x))) := by
  rw [punchAt,sandwich.mask_right (row_slide _ _) ((instant_stamp ..).slice_rowFin t)
    (slide_sscalar hc _ _),
    sscalarOp_mul_sscalarOp (memLp_area3 (cont_stampAt ..))
      (memLp_area3 (hc.comp (roll_cont _ _)))]
  rfl

theorem mask_punchAt {f : S3 → ℂ} (hc : Continuous f) (v i t) :
    sscalarOp f ⊚ punchAt v i t =
      sandwich (slide i.o (knob v.p i))
        (sscalarOp (fun x => stampAt v i t x * f (roll i.o (knob v.p i)⁻¹ x))) := by
  rw [punchAt, sandwich.mask_left (col_slide _ _) ((instant_stamp ..).slice_colFin t)
    (sscalar_slide hc _ _), sscalarOp_mul_sscalarOp (memLp_area3 (hc.comp (roll_cont _ _)))
    (memLp_area3 (cont_stampAt ..))]
  simp only [Function.comp_apply, mul_comm]

end

variable [TimeAPI] [RoughAPI] [GlideAPI] [KernelAPI] {v : Hy PartVeil}

theorem stamp_bound (hv : PartVeil.Basic v) (i : Pieces) (x : Hy ESU) :
    ‖stamp v i x‖ ≲[faint] N^(0.0001:ℝ) :=
  (tint_price hv.bound i (side i.o x)).head

theorem stamp_faint (hv : PartVeil.Basic v) (i : Pieces) (x : Hy ESU)
    (hx : Ev (¬Nearby v x)) : coarse.Little ‖stamp v i x‖ 1 :=
  faded hv i (side i.o x) (by simp only [side_side]; exact hx)

theorem stamp_lip (hv : PartVeil.Basic v) (i : Pieces) (x y : Hy ESU) :
    ‖stamp v i x - stamp v i y‖ ≲[faint]
      N^(0.021:ℝ)/v.R * cdist x y := by
  unfold stamp
  apply (Dew.lip (tint_price hv.bound i) (.of_forall (low_tint ..).per)
    (Budget.Bound.of_le (.of_forall zero_le_one) (.of_forall (tintScale_one _))) _ _).trans
  simp only [side_cdist]
  aprice [tint_rate hv.toScale,big]

theorem stampAt_lip (hv : PartVeil.Basic v) (i : Pieces) (t : Hy ℝ) (x y : Hy S3) :
    ‖stampAt v i t x - stampAt v i t y‖ ≲[faint]
      N^(0.021:ℝ)/v.R * dist x y := by
  simpa [stampAt,cdist] using stamp_lip hv i (t,x) (t,y)

theorem stamp_drop (hv : PartVeil.Basic v) (i : Pieces) (x : Hy ESU) {z : Hy ℂ}
    (hz : Ev (‖z‖ ≤ 1)) (he : Ev (Nearby v x) → Ev (z = 0)) :
    coarse.Little ‖stamp v i x * z‖ 1 := by
  by_cases hx : Ev (Nearby v x)
  · exact .inl ((he hx).mono (fun e => by change ‖stamp v i x * z‖ = 0; rw [e,mul_zero,norm_zero]))
  exact GRel.pre (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (hz.mono (fun e => (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) e))))
    (stamp_faint hv i x (ev_not.mpr hx))

theorem price_stamp (hv : PartVeil.Basic v) (i : Pieces) :
    OMB faint 1 1 (scalarOp (I := WaveIx) (stamp v i)) (N^(0.0001:ℝ)) :=
  price_scalar (.of_forall (fun [UIdx] => (cont_stamp v i).measurable)) (stamp_bound hv i)

theorem price_stampAt (hv : PartVeil.Basic v) (i : Pieces) (t : Hy ℝ) :
    OMB faint 1 1 (sscalarOp (I := WaveIx) (stampAt v i t)) (N^(0.0001:ℝ)) :=
  price_sscalar (.of_forall (fun [UIdx] => (cont_stampAt v i t).measurable))
    (fun x => stamp_bound hv i (t,x))

variable [TranslateAPI] [JointAPI]

theorem price_punch (hv : PartVeil.Basic v) (i : Pieces) :
    OMB faint 1 1 (punch v i) (N^(0.0001:ℝ)) :=
  (move_cost hv.bound i).congr (.of_forall (punch_eq ..).symm)

theorem price_punchAt (hv : PartVeil.Basic v) (i : Pieces) (t : Hy ℝ) :
    OMB faint 1 1 (punchAt v i t) (N^(0.0001:ℝ)) :=
  sandwich.price (.of_mbd (.of_forall (mbd_slide _ _))) (price_stampAt hv i t)

theorem punch_tail (hv : PartVeil.Basic v) (i : Pieces)
    {f : Hy (ℝ → ℂ)} (hc : Ev (Continuous f)) (hp : Ev (Function.Periodic f Period.len))
    (hb : Ev (∀ t, ‖f t‖ ≤ 1))
    (hs : Ev (∀ t, arc t v.tc ≤ 2*v.R → f t = 0)) :
    Powder (punch v i ⊚ scalarOp (fun x => f x.1)) ∧
      Powder (scalarOp (fun x => f x.1) ⊚ punch v i) := by
  suffices h : Powder (punch v i ⊚ scalarOp (fun x => f x.1)) from
    ⟨h,h.congr (by
      filter_upwards [hp,hc] with _ a b using (instant_punch ..).comm_scalar a b)⟩
  have e := hp.and hc
  apply RMB.congr _ (e.mono fun h => (punch_mask h.1 h.2 v i).symm)
  apply sandwich.price (.of_mbd (.of_forall (mbd_slideC _ _)))
  apply price_scalar
  · filter_upwards [hc] with _ h
    exact ((cont_stamp ..).mul (h.comp continuous_fst)).measurable
  intro x
  apply stamp_drop hv _ _ (hb.mono fun h => h _)
  intro hx
  filter_upwards [near_time hv,hx,hs] with _ a b c using c _ (a _ b).le

theorem punchAt_tail [Pace] [Span] (hv : PartVeil.Basic v) (hp : PartVeil.Placed v)
    (i : Pieces) (t : Hy ℝ) {f : Hy (S3 → ℂ)} (hc : Ev (Continuous f))
    (hb : Ev (∀ x, ‖f x‖ ≤ 1))
    (hs : ∀ x : Hy S3, polarDist x ≲[faint] v.R → Ev (f x = 0)) :
    Powder (punchAt v i t ⊚ sscalarOp f) ∧ Powder (sscalarOp f ⊚ punchAt v i t) := by
  have e (g : Hy S3) (hg : dist g 1 ≲[faint] v.R) :
      Powder (sandwich (slide i.o (knob v.p i))
        (sscalarOp (fun x => stampAt v i t x * f (roll i.o g x)))) := by
    apply sandwich.price (.of_mbd (.of_forall (mbd_slide _ _)))
    apply price_sscalar
    · filter_upwards [hc] with _ h
      exact ((cont_stampAt ..).mul (h.comp (roll_cont ..))).measurable
    intro x
    apply stamp_drop hv i (t,x) (hb.mono fun h => h _)
    intro hx
    have le : Ev (polarDist (roll i.o g x) ≤ 2 * dist g 1 + beacon (t,x)) := by
      refine .of_forall ?_
      intro
      apply le_trans _ (add_le_add le_rfl
        (show polarDist x ≤ beacon (t,x) from le_add_of_nonneg_left (abs_nonneg _)))
      exact sub_le_iff_le_add.mp ((le_abs_self _).trans ((polarDist_lip ..).trans (roll_cost ..)))
    apply hs
    exact (Budget.Bound.of_le (by unfold polarDist; exact .of_forall (norm_nonneg _)) le).trans
      (by aprice [near_beacon hv.toScale hp hx, hg])
  let g : Hy S3 := knob v.p i
  have hg : dist g 1 ≲[faint] v.R :=
    (knob_price v.p i).trans (by aprice [hv.R_pos,hv.p_pos,hv.high,big])
  have hgi : dist g⁻¹ 1 ≲[faint] v.R := by
    have l : Ev (dist g⁻¹ 1 ≤ 2 * dist g 1) :=
      .of_forall (by intro; rw [dist_comm]; simpa using left_lip g 1 (g⁻¹))
    exact (Budget.Bound.of_le (.of_forall dist_nonneg) l).trans (by aprice [hg])
  exact ⟨(e _ hg).congr (hc.mono fun h => (punchAt_mask h _ _ _).symm),
    (e _ hgi).congr (hc.mono fun h => (mask_punchAt h _ _ _).symm)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing

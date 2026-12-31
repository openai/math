module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Garden.Strip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Apertures and tube for Green

This file checks the apertures (plateaux, geometry of the ink region, etc.).
It also checks widths and rendering, including for the global window via a
smooth tube; in particular we take care about unbounded labels.
Finally we package all the illuminated geometry on a single branch,
including sharp control of the position differential.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Garden

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KSolve KArith RealArith
open Ultra ZoomCalc Set
open DSL Stave Geod Green
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast Matrix
open ZoomCalc.Cart (size)

variable [Request] [Design] [Block] [Zoom]

section
omit [Request] [Design] [Block]

theorem bright_pos {x : K} (h : Bright x) : 0 < x := by
  obtain ⟨c, hc, hc'⟩ := h
  exact lt_of_lt_of_le (by simpa only [map_zero] using K.real_strictMono hc) hc'

theorem pi_bound : K.pi ≤ 3.15 :=
  (Reads.real _).le readsSci (Ev.of_forall Real.pi_lt_d2.le)

theorem ramp_mono : Monotone pen.ramp := K.smoothTransition.monotone

theorem ramp_off {x : K} (h : pen.ramp x ≠ 1) : x < 1 :=
  lt_of_not_ge fun hx => h (ramp_one hx)

theorem bump_unit (r t : K) : pen.bump r t ∈ Icc 0 1 :=
  mul_unit (ramp_unit _) (ramp_unit _)

theorem hinge_range (i : Copy) : (i.hinge : K) ∈ Icc (-1.4) 1.4 := by
  cases i <;> rw [Copy.hinge] <;> constructor <;> karith

end

namespace Ground

variable (o : Ground)

abbrev start := o.f.dial.1.1
abbrev finish := o.f.dial.1.2

theorem timetable [GenericTheory] :
    (-1.6 ≤ o.start ∧ o.start ≤ -1.5) ∧ (1.5 ≤ o.finish ∧ o.finish ≤ 1.6) := by
  have h := fun i => (Cart.abs_coord_le_size _ i).trans o.strung.box
  have hs := abs_le.mp (h (.inl (.inl ())))
  have ht := abs_le.mp (h (.inl (.inr ())))
  change -_ ≤ o.start - (-1.570796326795) ∧ o.start - (-1.570796326795) ≤ _ at hs
  change -_ ≤ o.finish - 1.570796326795 ∧ o.finish - 1.570796326795 ≤ _ at ht
  ksolve [hs, ht]

theorem toe_pos : 0 < o.f.toe := o.positive 612

theorem toe_small : o.f.toe ≤ 0.01 := by
  unfold Forge.toe
  ksolve (dial := o.small) []

theorem card_mono {a b : K} (h : a ≤ b) : card o.f a ⊆ card o.f b :=
  let h' := mul_le_mul_of_nonneg_right h o.toe_pos.le
  Icc_subset_Icc (sub_le_sub_left h' _) (add_le_add_right h' _)

theorem card_run : card o.f 1.4 ⊆ o.f.runway :=
  o.card_mono (by karith : (1.4 : K) ≤ 3)

section
variable [GenericTheory]

theorem runway_range {t : K} (ht : t ∈ o.f.runway) : -2 ≤ t ∧ t ≤ 2 := by
  ksolve [o.timetable, o.toe_small, ht.1, ht.2]

theorem clear_length : o.start - 1.4*o.f.toe ≤ o.finish + 1.4*o.f.toe := by
  karith [o.timetable, o.toe_pos]

end

theorem bottom : -(2 * o.f.w) ≤ o.f.bottom o.i ∧ o.f.bottom o.i ≤ 0 := by
  cases o.i <;> simp only [Forge.bottom] <;> ksolve [o.w_pos]

abbrev beam (e : Bool) : Beam := ⟨o.i, e⟩
abbrev border := o.f.border (o.beam false)

theorem border_inside {x : K} (h : 0 < o.border x) : |x| ≤ 2 * o.f.w := by
  change 0 < (x - o.f.bottom o.i) * (o.f.w - x) / o.f.w at h
  have hp := (lt_div_iff₀ o.w_pos).mp h
  rw [zero_mul, mul_pos_iff] at hp
  ksolve [o.bottom, hp, o.w_pos]

end Ground

/-! ## Ink coordinates

We record a slightly larger chart than needed for ink. It will also
handle position extension along the same ruling. -/

namespace Bed

variable {o : Ground} (b : Bed o)

/-- Time is always Canvas time in the card condition; the input is in
optical coordinates. -/
structure Chart (a : Coord K) : Prop where
  glue : b.Glued (a.1 2)
  time : (b.brush.align a).2 ∈ card o.f 1.4

structure Lit (a : Coord K) : Prop where
  glue : b.Glued (a.1 2)
  time : (b.brush.align a).2 ∈ card o.f 1.1
  depth : 43 * b.p.deep ≤ o.border (a.1 2)
  small : |a.1 2| ≤ 2 * o.f.w

theorem narrow {l : Launch K} (h : b.brush.cut (l 2) = l 2) :
    b.brush.band.narrow l = l := by
  change ![l 0,l 1,b.brush.cut (l 2)] = l
  rw [h]
  funext i
  fin_cases i <;> rfl

theorem cut_small (x : K) : |b.brush.cut x| ≤ o.f.range / 2 :=
  (b.cut_range x).trans (le_trans (by karith [o.w_pos]) o.bounds.2.1)

theorem cut_runs (x : K) : |b.brush.cut x| ≤ o.f.range :=
  le_trans (b.cut_small x) (by karith [o.bounds.2.1, o.w_pos])

theorem tube_run [GenericTheory] (a : Coord K) : o.f.runs (b.brush.tube a) := by
  refine ⟨b.cut_runs _, ?_⟩
  apply Icc_subset_Icc _ _ (clip_range o.clear_length o.toe_pos _)
  all_goals karith [o.toe_pos]

section
variable {b} {a : Coord K}

theorem Lit.chart (h : b.Lit a) : b.Chart a :=
  ⟨h.glue, o.card_mono (by karith) h.time⟩

theorem Chart.usingAt (h : b.Chart a) :
    o.f.usingAt o.i b.brush.band o.dw a := by
  refine ⟨h.glue.active, ?_⟩
  rw [h.glue.align]
  exact o.card_run h.time

theorem Chart.run (h : b.Chart a) : o.f.runs (b.brush.align a) :=
  ⟨h.glue.cut ▸ b.cut_runs _, o.card_run h.time⟩

theorem Chart.apron (h : b.Chart a) : o.f.apron (b.brush.align a) :=
  ⟨h.glue.cut ▸ b.cut_small _, o.card_mono (by karith) h.time⟩

end

section
variable [ArcTheory] [IntegrationTheory]

theorem pace_pos (x : K) : 0 < b.brush.pace x :=
  lt_of_lt_of_le (by karith) (b.pace_mem x).1

theorem t_strict (x : K) : StrictMono (b.brush.t x) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (b.pace_pos x)) _

variable [GenericTheory]

theorem timed_span {x s : K} (h : b.brush.t x s ∈ o.f.runway) : -7 ≤ s ∧ s ≤ 7 := by
  have ht : -2 ≤ o.i.hinge + b.brush.pace x*s ∧ o.i.hinge + b.brush.pace x*s ≤ 2 :=
    o.runway_range h
  apply And.intro <;> apply le_of_mul_le_mul_right _ (b.pace_pos x)
  all_goals
    karith [ht, (hinge_range o.i).1, (hinge_range o.i).2, (b.pace_mem x).1]

theorem work_ok {x s : K} (h : b.brush.t x s ∈ o.f.runway) : b.brush.work s = s :=
  clip_id zero_lt_one (by constructor <;> karith [b.timed_span h])

theorem work_ok' {x s : K} (h : b.brush.timed x s ∈ o.f.runway) : b.brush.work s = s := by
  apply clip_inside zero_lt_one
  change -8 < b.brush.work s ∧ b.brush.work s < 8
  ksolve [b.timed_span h]

variable {a : Coord K}

theorem tube_ok (cut : b.brush.cut (a.1 2) = a.1 2)
    (time : (b.brush.align a).2 ∈ card o.f 1.4) :
    b.brush.tube a = b.brush.align a := by
  refine Prod.ext (b.narrow cut) ?_
  change b.brush.stop (b.brush.t (a.1 2) (b.brush.work a.2)) = _
  rw [b.work_ok (o.card_run time)]
  exact clip_id o.toe_pos time

variable {b}

theorem Chart.tube (h : b.Chart a) : b.brush.tube a = b.brush.align a :=
  b.tube_ok h.glue.cut h.time

end

/-! ## Aperture plateaux and monotonicity -/

variable {x k j u t s : K} {a : Coord K}

theorem grade_unit (k x : K) : b.brush.grade k x ∈ Icc 0 1 := ramp_unit _

theorem grade_off (hk : 0 ≤ k) : b.brush.grade k 0 = 0 := ramp_zero (by karith [hk])

theorem grade_on (hk : k ≤ 9) : b.brush.grade k 1 = 1 := ramp_one (by karith [hk])

theorem grade_in (hj : j+1 ≤ k) (h : b.brush.grade k x ≠ 0) :
    b.brush.grade j x = 1 :=
  ramp_one (by karith [hj, ramp_cut h])

theorem face_unit (k x t : K) : b.brush.face k x t ∈ Icc 0 1 :=
  mul_unit (b.grade_unit ..) (b.grade_unit ..)

theorem face_cut (hk : 0 ≤ k) (h : b.brush.face k x t ≠ 0) :
    b.brush.back x ≠ 0 ∧ b.brush.hours t ≠ 0 :=
  let hp := mul_ne_zero_iff.mp h
  ⟨fun hx => hp.1 (hx.symm ▸ b.grade_off hk),
   fun ht => hp.2 (ht.symm ▸ b.grade_off hk)⟩

theorem wash_unit (k : K) (a : Coord K) : b.brush.wash k a ∈ Icc 0 1 :=
  b.face_unit ..

theorem wash_in (hj : j+1 ≤ k) (h : b.brush.wash k a ≠ 0) : b.brush.wash j a = 1 :=
  let hp := mul_ne_zero_iff.mp h
  (congrArg₂ (· * ·) (b.grade_in hj hp.1) (b.grade_in hj hp.2)).trans (one_mul 1)

theorem face_mono (h : b.brush.hours s ≤ b.brush.hours t) (k x : K) :
    b.brush.face k x s ≤ b.brush.face k x t :=
  mul_le_mul_of_nonneg_left (ramp_mono (by karith [h])) (b.grade_unit ..).1

theorem hours_cut (h : b.brush.hours t ≠ 0) : t ∈ card o.f 1.1 := by
  have aux {y : K} (hy : pen.ramp (11 + 10*(y / o.f.toe)) ≠ 0) : -(1.1*o.f.toe) ≤ y := by
    rw [← neg_mul, ← le_div_iff₀ o.toe_pos]
    karith [ramp_cut hy]
  have h1 : -(1.1*o.f.toe) ≤ t - o.start := aux (mul_ne_zero_iff.mp h).1
  have h2 : -(1.1*o.f.toe) ≤ o.finish - t := aux (mul_ne_zero_iff.mp h).2
  constructor <;> karith [h1, h2]

theorem hours_one (h : t ∈ card o.f 1) : b.brush.hours t = 1 := by
  have aux {y : K} (hy : -1 * o.f.toe ≤ y) : pen.ramp (11 + 10*(y / o.f.toe)) = 1 :=
    ramp_one (by karith [(le_div_iff₀ o.toe_pos).mpr hy])
  exact (congrArg₂ (· * ·) (aux (by karith [h.1])) (aux (by karith [h.2]))).trans (one_mul 1)

section
variable [GenericTheory]

theorem hours_peak (h : (s ≤ t ∧ t ≤ o.i.hinge) ∨ (o.i.hinge ≤ t ∧ t ≤ s)) :
    b.brush.hours s ≤ b.brush.hours t := by
  let clip := fun x => pen.ramp (11 + 10*(x / o.f.toe))
  change clip (s - o.start) * clip (o.finish - s) ≤
    clip (t - o.start) * clip (o.finish - t)
  have mono : Monotone clip := fun _ _ h => ramp_mono
    (by karith [div_le_div_of_nonneg_right h o.toe_pos.le])
  have plateau {x y : K} (hy : 0 ≤ y) : clip x ≤ clip y := by
    have h1 : clip y = 1 := ramp_one (by karith [div_nonneg hy o.toe_pos.le])
    rw [h1]; exact (ramp_unit _).2
  rcases h with ⟨hst, ht⟩ | ⟨ht, hts⟩
  · exact mul_le_mul (mono (by karith [hst]))
      (plateau (by karith [o.timetable, ht, (hinge_range o.i).2]))
      (ramp_unit _).1 (ramp_unit _).1
  · exact mul_le_mul (plateau (by karith [o.timetable, ht, (hinge_range o.i).1]))
      (mono (by karith [hts])) (ramp_unit _).1 (ramp_unit _).1

variable [ArcTheory] [IntegrationTheory]

theorem wash_peak (l : Launch K) (k : K) (ht : t ∈ uIcc 0 s) :
    b.brush.wash k (l,s) ≤ b.brush.wash k (l,t) := by
  apply b.face_mono
  apply b.hours_peak
  have h0 : b.brush.t (l 2) 0 = o.i.hinge := by
    unfold Brush.t; rw [mul_zero, add_zero]
  rw [← h0]

  have m := (b.t_strict (l 2)).monotone
  rcases mem_uIcc.mp ht with h | h
  · exact Or.inr ⟨m h.1, m h.2⟩
  · exact Or.inl ⟨m h.1, m h.2⟩

theorem between (k : K) (l : Launch K) (hs : s ≤ t) (hu : t ≤ u) :
    min (b.brush.wash k (l,s)) (b.brush.wash k (l,u)) ≤ b.brush.wash k (l,t) := by
  rcases le_total t 0 with ht | ht
  · exact (min_le_left ..).trans (b.wash_peak _ _ (mem_uIcc.mpr (Or.inr ⟨hs,ht⟩)))
  · exact (min_le_right ..).trans (b.wash_peak _ _ (mem_uIcc.mpr (Or.inl ⟨ht,hu⟩)))

theorem short (x : K) (hs : |s| ≤ 0.01) : b.brush.t x s ∈ card o.f 1 := by
  have hp : |b.brush.pace x*s| ≤ 1*0.01 := by
    rw [abs_mul, abs_of_pos (b.pace_pos x)]
    exact mul_le_mul ((b.pace_mem x).2.trans (by karith)) hs (abs_nonneg _) zero_le_one
  change o.i.hinge + b.brush.pace x*s ∈ _
  constructor <;> karith [abs_le.mp hp, o.toe_pos, o.timetable,
    (hinge_range o.i).1, (hinge_range o.i).2]

end

theorem back_eq (x : K) :
    b.brush.back x = pen.shade b.c 0.33 (x / spacing o.f) *
      pen.ramp (o.border (b.brush.cut x) / b.p.deep - 43) :=
  rfl

theorem deep_pos : 0 < b.p.deep := b.order.bids.deep.1

theorem back_one (h : 50*b.p.deep ≤ o.border x) (hg : gate o.f b.c x ≠ 0) :
    b.brush.back x = 1 := by
  have sh : pen.shade b.c 0.33 (x / spacing o.f) = 1 :=
    shade_one (bud_ok ..) (by karith) ((shade_cut hg).le.trans (by karith))
  have hs := o.border_inside (lt_of_lt_of_le (by karith [b.deep_pos]) h)
  rw [b.back_eq, sh, one_mul, b.cut_id (hs.trans (by karith [o.w_pos]))]
  exact ramp_one (by karith [(le_div_iff₀ b.deep_pos).mpr h])

theorem shine_unit (l : Launch K) : b.brush.shine l ∈ Icc 0 1 := ramp_unit _

theorem canvas_one (h : b.brush.shine a.1 ≠ 0)
    (ht : (b.brush.align a).2 ∈ card o.f 1) :
    b.brush.wash 5 a = 1 := by
  unfold Brush.wash Brush.face
  change b.brush.t (a.1 2) a.2 ∈ _ at ht
  rw [b.grade_in _ h, one_mul, b.hours_one ht]
  · exact b.grade_on (by karith)
  · karith

theorem open_gate (h : 50*b.p.deep ≤ o.border (a.1 2))
    (ht : (b.brush.align a).2 ∈ card o.f 1) (hg : 0 < gate o.f b.c (a.1 2)) :
    b.brush.shine a.1 = 1 ∧ b.brush.wash 5 a = 1 := by
  have h1 : b.brush.shine a.1 = 1 := by
    rw [Brush.shine, b.back_one h hg.ne']
    exact b.grade_on (by karith)
  exact ⟨h1, b.canvas_one (by rw [h1]; exact one_ne_zero) ht⟩

theorem lit [ArcTheory] [IntegrationTheory] (hk : 0 ≤ k)
    (h : b.brush.wash k a ≠ 0) : b.Lit a := by
  obtain ⟨hb, ht⟩ := b.face_cut hk h
  rw [b.back_eq] at hb
  obtain ⟨sh, hd⟩ := mul_ne_zero_iff.mp hb
  have d := (lt_div_iff₀ b.deep_pos).mp (sub_pos.mp (ramp_cut hd))
  have hs := o.border_inside (lt_trans (by karith [b.deep_pos]) d)
  have hc : b.brush.cut (a.1 2) = a.1 2 := by
    apply clip_inside o.w_pos
    change b.brush.cut (a.1 2) ∈ _
    constructor <;> karith [abs_le.mp hs, o.w_pos]
  rw [hc] at hs d
  exact ⟨b.glued hs sh, b.hours_cut ht, d.le, hs⟩

/-! ## Visibility and longitude -/

variable {e : Bool} {v : K}

theorem visible_flag (h : (b.side e v).Visible a) : 0 < b.brush.wash 2 a := by
  rcases h with ⟨_, h⟩ | h <;> exact h

theorem light_visible (h : 0 < (b.side e v).light a) : (b.side e v).Visible a := by
  right
  change 0 < b.brush.wash 2 a
  rw [b.wash_in _ h.ne']
  · exact zero_lt_one
  · karith

theorem mark_visible {j} (h : 0 < (b.side e v).mark j a) : (b.side e v).Visible a := by
  right
  change 0 < b.brush.wash 2 a
  rw [b.wash_in _ h.ne']
  · exact zero_lt_one
  · karith

theorem tag_unit (i : Branch) (a : Coord K) : b.brush.tag i a ∈ Icc 0 1 :=
  mul_unit (b.wash_unit ..) (bump_unit ..)

theorem tag_cut {i : Branch} (h : 1/10 < b.brush.tag i a) :
    b.brush.wash 1 a ≠ 0 ∧ |a.1 1 - Brush.lonCenter i| < 1.8 :=
  let p := mul_ne_zero_iff.mp (lt_trans (by karith) h).ne'
  ⟨p.1, bump_cut p.2⟩

theorem check (h : (b.side e v).Check a) : b.brush.wash 0 a = 1 := by
  rcases h with h | ⟨_, h⟩
  · exact b.wash_in (by karith) (b.visible_flag h).ne'
  · exact b.wash_in (by karith) (b.tag_cut h).1

section
variable [ArcTheory] [IntegrationTheory]

theorem ink_lit (h : Bright ((b.side e v).ink a)) : b.Lit a :=
  b.lit le_rfl (bright_pos h).ne'

theorem visible_lit (h : (b.side e v).Visible a) : b.Lit a :=
  b.lit (by karith) (b.visible_flag h).ne'

theorem light_lit (h : 0 < (b.side e v).light a) : b.Lit a :=
  b.visible_lit (b.light_visible h)

theorem check_lit (h : (b.side e v).Check a) : b.Lit a :=
  b.lit le_rfl (by rw [b.check h]; exact one_ne_zero)

end

omit [Request] [Design] [Block] in
theorem longitude (i : Branch) : |(Brush.lonCenter i : K)| ≤ 1.6 := by
  unfold Brush.lonCenter
  split <;> ksolve []

theorem tagged_lon (h : (b.side e v).win.Tagged a) : |a.1 1| ≤ 4 := by
  obtain ⟨i, hi⟩ := h
  ksolve [(b.tag_cut hi).2, longitude i]

omit [Request] [Design] [Block] in
theorem longitude_cover (hx : |x| ≤ K.pi) :
    ∃ i : Branch, pen.bump 1.8 (x - Brush.lonCenter i) = 1 := by
  rcases le_total x 0 with h | h
  · refine ⟨0, bump_one ?_⟩
    change |x - -1.6| ≤ _
    ksolve [h, hx, pi_bound]
  · refine ⟨1, bump_one ?_⟩
    change |x - 1.6| ≤ _
    ksolve [h, hx, pi_bound]

theorem tag_exists (h : (b.side e v).Visible a) (hx : |a.1 1| ≤ K.pi) :
    ∃ i, b.brush.tag i a = 1 := by
  obtain ⟨i, hi⟩ := longitude_cover hx
  refine ⟨i, ?_⟩
  rw [Brush.tag, b.wash_in (show (1:K)+1 ≤ 2 by karith) (b.visible_flag h).ne', one_mul]
  exact hi

/-! ## Switch -/

theorem switch (s : K) :
    ((0 < b.brush.minus s ∨ 0 < b.brush.hinge s) → -0.001 ≤ s) ∧
    ((0 < b.brush.plus s ∨ b.brush.hinge s < 1) → s ≤ 0.001) := by
  constructor
  · rintro (h|h) <;> karith [ramp_cut h.ne']
  · rintro (h|h)
    · karith [ramp_cut h.ne']
    · karith [ramp_off h.ne]

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem aperture (e : Bool) (v : K) : (b.side e v).shot.Aperture (ask b.r) where
  ink := b.wash_unit 0
  stretch a _ h := b.wash_peak a.1 0 h
  extend h := b.wash_in (by karith) h.ne'
  extent := by
    intro a h
    have hl := b.ink_lit (e := e) (v := v) h
    have span := b.timed_span (o.card_run hl.chart.time)
    have p : Price 0 a.2 := price_range (Price.ofNat 7).neg (Price.ofNat 7) span
    exact p.mono (neg_nonpos.mpr b.ask_pos.le)
  shine := b.shine_unit
  canvas := b.wash_unit 5
  hinge _ := ramp_unit _
  light h := b.wash_in (by karith) h.ne'
  between l := b.between 5 l
  switch {l} hl := by
    have aux (s : K) (hs : |s| ≤ 0.01) : b.brush.wash 5 (l,s) = 1 :=
      b.canvas_one hl.ne' (b.short _ hs)
    exact ⟨-0.01, 0.01, aux _ (by ksolve []), aux _ (by ksolve []),
      ramp_zero (by dsimp only; karith), ramp_one (by dsimp only; karith)⟩
  mono _ _ _ h := ramp_mono (by karith [h])
  plus _ := ramp_unit _
  minus _ := ramp_unit _
  antitone _ _ _ h := ramp_mono (by karith [h])
  monotone _ _ _ h := ramp_mono (by karith [h])
  guard_plus _ _ h := ramp_one (by karith [ramp_off h])
  guard_minus _ _ h := ramp_one (by karith [ramp_cut h])

end

end Bed

/-! ## Rendering -/

section
omit [Request] [Design] [Block]

theorem reads_hinge (i : Copy) : Reads (i.hinge : K) i.hinge := by
  cases i
  · exact readsSci.neg
  · exact readsSci
  · exact readsSci

theorem reads_lon (j : Branch) : Reads (Brush.lonCenter j : K) (Brush.lonCenter j) := by
  unfold Brush.lonCenter
  by_cases h : j = 0
  · simp only [ite_eq_left h]
    exact readsSci.neg
  · simp only [ite_eq_right h]
    exact readsSci

end

namespace Bed

variable {o : Ground} (b : Bed o)

theorem reads_bottom (i : Copy) : Reads (o.f.bottom i) (b.source.f.bottom i) := by
  cases i
  · exact readsSci.neg.mul b.reads_w
  · exact b.reads_w.neg
  · exact b.reads_w.neg

theorem reads_toe : Reads o.f.toe b.source.f.toe :=
  b.order.label.d.pow _

theorem reads_west : Reads o.start b.source.dial.1.1 :=
  b.order.label.dial.fst.fst

theorem reads_east : Reads o.finish b.source.dial.1.2 :=
  b.order.label.dial.fst.snd

theorem models_narrow : Models b.brush.band.narrow b.source.band.narrow := by
  intro l _ lr hl i
  fin_cases i
  · exact hl.apply 0
  · exact hl.apply 1
  · exact b.reads_cut (hl.apply 2)

variable {k x t : K} {kr xr tr : Hy ℝ}

theorem reads_work (hx : Reads x xr) : Reads (b.brush.work x) (b.source.work xr) :=
  reads_clip (Reads.ofNat 8).neg (.ofNat 8) .one one_ne_zero hx

theorem reads_stop (hx : Reads x xr) : Reads (b.brush.stop x) (b.source.stop xr) :=
  reads_clip (b.reads_west.sub (readsSci.mul b.reads_toe))
    (b.reads_east.add (readsSci.mul b.reads_toe)) b.reads_toe o.toe_pos.ne' hx

theorem reads_grade (hk : Reads k kr) (hx : Reads x xr) :
    Reads (b.brush.grade k x) (b.source.grade kr xr) :=
  reads_ramp (((Reads.ofNat 10).mul hx).sub hk)

theorem reads_back (hx : Reads x xr) : Reads (b.brush.back x) (b.source.back xr) :=
  have h := b.reads_cut hx
  have m := ((h.sub (b.reads_bottom o.i)).mul (b.reads_w.sub h)).div b.reads_w o.w_pos.ne'
  (reads_shade (show (0.33:K) ≤ 0.4 by karith) readsSci _
    (hx.div b.reads_spacing o.spacing_pos.ne')).mul
    (reads_ramp ((m.div b.order.label.deep b.deep_pos.ne').sub (.ofNat 43)))

theorem reads_hours (hx : Reads x xr) : Reads (b.brush.hours x) (b.source.hours xr) :=
  have aux := fun {x : K} {xr : Hy ℝ} (h : Reads x xr) =>
    reads_ramp ((Reads.ofNat 11).add ((Reads.ofNat 10).mul (h.div b.reads_toe o.toe_pos.ne')))
  (aux (hx.sub b.reads_west)).mul (aux (b.reads_east.sub hx))

theorem models_shine : Models b.brush.shine b.source.shine :=
  fun _ _ _ hl => b.reads_grade (.ofNat 6) (b.reads_back (hl.apply 2))

theorem models_hinge :
    Models (fun a : Coord K => b.brush.hinge a.2) (fun a => b.source.hinge a.2) :=
  fun _ _ _ ha => reads_ramp (((Reads.ofNat 5000).mul ha.snd).add readsSci)

theorem models_plus :
    Models (fun a : Coord K => b.brush.plus a.2) (fun a => b.source.plus a.2) :=
  fun _ _ _ ha => reads_ramp ((Reads.ofNat 3).sub ((Reads.ofNat 10000).mul ha.snd))

theorem models_minus :
    Models (fun a : Coord K => b.brush.minus a.2) (fun a => b.source.minus a.2) :=
  fun _ _ _ ha => reads_ramp ((Reads.ofNat 3).add ((Reads.ofNat 10000).mul ha.snd))

variable [ArcTheory] [IntegrationTheory]

theorem reads_t (hx : Reads x xr) (ht : Reads t tr) :
    Reads (b.brush.t x t) (b.source.t xr tr) :=
  (reads_hinge o.i).add ((b.reads_pace hx).mul ht)

theorem models_tube : Models b.brush.tube b.source.tube :=
  fun _ _ _ ha =>
    (b.models_narrow (mem_univ _) ha.fst).pair (b.reads_stop
      (b.reads_t (ha.fst.apply 2) (b.reads_work ha.snd)))

theorem models_wash (hk : Reads k kr) : Models (b.brush.wash k) (b.source.wash kr) :=
  fun _ _ _ ha =>
    have hx := ha.fst.apply 2
    (b.reads_grade hk (b.reads_back hx)).mul
      (b.reads_grade hk (b.reads_hours (b.reads_t hx ha.snd)))

theorem models_tag (j : Branch) : Models (b.brush.tag j) (b.source.tag j) :=
  fun _ _ _ ha =>
    (b.models_wash .one (mem_univ _) ha).mul
      (reads_bump readsSci ((ha.fst.apply 1).sub (reads_lon j)))

variable [GenericTheory] [SpoolTheory]

theorem models_pos (e : Bool) {v : K} {g : Hy (Background ℝ)} (mg : Models (b.G v) g) :
    Models (b.side e v).win.pos (b.rawSide e g).win.pos :=
  fun a _ _ ha =>
    ((o.strung.usable o.i e).renders (b.season v) (b.metric_width v) b.room b.fine_tau
      b.order.label.pendant mg (b.tube_run a) (b.models_tube (mem_univ _) ha)).fst

theorem render [ElemTheory] {v : K} {g : Hy (Background ℝ)}
    (mg : Models (b.G v) g) (e : Bool) : (b.side e v).Render (b.rawSide e g) where
  bare := b.bare_render e v g mg (b.models_pos e mg)
  tag := b.models_tag
  ink := b.models_wash .zero
  light := b.models_wash (.ofNat 4)
  flag := b.models_wash (.ofNat 2)
  canvas := b.models_wash (.ofNat 5)
  hinge := b.models_hinge
  plus := b.models_plus
  minus := b.models_minus
  shine := b.models_shine

end Bed

/-! ## Width tools -/

section
omit [Request] [Design] [Block]
variable {X A B : Type} [Prices X] [Arcs X] [Prices A] [Arcs A] [Prices B] [Arcs B]
variable {p q : ℝ} {x : X}

theorem fair_const [Sub X] {a : A} (ha : Price 0 a) : FairZ 0 x (fun _ => a) :=
  .const le_rfl (by rwa [neg_zero])

namespace Rooted

theorem pi [Sub X] [Sub A] {ι : Type} {f : X → ι → A} (hp : 0 ≤ p)
    (hf : ∀ i, Rooted p x (fun y => f y i)) : Rooted p x f :=
  ⟨hp, fun _ ha h i => (hf i).hol ha h, fun h i => (hf i).bound h⟩

theorem times [Sub X] {f : X → K} (hf : Rooted p x f) (c : K) (hc : Price 0 c) :
    Rooted p x (fun y => c * f y) :=
  (hf.smul le_rfl (by rwa [neg_zero])).mono (by rw [add_zero])

variable [AddCommGroup X] [Module K X] [Cart X] [AddCommGroup A] [Module K A] [Cart A]
variable [ArcTheory] {f : X → A}

theorem chain [Sub B] (hf : Rooted p x f) {g : A → B} (hg : Rooted q (f x) g) :
    Rooted (2*p+q) x (fun y => g (f y)) where
  nonneg := by rarith [hf.nonneg, hg.nonneg]
  hol := hf.chainHol hg.hol hg.nonneg
  bound hy := (hg.bound (hf.maps hg.nonneg hy)).mono (by rarith [hf.nonneg])

theorem thenRoot [Sub B] (hf : Rooted 0 x f) {g : A → B} (hg : Rooted q (f x) g) :
    Rooted q x (fun y => g (f y)) :=
  (hf.chain hg).mono (by rw [mul_zero, zero_add])

theorem thenFair (hf : Rooted 0 x f) {g : A → B} (hg : FairZ q (f x) g) :
    FairZ q x (fun y => g (f y)) :=
  (hf.chainFair hg).mono (by rw [mul_zero, zero_add])

end Rooted

theorem joint_mask [AddCommGroup X] [Module K X] [Cart X] [ArcTheory] {R : Type} [Reps X R]
    {f : X → K} (lf : Lifts f) (hf : ∀ x, FairZ p x f) (h : p ≤ q) :
    UniformZ q (fun z : K × X => f z.2) where
  lifts := lf.comp LiftsOn.id.snd (mapsTo_univ _ _)
  hol _ := ((Rooted.id.snd.thenFair (hf _)).mono h).hol

theorem price_ten {a : K} (ha : -10 ≤ a ∧ a ≤ 10) : Price 0 a :=
  price_range (Price.ofNat 10).neg (.ofNat 10) ha

end

/-! ## Tube width -/

namespace Bed

variable {o : Ground} (b : Bed o)
variable [ArcTheory] [ElemTheory]

theorem fair_work (x : K) : FairZ 0 x b.brush.work :=
  (fair_clip (show (-8:K) ≤ 8 by karith) zero_lt_one le_rfl (Price.ofNat 8).neg (.ofNat 8) .one
    ExactPrice.one.2 x).mono (by rw [mul_zero])

theorem fair_stop [GenericTheory] (x : K) : FairZ (2 * o.fee 612) x b.brush.stop :=
  fair_clip o.clear_length o.toe_pos (o.nn _)
    (price_ten (by ksolve [o.timetable, o.toe_pos, o.toe_small]))
    (price_ten (by ksolve [o.timetable, o.toe_pos, o.toe_small]))
    (o.price0 _) (o.low _) x

theorem narrow_width (l : Launch K) :
    Rooted (o.fee 626) l b.brush.band.narrow := by
  apply Rooted.pi (o.nn _)
  intro i
  fin_cases i
  · exact (Rooted.id.apply 0).mono (o.nn _)
  · exact (Rooted.id.apply 1).mono (o.nn _)
  · have h := ((Rooted.id (x := l)).apply 2).thenFair (b.fair_cut _)
    exact Rooted.of_fair h

variable [IntegrationTheory]

abbrev look (a : Coord K) := b.brush.timed (a.1 2) a.2

theorem fair_look (a : Coord K) : FairZ (o.fee 626.4) a b.look := by
  have hp := (Rooted.id (x := a)).fst.apply 2 |>.thenFair (b.fair_pace _)
  have hh : Price 0 (o.i.hinge : K) :=
    price_ten (by ksolve [(hinge_range o.i).1, (hinge_range o.i).2])
  exact ((fair_const hh).plus (hp.mul (Rooted.id.snd.thenFair
    (b.fair_work _)))).mono (by rw [add_zero, zero_add])

variable [GenericTheory]

theorem tube_width (a : Coord K) : Rooted (o.fee 627) a b.brush.tube := by
  have hs := (Rooted.of_fair (b.fair_look a)).chainFair (b.fair_stop _)
  exact ((Rooted.id.fst.thenRoot (b.narrow_width _)).mono (o.step ..)).pair
    ((Rooted.of_fair hs).mono (by rarith [o.step 612 626.4, o.nn 612, o.gap 626.4 627]))

def tube (z : K × Coord K) := (z.1, b.brush.tube z.2)

theorem tube_root (z : K × Coord K) : Rooted (o.fee 627) z b.tube :=
  (Rooted.id.fst.mono (o.nn _)).pair (Rooted.id.snd.thenRoot (b.tube_width _))

omit [ElemTheory] [GenericTheory] in
theorem tube_lifts : Lifts b.tube :=
  have h : Lifts b.brush.tube := ⟨_, b.models_tube⟩
  LiftsOn.id.fst.pair (h.comp LiftsOn.id.snd (mapsTo_univ ..))

omit [ElemTheory]

theorem look_ok {a : Coord K} (h : b.look a ∈ o.f.runway) :
    b.look a = (b.brush.align a).2 :=
  congrArg _ (b.work_ok' h)

theorem look_ok' {a : Coord K} (h : (b.brush.align a).2 ∈ o.f.runway) :
    b.look a = (b.brush.align a).2 :=
  congrArg _ (b.work_ok h)

end Bed

theorem Ground.jitter (o : Ground) {s₀ t : K}
    (hs : s₀ ∈ card o.f 1.1) (h : High (o.fee 613) (t - s₀)) :
    t ∈ card o.f 1.4 := by
  have hsmall : o.f.d ^ s 613 ≤ 0.1 * o.f.toe := by
    unfold Forge.toe
    ksolve (dial := o.small) []
  constructor <;> karith [hs.1, hs.2, abs_lt.mp (o.tiny h), hsmall, o.toe_pos]

theorem Bed.Lit.through [ArcTheory] [IntegrationTheory] [ElemTheory] [GenericTheory]
    {o : Ground} {b : Bed o} {a a' : Coord K} (h : b.Lit a)
    (h' : High (o.fee 627) (a' - a)) : b.Chart a' := by
  have r := Rooted.of_fair (b.fair_look a)
  have j : b.look a' ∈ disc (o.fee 613) (b.look a) :=
    r.maps (o.nn _) (h'.mono (by rarith [o.step 613 626.4, o.nn 613, o.gap 626.4 627]))
  rw [b.look_ok' (o.card_run h.chart.time)] at j
  have t := o.jitter h.time j
  rw [b.look_ok (o.card_run t)] at t
  exact ⟨h.glue.through ((h'.fst.apply 2).mono (o.step ..)), t⟩

/-! ## Position width via Spool -/

namespace Bed

variable {o : Ground} (b : Bed o)

abbrev flight (e : Bool) (z : K × Coord K) := o.f.fly o.i e (b.G z.1) z.2

abbrev line (e : Bool) (z : K × Coord K) := (b.flight e z).1

abbrev pos (e : Bool) (z : K × Coord K) := (b.side e z.1).win.pos z.2

theorem runwayHol (e : Bool) (v : K) (a : Coord K) :
    o.f.Broad o.i e b.G b.u v a :=
  fun _ _ => b.order.width.hol _

variable [SpoolTheory]

theorem flight_width (e : Bool) (v : K) {a : Coord K} (ha : o.f.runs a) :
    Rooted (bid b.r) (v,a) (b.flight e) := by
  let c : Phase K := (b.line e (v,a),0)
  have h : Rooted (bid b.r) (v,a) (fun z => b.flight e z - c) := Rooted.of_fair
    ((o.strung.usable o.i e).width b.order.cycle b.room ha (b.runwayHol e v a))
  simpa only [sub_add_cancel] using h.add ((Rooted.const c).mono h.nonneg)

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]

theorem pos_width (e : Bool) (z : K × Coord K) :
    Rooted (ask b.r) z (b.pos e) :=
  have h := b.flight_width e z.1 (b.tube_run z.2)
  ((b.tube_root z).chain h.fst).mono (by rarith [b.drying, b.room.2.1, b.bid_pos])

theorem platform_ok (e : Bool) :
    Half.Platform b.r (fun v => (b.side e v).bare) := by
  apply b.platform
  refine ⟨?_, fun z => (b.pos_width e z).hol⟩
  have h := (o.strung.usable o.i e).lifts b.order.cycle
  exact (h.comp b.tube_lifts (fun z _ => b.tube_run z.2)).fst

end Bed

/-! ## Mask width -/

namespace Bed

variable {o : Ground} (b : Bed o)

theorem dues_bid_gap : 1000000 * b.dues ≤ bid b.r := by
  rarith [b.bid_gap, b.dues_pos]

theorem price_bottom : Price 0 (o.f.bottom o.i) :=
  price_range (price_mul (Price.ofNat 2) (o.price0 620)).neg .zero o.bottom

variable [ArcTheory] [ElemTheory]

theorem fair_back (x : K) : FairZ (10*b.dues) x b.brush.back := by
  have sh := (o.rooted_norm x).chainFair (fair_shade
    (show (0.33:K) ≤ 0.4 by karith) b.c _)
  have cut := b.fair_cut x
  have prod := (cut.minus (fair_const (price_bottom (o := o)))).mul
    ((fair_const (o.price0 620)).minus cut)
  have border := (Rooted.of_fair prod).div_const (o.nn 620) (o.low 620)
  have depth := border.div_const b.dues_pos.le b.order.bids.depth
  have h := (depth.minus (Rooted.const 43)).ramp
  exact (sh.mul h).mono (by rarith [o.step 620 626, o.gap 626 650, b.dues_top, o.nn 620])

theorem fair_grade (k x : K) : FairZ 0 x (b.brush.grade k) :=
  (((Rooted.id.times 10 (.ofNat 10)).minus (Rooted.const k)).ramp).mono (by rarith)

theorem fair_hours (x : K) : FairZ (10*b.dues) x b.brush.hours := by
  have aux {f : K → K} (hf : Rooted (0+0) x f) :=
    ((Rooted.const 11).plus ((hf.div_const (o.nn 612) (o.low 612)).times 10 (.ofNat 10))).ramp
  exact ((aux (Rooted.id.minus (Rooted.const o.start))).mul
    (aux ((Rooted.const o.finish).minus Rooted.id))).mono
    (by rarith [b.dues_top, o.step 612 650, b.dues_pos])

theorem fair_face (k : K) (z : K × K) :
    FairZ (100*b.dues) z (Function.uncurry (b.brush.face k)) :=
  have left := Rooted.of_fair ((Rooted.id (x := z)).fst.thenFair (b.fair_back _))
  have right := Rooted.of_fair ((Rooted.id (x := z)).snd.thenFair (b.fair_hours _))
  ((left.chainFair (b.fair_grade k _)).mul (right.chainFair (b.fair_grade k _))).mono
    (by rarith [b.dues_pos])

theorem fair_shine (l : Launch K) : FairZ (bid b.r) l b.brush.shine :=
  have back := Rooted.of_fair (((Rooted.id (x := l)).apply 2).thenFair (b.fair_back _))
  (back.chainFair (b.fair_grade 6 _)).mono (by rarith [b.dues_bid_gap, b.dues_pos])

theorem shine_uniform :
    UniformZ (ask b.r) (fun z : K × Launch K => b.brush.shine z.2) :=
  joint_mask ⟨_, b.models_shine⟩ b.fair_shine b.bid_ask

variable [IntegrationTheory] [GenericTheory]

omit [ElemTheory] in
theorem hours_look (a : Coord K) :
    b.brush.hours (b.brush.align a).2 = b.brush.hours (b.look a) := by
  by_cases he : b.look a = (b.brush.align a).2
  · rw [he]
  have go {t : K} (h : b.brush.hours t ≠ 0) : t ∈ o.f.runway :=
    o.card_mono (by karith) (b.hours_cut h)
  exact (not_ne_iff.mp (fun h => he (b.look_ok' (go h)))).trans
    (not_ne_iff.mp (fun h => he (b.look_ok (go h)))).symm

theorem fair_wash (k : K) (a : Coord K) : FairZ (bid b.r) a (b.brush.wash k) := by
  have eq : b.brush.wash k = fun y => b.brush.face k (y.1 2) (b.look y) := by
    funext y
    unfold Brush.wash Brush.face
    rw [← b.hours_look]
    rfl
  rw [eq]
  have r := ((Rooted.id.fst.apply 2).mono (o.nn _)).pair (Rooted.of_fair (b.fair_look a))
  exact (r.chainFair (b.fair_face k _)).mono
    (by rarith [b.dues_bid_gap, b.dues_pos, b.dues_top, o.step 626.4 650])

theorem wash_uniform (k : K) :
    UniformZ (ask b.r) (fun z : K × Coord K => b.brush.wash k z.2) :=
  joint_mask ⟨_, b.models_wash (.rep k)⟩ (b.fair_wash k) b.bid_ask

theorem fair_tag (i : Branch) (a : Coord K) : FairZ (bid b.r) a (b.brush.tag i) := by
  let lon := Brush.lonCenter i (A := K)
  have bump : FairZ 0 (a.1 1) (fun z => pen.bump 1.8 (z - lon)) :=
    ⟨le_rfl, hol_bump .., fun _ _ => by rw [neg_zero]; exact price_unit (bump_unit ..)⟩
  have tail := ((Rooted.id (x := a)).fst.apply 1).thenFair bump
  exact ((b.fair_wash 1 a).mul tail).mono (by rw [add_zero])

theorem tag_uniform (i : Branch) :
    UniformZ (ask b.r) (fun z : K × Coord K => b.brush.tag i z.2) :=
  joint_mask ⟨_, b.models_tag i⟩ (b.fair_tag i) b.bid_ask

omit [IntegrationTheory] [GenericTheory]

theorem hinge_uniform :
    UniformZ (ask b.r) (fun z : K × Coord K => b.brush.hinge z.2.2) :=
  joint_mask ⟨_, b.models_hinge⟩
    (fun _ => ((Rooted.id.snd.times 5000 (.ofNat _)).add (Rooted.const 0.5)).ramp)
    (by rarith [b.ask_pos])

theorem plus_uniform :
    UniformZ (ask b.r) (fun z : K × Coord K => b.brush.plus z.2.2) :=
  joint_mask ⟨_, b.models_plus⟩
    (fun _ => ((Rooted.const 3).minus (Rooted.id.snd.times 10000 (.ofNat _))).ramp)
    (by rarith [b.ask_pos])

theorem minus_uniform :
    UniformZ (ask b.r) (fun z : K × Coord K => b.brush.minus z.2.2) :=
  joint_mask ⟨_, b.models_minus⟩
    (fun _ => ((Rooted.const 3).plus (Rooted.id.snd.times 10000 (.ofNat _))).ramp)
    (by rarith [b.ask_pos])

end Bed

/-! ## The illuminated geometry

It remains to check what the stave actually shows in the ink region,
hand off to Spool optics, and to keep the sharp position bound when
passing between the two time coordinates.
-/

section
omit [Request] [Design] [Block]

theorem space_price {x : K4} (h : |AxK.srad x - 3| ≤ 0.002) :
    Price 0 (Fin.tail x) := by
  have hr : Price 0 (AxK.srad x) := price_ten (by ksolve [h])
  let w := Fin.tail x
  have hw (i) : 0 ≤ w i * w i := mul_self_nonneg _
  have eq : AxK.srad x ^ 2 = w ⬝ᵥ w :=
    K.sq_sqrt (Finset.sum_nonneg (fun i _ => hw i))
  intro i
  apply hr.of_abs_le
  rw [← sq_le_sq, eq, sq]
  exact Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => hw i) (Finset.mem_univ i)

theorem momentum {g : Background K} {z : Phase K}
    (h : Geod.vel g z 0 ≠ 0) : g z.1 *ᵥ Geod.vel g z = -z.2 := by
  have hu : IsUnit (g z.1).det := by
    by_contra hn
    apply h
    rw [Geod.vel, Matrix.nonsing_inv_apply_not_isUnit _ hn, Matrix.zero_mulVec, neg_zero]
    rfl
  rw [Geod.vel, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mulVec]

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem sharp_dif [ArcTheory] [GenericTheory]
    {f : A → B} {x : A} {p : ℝ} {c : K} (hf : HolAt f x)
    (bound : ∀ u, size u ≤ 1 → size (difZ f x u) ≤ c) (pc : Price p c)
    {v : A} {q : ℝ} (pv : Price q v) :
    Price (q+p) (difZ f x v) := by
  by_cases h : size v = 0
  · rw [Cart.size_eq_zero.mp h, difZ_dir_zero]
    exact .zero
  let u := (size v)⁻¹ • v
  have unit : size u = 1 := by
    rw [Cart.size_smul, abs_inv, abs_of_nonneg (Cart.size_nonneg _), inv_mul_cancel₀ h]
  have pu : Price p (difZ f x u) :=
    Cart.price_size.mp (pc.of_abs_le (by
      rw [abs_of_nonneg (Cart.size_nonneg _)]
      exact (bound u unit.le).trans (le_abs_self _)))
  have out := (Cart.price_size.mpr pv).smul pu
  rwa [← hf.difZ_dir_smul, smul_inv_smul₀ h] at out

end

namespace Bed

variable {o : Ground} (b : Bed o)

theorem optics_cost : o.fee 627 ≤ ask b.r := b.room.2.1.trans b.bid_ask

theorem η_room : 1000 * o.fee 627 < b.r.η := by
  rarith [o.gap 627 650, o.nn 627, b.order.bids.η]

theorem η_fee : o.fee 627 ≤ b.r.η := by
  rarith [o.nn 627, b.η_room]

theorem tiled : b.r.tiled ≠ false := by rw [b.order.bids.tiled]; decide

theorem base_fit (e : Bool) (v : K) : (b.side e v).bare.BaseFit b.r where
  hit := rfl
  origin := rfl
  window := rfl
  tau_pos := b.order.bids.tau.1
  tau := b.order.bids.tau.2
  port := b.order.bids.port.symm
  port_pos := o.positive 627
  port_small := by
    change o.f.d ^ s 627 ≤ _
    ksolve (dial := o.small) []
  port_low := (o.low 627).mono (le_min b.optics_cost
    (by rw [b.order.bids.offset]; rarith [b.η_room, o.nn 627]))
  plain h := (b.tiled h).elim
  bias _ := Price.zero

abbrev vel (e : Bool) (v : K) := o.f.lineVelAt (o.beam e) (b.G v)

theorem flight_ok [SpoolTheory] (e : Bool) (v : K) {a : Coord K} (ha : o.f.runs a) :
    o.f.Flight o.i e (b.G v) a :=
  (o.strung.usable o.i e).flight (b.season v) ha

theorem plain [CanvasTheory] (e : Bool) (v : K) :
    o.f.Plain (o.beam e) (b.G v) := o.strung.tickets.plain (b.season v)

theorem booth [CanvasTheory] (e : Bool) :
    o.f.Booth (o.beam e) b.G o.dw b.u :=
  o.strung.tickets.booth b.order.cycle b.order.drifts b.order.bids.metric b.order.width

variable [ArcTheory] [IntegrationTheory]

namespace Chart
variable {b} {a : Coord K} (ha : b.Chart a) (e : Bool) (v : K)
include ha

section
variable [GenericTheory]

theorem pos : (b.side e v).win.pos a = b.line e (v,b.brush.align a) :=
  congrArg (fun x => b.line e (v,x)) ha.tube

theorem reads : o.f.reads (o.beam e) (b.G v) ((b.side e v).win.pos a) (b.brush.align a) :=
  ⟨ha.run, (ha.pos e v).symm⟩

end

variable [ElemTheory] [SpoolTheory]

theorem tension : o.f.Tension o.i e (b.G v) b.brush.band o.dw a :=
  (o.strung.usable o.i e).tension (b.season v) b.clean ha.usingAt

theorem ready : Spool.Ready (bid b.r) (o.f.bobbins o.i e b.G b.brush.band) v a :=
  (o.strung.usable o.i e).tensionWide b.order.cycle b.clean b.room ha.usingAt
    (b.runwayHol e v _)

theorem ride :
    (b.side e v).guide.ride a = Round.rescale (b.brush.pace (a.1 2))
      (b.flight e (v,b.brush.align a)) := by
  rw [← ha.glue.align, ← ha.glue.stretch]
  exact (ha.tension e v).ray.1

theorem heading :
    (b.side e v).guide.heading a =
      b.brush.pace (a.1 2) • b.vel e v (b.brush.align a) := by
  rw [← ha.glue.align, ← ha.glue.stretch]
  exact (ha.tension e v).ray.2

theorem line : (b.side e v).guide.Z a = b.line e (v,b.brush.align a) :=
  have h := congrArg Prod.fst (ha.ride e v)
  h

theorem heading_time : 1 ≤ |(b.side e v).guide.heading a 0| := by
  have speed : 5 ≤ |b.vel e v (b.brush.align a) 0| := (b.flight_ok e v ha.run).time_vel.1
  rw [ha.heading, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (b.pace_pos _)]
  exact le_trans (show (1:K) ≤ 0.5*5 by karith)
    (mul_le_mul (b.pace_mem _).1 speed (by karith) (b.pace_pos _).le)

theorem seat_square :
    0 < (b.side e v).square a ∧ Low (ask b.r) ((b.side e v).square a) := by
  have hs : o.f.d ^ s 627 ≤ (b.side e v).square a := (ha.tension e v).optics.square
  exact ⟨(o.positive 627).trans_le hs,
    (low_of_le (o.low _) (o.positive _).le hs).mono b.optics_cost⟩

variable [GenericTheory]

theorem cotangent :
    b.G v ((b.side e v).win.pos a) *ᵥ (b.side e v).guide.heading a =
      -((b.side e v).guide.ride a).2 := by
  let z := b.flight e (v,b.brush.align a)
  have hv : 5 ≤ |Geod.vel (b.G v) z 0| := (b.flight_ok e v ha.run).time_vel.1
  rw [ha.pos, ha.heading, ha.ride, Matrix.mulVec_smul]
  change _ • (b.G v z.1 *ᵥ Geod.vel (b.G v) z) = _
  rw [momentum (abs_pos.mp (by karith [hv])), smul_neg]
  rfl

theorem close :
    ∃ c ∈ Icc (0.99 : K) 1.01,
      size (c • (b.side e v).grad a +
        b.G v ((b.side e v).win.pos a) *ᵥ (b.side e v).guide.heading a) ≤ o.f.d ^ s 624 := by
  refine ⟨b.brush.band.χ (a.1 2), b.clean.χ _, ?_⟩
  rw [ha.cotangent, ← sub_eq_add_neg]
  exact (ha.tension e v).close

end Chart

variable [ElemTheory] [SpoolTheory] [GenericTheory]

namespace Lit

variable {b} {a : Coord K} (ha : b.Lit a) (e : Bool) (v : K)
include ha

theorem agrees : (b.side e v).win.pos =ᶠ[nhdsZ a] (b.side e v).guide.Z := by
  filter_upwards [disc_mem_nhdsZ (o.fee 627)] with a' h'
  have chart := ha.through h'
  rw [chart.pos, chart.line]

theorem jointly :
    b.pos e =ᶠ[nhdsZ (v,a)] (fun z => (b.side e z.1).guide.Z z.2) := by
  filter_upwards [disc_mem_nhdsZ (o.fee 627)] with z hz
  have chart : b.Chart z.2 := ha.through (High.snd hz)
  exact (chart.pos e z.1).trans (chart.line e z.1).symm

theorem token :
    Token (bid b.r) (b.side e v).bare.shot (b.side e v).guide (b.side e v).fringe a where
  g := rfl
  tile := rfl
  u := rfl
  hit := rfl
  pos := ha.agrees e v
  guide := (ha.chart.ready e v).guide
  fringe := (ha.chart.ready e v).fringe

theorem center :
    (b.side e v).bare.shot.Center (ask b.r) b.r a ∧
      o.f.d ^ s 627 ≤ (b.side e v).bare.shot.separation a :=
  (ha.chart.tension e v).optics.calibrated (ha.token e v) rfl rfl b.optics_cost b.η_fee
    (by rw [b.order.bids.cost]; exact b.η_fee) le_rfl

theorem seat : (b.side e v).bare.Seat b.r a where
  pos := ha.agrees e v
  guide := (ha.token e v).guide
  fringe := (ha.token e v).fringe
  center := (ha.center e v).1
  time := (ExactPrice.one.2.of_abs_le
    ((abs_one (α := K)).le.trans (ha.chart.heading_time e v))).mono b.ask_pos.le
  square _ := ha.chart.seat_square e v
  space := by
    change Price 0 (Fin.tail ((b.side e v).guide.Z a))
    rw [ha.chart.line]
    exact space_price (b.flight_ok e v ha.chart.run).radius

omit [GenericTheory] in
theorem atSeat : Half.AtSeat b.r (fun w => (b.side e w).bare) v a :=
  let r := ha.chart.ready e v
  ⟨r.joint.launch, r.fringeJoint⟩

theorem gradient [LensTheory] : (b.side e v).shot.gradient a = (b.side e v).grad a := by
  have h : (b.side e v).shot.core a = (b.side e v).guide.jac a :=
    (ha.token e v).facts.core
  rw [Lens.Shot.gradient, h]
  rfl

theorem glimpse [LensTheory] :
    Green.Glimpse o.f (o.beam e) b.p (b.G v) (b.side e v) b.brush.paint a where
  depth := ha.depth
  time := o.card_mono (by karith) ha.time
  pos t ht := by
    have h : b.Chart (a.1,t) := ⟨ha.glue, o.card_mono (by karith) ht⟩
    exact ⟨h.pos e v, h.line e v⟩
  heading := ha.chart.heading e v
  head := (ha.token e v).facts.head
  gradient := ha.gradient e v
  close := ha.chart.close e v
  snag hs hc ht := hc.ne (b.canvas_one hs.ne' ht)

end Lit

theorem display [LensTheory] (v : K) :
    Display o.f o.i b.p (b.G v) b.brush.paint (gate o.f b.c) where
  pace := b.pace_mem
  switch _ a := b.switch a.2
  glimpse {e _} h := (b.visible_lit (e := e) (v := v) h).glimpse e v
  open_gate hd ht hg := b.open_gate hd ht hg

variable [CanvasTheory]

theorem pos_dif (e : Bool) (z : K × Coord K) {d : K × Coord K} (hd : Price 0 d) :
    Price (-b.r.η / 100) (difZ (b.pos e) z d) := by
  have ht := b.tube_root z
  have hr := b.tube_run z.2
  have hl : HolAt (b.line e) (b.tube z) := (b.flight_width e z.1 hr).fst.holAt
  have eq : difZ (b.pos e) z d = difZ (b.line e) (b.tube z) (difZ b.tube z d) := by
    exact hl.difZ_comp ht.holAt d
  rw [eq]
  exact (sharp_dif hl (fun _ => (b.booth e).sharp hr)
    (o.low 612.1).inv (ht.dif hd).price).mono
      (by rarith [o.step 612.1 627, b.η_room, o.nn 627])

theorem sharp (e : Bool) : Half.SharpThrough b.r (b.side e) := by
  intro v a h
  have hl := b.light_lit h
  refine ⟨fun {d} hd => ?_, ?_⟩
  · have p := b.pos_dif e (v,a) hd
    rw [difZ_congr (hl.jointly e v)] at p
    exact p
  · exact ((o.low 612).of_abs_le ((abs_of_pos (o.positive 612)).le.trans
      (hl.chart.tension e v).det)).mono
        (by rarith [o.step 612 627, b.η_room, o.nn 627])

end Bed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Garden

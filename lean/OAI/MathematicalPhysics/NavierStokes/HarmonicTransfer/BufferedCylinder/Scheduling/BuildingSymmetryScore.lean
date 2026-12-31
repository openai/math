module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Using
public import OAI.Analysis.AsymptoticField.Signature.Sig.Slots


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.BufferedCylinder.Scheduling

open Analysis.AsymptoticField Asymptotic.Wind Set
open scoped FastCol

variable [Scale] [p : Params]

section

/-!
## One trip and one return

The positive-time trip starts at root. Play the loop, then execute
three equal-duration legs: step out, step back, hop backwards to straight.
Only during that first step we ramp the effective stress, at
the two plateaus. No stress switch on the way back.

The return is simply a hop out to the root again.

Here each is made at prescribed dates, with certified observations
on its interval (still valid when placed in the complete schedule).
For endpoint symmetry what will matter is:
* all trips identical up to time translation and orientation;
* returns identical up to *affine* time and orientation.

-/

/-! ### Ramp pair within a step

The step reserves at least its first and last quarter for its endpoint
plateaus. Do the ramps on the second and seventh eighths.
-/

def marks (a d : 𝓡) : Marks where
  rise := a + d / 8
  high := a + d / 8 + d / 8
  fall := a + 3 / 4 * d
  low := a + 3 / 4 * d + d / 8
  turn := a + d

def bump (a d t : 𝓡) :=
  cramp (marks a d).rise (d / 8) t - cramp (marks a d).fall (d / 8) t

variable {a d t : 𝓡} {K : Kit} {T : Tube}

section
omit p

lemma jet_cramp {w} (wide : w ≤ ‖d‖) : JetBound (Metric.closedBall 0 w) (cramp a d) t 1 :=
  (cramp.jetNorm wide).mono_set (fun _ => mem_closedBall_zero_iff.mp)

lemma cramp_disc {p w} (hw : 0 < w) (wide : w ≤ ‖d‖) (hp : WDisc t w p) :
    Disc (fun z => cramp a d (p z)) := by
  exact (hp.bdisc_of_cjet hw ((cramp.reg a d).mono (subset_univ _))
    (fun _ _ => jet_cramp wide)).disc

lemma bump_shift (a b d t : 𝓡) : bump (a + b) d t = bump b d (-a + 1 * t) := by
  simp only [bump, cramp, marks, add_assoc, ← sub_sub, neg_add_eq_sub, one_mul]

end

namespace Long
variable (h : Long d)
include h

lemma eighth : 0 < d / 8 := div_pos h.pos (by norm_num)

lemma rise : a < (marks a d).rise := lt_add_of_pos_right a h.eighth

lemma high : (marks a d).rise < (marks a d).high := lt_add_of_pos_right _ h.eighth

lemma fall : (marks a d).high < (marks a d).fall := by
  simp only [marks]; linarith only [h.pos]

lemma low : (marks a d).fall < (marks a d).low := lt_add_of_pos_right _ h.eighth

lemma turn : (marks a d).low < a + d := by simp only [marks]; linarith only [h.pos]

lemma bounds : bump a d t ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (monotone_cstep (div_le_div_of_nonneg_right
      (sub_le_sub_left (h.high.trans h.fall).le _) h.eighth.le)),
    sub_le_self _ (cstep_nonneg _) |>.trans (cstep_le_one _)⟩

lemma rising (ht : t ≤ (marks a d).fall) : bump a d t = cramp (marks a d).rise (d / 8) t := by
  rw [bump, cramp.left h.eighth ht, sub_zero]

lemma falling (ht : (marks a d).high ≤ t) :
    bump a d t = 1 - cramp (marks a d).fall (d / 8) t := by
  unfold bump
  rw [cramp.right h.eighth (a := (marks a d).rise) ht]

lemma early (ht : t ≤ (marks a d).rise) : bump a d t = 0 := by
  rw [h.rising (ht.trans (h.high.trans h.fall).le), cramp.left h.eighth ht]

lemma late (ht : (marks a d).low ≤ t) : bump a d t = 0 := by
  rw [h.falling ((h.fall.trans h.low).le.trans ht),
    cramp.right h.eighth (a := (marks a d).fall) ht, sub_self]

lemma ramps {f b} (hb : a + d < b) (eq : EqOn f (bump a d) (Icc a b)) :
    Ramps f a b (marks a d) := by
  -- Exhibit both ramps on the slot, which continues
  -- past the turn (end of step).
  have start := (h.rise (a := a)).le
  have left := start.trans h.high.le
  have left' := left.trans h.fall.le
  have stop := h.turn.le.trans hb.le
  have right := h.low.le.trans stop
  have right' := h.fall.le.trans right
  refine ⟨h.rise, h.high, h.fall, h.low, h.turn, hb, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ht => (eq (Icc_subset_Icc le_rfl (h.high.le.trans right') ht)).trans (h.early ht.2)
  · exact fun ht => (eq (Icc_subset_Icc left right ht)).trans
      ((h.rising ht.2).trans (cramp.right h.eighth ht.1))
  · exact fun ht => (eq (Icc_subset_Icc (left'.trans h.low.le) le_rfl ht)).trans (h.late ht.1)
  · intro x hx y hy e
    rw [eq (Icc_subset_Icc start right' hx), eq (Icc_subset_Icc start right' hy),
      h.rising (hx.2.trans h.fall.le), h.rising (hy.2.trans h.fall.le)]
    exact cramp.monotone h.eighth.le e
  · intro x hx y hy e
    rw [eq (Icc_subset_Icc left' stop hx), eq (Icc_subset_Icc left' stop hy),
      h.falling (h.fall.le.trans hx.1), h.falling (h.fall.le.trans hy.1)]
    exact sub_le_sub_left (cramp.monotone h.eighth.le e) _

variable [FarApart]

lemma gap : schedWidth ≤ ‖d / 8‖ := by trop [h.wide]

lemma rise_gap : schedWidth ≤ ‖(marks a d).rise - a‖ := by
  simpa only [marks, add_sub_cancel_left] using h.gap

lemma turn_gap : schedWidth ≤ ‖a + d - (marks a d).low‖ := by
  rw [show a + d - (marks a d).low = d / 8 by simp only [marks]; ring]
  exact h.gap

lemma before (ht : Fringe schedWidth t a) : bump a d t = 0 :=
  h.early (ht.upper h.rise h.rise_gap).le

lemma after (ht : Fringe schedWidth (a + d) t) : bump a d t = 0 :=
  h.late (ht.lower h.turn h.turn_gap).le

lemma watch {M : Motif} {g b} (k : K.Nice T) (hb : a + d < b)
    (eq : EqOn M.dip (bump a d) (Icc a b))
    (step : ∀ δ ∈ phases, ∀ t ∈ Icc a (a + d), (M.play δ).Same ((fit K.step a d).conj g) t) :
    Watch K M a b g (marks a d) := by
  have e : (marks a d).turn - a = d := add_sub_cancel_left ..
  refine ⟨h.ramps hb eq, ?_, ?_, ?_, h.rise_gap, h.turn_gap⟩
  · rw [e]
    exact fun hd ht => step _ hd _ ht
  · rw [e]
    intro t ht
    refine fit_rest (k.step_start ?_)
    rw [div_le_iff₀ h.pos, sub_le_iff_le_add']
    exact ht.2.trans_eq (by simp only [marks]; ring)
  · rw [e]
    intro t ht
    refine fit_rest (k.step_end ?_)
    rw [le_div_iff₀ h.pos, le_sub_iff_add_le']
    exact ht.1

end Long

/-! ### Trip construction -/

/-- The excursion after the loop begins at this date. -/
def mid (K : Kit) (a) := a + loopScale * K.dur

/-- Allot equal time to each leg of the excursion. -/
def slice (K : Kit) (u : 𝓡) := (u - loopScale * K.dur) / 3

/-- Last two legs, after the turn. -/
def headHome (K : Kit) (a d : 𝓡) :=
  Play.cut (a + d)
    (fit K.step (a + d) (-d))
    (fit K.hop (a + d + d) (-d))

def excursion (K : Kit) (a d : 𝓡) :=
  Play.cut (a + d)
    (fit K.step a d)
    (headHome K (a + d) d)

/-- Complete trip, beginning at `a` and of duration `u`. -/
def trip (K : Kit) (a u : 𝓡) : Motif where
  play δ :=
    Play.cut (mid K a)
      (fit (K.loop δ) a loopScale)
      (excursion K (mid K a) (slice K u))
  dip := bump (mid K a) (slice K u)

/-- All trips identical after translation. -/
lemma trip_shift (K : Kit) (a u) :
    trip K a u = affine (trip K 0 u) (-a) 1 := by
  simp only [trip, affine, mid, excursion, headHome, zero_add, shift_cut, shift_fit,
    add_zero, add_assoc]
  rw [show bump (a + loopScale * K.dur) (slice K u) = _ from funext (bump_shift _ _ _)]

def tripMarks (K : Kit) (a u) := marks (mid K a) (slice K u)

lemma mid_start (K : Kit) : mid K K.start = K.park := sub_add_cancel ..

variable {u : 𝓡}

lemma Long.slice_long (h : Long u) (k : K.Timing) : Long (slice K u) := by
  have q : ‖loopScale * K.dur‖ < ‖u‖ := by rw [norm_mul, k.norm, mul_one]; exact h.large
  have e : ‖slice K u‖ = ‖u‖ := by unfold slice; trop [q]
  exact ⟨div_pos (sub_pos.mpr (col_lt h.pos.le q)) (by norm_num),
    e.symm ▸ h.large, e.le.trans h.small⟩

lemma finish_trip : mid K a + slice K u + slice K u + slice K u = a + u := by
  unfold mid slice
  ring

section
variable [FarApart] [Play.Laws]

variable (k : K.Nice T)
include k

lemma leg_home (h : Long d) (a) : Leg T a (a + d + d) K.top id (fun _ => headHome K a d) :=
  (h.reverse k.step k.step_start k.step_end _).concat
    (h.reverse k.hop k.hop_start k.hop_end _)

lemma leg_step (h : Long d) (a) : Leg T a (a + d) K.root K.top (fun _ => fit K.step a d) :=
  h.forward k.step k.step_start k.step_end _

lemma loop_leg (a) :
    Leg T a (mid K a) K.root K.root (fun δ => fit (K.loop δ) a loopScale) where
  lt := lt_add_of_pos_right a (mul_pos loopScale_pos k.pos)
  arena := arena_fit k.loop _ le_rfl
  start := by
    intro δ t hd ht
    refine fit_rest (k.loop_start hd ?_)
    rcases ht with ht | ht
    · exact .inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) loopScale_pos.le)
    · right
      rw [sub_zero, norm_div, div_lt_iff₀ (norm_pos_iff.mpr loopScale_pos.ne')]
      exact ht.trans_le schedWidth_le
  stop := by
    intro δ t hd ht
    refine fit_rest (k.loop_end hd ?_)
    rcases Fringe.rev.mp ht with ht | ht
    · left
      rw [le_div_iff₀ loopScale_pos, mul_comm, le_sub_iff_add_le']
      exact ht
    · exact .ball' (near_of_date loopScale_pos.ne' schedWidth_le ht)

variable (h : Long u)
include h

lemma leg_excursion (a) :
    Leg T (mid K a) (a + u) K.root id (fun _ => excursion K (mid K a) (slice K u)) := by
  rw [← finish_trip (K := K)]
  have d := h.slice_long k.toTiming
  exact (leg_step k d _).concat (leg_home k d _)

lemma turn_lt : mid K a + slice K u < a + u := by
  rw [← finish_trip (K := K) (a := a) (u := u)]
  exact (leg_home k (h.slice_long k.toTiming) _).lt

lemma leg_trip (a) : Leg T a (a + u) K.root id (trip K a u).play :=
  (loop_leg k a).concat (leg_excursion k h a)

lemma good_trip (a) : (trip K a u).Good T schedWidth where
  ready := k.ready
  arena := (leg_trip k h a).arena
  bounds _ := (h.slice_long k.toTiming).bounds
  ni := (cramp.reg _ _).ni.sub (cramp.reg _ _).ni
  disc := by
    have g := (h.slice_long k.toTiming).gap
    exact fun {_ _} hp =>
      (cramp_disc width_sched_pos g hp).sub (cramp_disc width_sched_pos g hp)

lemma rest_trip_start (ht : Fringe schedWidth t a) : (trip K a u).Rest t K.root where
  dip := (h.slice_long k.toTiming).before (ht.trans_le (loop_leg k a).lt.le)
  play := fun hd => (leg_trip k h a).start hd ht

lemma rest_trip_stop (ht : Fringe schedWidth (a + u) t) : (trip K a u).Rest t id where
  dip := (h.slice_long k.toTiming).after (ht.of_le (turn_lt k h).le)
  play := fun hd => (leg_trip k h a).stop hd ht

lemma loop_trip {δ} (hd : δ ∈ phases) (ht : Fringe schedWidth t (mid K a)) :
    ((trip K a u).play δ).Same (fit (K.loop δ) a loopScale) t :=
  (loop_leg k a).left (leg_excursion k h a) hd ht

lemma rest_trip_mid (ht : ‖t - mid K a‖ < schedWidth) : (trip K a u).Rest t K.root where
  dip := (h.slice_long k.toTiming).before (.inr ht)
  play := fun hd => (loop_trip k h hd (.inr ht)).rest ((loop_leg k a).stop hd (.ball' ht))

/-- Exhibit a trip in any schedule playing it on this slot. -/
lemma row_trip {M : Motif} {g}
    (eq : ∀ t ∈ Icc a (a + u), Same M (orient (trip K a u) g) t) :
    Row K M a (a + u) (mid K a) g (tripMarks K a u) := by
  have l := loop_leg k a
  have r := leg_excursion k h a
  have d := h.slice_long k.toTiming
  have turn := turn_lt (a := a) k h
  have e₁ := fun t ht => eq t (Icc_subset_Icc le_rfl r.lt.le ht)
  have e₂ := fun t ht => eq t (Icc_subset_Icc l.lt.le le_rfl ht)
  have p₂ : ∀ δ ∈ phases, ∀ t ∈ Icc (mid K a) (a + u),
      (M.play δ).Same ((excursion K (mid K a) (slice K u)).conj g) t :=
    fun _ hd t ht => ((e₂ t ht).play hd).trans (same_conj (l.right r hd (.inl ht.1)) g)
  refine ⟨r.lt, ⟨rfl, l.lt, ?_, ?_⟩, d.watch k turn (fun t ht => (e₂ t ht).dip) ?_, ?_⟩
  · exact fun {t} ht => (e₁ t ht).dip.trans (d.before (.le ht.2))
  · intro δ t hd ht
    exact ((e₁ t ht).play hd).trans (same_conj (loop_trip k h hd (.le ht.2)) g)
  · intro δ hd t ht
    exact (p₂ δ hd t (Icc_subset_Icc le_rfl turn.le ht)).trans
      (same_conj ((leg_step k d _).left (leg_home k d _) hd (.inl ht.2)) g)
  · exact fun δ hd t ht => (p₂ δ hd t ht).trans (p₂ _ zero_phase _ ht).symm

end

/-! ### Return construction -/

/-- Prototype for a return. -/
def hop (K : Kit) := bare (fun _ => K.hop)

def juncture (K : Kit) (a d : 𝓡) := affine (hop K) (-a / d) d⁻¹

omit p in
lemma plain_juncture {M : Motif} {g b}
    (e : ∀ t ∈ Icc a b, Same M (orient (juncture K a d) g) t) : Plain M a b where
  dip := fun ht => (e _ ht).dip
  fixed := fun _ hd _ ht => ((e _ ht).play hd).trans ((e _ ht).play zero_phase).symm

variable (k : K.Nice T)
include k

lemma good_hop : (hop K).Good T legWidth := good_bare k.ready k.hop

variable [FarApart] [Play.Laws]

lemma leg_juncture (h : Long d) (a) : Leg T a (a + d) id K.root (juncture K a d).play :=
  h.forward k.hop k.hop_start k.hop_end a

lemma good_juncture (h : Long d) (a) : (juncture K a d).Good T schedWidth :=
  good_bare k.ready (leg_juncture k h a).arena

lemma rest_juncture_start (h : Long d) (ht : Fringe schedWidth t a) :
    (juncture K a d).Rest t id :=
  ⟨rfl, fun hd => (leg_juncture k h a).start hd ht⟩

lemma rest_juncture_stop (h : Long d) (ht : Fringe schedWidth (a + d) t) :
    (juncture K a d).Rest t K.root :=
  ⟨rfl, fun hd => (leg_juncture k h a).stop hd ht⟩

end

/-! ## Score -/

/-- Booking inputs with suitable symmetrization schedule already chosen. -/
structure Score where
  K : Kit
  timing : K.Timing
  s : Sig.Schedule
  slots : Sig.Slots s
  expense : ‖loopScale‖ < ‖s.n‖⁻¹
  bound : ‖s.n‖ < dn 0.001
  symm : s.symm

lemma score_exists [FarApart] [Sig.SymTheory] {K : Kit} (k : K.Timing) :
    ∃ p : Score, p.K = K := by
  have r : 1 < min ‖loopScale‖⁻¹ (dn 0.001) := lt_min (by trop [norm_loopScale]) (by trop [])
  obtain ⟨R, r₁, r₂⟩ := exists_between r
  obtain ⟨s, c, h⟩ := Sig.exists_schedule r₁
  obtain ⟨l⟩ := Sig.slots s
  obtain ⟨a, b⟩ := lt_min_iff.mp (c.trans_lt r₂)
  exact ⟨⟨K, k, s, l, by trop [s.norm_n, a], b, h⟩, rfl⟩

namespace Score

variable (S : Score)

/-- Transport normalized time to actual date. -/
def slope := S.K.start - tEnd

def date (t : 𝓡) := tEnd + t * S.slope

abbrev n := S.slots.T.n

/-- Number slots chronologically in the booked timeline, but backwards
from straight in the symmetrization schedule. This converts (both ways). -/
def idx (i : Hyper ℕ) := S.n - (i + 1)

lemma slope_neg : S.slope < 0 := sub_neg.mpr (lt_straight (start_near S.timing))

lemma slope_norm : ‖S.slope‖ = 1 := (norm_sub_rev ..).trans (norm_left (start_near S.timing))

lemma date_anti : StrictAnti S.date := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_neg_right h S.slope_neg) _

lemma date_zero : S.date 0 = tEnd := by rw [date, zero_mul, add_zero]
lemma date_one : S.date 1 = S.K.start := by rw [date, one_mul, slope, add_sub_cancel]

lemma date_map : MapsTo S.date (Icc 0 1) dates := by
  intro t ht
  exact short_dates.conn.out (S.date_one ▸ start_mem S.timing)
    (S.date_zero ▸ straight_date) ⟨S.date_anti.antitone ht.2, S.date_anti.antitone ht.1⟩

variable {i : Hyper ℕ}

lemma idx_lt (h : i < S.n) : S.idx i < S.n := by transfer k [h]; omega

lemma idx_inv (h : i < S.n) : S.idx (S.idx i) = i := by transfer k [h]; omega

lemma idx_add (h : i < S.n) : S.idx i + 1 = S.n - i := by transfer k [h]; omega

lemma ni_idx : NearlyInternal S.idx := by unfold idx; ni_hyper

/-- Chronological timeline. -/
def A : Timeline where
  n := S.n
  t i := S.date (S.slots.T.t (S.n - i))
  pos := S.slots.T.pos
  ni := by
    have d : NearlyInternal S.date := (NearlyInternalOn.const _).add
      (NearlyInternalOn.id.mul (.const _))
    have r : NearlyInternal (fun i => S.n - i) := by ni_hyper
    refine d.after (S.slots.T.ni.comp (r.mono (subset_univ _)) ?_)
    intro i _
    change S.n - i ≤ S.n
    exact tsub_le_self
  step i hi := S.date_anti (by
    rw [← S.idx_add hi]
    exact S.slots.T.step _ (S.idx_lt hi))

lemma start : S.A.t 0 = S.K.start := by
  change S.date (S.slots.T.t (S.n - 0)) = _
  rw [tsub_zero _,
    show S.slots.T.t S.n = 1 from S.slots.stop, S.date_one]

lemma stop : S.A.stop = tEnd := by
  change S.date (S.slots.T.t (S.n - S.n)) = _
  rw [tsub_self,
    show S.slots.T.t 0 = 0 from S.slots.start, S.date_zero]

lemma span : S.A.span ⊆ dates := by
  rw [Timeline.span, Timeline.start, S.start, S.stop]
  exact short_dates.conn.out (start_mem S.timing) straight_date

lemma left (hi : i < S.n) :
    S.A.t i = S.date (S.slots.T.t (S.idx i + 1)) := by rw [S.idx_add hi]; rfl

lemma dur (hi : i < S.n) :
    S.A.dur i = -S.slope * S.slots.T.dur (S.idx i) := by
  rw [Timeline.dur, S.left hi]
  change S.date (S.slots.T.t (S.idx i)) - _ = _
  unfold date Timeline.dur
  ring

lemma stamp (hi : i < S.n) (t) :
    S.date (S.slots.T.stamp (S.idx i) t) = S.A.stamp i (1 - t) := by
  rw [Timeline.stamp, Timeline.stamp, S.left hi, S.dur hi]
  unfold date Timeline.dur
  ring

lemma long (hi : i < S.n) : Long (S.A.dur i) := by
  have e : ‖S.A.dur i‖ = ‖S.s.n‖⁻¹ := by
    rw [S.dur hi, norm_mul, norm_neg, S.slope_norm, one_mul, S.slots.norm (S.idx_lt hi)]
  exact ⟨S.A.dur_pos hi, e.symm ▸ S.expense, e.le.trans (inv_lt_one_of_one_lt₀ S.s.norm_n).le⟩

lemma fits [FarApart] : S.A.Fits schedWidth := ⟨width_sched_pos, fun _ hi => (S.long hi).wide⟩

/-- Chronological slot labels. -/
def side (i) := S.slots.side (S.idx i)
/-- Orientation. -/
def g (i) := S.s.g (S.slots.pair (S.idx i))

/-- Trip duration. -/
def u := -S.slope * S.s.L⁻¹

lemma ni_side : NearlyInternalOn S.side (Iio S.n) :=
  S.slots.ni_side.comp (S.ni_idx.mono (subset_univ _)) (fun _ hi => S.idx_lt hi)

lemma ni_g : NearlyInternalOn S.g (Iio S.n) :=
  (S.s.ni_g.comp S.slots.ni_pair (fun _ hi => S.slots.mem hi)).comp
    (S.ni_idx.mono (subset_univ _)) (fun _ hi => S.idx_lt hi)

lemma at_start : S.side 0 = false ∧ S.g 0 = 1 := by
  have e := S.slots.last (j := S.idx 0) ((S.idx_add S.A.pos).trans (tsub_zero _))
  exact ⟨e.2, by rw [g, e.1, S.s.g_last]⟩

lemma at_end (h : i + 1 = S.n) : S.side i = false := by
  rw [side, idx, h, tsub_self]
  exact S.slots.first.2

/-- At the root→root seam, same orientation. At straight→straight, free. -/
lemma follows (hi : i + 1 < S.n) :
    (S.side i = false ∧ S.side (i + 1) = true) ∨
    (S.side i = true ∧ S.side (i + 1) = false ∧ S.g i = S.g (i + 1)) := by
  have e : S.idx (i + 1) + 1 = S.idx i := S.idx_add hi
  have f := S.slots.follows (j := S.idx (i + 1))
    (e.trans_lt (S.idx_lt ((lt_add_one _).trans hi)))
  rw [e] at f
  exact f.elim (fun h => .inr ⟨h.2.1, h.1, congrArg S.s.g h.2.2⟩) (fun h => .inl ⟨h.2.1, h.1⟩)

lemma dur_trip (hi : i < S.n) (e : S.side i = false) : S.A.dur i = S.u := by
  have stamp := S.slots.leg1 (S.idx_lt hi) e
  rw [S.dur hi, Timeline.dur, ← Timeline.stamp_one, ← S.slots.T.stamp_zero (S.idx i),
    stamp, stamp, one_mul, zero_mul, add_zero, add_sub_cancel_left, u]

lemma long_trip : Long S.u :=
  S.dur_trip S.A.pos S.at_start.1 ▸ S.long S.A.pos

lemma end_trip (hi : i < S.n) (e : S.side i = false) : S.A.t i + S.u = S.A.t (i + 1) := by
  rw [← S.dur_trip hi e, Timeline.dur, add_sub_cancel]

lemma end_slot (i) : S.A.t i + S.A.dur i = S.A.t (i + 1) := add_sub_cancel ..

/-! ## Realization

In particular we check joint near-internality even as the slot index varies:
reindexing and affine transforms of fixed motifs.
-/

/-- Play this on its slot. -/
def part (i : Hyper ℕ) : Motif :=
  orient (if S.side i then juncture S.K (S.A.t i) (S.A.dur i)
    else trip S.K (S.A.t i) S.u) (S.g i)

def M := splice S.A S.part

def booking : Booking where
  M := S.M
  A := S.A
  first := tripMarks S.K S.K.start S.u

lemma part_trip (e : S.side i = false) :
    S.part i = orient (trip S.K (S.A.t i) S.u) (S.g i) := by simp [part, e]

lemma part_return (e : S.side i = true) :
    S.part i = orient (juncture S.K (S.A.t i) (S.A.dur i)) (S.g i) := by simp [part, e]

variable [FarApart] [DynamicAPI] [Play.Laws] {t : 𝓡} {T : Tube} (k : S.K.Nice T)
include k

lemma good_part (hi : i < S.n) : (S.part i).Good T schedWidth := by
  apply orient_good
  split
  · exact good_juncture k (S.long hi) _
  · exact good_trip k S.long_trip _

omit [DynamicAPI] in
lemma family : Family S.part (Iio S.n) := by
  refine Family.oriented (family_select (P := fun b i => if b then
    juncture S.K (S.A.t i) (S.A.dur i) else trip S.K (S.A.t i) S.u) S.ni_side ?_) S.ni_g
  have a := (S.A.ni.mono Iio_subset_Iic_self).neg
  rintro (_ | _)
  · change Family (fun i => trip S.K (S.A.t i) S.u) _
    rw [show (fun i => trip S.K (S.A.t i) S.u) =
      (fun i => affine (trip S.K 0 S.u) (-S.A.t i) 1) from funext fun i => trip_shift ..]
    exact (family_const (good_trip k S.long_trip 0)).affine_time a (.const 1)
  · have pos : ∀ i ∈ Iio S.n, S.A.dur i ≠ 0 := fun _ hi => (S.long hi).pos.ne'
    exact (family_const (good_hop k)).affine_time (a.div S.A.niOn_dur pos) (S.A.niOn_dur.inv pos)

omit [DynamicAPI] in
lemma stop_part_trip (hi : i < S.n) (e : S.side i = false)
    (ht : Fringe schedWidth (S.A.t (i + 1)) t) : (S.part i).Rest t id := by
  rw [S.part_trip e]
  rw [← S.end_trip hi e] at ht
  exact orient_rest_id (rest_trip_stop k S.long_trip ht) _

lemma sequence : Sequence T S.A S.part where
  fits := S.fits
  good := S.good_part k
  family := S.family k
  seam := by
    intro i hi t ht
    have hj : i < S.A.n := (lt_add_one _).trans hi
    rcases S.follows hi with ⟨l, r⟩ | ⟨l, r, e⟩
    · refine same_of_rest (S.good_part k hj) (S.good_part k hi)
        (S.stop_part_trip k hj l (.ball' ht)) ?_
      rw [S.part_return r]
      exact orient_rest_id (rest_juncture_start k (S.long hi) (.inr ht)) _
    · have after := orient_rest (rest_trip_start k S.long_trip (.inr ht)) (S.g (i + 1))
      rw [← S.part_trip r] at after
      refine same_of_rest (S.good_part k hj) (S.good_part k hi) ?_ after
      rw [S.part_return l, e]
      exact orient_rest (rest_juncture_stop k (S.long hj) (by rw [S.end_slot]; exact .ball' ht)) _

lemma good : S.M.Good T schedWidth := (S.sequence k).good_splice

lemma agree (hi : i < S.n) (ht : t ∈ S.A.seg i) :
    Same S.M (S.part i) t :=
  (S.sequence k).agree hi (subset_thicken width_sched_pos (S.A.seg_row ht))

lemma row (hi : i < S.n) (e : S.side i = false) :
    Row S.K S.M (S.A.t i) (S.A.t (i + 1)) (mid S.K (S.A.t i))
      (S.g i) (tripMarks S.K (S.A.t i) S.u) := by
  rw [← S.end_trip hi e]
  apply row_trip k S.long_trip
  rw [S.end_trip hi e, ← S.part_trip e]
  exact fun _ => S.agree k hi

lemma plain (hi : i < S.n) (e : S.side i = true) :
    Plain S.M (S.A.t i) (S.A.t (i + 1)) :=
  plain_juncture fun _ ht =>
    S.part_return e ▸ S.agree k hi ht

lemma first : Row S.K S.M S.K.start (S.A.t 1) S.K.park 1 S.booking.first := by
  have h := S.row k S.A.pos S.at_start.1
  rw [S.start, zero_add, S.at_start.2, mid_start] at h
  exact h

lemma early (ht : Fringe schedWidth t S.K.park) : Same S.M (trip S.K S.K.start S.u) t := by
  have l := ht.trans_le (S.first k).lt.le
  have m : Iic (S.A.t 1) ⊆ S.A.row 0 := fun _ ht =>
    ⟨fun e => (lt_irrefl _ e).elim, fun _ => by rw [zero_add]; exact ht⟩
  have a := (S.sequence k).agree S.A.pos (thicken_set_mono m (onLeft l width_sched_pos))
  rw [S.part_trip S.at_start.1, S.at_start.2, orient_one, S.start] at a
  exact a

lemma before (ht : Fringe schedWidth t S.K.start) : S.M.Rest t S.K.root :=
  (S.early k (ht.trans_le (S.first k).visit.order.le)).rest (rest_trip_start k S.long_trip ht)

lemma park (ht : ‖t - S.K.park‖ < schedWidth) : S.M.Rest t S.K.root :=
  (S.early k (.inr ht)).rest (rest_trip_mid k S.long_trip (by rwa [mid_start]))

lemma after (ht : Fringe schedWidth tEnd t) : S.M.Rest t id := by
  rw [← S.stop] at ht
  have m : Ici S.A.stop ⊆ S.A.row S.A.last := fun _ h => S.A.row_right_of_ge h
  refine ((S.sequence k).agree S.A.last_lt (thicken_set_mono m (onRight ht width_sched_pos))).rest
    (S.stop_part_trip k S.A.last_lt (S.at_end S.A.last_add) ?_)
  rw [S.A.last_add]
  exact ht

end Score

/-!
## Replay proof

Pull the booked drive back to unit time *running backwards*. To invoke
symmetrization we need fixed prototype drives which this one replays.
These are the trip and the hop, also run backwards.

There are two different clocks here. Command speeds are adjusted with
all time changes, including for returns of slightly variable duration.
But the intrinsic dynamics runs in unmodified positive chronological time.
When invoking symmetrization, its clock gets the global signed factor,
not scaled by slot duration.

-/

open Motif.Good

namespace Score
variable (S : Score) {d : Dial} {T : Tube}

def globalDrive (d : Dial) :=
  (S.M.drive d).affine tEnd S.slope

/-- Replay a motif from time x toward time zero, with global signed clock. -/
def backwards (M : Motif) (x : 𝓡) (d : Dial) : Drive :=
  { (M.drive d).affine x (-x) with clock := fun _ => S.slope * d.clock }

lemma backwards_good [DriveAPI] {M : Motif} {w} (g : M.Good T w)
    {x} (hx : ‖x‖ ≤ 1) (hd : d.OK) : (S.backwards M x d).Good T (Icc 0 1) := by
  have h := good_affine (a := x) (l := Icc 0 1)
    (g.good_drive hd univ) (mapsTo_univ ..) ((norm_neg x).trans_le hx)
  exact ⟨h.good, h.family, .const _, fun _ => um_mul_left S.slope_norm.le hd.clock⟩

/-- The drive sees just the forward map and dip of what's played. -/
lemma match_of_same {t g M a b x y}
    (h : Same S.M (orient (affine M a b) g) (S.date t))
    (e : a + b * S.date t = x + y * (-x)) :
    (S.globalDrive d).Match T t ((S.backwards M x d).orient g) y where
  pos := by
    intro z hz
    change (S.M.play z.1).f (S.date t) z.2 = g.act ((M.play z.1).f (x + y * (-x)) (g⁻¹.act z.2))
    rw [(h.play hz.1).f]
    change (((affine M a b).play z.1).conj g).f _ _ = _
    rw [Play.conj_f, ← e]
    rfl
  stress := by
    change d.base - S.M.dip (S.date t) * d.cut = d.base - M.dip (x + y * (-x)) * d.cut
    rw [h.dip, ← e]
    rfl
  clock := rfl

variable [FarApart] [DynamicAPI] [Play.Laws]
variable (k : S.K.Nice T) {i : Hyper ℕ} {t : 𝓡}
include k

lemma slot_agree (hi : i < S.n) (ht : t ∈ Icc 0 1) :
    Same S.M (S.part i) (S.date (S.slots.T.stamp (S.idx i) t)) := by
  rw [S.stamp hi]
  exact S.agree k hi (S.A.stamp_mem hi
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)

lemma slot_trip (hi : i < S.n) (e : S.side i = false) (ht : t ∈ Icc 0 1) :
    (S.globalDrive d).Match T (S.slots.T.stamp (S.idx i) t)
      ((S.backwards (trip S.K 0 S.u) S.u d).orient (S.g i)) t := by
  have a := S.slot_agree k hi ht
  rw [S.part_trip e, trip_shift] at a
  apply S.match_of_same a
  rw [S.stamp hi, Timeline.stamp, S.dur_trip hi e]
  ring

lemma slot_return (hi : i < S.n) (e : S.side i = true) (ht : t ∈ Icc 0 1) :
    (S.globalDrive d).Match T (S.slots.T.stamp (S.idx i) t)
      ((S.backwards (hop S.K) 1 d).orient (S.g i)) t := by
  have a := S.slot_agree k hi ht
  rw [S.part_return e, juncture] at a
  apply S.match_of_same a
  rw [S.stamp hi, Timeline.stamp, arg, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (S.long hi).pos.ne', mul_neg_one]
  rfl

lemma replays :
    Replays T S.s (S.backwards (trip S.K 0 S.u) S.u d)
      (S.backwards (hop S.K) 1 d) (S.globalDrive d) where
  first := by
    intro p hp t ht
    obtain ⟨i, hi, rfl, e⟩ := S.slots.has1 p hp
    have h := S.slot_trip (d := d) k (S.idx_lt hi) (by rwa [side, S.idx_inv hi]) ht
    rwa [g, S.idx_inv hi, S.slots.leg1 hi e] at h
  second := by
    intro p hp ne t ht
    obtain ⟨i, hi, rfl, e⟩ := S.slots.has2 p hp ne
    have h := S.slot_return (d := d) k (S.idx_lt hi) (by rwa [side, S.idx_inv hi]) ht
    rwa [g, S.idx_inv hi, (S.slots.leg2 hi e).2] at h

variable [DriveAPI]

lemma endpoint (hd : d.OK) {s : Straight} (hs : s.Good T) (g : O2) :
    EqOn ((S.M.run d T s S.K.start).orient g) (S.M.run d T s S.K.start) T.dom := by
  have good := S.good k
  rw [← S.date_one]
  refine symmetric_finish S.symm S.bound ?_ ?_ ?_ (S.replays (d := d) k)
    (s := s) (X := fun t => S.M.run d T s (S.date t)) ?_ g ?_
  · exact good_affine (good_drive good hd dates) S.date_map S.slope_norm.le
  · exact S.backwards_good (good_trip k S.long_trip 0) S.long_trip.small hd
  · exact S.backwards_good (good_hop k) (by simp) hd
  · exact tracks_affine (good.tracks hd hs) S.date_map
  · rw [S.date_zero]
    exact straight_symm good hd hs g

lemma certified : S.booking.Good S.K T where
  nice := k
  good := S.good k
  start := S.start
  stop := S.stop
  span := S.span
  rows := by
    intro i hi
    cases e : S.side i
    · exact .inr ⟨_, _, _, S.row k hi e⟩
    · exact .inl (S.plain k hi e)
  first := S.first k
  before := S.before k
  park := S.park k
  after := S.after k
  symm := S.endpoint k

end Score

/-- Make a shallow booking. If supplied good tube data, it will have the
required geometry and yield endpoint symmetry. Crucially, the booking itself
is fixed without these data. -/
lemma assemble [FarApart] [Play.Laws] [DriveAPI] [DynamicAPI]
    [Sig.SymTheory] {K : Kit} (h : K.Timing) :
    ∃ B : Booking, ∀ T, K.Nice T → B.Good K T := by
  obtain ⟨S, rfl⟩ := score_exists h
  exact ⟨S.booking, fun _ h => S.certified h⟩

end HarmonicTransfer.BufferedCylinder.Scheduling

end

end OAI.MathematicalPhysics.NavierStokes

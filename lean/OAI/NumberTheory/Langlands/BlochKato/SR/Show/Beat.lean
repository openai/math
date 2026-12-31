module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Bus
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import Mathlib.Analysis.Convex.Deriv

/-!
# Single-meter beats

The response to heating a single meter for a single gauge.
Total readings inherit derivatives. Compare responses with secants,
with costs to change the pre-meter point.

Here we phrase as hypotheses some local facts about meter motions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open EN Lab Cal _root_.MeasureTheory Filter
open scoped Topology GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}


abbrev Gauge (T : Screen B S) := Meter T.top
abbrev atLog {T : Screen B S} (M : Gauge T) (r : ℝ) : Gauge T := { M with r := r }
abbrev warmBy {T : Screen B S} (M : Gauge T) (h : ℝ) := atLog M (M.r-h)

abbrev dial (u : T.Rep a) (M : Gauge T) :
    TrackState T (fun i => (T.plus i a).lab) :=
  fun i => T.meter i (u i) M

lemma warm_zero (M : Gauge T) : warmBy M 0 = M := by simp [warmBy, atLog]

/-- Distance data for meter heat. -/
structure Measured (T : Screen B S) : Prop where
  flat_bound {a : T.R} (r : Render a) (u : T.Rep a) (x : r.V) :
    ∃ d, ∀ᶠ i in T.U.f, dist (r.ins i (u i) 0) (r.ins i (u i) x.ofLp) ≤ d
  dial_dist {a : T.R} {u v : T.Rep a} {d} (sep : Apart T u v d) (M : Gauge T) r s :
    Apart T (dial u (atLog M r)) (dial v (atLog M s)) (√(d^2+(s-r)^2))


lemma apart_self {Y} (x : TrackState T Y) : Apart T x x 0 := by simp [Apart]

lemma apart_flip {Y} {x y : TrackState T Y} {d} (sep : Apart T x y d) :
    Apart T y x d := sep.congr fun _ => dist_comm ..

lemma Measured.warm (h : Measured T) (u : T.Rep a) (M : Gauge T) (x : ℝ) :
    Apart T (dial u M) (dial u (warmBy M x)) |x| := by
  simpa [Real.sqrt_sq_eq_abs] using h.dial_dist (apart_self u) M M.r (M.r-x)

lemma Measured.base (h : Measured T) {u v : T.Rep a} {d} (sep : Apart T u v d) (M : Gauge T) :
    Apart T (dial u M) (dial v M) d := by
  have hd : 0 ≤ d := ge_of_tendsto' sep fun _ => dist_nonneg
  simpa [Real.sqrt_sq hd] using h.dial_dist sep M M.r M.r

namespace Bus
variable {A : Venue T} (b : Bus A)

def beat (t : Paint T a b.Ω) (w : b.Spot) (u : T.Rep a) (M : Gauge T) : ℝ :=
  deriv (fun x => b.heard t w (dial u M) (dial u (warmBy M x))) 0


structure Regular : Prop extends b.Good where
  metric : Measured T
  peel {a : T.R} (r : Render a) (d : r.Tag) {t : Paint T a b.Ω}
    (tt : Tour T t) i y x z :
    b.J (expand t r d) i (r.ins i y x) z =
    b.J t i (T.meter i y (warmBy (r.meter d) (x d))) z
  play {a : T.R} {t : Paint T a b.Ω} {c} (tt : Badge t c)
    (w : b.Spot) (u : T.Rep a) (M : Gauge T) (x : ℝ) :
    let f := fun s => b.heard t w (dial u M) (dial u (warmBy M (s*x)))
    ConcaveOn ℝ Set.univ f ∧ HasDerivAt f (b.beat t w u M * x) 0

variable {b}

namespace Good
variable (g : b.Good)
  {Y} {t : b.Probe Y} (tt : Tour T t) (w : b.Spot)
  {x y z : TrackState T Y} {d e}
include g tt


lemma heard_add (p : Apart T x y d) (q : Apart T y z e) :
    b.heard t w x z = b.heard t w x y + b.heard t w y z :=
  w.eval_eq (((g.heard tt p w).add (g.heard tt q w)).congr (fun _ => by
    simp only [Bus.strike]; ring))

lemma heard_self (x : TrackState T Y) : b.heard t w x x = 0 := by
  have p := apart_self x
  linarith only [g.heard_add tt w p p]

lemma heard_neg (p : Apart T x y d) :
    b.heard t w y x = -b.heard t w x y := by
  linarith only [g.heard_add tt w p (apart_flip p), g.heard_self tt w x]

lemma heard_zero (p : Apart T x y 0) :
    b.heard t w x y = 0 := by
  obtain ⟨L,_,l⟩ := tt.cool
  simpa using g.heard_le tt p w (Light.const L).tame l

end Good

namespace Regular

variable (r : b.Regular)
  {t : Paint T a b.Ω} {fee : b.Weight} (tt : Badge t fee)
  (u : T.Rep a) (M : Gauge T)
include r tt


lemma beat_close {u' : T.Rep a} (p : Apart T u u' 0) (w) :
    b.beat t w u' M = b.beat t w u M := by
  unfold beat
  refine congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun x => ?_)
  let Q := warmBy M x
  have left := r.metric.base p M
  have right := r.metric.base p Q
  have tt := tt.tour r.venue.toRunning
  have h := (r.heard_add tt w left (r.metric.warm u' M x)).symm.trans
    (r.heard_add tt w (r.metric.warm u M x) right)
  rwa [r.heard_zero tt w left,r.heard_zero tt w right,zero_add,add_zero] at h

/-- Tangent inequality along the meter. -/
lemma secant (w x) :
    b.heard t w (dial u M) (dial u (warmBy M x)) ≤ b.beat t w u M * x := by
  obtain ⟨c,d⟩ := r.play tt w u M x
  simpa [slope_def_field, warm_zero, r.heard_self (tt.tour r.venue.toRunning)] using
    c.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) zero_lt_one d


lemma secant_log (w s z) :
    b.heard t w (dial u (atLog M s)) (dial u (atLog M z)) ≤
      b.beat t w u (atLog M s) * (s-z) := by
  simpa [warmBy, atLog] using r.secant tt u (atLog M s) w (s-z)

lemma beat_total :
    ∃ c, HasDerivAt (fun x => b.cost t (dial u M) (dial u (warmBy M x))) c 0 ∧
      Pic (fun w => b.beat t w u M) c := by
  obtain ⟨c,d,p⟩ := rates_total (E := ℝ) r.thick
    (fun x => r.strike (tt.tour r.venue.toRunning) (r.metric.warm u M x))
    (fun w x => (r.play tt w u M x).1)
    (r := fun w => b.beat t w u M)
    (fun w x => by simpa [Real.inner_apply, mul_comm x] using (r.play tt w u M x).2)
    (Light.const 1).tame
  refine ⟨c, ?_, ?_⟩
  · simpa [Real.inner_apply] using d 1
  · have e (w : b.Spot) : w.eval (fun _ _ => (1 : ℝ)) = 1 := w.eval_eq tendsto_const_nhds
    simpa [Real.inner_apply,e] using p 1


lemma meter_play {R : Render a} {μ : ∀ i, Measure (b.Ω i)} {c : Mic R μ}
    {p} {j : R.Tag} (d : b.Has c (expand t R j) p) :
    c.Audible u ∧ Pic (fun w => b.val w p * b.beat t w u (R.meter j)) (c.grad u j) ∧
      ∀ k ≠ j, c.grad u k = 0 := by
  let N := R.meter j
  have e (x : R.V) :
      Mic.hit (b.J (expand t R j)) u x =
        b.strike t (dial u N) (dial u (warmBy N (x j))) := by
    funext i z
    have tt := tt.tour r.venue.toRunning
    rw [Mic.hit,r.peel R j tt,r.peel R j tt,Pi.zero_apply,warm_zero]
    rfl
  obtain ⟨h,l⟩ := d.play (u := u) (r.metric.flat_bound R u)
    (g := fun w => EuclideanSpace.single j (b.beat t w u N)) (fun w x => by
      simp only [e,EuclideanSpace.inner_single_left]
      exact r.play tt w u N (x j))
  refine ⟨h, by simpa using l j, fun k ne => (l k).uniq (Pic.zero r.thick) (fun _ => ?_)⟩
  simp [ne]

end Regular
end Bus


namespace Badge
variable {A : Venue T} {b : Bus A} {c : b.Weight} {t : Paint T a b.Ω}
    (p : Badge t c)
include p

lemma light : b.Light c where
  meas := p.temp
  bound := by
    obtain ⟨L,l,j⟩ := p.cap
    exact ⟨_,l,fun i => ae_of_all _ fun z =>
      (abs_of_nonneg (p.count i z).1).trans_le (j i z)⟩

lemma val_nonneg (w : b.Spot) : 0 ≤ b.val w c :=
  ge_of_tendsto' (p.light.tame.tendsto w) fun _ => (p.count ..).1

variable (r : b.Regular)
include r

lemma limit {x y} {d} (sep : Apart T x y d) (w) :
    |b.heard t w x y| ≤ b.val w c * d :=
  r.heard_le (p.tour r.venue.toRunning) sep w p.light.tame (p.cool r.venue.toRunning)

lemma beat_le (w u M) : b.beat t w u M ≤ b.val w c := by
  have a := r.secant p u M w (-1)
  have l := (abs_le.mp (p.limit r (r.metric.warm u M (-1)) w)).1
  rw [abs_neg, abs_one] at l
  linarith only [a,l]


/-- Test a response at u using a meter displacement measured at y. -/
lemma compare (w : b.Spot) {u y : T.Rep a} {d}
    (sep : Apart T u y d) (M : Gauge T) (s z : ℝ) :
    b.heard t w (dial y (atLog M s)) (dial y (atLog M z)) ≤
      b.beat t w u (atLog M s) * (s-z) + 2 * (b.val w c * d) := by
  have t' := p.tour r.venue.toRunning
  have a := r.metric.base sep (atLog M s)
  have j := r.metric.base sep (atLog M z)
  have e := (r.heard_add t' w a (r.metric.dial_dist (apart_self y) M s z)).symm.trans
    (r.heard_add t' w (r.metric.dial_dist (apart_self u) M s z) j)
  linarith only [e, (abs_le.mp (p.limit r a w)).1, (abs_le.mp (p.limit r j w)).2,
    r.secant_log p u M w s z]

lemma compare_beat (w : b.Spot) {u y : T.Rep a} {d}
    (sep : Apart T u y d) (M : Gauge T) (s z : ℝ) :
    b.beat t w y (atLog M z) * (s-z) ≤
      b.beat t w u (atLog M s) * (s-z) + 2 * (b.val w c * d) := by
  have t' := p.tour r.venue.toRunning
  linarith only [r.heard_neg t' w (r.metric.dial_dist (apart_self y) M s z),
    r.secant_log p y M w z s, p.compare r w sep M s z]

end Badge


/-- Local hypotheses for solo heat motions, for all buses in an arena. -/
structure Warmup (A : Arena T) : Prop extends A.Stable where
  front o side : (arm A.toVenue o side).Regular
  leg o R : (tape A.toVenue o R).Regular
  rayBus o {s R} : 0 < s → A.toVenue.fits (some R) → (face A.toVenue o s R).Regular

variable {A : Arena T}

abbrev seat (A : Arena T) (x : A.g.X a) : T.Rep a := fun i => A.rep i x

abbrev knob (T : Screen B S) (o : Bool) (r : ℝ) : Gauge T :=
  ⟨o, .central _, 1, r⟩

abbrev stakeAt (o : Bool) (u : T.Rep a) (r : ℝ) :=
  dial u (knob T o r)

abbrev frontBus (A : Arena T) (o : Bool) := arm A.toVenue o false

def frontBeat (A : Arena T) (o : Bool) (u : T.Rep a) (r : ℝ) (w : (frontBus A o).Spot) :=
  (frontBus A o).beat (stakeTone A.toVenue o a) w u (knob T o r)

lemma sideBus (A : Arena T) (o side) :
    arm A.toVenue o side = frontBus A (o ^^ side) := by cases o <;> cases side <;> rfl

namespace Warmup

variable (q : Warmup A) (o : Bool)
include q

lemma fb : (frontBus A o).Regular := q.front ..

lemma measured : Measured T := (q.fb false).metric


lemma frontBadge (a : T.R) : Badge (stakeTone A.toVenue o a) (fun _ _ => A.s.d) :=
  stake_badge _ o a q.toGood

lemma frontTour (a : T.R) : Tour T (stakeTone A.toVenue o a) :=
  (stake_badge _ o a q.toGood).tour q.toRunning

lemma front_value (u : T.Rep a) r i :
    (∫ z, (frontBus A o).J (stakeTone A.toVenue o a) i (stakeAt o u r i) z
      ∂(frontBus A o).μ i) = A.s.d * A.toVenue.stakeJ o i (u i) r := by
  rw [Venue.stakeJ, mul_div_cancel₀ _ A.s.dpos.ne', Venue.axis, q.prime]
  simp only [frontBus, arm, Venue.axisLaw, Lightbox.axis, integral_smul_measure]
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (logPrime_pos A.p).le), smul_eq_mul,
    div_eq_inv_mul]

lemma front_cost (x y : A.g.X a) (r s : ℝ) :
    (frontBus A o).cost (stakeTone A.toVenue o a) (stakeAt o (seat A x) r)
      (stakeAt o (seat A y) s) =
    A.s.d * (A.J o y s - A.J o x r) := by
  have h := (q.fb o).recover (q.frontTour o a)
    (show Apart T (stakeAt o (seat A x) r) (stakeAt o (seat A y) s) _ from
      q.measured.dial_dist (q.dist_rep x y) (knob T o 0) r s)
  apply tendsto_nhds_unique h
  exact ((q.stakeJ o y x s r).const_mul A.s.d).congr fun i => by
    rw [mul_sub,q.front_value,q.front_value]


lemma front_pic (x y : A.g.X a) (r s : ℝ) :
    Pic (fun w => (frontBus A o).heard (stakeTone A.toVenue o a) w (stakeAt o (seat A x) r)
        (stakeAt o (seat A y) s))
      (A.s.d * (A.J o y s - A.J o x r)) := by
  rw [← q.front_cost]
  exact (q.fb o).cost (q.frontTour o a)
    (q.measured.dial_dist (q.dist_rep x y) (knob T o 0) r s)

lemma screen (x : A.g.X a) (r : ℝ) :
    DifferentiableAt ℝ (A.J o x) r ∧
    Pic (frontBeat A o (seat A x) r) (A.s.d * (1 - A.leak o x r)) := by
  obtain ⟨c,d,p⟩ := (q.fb o).beat_total (q.frontBadge o a) (seat A x) (knob T o r)
  change HasDerivAt (fun s => (frontBus A o).cost _ (stakeAt o (seat A x) r)
    (stakeAt o (seat A x) (r-s))) c 0 at d
  simp_rw [q.front_cost] at d
  rw [← sub_self r] at d
  have h := (((d.comp r ((hasDerivAt_id' r).const_sub r)).div_const A.s.d).add_const (A.J o x r))
  simp only [Function.comp_def,sub_sub_cancel, mul_div_cancel_left₀ _ A.s.dpos.ne',
    sub_add_cancel] at h
  refine ⟨h.differentiableAt, ?_⟩
  have l := ((hasDerivAt_id' r).add h).deriv
  change A.leak o x r = _ at l
  rw [l,sub_add_cancel_left, mul_neg_one, neg_div, neg_neg,
    mul_div_cancel₀ _ A.s.dpos.ne']
  exact p


lemma front_max (u : T.Rep a) r w : frontBeat A o u r w ≤ A.s.d := by
  have h := (stake_badge _ o a q.toGood).beat_le (q.fb o) w u (knob T o r)
  exact h.trans_eq (w.eval_eq tendsto_const_nhds)

lemma constant (c : ℝ) : Pic (fun _ : (frontBus A o).Spot => c) c := by
  have h := (q.fb o).const c
  simpa only [show (frontBus A o).mass = 1 from rfl,one_mul] using h

lemma leak_nn (x : A.g.X a) r : 0 ≤ A.leak o x r := by
  have h := (q.screen o x r).2.mono (q.constant o A.s.d) (fun w => q.front_max o _ r w)
  rw [mul_sub,mul_one,sub_le_self_iff] at h
  exact nonneg_of_mul_nonneg_right h A.s.dpos

lemma meter_pic {x : A.g.X a} {u} (hx : A.Sees x u) r :
    Pic (frontBeat A o u r) (A.s.d * (1-A.leak o x r)) := by
  have e : frontBeat A o (seat A x) r = frontBeat A o u r :=
    funext fun _ => (q.fb o).beat_close (q.frontBadge o a) u _ hx _
  exact e ▸ (q.screen o x r).2


/-- Stake leak at end bounded by loss in the interval. -/
lemma leak_gap (x : A.g.X a) s z :
    A.leak o x s * (s-z) ≤ A.gain o x z s := by
  have h := (q.front_pic o x x s z).mono ((q.screen o x s).2.mul (s-z)) (fun w => by
    rw [mul_comm]
    exact (q.fb o).secant_log (q.frontBadge o a) _ (knob T o s) w s z)
  rw [Arena.gain,← mul_le_mul_iff_right₀ A.s.dpos]
  linarith only [h]

lemma stake_compare (x y : A.g.X a) s z :
    A.leak o x s * (s-z) ≤ A.leak o y z * (s-z) + 2 * dist x y := by
  have h := ((q.screen o y z).2.mul (s-z)).mono
    (((q.screen o x s).2.mul (s-z)).add (q.constant o (2*(A.s.d*dist x y)))) (fun w => by
      have e : (frontBus A o).val w (fun _ _ => A.s.d) = A.s.d := w.eval_eq tendsto_const_nhds
      have c := (stake_badge _ o a q.toGood).compare_beat (q.fb o)
        w (q.dist_rep x y) (knob T o s) s z
      rw [e] at c
      rw [mul_comm,mul_comm (s-z)]
      exact c)
  rw [← mul_le_mul_iff_right₀ A.s.dpos]
  linarith only [h]

end Warmup


namespace Bill

variable {o dir : Bool} {v : ℝ} {h : Harvest T.music dir v} {P : Poster A o a h}
    (p : Bill P) (w : Warmup A) (N : ℕ+)
include p w

lemma active {x : A.g.X a} {u} (hx : A.Sees x u) side j :
    ((P.run N).chord side (.inl j)).Audible u ∧
    ∀ tag, ((P.run N).chord side (.inl j)).grad u tag =
      if tag = (P.run N).stake side j then
        A.s.d * (1-A.leak (o ^^ side) x (5*j.1.val)) else 0 := by
  let b := frontBus A (o ^^ side)
  have d : b.Has ((P.run N).chord side (.inl j))
      (expand (stakeTone A.toVenue (o ^^ side) a) (P.run N) ((P.run N).stake side j))
      (fun _ _ => 1) := by
    cases o <;> cases side <;> exact p.chord w.toGood _ _ _
  obtain ⟨l,g,c⟩ := (w.fb _).meter_play (w.frontBadge ..) u d
  refine ⟨l,fun tag => ?_⟩
  split
  · subst tag
    refine g.uniq (w.meter_pic _ hx _) fun z => ?_
    rw [show b.val z (fun _ _ => 1) = 1 from z.eval_eq tendsto_const_nhds, one_mul]
    rfl
  · exact c tag ‹_›


lemma vacancy (u : T.Rep a) side q :
    ((P.run N).chord side (.inr q)).Audible u ∧
    ((P.run N).chord side (.inr q)).grad u = 0 := by
  let b := arm A.toVenue o side
  let R := P.run N
  let K := b.J (chordTone R side (.inr q))
  have e (x : R.V) : Mic.hit K u x = fun _ _ => 0 := by
    funext i z
    have v := w.front o side
    have l := v.law i
    have := v.cone i
    rw [Mic.hit]
    cases q <;> simp only [K,Bus.J,chordTone,Render.axis]
    · rw [show (0 : R.Broad i) _ = 0 from rfl,l.J_zero_right,l.J_zero_right,sub_self]
    · split
      · rw [show (0 : R.Broad i) _ = 0 from rfl,l.J_zero_right,l.J_zero_right,sub_self]
      · simp only [Render.ins, Render.spread]
        have hz (Y) : Tone.full Y 0 = 0 := by funext x y; simp [Tone.full]
        rw [← hz, l.J_prism (v.prism i) _ _ (p.axis ..),
          l.J_prism (v.prism i) _ _ (p.axis ..)]
        simp
  obtain ⟨l,c⟩ := (p.chord w.toGood N side (.inr q)).play
    (w.measured.flat_bound R u) (g := fun _ => 0) (fun _ _ => by
      unfold K b R at e
      simp only [e,inner_zero_left]
      exact ⟨concaveOn_const _ convex_univ, hasDerivAt_const ..⟩)
  refine ⟨l, ?_⟩
  ext j
  exact (c j).uniq (Pic.zero (w.front o side).thick) (by simp)


lemma plays (s) {x : A.g.X a} {u} (hx : A.Sees x u) : P.Plays N s x u := by
  let l (j) := p.badge j
  have pitch (b j) :=
    (w.leg o _).meter_play (l j) u (p.pitch w.toGood N b j)
  have echo (j) :=
    (w.leg o _).meter_play (l j) u (p.echoLeg w.toGood N s j)
  have song (f j) :=
    (w.leg o _).meter_play (l j) u (p.song w.toGood N f j)
  exact {
    chord b k := by
      rcases k with j|q
      · exact (p.active w N hx b j).1
      · exact (p.vacancy w N u b q).1
    pitch b j := (pitch b j).1
    echoLeg j := (echo j).1
    song f j := (song f j).1
    vacancy b q := (p.vacancy w N u b q).2
    active b j := (p.active w N hx b j).2
    echoLeg_cross j := (echo j).2.2 _
    song_cross f j := (song f j).2.2 _
  }

abbrev legBeat (P : Poster A o a h) R j (u : T.Rep a) (z : (tape A.toVenue o R).Spot) :=
  (tape A.toVenue o R).beat (noteLeg P j) z u P.meter

lemma echo_pic (s j) (u : T.Rep a) :
    Pic (fun z => (tape A.toVenue o (h.core j)).val z (patchWeight T (listen T s)) *
        legBeat P (h.core j) j u z)
      ((P.echoLeg N s j).grad u ((P.run N).priv j)) :=
  ((w.leg o _).meter_play (p.badge j) u
    (p.echoLeg w.toGood N s j)).2.1


lemma song_pic (f j) (u : T.Rep a) :
    Pic (fun z => (tape A.toVenue o (h.pod j).coat).val z (patchWeight T (tuneK T f)) *
        legBeat P (h.pod j).coat j u z)
      (((P.run N).song f j).grad u ((P.run N).priv j)) :=
  ((w.leg o _).meter_play (p.badge j) u
    (p.song w.toGood N f j)).2.1

end Bill
end OAI.NumberTheory.Langlands.BlochKato.SR.Show

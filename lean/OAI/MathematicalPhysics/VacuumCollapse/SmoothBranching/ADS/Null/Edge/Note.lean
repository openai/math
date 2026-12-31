module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GaugeMajor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroBridgeLp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Credits for the cubic estimate

Apply the angular interpolation of `Spin` to a small "atomic norm" calculus.
The certificates are about scalar fields on the cylinder. They allow us
to assemble the cancellations in a cubic estimate where just one slot has
angular regularity. Also used for exterior RMS estimates.

* `Smoke`/`Wisp`: the basic pieces including an approximation allowance;
  we accept limits in strong L² so our estimates can handle rough tails.
* `Note`: a certificate. `Note.pair` bounds paid × ordinary,
  `Note.triple` the cubic, `Note.ball` the RMS.
* `tone_of_bw`: higher turn/momentum control comes from angular width.
* `Held`: input hypotheses about arrays, before passing to fields.
  `Held.truncate` uses radial lowpass filters and just one temporal
  derivative to approximate even arbitrary rough tails.
* `Receipt`: a note specialized to charging a scalar component.
  `Stay` records hypotheses on the scalar fields that we will get
  from ordinary filtered slots; `bright_stay`/`dark_stay` builds it
  from arrays. `Stay.cash` obtains a basic receipt. `Stay.discount` gets
  a cheaper one except for high, non-overflow frequencies.
  For those, a similar discount will involve localization relative to
  stripes, and rely on a separate ray argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Grow

section

open Filter MeasureTheory Set
open Ultra Gauge Years RM Leak.Rays

/-! ## Approximation and the angular pair bound -/

variable [Request] [Design] [Scene]

/-- An approximation allowance, useful for rough tails. -/
structure Smoke (c : Hy ESU) (R T p : Hy ℝ) (pay reg : Prop) (s : Signal) : Prop where
  meas : Ev (AEStronglyMeasurable s cylVol)
  approx (δ : Hy ℝ) (h : Ev (0 < δ)) :
    ∃ g : Signal, Piece4 faint c R T p pay reg g ∧ Ev (Per g) ∧
      Echo faint (s - g) δ ∧ Major volume (fun u _ => Mass faint (row u (s - g)) δ)

variable {c : Hy ESU} {R T p a : Hy ℝ} {pay reg : Prop} {s : Signal}

lemma Piece4.smoke (h : Piece4 faint c R T p pay reg s) (per : Ev (Per s)) :
    Smoke c R T p pay reg s where
  meas := h.continuous.mono (·.aestronglyMeasurable)
  approx δ _ := ⟨s, h, per, by simp only [sub_self]; exact ⟨.lzero, .of_forall (fun _ _ => .lzero)⟩⟩

/-- One angular piece including the approximation allowance, discounted. -/
structure Wisp (c : Hy ESU) (R T p : Hy ℝ) (pay reg : Prop) (a : Hy ℝ) (s : Signal) : Prop
    extends Smoke c R T p pay reg s where
  pos : Ev (0 < a)
  discount : Echo faint s (√R * a^4)

lemma Wisp.approxLess (h : Wisp c R T p pay reg a s) (hR : Ev (0 < R))
    (δ : Hy ℝ) (hd : Ev (0 < δ)) :
    ∃ g : Signal, Piece4 faint c R T p pay reg g ∧ Ev (Per g) ∧ Echo faint g (√R * a^4) ∧
      Echo faint (s - g) δ ∧ Major volume (fun u _ => Mass faint (row u (s - g)) δ) := by
  let d : Hy ℝ := min δ (√R * a^4)
  have k : Ev (0 < d) := filter_all _ =>
    lt_min ¡hd (mul_pos (Real.sqrt_pos.mpr ¡hR) (pow_pos ¡h.pos _))
  obtain ⟨g, piece, per, err, band⟩ := h.approx d k
  have le : d ≲[faint] δ := .of_le (k.mono le_of_lt) (.of_forall (min_le_left ..))
  refine ⟨g, piece, per, ?_, err.trans le, band.mono fun _ _ e => e.trans le⟩
  simpa only [sub_sub_cancel] using show Echo faint (s - (s - g)) (√R * a^4) from
    h.discount.lsub (err.trans (.of_le (k.mono le_of_lt) (.of_forall (min_le_right ..))))

section
omit [Request] [Design] [Scene]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s t : X → ℂ}

private def clip (M : ℝ) (s t : X → ℂ) (x : X) : ℝ :=
  min M ‖s x‖ * min M ‖t x‖

private lemma unclip (hs : AEStronglyMeasurable s μ) (ht : AEStronglyMeasurable t μ)
    {b : ℝ} (h : ∀ M, 0 < M → L2 μ (clip M s t) b) :
    L2 μ (fun x => s x * t x) b := by
  have c (M : ℝ) : AEStronglyMeasurable (clip M s t) μ :=
    (aestronglyMeasurable_const.inf hs.norm).mul (aestronglyMeasurable_const.inf ht.norm)
  have k : eLpNorm (fun x => s x * t x) 2 μ ≤ ENNReal.ofReal b := by
    rw [← eLpNorm_norm (fun x => s x * t x) (hs.mul ht)]
    refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) ?_ c (hs.mul ht).norm (.of_forall fun x => ?_)
    · filter_upwards [eventually_gt_atTop 0] with M hm
      rw [← ofReal_lpNorm ((L2_mem (c M)).mp ⟨_, h M hm⟩)]
      exact ENNReal.ofReal_le_ofReal (h M hm).llpNorm
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ‖s x‖, eventually_ge_atTop ‖t x‖] with M ms mt
      rw [norm_mul, clip, min_eq_right ms, min_eq_right mt]
  have m : MemLp (fun x => s x * t x) 2 μ := (k.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_lpNorm m, ENNReal.ofReal_le_ofReal_iff (h _ one_pos).lnonneg] at k
  exact (ball.lof_lpNorm m).lmono k
end

omit [Request] [Design] [Scene] in
lemma fork {E : Type*} [SeminormedAddCommGroup E] (b : Budget) (x y : Hy E) :
    (‖x‖ ≲[b] ‖x-y‖) ∨ (‖x‖ ≲[b] ‖y‖) := by
  rcases b.total ‖x-y‖ ‖y‖ with h | h
  · exact .inr (by simpa using h.norm_add (.refl ‖y‖))
  · exact .inl (by simpa using Budget.Bound.norm_add (.refl ‖x-y‖) h)

lemma Wisp.pair [Angular] {q d : Hy ℝ} {pay' reg' : Prop} {t : Signal}
    (h : Wisp c R T p pay reg a s) (k : Wisp c R T q pay' reg' d t)
    (e : Ev (Edge c R)) (tp : Ev (0 < p)) (tt : Ev (0 < T))
    (hp : 1/R ≲[faint] p) (w : pay) (r : reg ∨ reg') :
    Echo faint (fun x => s x * t x) (√|p*T/R| * a*d) := by
  let z : Hy ℝ := √|p*T/R| * a*d
  suffices fixed : ∀ M : Hy ℝ, Ev (0 < M) →
      clip M s t ≲g[faint,L2 cylVol] z by
    obtain ⟨b, hb, -, hb'⟩ := L_ev.uniform_const (fun M => 0 < M) (fun M => clip M s t) z fixed
    exact ⟨_, filter_all _ => unclip ¡h.meas ¡k.meas ¡hb', hb⟩
  intro M hm
  have hR := e.mono Edge.pos
  have l : Ev (0 < z/M) := by
    filter_upwards [hR, tp, tt, h.pos, k.pos, hm]; unfold z; intros; positivity
  obtain ⟨u, u1, -, u2, us, -⟩ := h.approxLess hR _ l
  obtain ⟨v, v1, -, v2, vt, -⟩ := k.approxLess hR _ l
  have uv : Echo faint (fun x => u x * v x) z := u1.pair v1 e hp u2 v2 w r
  majorize₂ [us, vt, uv] with x B us vt uv
  simp only [Pi.sub_apply] at us vt
  simp only [norm_mul] at uv
  have lo (y : Signal) : min M ‖y x‖ ≲[faint] ‖y x‖ :=
    .of_le (hm.mono fun h => le_min h.le (norm_nonneg _)) (.of_forall (min_le_right ..))
  have hi (y : Signal) : min M ‖y x‖ ≲[faint] M :=
    .of_le (hm.mono fun h => le_min h.le (norm_nonneg _)) (.of_forall (min_le_left ..))
  apply Budget.Bound.abs
  rcases fork faint (s x) (u x) with l|l
  · exact (((lo s).trans (l.trans us)).mul (hi t)).trans (by ugrow [])
  rcases fork faint (t x) (v x) with j|j
  · exact ((hi s).mul ((lo t).trans (j.trans vt))).trans (by ugrow [])
  exact (((lo s).trans l).mul ((lo t).trans j)).trans uv

/-! ## The angular ball bound -/

section
omit [Request] [Design] [Scene]

lemma rhythm_meas {g : ESU → ℂ} (h : Continuous g) : Measurable (rhythm g) := by
  have e : rhythm g = fun u => √(∫ y, ‖g (u,y)‖ ^ 2 ∂area3) := funext fun _ =>
    (Real.sqrt_sq lpNorm_nonneg).symm.trans (congrArg _ (size_sq
      (h.comp (continuous_const.prodMk continuous_id))))
  rw [e]
  apply Measurable.sqrt
  exact (StronglyMeasurable.integral_prod_right (h.norm.pow 2).stronglyMeasurable).measurable

variable [Period]

lemma rhythm_per {g : ESU → ℂ} (p : Per g) : Function.Periodic (rhythm g) Period.len :=
  fun u => congrArg size (funext fun y => p (u,y))

lemma shiftBeat [TimeAPI] {f : ℝ → ℝ} {b : ℝ} (p : Function.Periodic f Period.len)
    (h : L2 timeVol f b) (m : Measurable f) (u : ℝ) :
    L2 volume ((Icc u (u + Period.len)).indicator f) b := by
  have v := (L2_mem m.aestronglyMeasurable).mp ⟨_, h⟩
  apply ball.lindicator _ measurableSet_Icc
  refine (ball.lof_lpNorm (time_memLp p v ..)).lmono (le_of_sq_le_sq ?_ h.lnonneg)
  rw [lpNorm_two_sq_integral m.aestronglyMeasurable, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right Period.len_pos.le),
    time_integral (f := fun x => ‖f x‖ ^ 2) (p.comp (fun z => ‖z‖ ^ 2))
      (MemLp.integrable_norm_pow (by simpa using v) (by decide))]
  exact h.lintegral_sq
end

lemma Echo.time [TimeAPI] (e : Ev (Edge c R)) (h : Echo faint s a)
    (m : Ev (Continuous s)) (p : Ev (Per s)) :
    Major volume fun u B => Ev (|u-c.1| ≤ R) → rhythm s u ≲[faint] a*B := by
  let I : Hy (Set ℝ) := Icc (c.1-R) (c.1-R+Period.len)
  have k : I.indicator (rhythm s) ≲g[faint, L2 volume] a :=
    h.beat.map (filter_all _ => fun _ l => shiftBeat (rhythm_per ¡p) l (rhythm_meas ¡m) _)
  majorize [k.major] with u B k hu
  have v : Ev (u ∈ I) := by
    filter_upwards [hu, e] with _ hu e
    have : 2 ≤ Period.len := by
      unfold Period.len
      nlinarith only [Period.valid, Real.two_le_pi]
    constructor <;> linarith only [abs_le.mp hu, this, e.top]
  exact (Budget.Bound.of_abs_le (v.mono fun v => by rw [indicator_of_mem v]; simp)).trans k

lemma pulse (e : Ev (Edge c R)) :
    Major volume fun u B => Ev (|u-c.1| ≤ R) → 1 ≲[faint] √R * B := by
  let I : Hy (Set ℝ) := Icc (c.1-R) (c.1+R)
  have k : I.indicator (fun _ => (1 : ℝ)) ≲g[faint,L2 volume] √R := by
    suffices Ev (L2 volume (I.indicator (fun _ => (1 : ℝ))) √(2 * R)) from
      (GBound.of_ball this).trans (by ugrow [e.mono Edge.pos])
    filter_upwards [e] with _ e
    refine ball.lindicator (ball.lunit.lmono ?_) measurableSet_Icc
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_real_Icc_of_le (by linarith only [e.pos])]
    exact Real.sqrt_le_sqrt (by linarith)
  majorize [k.major] with u B k hu
  have v : Ev (u ∈ I) := hu.mono fun h => by constructor <;> linarith only [abs_le.mp h]
  exact (Budget.Bound.of_ev_eq (v.mono fun v => by rw [indicator_of_mem v]; simp)).trans k

/-- Request ball bounds at costs `h/R·√T`, and also
`h/R·√T·a²·(√R·B)` after paying a generic time density `B`. -/
def Ask (R T a h B d : Hy ℝ) :=
  ((h / R * √T ≲[faint] d) ∨ (h / R * √T * (a^2 * (√R * B)) ≲[faint] d))

abbrev cap {E : Type*} [NormedAddCommGroup E] (x : S3) (h : ℝ) : Gauge (S3 → E) :=
  L2 (area3.restrict (Metric.closedBall x h))

lemma Wisp.ball [Angular] [TimeAPI] (e : Ev (Edge c R)) (tt : Ev (0 < T))
    (w : Wisp c R T p pay reg a s) (r : reg) {h : Hy ℝ} (hh : Ev (0 < h)) :
    Major volume fun u B => Ev (|u-c.1| ≤ R) → ∀ (x : Hy S3) (d : Hy ℝ),
      Ask R T a h B d → row u s ≲g[faint,cap x h] d := by
  have hr := e.mono Edge.pos
  let δ : Hy ℝ := h/R * √T * min 1 (a^2)
  have pos : Ev (0 < δ) := by
    filter_upwards [tt, w.pos, hr, hh]; intros; unfold δ; positivity
  obtain ⟨g, piece, per, cost, -, err⟩ := w.approxLess hr _ pos
  majorize [cost.time e piece.continuous per, pulse e, err] with u B cheap base err hu x d ask
  specialize base hu
  have k : row u g ≲g[faint, cap x h] d := by
    have pc := piece.piece u
    refine (GBound.of_ball (pc.continuous.mono fun H =>
      ball.lof_integrable_sq ((integ (H.norm.pow 2)).restrict))).trans ?_
    have v := pc.ball e r x hh
    rcases ask with lo|lo
    · ugrow [v, tt, pc.mass.bound, lo]
    · have size : size (row u g) ≲[faint] √R * a ^ 4 * B := cheap hu
      ugrow [v, size, tt, base, lo]
  have small : δ ≲[faint] d := by
    have m : Ev (0 ≤ min 1 (a ^ 2)) := .of_forall (le_min zero_le_one (sq_nonneg _))
    unfold δ; rcases ask with lo|lo
    · exact (Budget.Bound.mul_right .rfl (.of_le m (.of_forall (min_le_left ..)))).trans lo
    · have a2 : min 1 (a^2) ≲[faint] a^2 := .of_le m (.of_forall (min_le_right ..))
      ugrow [lo, base, a2]
  exact (k.ladd (err.lrestrict.trans small)).congr (.of_forall (funext fun _ => add_sub_cancel ..))

/-! ## Credits

We want to estimate the magnitude of a cubic averaged over a patch.
One slot pays (e.g. the low connection). Orthogonally, some slot
has angular regularity. `Note` is a certificate for one slot,
allowing gains independently. It only needs to work on a given region
(for us inside or outside some stripe).

Name of the game: a **paid** field times an ordinary one, one of the
two regular, has L² cost √R (times the small angular loss). Paid
fields can be very large so a naïve L² bound for two ordinary slots
isn't enough.

* `Note.pair` is that pairing rule.
* `Note.triple` handles the full cubic.
* `Note.ball` gives the RMS benefit of angular regularity for an
  ordinary field.

The estimates include a discount for each slot: roughly, if its
L² norm improves by the fourth power of a factor, the factor is
available in the majorization.
-/

abbrev Region := Hy ESU → Prop
abbrev Bill := Hy (ESU → ℝ)

inductive Note (c : Hy ESU) (R T : Hy ℝ) (pay : Bool) (reg : Prop) (a : Hy ℝ)
    (W : Region) : Bill → Prop
  | zero : Note c R T pay reg a W 0
  | add {f g : Bill} : Note c R T pay reg a W f → Note c R T pay reg a W g →
      Note c R T pay reg a W (fun x => f x + g x)
  | cheaper {f g : Bill} : Note c R T pay reg a W f →
      (∀ x : Hy ESU, W x → g x ≲[faint] f x) → Note c R T pay reg a W g
  | low {f : Bill} : pay = true → (∀ x : Hy ESU, W x → f x ≲[faint] a^4) →
      Note c R T pay reg a W f
  | ordinary {p : Hy ℝ} {s : Signal} : pay = false → Wisp c R T p False reg a s →
      Note c R T pay reg a W (fun x => ‖s x‖)
  | paid {p : Hy ℝ} {s : Signal} : pay = true → Ev (0 < p) → 1/R ≲[faint] p →
      Wisp c R T p True reg a s → Note c R T pay reg a W (fun x => R / √p * ‖s x‖)

namespace Note

variable {pay : Bool} {W V : Region} {f g : Bill}

lemma sum {ι : Type*} {l : Finset ι} {g : Hy (ι → ESU → ℝ)}
    (h : ∀ i ∈ l, Note c R T pay reg a W (g i)) :
    Note c R T pay reg a W (fun x => ∑ i ∈ l, g i x) :=
  summing zero add h

lemma shrink (k : Note c R T pay reg a W (@f)) (le : ∀ x, V x → W x) :
    Note c R T pay reg a V f := by
  induction k with
  | zero => exact zero
  | add _ _ i j => exact i.add j
  | cheaper _ h i => exact i.cheaper (fun x hx => h x (le x hx))
  | low w h => exact low w (fun x hx => h x (le x hx))
  | ordinary w h => exact ordinary w h
  | paid w h p s => exact paid w h p s

lemma major (k : Note c R T false reg a W (@f)) :
    Major cylVol fun x z => W x → f x ≲[faint] √R * a^4 * z := by
  induction k with
  | zero => exact .of_forall fun _ _ _ => .zero
  | add _ _ i j => exact (i.and j).mono fun _ _ v hx => (v.1 hx).add (v.2 hx)
  | cheaper _ h i => exact i.mono fun x _ v hx => (h x hx).trans (v hx)
  | low w => cases w
  | ordinary _ h => exact h.discount.major.mono fun _ _ v _ => v
  | paid w => cases w

lemma major_paid (k : Note c R T true reg a W (@f)) :
    Major cylVol fun x z => W x → 1 ≲[faint] R^2 * z → f x ≲[faint] R^2 * a^4 * z := by
  induction k with
  | zero => exact .of_forall fun _ _ _ _ => .zero
  | add _ _ i j => exact (i.and j).mono fun _ _ v hx b => (v.1 hx b).add (v.2 hx b)
  | cheaper _ h i => exact i.mono fun x _ v hx b => (h x hx).trans (v hx b)
  | low _ h => exact .of_forall fun x _ hx b => (h x hx).trans (by ugrow [b])
  | ordinary w => cases w
  | paid _ _ hp h =>
    majorize [h.discount.major] with x z v _ _
    ugrow [hp, v]

def Covers (W : Region) (u : Hy ℝ) (x : Hy S3) (h : Hy ℝ) : Prop :=
  ∀ y : Hy S3, Ev (y ∈ Metric.closedBall x h) → W (u,y)

lemma ball [Angular] [TimeAPI] (k : Note c R T false reg a W (@f))
    (e : Ev (Edge c R)) (tt : Ev (0 < T)) (r : reg) {h : Hy ℝ} (hh : Ev (0 < h)) :
    Major volume fun u B => Ev (|u-c.1| ≤ R) → ∀ (x : Hy S3), Covers W u x h →
      ∀ (d : Hy ℝ), Ask R T a h B d → row u f ≲g[faint,cap x h] d := by
  induction k with
  | zero => exact .of_forall fun _ _ _ _ _ _ _ => .lzero
  | add _ _ i j =>
    majorize [i,j] with u B i j t x co d l
    exact (i t x co d l).ladd (j t x co d l)
  | cheaper _ k i =>
    majorize [i] with u B i t x co d l
    refine (i t x co d l).ldomOn (· ∈ Metric.closedBall x h)
      (.of_forall (ae_restrict_mem measurableSet_closedBall)) ?_
    intro y hy
    exact (k _ (co y hy)).abs.trans (.of_abs_le (.of_forall (by simp [row])))
  | low w => cases w
  | paid w => cases w
  | ordinary _ k =>
    majorize [k.ball e tt r hh] with u B l t x _ d i
    exact (l t x d i).lnorm

variable [Angular] {r : Prop} {d : Hy ℝ} (e : Ev (Edge c R))
include e

private lemma pair_aux (tt : Ev (0 < T)) (tp : Ev (0 < p)) (hp : 1/R ≲[faint] p)
    (m : Wisp c R T p True reg a s)
    (k : Note c R T false r d V (@g)) (orReg : reg ∨ r) :
    Major cylVol fun x z => V x → R / √p * ‖s x‖ * g x ≲[faint] √R * √T * a*d * z := by
  induction k with
  | zero =>
    majorize [] with x z _
    simp only [Pi.zero_apply, mul_zero]; exact .zero
  | add _ _ i j =>
    majorize [i, j] with x z i j hx
    simpa only [mul_add] using (i hx).add (j hx)
  | cheaper _ h i =>
    majorize [i] with x z i hx
    exact (Budget.Bound.mul .rfl (h x hx)).trans (i hx)
  | low w => cases w
  | paid w => cases w
  | ordinary _ k =>
    majorize [(m.pair k e tp tt hp trivial orReg).major] with x z cheap _
    simp only [norm_mul] at cheap
    ugrow [cheap, e.mono Edge.pos, tt, tp]

lemma pair (m : Note c R T true reg a W (@f)) (k : Note c R T false r d V g)
    (orReg : reg ∨ r) (tt : Ev (0 < T)) (ht : 1 ≲[faint] T)
    (ha : a ≲[faint] 1) (hd : d ≲[faint] 1) :
    Major cylVol fun x z => W x → V x → f x * g x ≲[faint] √R * √T * a*d * z := by
  induction m with
  | zero =>
    majorize [] with x z _ _
    simp only [Pi.zero_apply, zero_mul]; exact .zero
  | add _ _ i j =>
    majorize [i, j] with x z i j hw hv
    simpa only [add_mul] using (i hw hv).add (j hw hv)
  | cheaper _ h i =>
    majorize [i] with x z i hw hv
    exact ((h x hw).mul .rfl).trans (i hw hv)
  | low _ h =>
    majorize [k.major] with x z k hw hv
    ugrow [h x hw, k hv, tt, ht, ha, hd]
  | ordinary w => cases w
  | paid _ tp hp h =>
    exact (pair_aux e tt tp hp h k orReg).mono fun _ _ i _ => i

lemma triple {l : Hy ℝ} {r' : Prop} {U : Region} {v : Bill}
    (m : Note c R T true reg a W f) (k : Note c R T false r d V g) (n : Note c R T false r' l U v)
    (orReg : reg ∨ r ∨ r') (tt : Ev (0 < T)) (ht : 1 ≲[faint] T)
    (ha : a ≲[faint] 1) (hd : d ≲[faint] 1) (hl : l ≲[faint] 1) :
    Major cylVol fun x z => W x → V x → U x → f x*g x*v x ≲[faint] R*√T*a*d*l*z^2 := by
  rcases or_assoc.symm.mp orReg with r|r
  · majorize [m.pair e k r tt ht ha hd, n.major] with x z i j hw hv hu
    ugrow [i hw hv, j hu, hl]
  · majorize [m.pair e n (.inr r) tt ht ha hl, k.major] with x z i j hw hv hu
    ugrow [i hw hu, j hv, hd]

end Note

end

section

open Filter MeasureTheory
open Ultra Gauge Years RM Micro Leak Leak.Rays
open scoped ContDiff

/-! ## Palette bounds from angular width -/

variable [Request] [Design] [Scene] {K p a : Hy ℝ} {I : Type} [Fintype I]

structure Rate (K p a : Hy ℝ) (g : Hy (ESU → Arr I)) : Prop where
  lo : 1 ≲[coarse] a
  clear : Ev (Clear g)
  band : Bw K p (coeff g)
  cost : OBall faint 1 (coeff g) a

namespace Rate
variable {g : Hy (ESU → Arr I)}

lemma one_step [BaseAPI] [RoughAPI] [BandAPI] [ZAPI] (h : Rate K p a g) (k : ZIdx) :
    Rate K p (K * a) (vfMom (Z k) g) := by
  have e := filter_all _ => momOp_coeff (¡(clearZ k)).per (¡(clearZ k)).cm.one
    (¡h.clear).per (¡h.clear).cm.one
  refine ⟨?_, filter_all _ => (¡h.clear).mom ¡(clearZ k), ?_, ?_⟩
  · simpa using (h.band.axes.l_lo.mono (Budget.subpow_le_poly ..)).mul h.lo
  · exact (h.band.mom (ZAPI.coeff k) fun _ => .of_forall (ZAPI.tangent k)).congr e
  · have v := h.band.z_word h.cost h.lo [k]
    simp at v
    exact v.congr e
end Rate

omit [Fintype I] in
lemma one_time [TimeAPI] {x : Hy (CField I)} (h : OBall faint (RM.temp 1) x a) (u : Hy ℝ) :
    OBall faint 1 (RM.atTime x u) a :=
  let ⟨_, k, l⟩ := h
  ⟨_, k.mono (fun k => ball_atTime_one k u), .mul_left (.const _) l⟩

lemma mass_slice [BaseAPI] [TimeAPI]
    {g : Hy (ESU → Arr I)} (h : Ev (Clear g)) (i : I) {u : Hy ℝ}
    (k : OBall faint 1 (RM.atTime (coeff g) u) a) :
    Mass faint (row u (fun x => g x i)) a := by
  refine ((gbound_iff_srep ?_).mpr k).lle (.of_forall (fun _ => norm_le_pi_norm (g _) i))
  exact h.mono fun h =>
    CRep.slice ⟨h.per, memLp_cylVol h.cm.continuous, rfl⟩ h.cm.continuous u
section palette

variable [BaseAPI] [TimeAPI] [RoughAPI] [BandAPI] [ZAPI]

lemma Rate.response {g : Hy (ESU → Arr I)} (h : Rate K p a g)
    (i : I) (w : List ZIdx) (u : Hy ℝ) :
    Mass faint (row u (strike w (fun x => g x i))) (K^w.length * (p * a)) := by
  induction w using List.reverseRecOn generalizing a g with
  | nil =>
    simp only [strike, id_eq, List.length_nil, pow_zero, one_mul]
    apply mass_slice h.clear i (one_time _ u)
    simpa using h.band.temp_ball h.cost h.lo 1
  | append_singleton w k ih =>
    simp only [List.length_append, List.length_singleton, ← strike_snoc, pow_succ]
    refine ((ih (h.one_step k)).trans (by ugrow [])).congr ?_
    exact h.clear.mono fun h => congrArg (row u) <| congrArg (strike w) <|
      funext fun _ => mom_apply h.cm.one _ _ i

lemma tone_of_bw {reg : Prop} {g : Hy (ESU → Arr I)}
    (ha : 1 ≲[coarse] a) (h : Ev (Clear g)) (hb : reg → Bw K p (coeff g))
    (k : ∀ u : Hy ℝ, OBall faint 1 (atTime (coeff g) u) a) (i : I) :
    Tone K a reg (fun x => g x i) := by
  have cl : Ev (Clear (fun x => g x i)) :=
    h.mono fun h => ⟨fun x => congrFun (h.per x) i, h.cm.apply i⟩
  refine ⟨cl.mono Clear.cm, fun u => mass_slice h i (k u), fun r => ?_⟩
  specialize hb r
  obtain ⟨d, hd, rate⟩ : ∃ d : Hy ℝ, d ≲[coarse] 1 ∧ Rate K p d g := by
    obtain ⟨d, hi, z⟩ := hb.z_width
    rcases faint.total d 1 with l|l
    · exact ⟨_, .rfl, .rfl, h, hb, z.ball.trans l⟩
    · exact ⟨_, hi, l.mono (Budget.subpow_le_poly ..), h, hb, z.ball⟩
  refine ⟨p*d, (hb.axes.p_hi.mul_left hd).trans ha, fun w => ?_⟩
  exact ⟨(clearStrike cl w).mono Clear.cm, fun u => (rate.response i w u).trans (by ugrow [])⟩

end palette

/-! ## From coefficients to pieces -/

/-- Array-level hypotheses: slice bound, and optionally angular width. -/
structure Held (K Q a : Hy ℝ) (reg : Prop) (x : Hy (CField I)) : Prop where
  temp : Ev (Fits (RM.temp 1) x)
  slice (u : Hy ℝ) : OBall faint 1 (atTime x u) a
  width : reg → Bw K Q x

def Bright (x : Hy (CField I)) := Ev (∀ s : ℝ, Fits (full s) x)

variable {x y : Hy (CField I)} {reg : Prop} {Q d : Hy ℝ}

section
omit [Fintype I]

lemma Bright.process {J : Type} {O : Hy (COp I J)}
    (h : Bright x) (k : Ev (∀ z : CField I, (∀ s : ℝ, Fits (full s) z) →
      ∀ s : ℝ, Fits (full s) (O z))) :
    Bright (O x) := filter_all _ => (¡k) x ¡h

lemma Bright.smul (h : Bright x) (c : Hy ℂ) : Bright (c • x) := h.mono fun h s => (h s).smul _

lemma Bright.rsmul (h : Bright x) (c : Hy ℝ) : Bright (c • x) := by
  simpa only [Complex.coe_smul] using h.smul c

lemma Held.trans (h : Held K Q a reg x) (le : a ≲[faint] d) :
    Held K Q d reg x := ⟨h.temp, fun u => (h.slice u).trans le, h.width⟩

lemma Held.smul (h : Held K Q a reg x) {c : Hy ℂ} (hc : ‖c‖ ≲[coarse] 1) :
    Held K Q (‖c‖ * a) reg (c • x) where
  temp := h.temp.mono (·.smul _)
  slice u := by simpa only [map_smul, Pi.smul_apply] using
    (h.slice u).smul (a := c) .rfl
  width r := (h.width r).smul hc

lemma Held.rsmul (h : Held K Q a reg x) {c : Hy ℝ} (hc : c ≲[coarse] 1) :
    Held K Q (c * a) reg (c • x) := by
  have v := h.smul (c := c) (by simpa using hc.abs)
  simp only [Complex.coe_smul, Complex.norm_real, Real.norm_eq_abs] at v
  exact v.trans (by ugrow [])

lemma Held.congr (h : Held K Q a reg x) (e : Ev (x = y)) :
    Held K Q a reg y where
  temp := by filter_upwards [h.temp,e] with _ h e; rwa [← e]
  slice u := (h.slice u).congr (e.mono fun e => by rw [e])
  width r := (h.width r).congr e

lemma Held.fit (h : Held K Q a reg x) : Ev (Fits 1 x) :=
  h.temp.mono fun h => h.wmono (RM.temp.one_le zero_le_one)

lemma Bright.temp (h : Bright x) : Ev (Fits (RM.temp 1) x) :=
  h.mono fun h => (h 1).wmono (temp_le_full zero_le_one)

lemma Bright.fit (h : Bright x) : Ev (Fits 1 x) :=
  h.mono fun h => by simpa using h 0
end

abbrev noteFn [Period] (x : CField I) (i : I) (z : ESU) := toFn x z i

lemma Bright.clear [BaseAPI] (h : Bright x) : Ev (Clear (toFn x)) :=
  h.mono fun h => ⟨toFn_per _, cm_toFn_infty h⟩

variable {c : Hy ESU} {R : Hy ℝ} {pay : Prop} {χ : Signal}

section
variable [BaseAPI] [TimeAPI] [RoughAPI] [BandAPI] [ZAPI]

lemma Held.tone_coeff {f : Hy (ESU → Arr I)}
    (h : Held K Q a reg (coeff f)) (cl : Ev (Clear f)) (ha : 1 ≲[coarse] a) (i : I) :
    Tone K a reg (fun z => f z i) :=
  tone_of_bw ha cl h.width h.slice i

lemma Held.tone (h : Held K Q a reg x) (b : Bright x) (ha : 1 ≲[coarse] a) (i : I) :
    Tone K a reg (noteFn x i) :=
  (h.congr (h.fit.mono fun h => (coeff_toFn h).symm)).tone_coeff b.clear ha i

lemma Held.tone_der {j : Fin 4} (h : Held K Q a reg (frameOp j x)) (b : Bright x)
    (ha : 1 ≲[coarse] a) (i : I) :
    Tone K a reg (Ederiv j (noteFn x i)) := by
  let f : Hy (ESU → Arr I) := fun z k => Ederiv j (noteFn x k) z
  have d : Ev (f = Ederiv j (toFn x)) :=
    b.clear.mono fun h => funext fun z => funext fun k => frD_apply _ h.cm.one.cmAt k j
  refine (h.congr ?_).tone_coeff (f := f) ?_ ha i
  · filter_upwards [b.clear, b.fit, d] with _ h k d
    rw [d, coeff_Ederiv h.per h.cm.one, coeff_toFn k]
  · filter_upwards [b.clear, d] with _ h d
    rw [d]; exact ⟨h.per.ederiv h.cm.one j, h.cm.Ederiv j⟩

lemma Held.piece [Angular] [Stripe] (h : Held K Q 1 reg x) (b : Bright x)
    (frame : pay → ∀ j : Fin 3, Held K Q p reg (frameOp j.succ x))
    (hk : 1 ≲[faint] K) (e : Ev (Edge c R)) (hp : 1/R ≲[faint] p)
    (cut : Pigment faint c R 1 χ) (i : I) :
    Piece4 faint c R ((N*K)^2) p pay reg (fun z => χ z * noteFn x i z) := by
  have lp : 1 ≲[faint] p := (Budget.Bound.of_le (.of_forall zero_le_one)
    (e.mono fun e => (le_div_iff₀ e.pos).mpr (by simpa using e.top))).trans hp
  exact (h.tone b .rfl i).piece4 e hk hp
    (fun w j => (frame w j).tone_der b (lp.mono (Budget.subpow_le_poly ..)) i) cut

end

end

section

open Filter MeasureTheory
open Ultra Gauge Years RM Micro Leak Leak.Rays
open scoped ContDiff

variable {I : Type}

/-! ## Gently truncate even in an overflow band -/
namespace Trim

def low (x : ℝ) : ℂ := Real.smoothTransition (2-x)

lemma off {x : ℝ} (h : 2 ≤ x) : low x = 0 := by
  rw [low, Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero]

section
variable [Period]

def trim (d : ℝ) : COp I I := MatOp.diag fun i => low (lam i.1 / d)

lemma finite [BaseAPI] [Fintype I] {d : ℝ} (hd : 0 < d) (x : CField I) :
    FinSupp (trim d x) := by
  refine (finite_full_le (2*d)).subset ?_
  intro i nz
  by_contra! hi
  apply nz
  rw [trim, MatOp.diag_ap, off ((le_div_iff₀ hd).mpr (le_of_not_ge hi)), zero_mul]

lemma tail {x : CField I} {w : Wt (CIdx × I)} (hx : Fits w x) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ d in atTop, Ball w (x - trim d x) δ := by
  classical
  obtain ⟨s, h⟩ := hx.tail hd
  have k : ∀ᶠ d in atTop, ∀ i ∈ s, lam i.1 ≤ d :=
    (eventually_all_finset s).mpr fun _ _ => eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop 0, k] with d dp k
  refine h.dom fun i => mul_le_mul_of_nonneg_left ?_ (w.pos i).le
  rw [Pi.sub_apply, trim, MatOp.diag_ap, low]
  by_cases m : i ∈ s
  · rw [Real.smoothTransition.one_of_one_le (by
      linarith only [(div_le_one dp).mpr (k i m)])]
    simp
  · rw [← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (Real.smoothTransition.nonneg _))).trans ?_
    simp [projOp, diagOp_apply, m]

lemma frame [BaseAPI] (d : ℝ) (j : Fin 4) (x : CField I) :
    frameOp j (trim d x) = trim d (frameOp j x) := by
  rw [trim, ← (rowFin_frameOp j).mul_ap, frameOp_diag, MatOp.diag_mul_ap]
  intro p q h
  simp only [cBlock, Prod.mk.injEq] at h
  simp only [lam, lamAt, slam, h.1, h.2.1]

end
variable [Fintype I] [Request] [Design] [Scene]

lemma rough [RoughAPI] [SpectralAPI] {d : Hy ℝ} (hd : Ev (0 < d)) :
    Rough faint 1 0 .T .T (trim (I := I) d) := by
  classical
  have hl : ContDiff ℝ ∞ low :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have k := (principal_lam (I := I) hl ⟨0, 2, fun _ h => off h.le⟩ 0 hd).smooth
  simp only [Real.rpow_zero, one_smul] at k
  exact (k.mono_budget (Budget.base_le faint)).tt le_rfl

lemma bright [BaseAPI] {d : Hy ℝ} (hd : Ev (0 < d)) (x : Hy (CField I)) :
    Bright (trim d x) := hd.mono fun hd _ => (finite hd x).fits _

lemma held [BaseAPI] [TimeAPI] [RoughAPI] [SpectralAPI] [BandAPI]
    {K Q a d : Hy ℝ} {reg : Prop} {x : Hy (CField I)}
    (h : Held K Q a reg x) (hd : Ev (0 < d))
    (err : OBall faint (RM.temp 1) (x - trim d x) a) :
    Held K Q a reg (trim d x) where
  temp := (bright hd x).temp
  slice u := by
    simpa only [map_sub, Pi.sub_apply, sub_sub_cancel] using (h.slice u).sub (one_time err u)
  width r := (h.width r).rough₁ (rough hd)
end Trim

variable [Fintype I] [Request] [Design] [Scene]
variable {K Q p a : Hy ℝ} {reg pay : Prop} {x : Hy (CField I)}

open Trim

lemma Held.truncate [BaseAPI] [TimeAPI] [RoughAPI] [SpectralAPI] [BandAPI]
    (h : Held K Q 1 reg x) (fr : pay → ∀ j : Fin 3, Held K Q p reg (frameOp j.succ x))
    (lp : 1 ≲[faint] p) {δ : Hy ℝ} (hδ : Ev (0 < δ)) :
    ∃ y : Hy (CField I), Held K Q 1 reg y ∧ Bright y ∧
      (pay → ∀ j : Fin 3, Held K Q p reg (frameOp j.succ y)) ∧
      OBall faint (RM.temp 1) (x-y) δ := by
  let b : Hy ℝ := min δ 1
  have hb := hδ.mono fun h => lt_min h one_pos
  let good : Hy (ℝ → CField I → Prop) := fun d z => Ball (RM.temp 1) (z - trim d z) b
  have k : Ev (∀ᶠ d in atTop, pay → ∀ j : Fin 3, good d (frameOp j.succ x)) := by
    by_cases w : pay
    · simp only [w, forall_const, eventually_all]
      exact eventually_all.mpr fun j => filter_all _ => tail ¡(fr w j).temp ¡hb
    · exact .of_forall (.of_forall (fun _ h => (w h).elim))
  have v := ev_exists.mp <| filter_all _ =>
    ((eventually_gt_atTop 0).and ((tail ¡h.temp ¡hb).and ¡k)).exists
  obtain ⟨d, v⟩ := v
  have lo : b ≲[faint] 1 := .of_le (hb.mono le_of_lt) (.of_forall (min_le_right ..))
  have err := RBall.of_ball (b := faint) v.right.left
  refine ⟨_, Trim.held h v.left (err.trans lo), bright v.left x, ?_,
    err.trans (.of_le (hb.mono le_of_lt) (.of_forall (min_le_left ..)))⟩
  intro w j
  refine Held.congr (Trim.held (fr w j) v.left ?_) (.of_forall (frame _ _ _).symm)
  exact (RBall.of_ball (v.mono fun v => v.2.2 w j)).trans (lo.trans lp)

variable {c : Hy ESU} {R : Hy ℝ} {χ : Signal}
variable [BaseAPI]

lemma mask_echo (cut : Pigment faint c R 1 χ) (h : OBall faint 1 x a) (i : I) :
    Echo faint (fun z => χ z * noteFn x i z) a :=
  h.ltoFn.ldom fun z => by
    simp only [norm_mul]
    exact (cut.localInk z).val.mul_left (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_pi_norm (toFn x _) i)))

lemma mask_major [TimeAPI] (cut : Pigment faint c R 1 χ) (h : Ev (Fits 1 x))
    (sl : ∀ u : Hy ℝ, OBall faint 1 (atTime x u) a) (i : I) :
    Major volume fun u _ => Mass faint (row u (fun z => χ z * noteFn x i z)) a := by
  have k := h.mono fun h => (CRep.to_fn h).slice_ae
  majorize [Major.ae k] with u _ rep
  refine ((gbound_iff_srep rep).mpr (sl u)).ldom fun y => ?_
  simp only [row, norm_mul]
  exact (cut.localInk _).val.mul_left (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_pi_norm (toFn x _) i)))

lemma meas (h : Ev (Fits 1 x)) (i : I) :
    Ev (AEStronglyMeasurable (noteFn x i) cylVol) :=
  h.mono fun h => (continuous_apply i).comp_aestronglyMeasurable (CRep.to_fn h).memLp.aestronglyMeasurable

omit [BaseAPI] [Request] [Design] [Scene] [Fintype I] in
lemma per_note [Period] (x : CField I) (i : I) : Per (noteFn x i) :=
  fun z => congrFun (toFn_per x z) i

lemma Held.smoke [TimeAPI] [BandAPI] [Angular] [Stripe] [ZAPI] [RoughAPI] [SpectralAPI]
    (h : Held K Q 1 reg x) (fr : pay → ∀ j : Fin 3, Held K Q p reg (frameOp j.succ x))
    (hk : 1 ≲[faint] K) (e : Ev (Edge c R)) (hp : 1/R ≲[faint] p)
    (cut : Pigment faint c R 1 χ) (per : Ev (Per χ)) (i : I) :
    Smoke c R ((N*K)^2) p pay reg (fun z => χ z * noteFn x i z) where
  meas := filter_all _ => (¡cut.cm).continuous.aestronglyMeasurable.mul ¡(meas h.fit i)
  approx δ l := by
    have k : 1 ≲[faint] 1/R := .of_le (.of_forall zero_le_one)
      (e.mono fun e => one_le_div e.pos |>.mpr e.top)
    obtain ⟨y, g, b, f, err⟩ := h.truncate fr (k.trans hp) l
    refine ⟨_, g.piece b f hk e hp cut i,
      per.mono (fun p z => congrArg₂ (·*·) (p z) (per_note y i z)), ?_⟩
    have v : OBall faint 1 (x-y) δ := by
      obtain ⟨d,h,l⟩ := err
      exact ⟨_, h.mono fun h => h.wmono (RM.temp.one_le zero_le_one), l⟩
    have ee : ∀ [UIdx], (fun z => χ z * noteFn x i z) - (fun z => χ z * noteFn y i z) =
        fun z => χ z * noteFn (x-y) i z := by intros; ext; simp [noteFn, mul_sub]
    simp only [ee]
    exact ⟨mask_echo cut v i, mask_major cut v.fits (one_time err) i⟩

end

open Filter MeasureTheory
open Ultra Gauge Years RM Micro Leak Leak.Rays
open scoped ContDiff

/-! ## Billing on an exterior patch

A `Room` holds the main scales:

* `R` patch radius, `Q` the main frequency;
* discount `δ`: the desired gain where possible.
  We only try for a gain if `Q R ≥ δ^(-80)`.
  Thus `δ` sets the scale for stripe apertures (we will take about
  `δ^8` in patch units).
-/

def zone (c : Hy ESU) (R : Hy ℝ) [Request] [Design] [Scene] : Region :=
  fun z => Ev (cdist z c ≤ 0.0002 * R)

variable [Request] [Design] [Scene]

def LitBand (δ R p : Hy ℝ) : Prop := 1 ≲[faint] δ^72 * R * p

structure Space (c : Hy ESU) (R δ Q : Hy ℝ) : Prop where
  edge : Ev (Edge c R)
  posQ : Ev (0 < Q)
  pos : Ev (0 < δ)
  small : δ ≲[faint] 1 / N ^ 100
  gap : 1 ≲[faint] δ^80 * R * Q

structure Backdrop (c : Hy ESU) (R : Hy ℝ) (χ : Signal) : Prop
    extends Pigment faint c R 1 χ where
  per : Ev (Per χ)
  plateau (z : Hy ESU) : zone c R z → Ev (χ z = 1)

structure Room (c : Hy ESU) (R δ Q : Hy ℝ) : Prop extends Space c R δ Q where
  drop : ∃ χ, Backdrop c R χ

lemma tax_N : 1 ≲[faint] N :=
  .of_le (.of_forall zero_le_one) (scaleN.1.one_lt.mono le_of_lt)

variable {c : Hy ESU} {p Q R δ : Hy ℝ}

lemma Space.le (h : Space c R δ Q) : δ ≲[faint] 1 := by ugrow [h.small, tax_N]
lemma Space.posR (h : Space c R δ Q) : Ev (0 < R) := h.edge.mono Edge.pos
lemma Space.top (h : Space c R δ Q) : R ≲[faint] 1 :=
  .of_le (h.posR.mono le_of_lt) (h.edge.mono Edge.top)
lemma Space.high (h : Space c R δ Q) (l : LitBand δ R p) : 1/R ≲[faint] p := by
  unfold LitBand at l; ugrow [l, h.le]

abbrev tax : Hy ℝ := (N*(N^20))^2

lemma tax_pos : Ev (0 < tax) := by
  apply Ev.of_forall
  intro
  have := N_pos
  unfold tax; positivity

lemma tax_min : 1 ≲[faint] tax := by unfold tax; ugrow [tax_N]

def due (pay : Bool) (R p Q : ℝ) : ℝ :=
  if pay then R/p else (√Q)⁻¹

/-- Receipt for a scalar field.
When paying, we are estimating a connection field, previously multiplied
by `p` so as to have the same bounds as the other fields. -/
def Receipt (c : Hy ESU) (R p Q : Hy ℝ) (pay : Bool) (reg : Prop) (a : Hy ℝ)
    (W : Region) (s : Signal) : Prop :=
  Note c R tax pay reg a W (fun z => due pay R p Q * ‖s z‖)

variable {pay : Bool} {reg : Prop} {a : Hy ℝ} {W V : Region} {s t : Signal}

lemma Receipt.cheaper (h : Receipt c R p Q pay reg a W s)
    (k : ∀ z : Hy ESU, W z → ‖t z‖ ≲[faint] ‖s z‖) :
    Receipt c R p Q pay reg a W t :=
  Note.cheaper h (fun z hz => .mul .rfl (k z hz))

lemma Receipt.restrict (h : Receipt c R p Q pay reg a W s) (le : ∀ z, V z → W z) :
    Receipt c R p Q pay reg a V s :=
  Note.shrink h le

/-- A common envelope bill. -/
lemma Receipt.invoice {I : Type*} [Fintype I] {g : Hy (I → ESU → ℂ)}
    (h : ∀ i, Receipt c R p Q pay reg a W (g i)) :
    Note c R tax pay reg a W (fun z => due pay R p Q * ∑ i, ‖g i z‖) := by
  simp only [Finset.mul_sum]
  exact Note.sum (fun i _ => h i)

lemma Receipt.by_family {I : Type*} [Fintype I] {g : Hy (I → ESU → ℂ)}
    (h : ∀ i, Receipt c R p Q pay reg a W (g i))
    (k : ∀ z : Hy ESU, W z → ‖s z‖ ≲[faint] ∑ i, ‖g i z‖) :
    Receipt c R p Q pay reg a W s :=
  (Receipt.invoice h).cheaper fun z hz => .mul .rfl (k z hz)

/-- Renormalize at frequency `p`. -/
def thin (p : ℝ) (f : ESU → ℂ) (z : ESU) := (√p)⁻¹ • f z

lemma receipt (tp : Ev (0 < p)) (hp : 1/R ≲[faint] p) {l : Hy ℝ} (tl : Ev (0 < l))
    (pl : l ≲[faint] p) (ql : l ≲[faint] Q)
    (w : Wisp c R tax p pay reg a t) (eq : ∀ z : Hy ESU, W z → Ev (t z = thin l s z)) :
    Receipt c R p Q pay reg a W s := by
  cases pay
  · refine (Note.ordinary rfl (p := p) (s := t) (by simpa using w)).cheaper ?_
    intro z hz
    have k := Budget.Bound.of_ev_eq ((eq z hz).mono fun h => (congrArg Norm.norm h).symm)
      (b := faint)
    apply Budget.Bound.trans _ k
    simp only [thin, norm_smul, Real.norm_eq_abs, due, Bool.false_eq_true, ↓reduceIte]
    ugrow [tl, ql]
  · refine (Note.paid rfl tp hp (s := t) (by simpa using w)).cheaper ?_
    intro z hz
    have k := Budget.Bound.of_ev_eq ((eq z hz).mono fun h => (congrArg Norm.norm h).symm)
      (b := faint)
    apply Budget.Bound.trans _ (.mul .rfl k)
    simp only [thin, norm_smul, Real.norm_eq_abs, due, ↓reduceIte]
    ugrow [tl, pl, tp]

/-- Field regularity across the spectrum.

The bright case (below the threshold) gives smoothness,
pointwise bounds, width control, and a spatial derivative to spare.
Above the threshold, L² smallness is automatic, but we need to
combine that with regularity. For that we use the approximation
allowance.
-/
structure Stay (p Q : Hy ℝ) (pay : Bool) (reg : Prop) (s : Signal) : Prop where
  meas : Ev (AEStronglyMeasurable s cylVol)
  per : Ev (Per s)
  price : Echo faint s √p
  breach : Ev (Q < p) → Echo faint s 1
  dark : Ev (Q < p) → ∀ {c : Hy ESU} {R : Hy ℝ} {χ : Signal},
    Ev (Edge c R) → (1/R ≲[faint] p) → Backdrop c R χ →
    Smoke c R tax p pay reg (fun z => χ z * thin Q s z)
  tone : Ev (p ≤ Q) → Tone (N^20) 1 reg (thin p s)
  grad : Ev (p ≤ Q) → ∀ j : Fin 4, Tone (N^20) p reg (Ederiv j (thin p s))
  peak : Ev (p ≤ Q) → ∀ z : Hy ESU, ‖s z‖ ≲[faint] p^2

lemma Stay.echo (h : Stay p Q pay reg s) (hq : Ev (1 ≤ Q)) : Echo faint s √Q := by
  by_cases k : Ev (Q < p)
  · exact (h.breach k).trans (.of_le (.of_forall zero_le_one)
      (hq.mono fun h => by simpa using Real.sqrt_le_sqrt h))
  exact h.price.trans (.of_le (.of_forall (Real.sqrt_nonneg _))
    ((ev_not.mpr k).mono fun k => Real.sqrt_le_sqrt (le_of_not_gt k)))

lemma Stay.clearance (h : Stay p Q pay reg s) (b : Room c R δ Q) (k : Ev (Q < p))
    (ha : δ ≲[faint] a) (ta : Ev (0 < a)) :
    Receipt c R p Q pay reg a (zone c R) s := by
  obtain ⟨χ,d⟩ := b.drop
  have tp : Ev (0 < p) := filter_all _ => (¡b.posQ).trans ¡k
  have pl : Q ≲[faint] p := .of_le (b.posQ.mono le_of_lt) (k.mono le_of_lt)
  have hp : 1/R ≲[faint] p := by ugrow [b.le, b.gap, pl]
  refine receipt tp hp b.posQ pl .rfl ⟨h.dark k b.edge hp d, ta, ?_⟩ ?_
  · majorize₂ [h.breach k] with z u v
    simp only [thin, norm_mul, norm_smul, Real.norm_eq_abs]
    ugrow [v, b.gap, b.le, ha, b.posR, b.posQ, (d.localInk z).val]
  · intro z hz
    exact (d.plateau z hz).mono fun e => by rw [e, one_mul]

lemma Stay.per_thin (h : Stay p Q pay reg s) : Ev (Per (thin p s)) :=
  h.per.mono fun p z => by unfold thin; rw [p z]

lemma tax_width : 1 ≲[faint] N^20 := by ugrow [tax_N]

section
variable [Angular] [Stripe] [ZAPI]

lemma Stay.piece (h : Stay p Q pay reg s) (k : Ev (p ≤ Q)) (e : Ev (Edge c R))
    (hp : 1/R ≲[faint] p) {χ : Signal} (cut : Pigment faint c R 1 χ) {flag : Prop} :
    Piece4 faint c R tax p flag reg (fun z => χ z * thin p s z) :=
  (h.tone k).piece4 e tax_width hp (fun _ _ => h.grad k _) cut

lemma Stay.prepay (h : Stay p Q true reg s) (k : Ev (p ≤ Q))
    (tp : Ev (0 < p)) (b : Room c R δ Q) :
    Receipt c R p Q true reg 1 (zone c R) s := by
  rcases faint.total p (1/R) with lo|hi
  · refine Note.low rfl fun z _ => ?_
    simp only [due, ↓reduceIte]
    ugrow [lo, h.peak k z]
  obtain ⟨χ,d⟩ := b.drop
  have pc := h.piece k b.edge hi d.toPigment (flag := (true : Bool))
  refine receipt tp hi tp .rfl (.of_le (tp.mono le_of_lt) k)
    ⟨pc.smoke ?_, .of_forall one_pos, (pc.echo b.edge).trans (by ugrow [])⟩ ?_
  · exact filter_all _ => fun z => congrArg₂ (·*·) ((¡d.per) z) ((¡h.per_thin) z)
  · intro z hz
    exact (d.plateau z hz).mono fun e => by rw [e, one_mul]

lemma Stay.plain (h : Stay p Q false reg s) (k : Ev (p ≤ Q))
    (tp : Ev (0 < p)) (b : Room c R δ Q)
    (ta : Ev (0 < a)) (r : p / Q ≲[faint] a^8) :
    Receipt c R p Q false reg a (zone c R) s := by
  obtain ⟨χ,d⟩ := b.drop
  let sc : Hy ℂ := Complex.ofReal (√p / √Q)
  have sq : p ≲[faint] Q := .of_le (tp.mono le_of_lt) k
  have small : ‖sc‖ ≲[faint] 1 := by
    simp only [sc, Complex.norm_real, Real.norm_eq_abs]
    ugrow [sq, tp, b.posQ]
  have cut : Pigment faint c R 1 (fun z => sc * χ z) := by
    simpa only [mul_one] using d.toPigment.times (fun _ _ => Ink.const small)
  have mk (g : Signal) (m : Pigment faint c R 1 g) :
      Piece4 faint c R tax (1/R) False reg (fun z => g z * thin p s z) :=
    (h.tone k).piece4 b.edge tax_width .rfl False.elim m
  refine (Note.ordinary rfl (a := a)
    ⟨(mk _ cut).smoke ?_,ta,?_⟩).cheaper ?_
  · filter_upwards [d.per,h.per_thin] with _ d h z
    simp only [d z, h z]
  · majorize₂ [(mk _ d.toPigment).echo b.edge] with z u v
    simp only [norm_mul, sc, Complex.norm_real, Real.norm_eq_abs] at v ⊢
    ugrow [v, r, tp, b.posQ]
  · intro z hz
    have nz : 1 ≲[faint] ‖χ z‖ :=
      .of_ev_eq ((d.plateau z hz).mono fun e => by rw [e, norm_one])
    simp only [norm_mul, sc, Complex.norm_real, Real.norm_eq_abs, due, Bool.false_eq_true, ↓reduceIte,
      thin, norm_smul]
    ugrow [tp, b.posQ, nz]

lemma Stay.cash (h : Stay p Q pay reg s) (tp : Ev (0 < p)) (b : Room c R δ Q) :
    Receipt c R p Q pay reg 1 (zone c R) s := by
  by_cases k : Ev (p ≤ Q)
  · cases pay
    · have l : p ≲[faint] Q := .of_le (tp.mono le_of_lt) k
      exact h.plain k tp b (.of_forall one_pos) (by ugrow [l])
    · exact h.prepay k tp b
  exact h.clearance b ((ev_not.mpr k).mono lt_of_not_ge) b.le (.of_forall one_pos)

lemma Stay.discount (h : Stay p Q pay reg s) (b : Room c R δ Q) (tp : Ev (0 < p))
    (high : pay → LitBand δ R p)
    (cheap : Ev (p ≤ Q) → ¬ LitBand δ R p) :
    Receipt c R p Q pay reg δ (zone c R) s := by
  by_cases k : Ev (p ≤ Q)
  · cases pay
    · have v := cheap k
      unfold LitBand at v
      exact h.plain k tp b b.pos (by ugrow [v, b.gap])
    · exact (cheap k (high rfl)).elim
  exact h.clearance b ((ev_not.mpr k).mono lt_of_not_ge) .rfl b.pos

end

variable {I : Type} [Fintype I] {x : Hy (CField I)}

lemma note_echo [BaseAPI] (h : OBall faint 1 x a) (i : I) :
    Echo faint (noteFn x i) a :=
  h.ltoFn.lle (.of_forall (fun _ => norm_le_pi_norm (toFn x _) i))

omit [Fintype I] in
lemma Held.shrink {l : Hy ℝ} (hl : Ev (1 ≤ l))
    (h : Held (N^20) Q (√l*a) reg x) :
    Held (N^20) Q a reg ((√l)⁻¹ • x) := by
  have lp : 1 ≲[coarse] √l := .of_le (.of_forall zero_le_one)
    (hl.mono fun h => by simpa using Real.sqrt_le_sqrt h)
  exact (h.rsmul (by ugrow [lp])).trans (by ugrow [])

omit [Fintype I] in
lemma Held.slim {l : Hy ℝ} (hl : Ev (1 ≤ l))
    (h : Held (N^20) Q √l reg x) :
    Held (N^20) Q 1 reg ((√l)⁻¹ • x) :=
  Held.shrink hl (by simpa using h)

omit [Request] [Design] [Scene] [Fintype I] in
lemma thin_noteFn [Period] (x : CField I) (i : I) (p : ℝ) :
    thin p (noteFn x i) = noteFn ((√p)⁻¹ • x) i :=
  funext fun z => by simp only [thin, noteFn, LinearMap.map_smul_of_tower, Pi.smul_apply]

variable [BaseAPI] [TimeAPI] [BandAPI] [ZAPI] [RoughAPI]

lemma bright_stay (k : Ev (p ≤ Q)) (hp : Ev (1 ≤ p))
    (b : Bright x) (h : Held (N^20) Q √p reg x)
    (fr : ∀ j, Held (N^20) Q (√p*p) reg (frameOp j x))
    (cheap : OBall faint 1 x √p)
    (peak : ∀ z : Hy ESU, ‖toFn x z‖ ≲[faint] p^2) (i : I) :
    Stay p Q pay reg (noteFn x i) where
  meas := meas h.fit i
  per := .of_forall (per_note x i)
  price := note_echo cheap i
  breach w := (ev_not.mp (k.mono not_lt_of_ge) w).elim
  dark w := (ev_not.mp (k.mono not_lt_of_ge) w).elim
  tone _ := by
    simp only [thin_noteFn]
    exact (h.slim hp).tone (b.rsmul _) .rfl i
  grad _ j := by
    simp only [thin_noteFn]
    exact Held.tone_der (by
      simp only [LinearMap.map_smul_of_tower]
      exact (fr j).shrink hp) (b.rsmul _) (.of_le (.of_forall zero_le_one) hp) i
  peak _ z := (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_pi_norm (toFn x z) i))).trans (peak z)

lemma dark_stay [Angular] [Stripe] [SpectralAPI]
    (k : Ev (Q < p)) (hq : Ev (1 ≤ Q))
    (h : Held (N^20) Q √Q reg x)
    (fr : pay → ∀ j, Held (N^20) Q (√Q*p) reg (frameOp j x))
    (cheap : OBall faint 1 x 1) (i : I) :
    Stay p Q pay reg (noteFn x i) where
  meas := meas h.fit i
  per := .of_forall (per_note x i)
  price := (note_echo cheap i).trans (.of_le (.of_forall zero_le_one)
    (filter_all _ => by simpa using Real.sqrt_le_sqrt (le_trans ¡hq (le_of_lt ¡k))))
  breach _ := note_echo cheap i
  dark _ _ _ _ e hp cut := by
    simp only [thin_noteFn]
    refine (h.slim hq).smoke (fun w j => ?_) tax_width e hp cut.toPigment cut.per i
    simp only [LinearMap.map_smul_of_tower]
    exact (fr w _).shrink hq
  tone w := (ev_not.mp (k.mono not_le_of_gt) w).elim
  grad w := (ev_not.mp (k.mono not_le_of_gt) w).elim
  peak w := (ev_not.mp (k.mono not_le_of_gt) w).elim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro.Drift

/-!
# Radial returns and early times

Reflecting proof (ADS §§H, I, Y). Compare long exact radial returns
to the axial model in the future direction, for the early shear
test. We also give size estimates in both directions and the
long-distance jet upper bounds (view test).

* Use the frame for first derivative control.
* For high jets of directions, apply the segment lemma with the
  return renormalized to preserve momentum radius.
* Compare log-energy gain per unit slow time with the axial average,
  through negligible error even with derivatives. For this we
  telescope the discrepancy at individual steps.
* Finite type of model shear. Taking two diagonal entries suffices,
  including at the poles. Clearance of the 1D jets translates into
  a lower bound on a jet of order at most four.
* Transfer to actual shear via log-energy prediction. This is an
  early-time test; in particular the one-step signal scale is large
  compared with the detection threshold.
* `markTheory` assembles these optical estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
@[expose] public section

open Filter Set
open scoped Real Matrix Matrix.Norms.Elementwise Topology ContDiff
open SmoothBranching.Extensions
open scoped Ultra.Auction Ultra.Grow Ultra.JGrow
open Ultra Years Ray
open Yard (time)
open scoped FastInstances FastInstances.Normed

section Journey
/-! ## Radially renormalized product -/

def aim (g : Metric) (i j : ℤ) (p : V 3) :=
  rad p • dir (mark g i j p)

namespace Valid

variable {g : Metric} {T : ℝ} (h : Valid g T) {i j k : ℤ} {p : V 3}
include h

omit h in
lemma aim_scale (i j) : aim g i j p =
    (rad p / rad (mark g i j p)) • mark g i j p := by
  rw [aim, dir, smul_smul, div_eq_mul_inv]

lemma aim_smooth (hi : Fits T i) (hj : Fits T j) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (aim g i j) p :=
  (contDiffAt_rad hp).smul ((contDiffAt_dir (h.ne i j hp)).comp p (h.smooth hi hj _ hp))

omit h in
lemma aim_dir (i j) (hp : p ≠ 0) : dir (aim g i j p) = dir (mark g i j p) := by
  rw [aim, dir_smul (rad_pos_iff.mpr hp), dir_dir]

lemma aim_rad (i j) (hp : p ≠ 0) : rad (aim g i j p) = rad p := by
  rw [aim, rad_smul, rad_dir (h.ne i j hp), mul_one, abs_of_nonneg (rad_nonneg p)]

lemma aim_ratio (i j) (hp : p ≠ 0) : 0 < rad p / rad (mark g i j p) :=
  div_pos (rad_pos_iff.mpr hp) (rad_pos_iff.mpr (h.ne i j hp))

lemma aim_gain (hi : Fits T i) (hj : Fits T j) (hk : Fits T k) (hp : p ≠ 0) :
    gain g i k p = gain g j k (aim g i j p) + gain g i j p := by
  rw [aim_scale, h.gain_scale j k (h.ne i j hp) (h.aim_ratio i j hp), h.gain_add hi hj hk hp]

lemma aim_cocycle (hi : Fits T i) (hj : Fits T j) (hk : Fits T k) (hp : p ≠ 0) :
    aim g i k p = aim g j k (aim g i j p) := by
  rw [aim, aim, h.aim_rad i j hp, aim_scale, h.scale j k (h.ne i j hp) (h.aim_ratio i j hp),
    dir_smul (h.aim_ratio i j hp), h.cocycle hi hj hk _ hp]

lemma aim_self (i) (hp : p ≠ 0) : aim g i i p = p := by
  rw [aim, h.self i hp, rad_smul_dir]

end Valid

/-! ## Segment bounds -/

variable [Request] [Design]

/-- Forwards journey up to our slow-time horizon. -/
structure Journey [Moment] [Tempo] (T : ℝ) (i j : ℤ) : Prop where
  fst : Fits T i
  snd : Fits T j
  le : j ≤ i
  time : dur i j ∈ Icc 0 horizon

def atStep (i : ℤ) (n : ℕ) := i - n

def count (i j : ℤ) := (i-j).toNat

omit [Request] [Design] in
lemma atStep_succ (i : ℤ) (n : ℕ) : atStep i n = atStep i (n+1) + 1 := by
  unfold atStep; omega

namespace Journey
variable [Moment] [Tempo] {T : ℝ} {i j : ℤ} (s : Journey T i j)
include s

lemma sub (pos : 0 ≤ tick) {k l : ℤ} (a : j ≤ l) (b : l ≤ k) (c : k ≤ i) :
    Journey T k l := by
  refine ⟨between s.snd s.fst (a.trans b) c, between s.snd s.fst a (b.trans c), b,
    dur_nonneg b pos, le_trans ?_ s.time.2⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub (Int.cast_le.mpr c) (Int.cast_le.mpr a)) pos

lemma last : atStep i (count i j) = j := by
  have := s.le
  unfold atStep count
  omega

lemma total : dur i j = count i j * tick := by
  have h : (count i j : ℤ) = i - j := by have := s.le; unfold count; omega
  rw [dur, ←Int.cast_sub, ← h]
  push_cast
  ring

lemma range {m} (a : m ≤ count i j) : j ≤ atStep i m ∧ atStep i m ≤ i := by
  have := s.last
  unfold atStep at *
  omega

lemma part (pos : 0 ≤ tick) {m n} (a : m ≤ n) (b : n ≤ count i j) :
    Journey T (atStep i m) (atStep i n) :=
  s.sub pos (s.range b).1 (by unfold atStep; omega) (s.range (a.trans b)).2

lemma step {m} (b : m < count i j) : Step T (atStep i m) (atStep i (m+1)) :=
  ⟨between s.snd s.fst (s.range b.le).1 (s.range b.le).2,
    between s.snd s.fst (s.range b).1 (s.range b).2, .inr (atStep_succ ..)⟩

end Journey

variable [Scene]

private lemma op_cost {L : Hy (V 3 →L[ℝ] V 3)} {A : Hy ℝ}
    (h : ∀ v : Hy (V 3), ‖L v‖ ≲[fee] A * ‖v‖) :
    ‖L‖ ≲[fee] A := by
  obtain ⟨C, c, pos, b⟩ := fee.uniform (fun _ => True) (fun v => ‖L v‖)
    (fun v => A * ‖v‖) (fun v _ => h v)
  refine ⟨C, c, pos, ?_⟩
  filter_upwards [b, pos] with _ b p
  rw [abs_norm]
  exact L.opNorm_le_bound (by positivity) fun v => by
    simpa only [abs_mul, abs_norm, mul_assoc] using b v trivial

variable [Rudder] [Book] [Clearance]

local notation "D" => fderiv ℝ

lemma stretch_cost {g : Hy Metric} {i j : Hy ℤ} {a : Hy ℝ} {p : Hy (V 3)}
    (s : Ev (Growth g Rudder.now i j a)) (hp : Shell p)
    (ne : Ev (mark g i j p ≠ 0)) :
    ‖D (mark g i j) p‖ ≲[fee] Real.exp (a/2) * rad (mark g i j p) := by
  apply op_cost
  intro v
  have nn : Ev (0 ≤ normsq Rudder.now (mark g i j p) (D (mark g i j) p v)) :=
    .of_forall ((sq_nonneg _).trans (normsq_lo ..))
  aprice [hp, nn, metric_cost p v, metric_cost (mark g i j p) (D (mark g i j) p v),
    (s.and hp.ne).mono fun x => x.1 _ x.2 v, ne.mono rad_pos_iff.mpr]

variable [Sparse] [RudderOK] [AstroSize] [Pace] [PaceOK]

namespace Trial
variable {g : Hy Metric} {T : Hy ℝ} {i j : Hy ℤ} (h : Trial g T) {p : Hy (V 3)}
include h

lemma aim_first (s : Ev (Journey T i j)) (hp : Shell p) :
    ‖D (aim g i j) p‖ ≲[fee] 1 := by
  let q : Hy (V 3) := mark g i j p
  have ne := (h.valid.and hp.ne).mono fun a => a.1.ne i j a.2
  have bound : Real.exp (dur i j * horizon⁻¹ / 2) ≲[fee] 1 := by
    have u : Ev (Real.exp (dur i j * horizon⁻¹ / 2) ≤ Real.exp (1/2)) := by
      filter_upwards [s] with _ a
      have p : 0 < horizon := Real.rpow_pos_of_pos d_pos _
      rw [← div_eq_mul_inv]
      gcongr
      exact (div_le_one p).mpr a.time.2
    aprice [u]
  have r : ‖D (mark g i j) p‖ ≲[fee] rad q :=
    (stretch_cost ((h.path.and s).mono fun a =>
      (a.1.future a.2.fst a.2.snd a.2.le).growth) hp ne).trans (by aprice [bound])
  apply op_cost
  intro v
  let w : Hy (V 3) := D (mark g i j) p v
  have e : Ev (D (aim g i j) p v =
      rad p • ((rad q)⁻¹ • (w - (dir q ⬝ᵥ w) • dir q)) +
      (dir p ⬝ᵥ v) • dir q) := by
    filter_upwards [h.valid, s, hp.ne, ne] with _ t s hp ne
    rw [← fderiv_rad hp v, ← fderiv_dir ne w]
    exact DFunLike.congr_fun ((differentiableAt_rad hp).hasFDerivAt.smul
      ((differentiableAt_dir ne).hasFDerivAt.comp p
        (t.diff s.fst s.snd hp).hasFDerivAt)).fderiv v
  have b : (dir p ⬝ᵥ v) ≲[fee] ‖v‖ ∧ (dir q ⬝ᵥ w) ≲[fee] ‖w‖ ∧ ‖dir q‖ ≲[fee] 1 := by
    aprice [dot_bound (dir p) v, dot_bound (dir q) w, hp.ne.mono rad_dir, ne.mono rad_dir]
  have w0 : ‖w‖ ≲[fee] rad q * ‖v‖ := by unfold w; vgrow [r]
  vgrow [e, w0, b, (show rad p ≐ 1 from hp)]

omit [Sparse] [RudderOK] [AstroSize] [PaceOK] [Book] [Clearance] in
lemma aim_image (hp : Shell p) (i j : Hy ℤ) : Shell (aim g i j p) := by
  aprice [hp, (h.valid.and hp.ne).mono fun a => a.1.aim_rad i j a.2]

lemma aim_jet (s : Ev (Journey T i j)) : Probe (aim g i j) := by
  have sub {k l : Hy ℕ} (a : Ev (k ≤ l)) (b : Ev (l ≤ count i j)) :
      Ev (Journey T (atStep i k) (atStep i l)) := by
    filter_upwards [s, tick_size.2, a, b] with _ s p a b using s.part p.le a b
  intro p hp n
  suffices w : JetAt fee (n+1) 1 (aim g (atStep i 0) (atStep i (count i j))) p from
    (w.of_le (.of_forall (Nat.le_succ n))).congr (s.mono fun a => by
      rw [a.last, atStep]; simp)
  refine segment_jets (H:=tick) n Shell
    (fun k l => aim g (atStep i k) (atStep i l)) ?_ ?_ ?_ ?_ ?_ 0 (count i j)
      (.of_forall (Nat.zero_le _)) (.of_forall le_rfl) p hp
  · intro k l a b x hx
    have t := sub a b
    have u := h.aim_image hx (atStep i k) (atStep i l)
    refine ⟨?_, by aprice [u], h.aim_first t hx, u⟩
    filter_upwards [h.valid, t, hx.ne] with _ v t ne using v.aim_smooth t.fst t.snd ne
  · intro k _ x hx
    filter_upwards [h.valid, hx.ne] with _ v ne using
      (eventually_ne_nhds ne).mono fun _ => v.aim_self _
  · intro k l m a b c x hx
    filter_upwards [h.valid, sub a ((b.and c).mono fun p => p.1.trans p.2), sub b c, hx.ne]
      with _ v t t' ne using (eventually_ne_nhds ne).mono fun _ =>
        v.aim_cocycle t.fst t'.fst t'.snd
  · intro k a x hx
    have u := h.increment dir_law ((s.and a).mono fun z => z.1.step z.2) hx
    refine (((rad_probe _ hx).smul u (n+1)).mono (by ugrow [])).congr ?_
    exact .of_forall (.of_forall fun q => by
      dsimp only
      rw [smul_sub, rad_smul_dir]; rfl)
  · price [s.mono Journey.total, s.mono fun a => a.time.1, s.mono fun a => a.time.2]

end Trial

/-! ## Log-energy prediction -/

/-- Per-unit-time gain of the axial model. -/
def model [UIdx] (s : ℝ) (p : V 3) : ℝ := J Rudder.now.v Rudder.now.r s (lat p)

/-- Predicted cumulative gain. -/
def prediction [UIdx] (i j : ℤ) (p : V 3) := dur i j * model (dur i j) p

/-- Predicted total, using actual dynamics up to the intermediate
index k and the model from k on. -/
def splice [UIdx] (g : Metric) (i j k : ℤ) (p : V 3) :=
  gain g i k p + prediction k j (aim g i k p)

/-- Local defect from advancing the splice index i → k. -/
def fault [UIdx] (g : Metric) (i j k : ℤ) (p : V 3) :=
  gain g i k p + prediction k j (aim g i k p) - prediction i j p

section
omit [Sparse] [RudderOK] [AstroSize] [PaceOK]

omit [Pace] in
lemma model_probe {s : Hy ℝ} (a : Ev (s ∈ Icc 0 horizon)) :
    Probe (model s) :=
  (steady.mildJ r_mild a).probe

lemma prediction_probe {i j : Hy ℤ} (a : Ev (dur i j ∈ Icc 0 horizon)) :
    Probe (prediction i j) := by
  have b : dur i j ≲[fee] 1 := range_bound a steady.time
  intro p hp
  unfold prediction
  jgrow [model_probe a p hp, b]

omit [Pace] in
lemma avg_error {f : Hy (ℝ → ℝ)} (g : Mild fee f)
    {s z : Hy ℝ} (a : Ev (s ∈ Icc 0 horizon)) (b : Ev (z ∈ strip)) :
    J Rudder.now.v f s z - f z ≲[fee] s := by
  obtain ⟨t, r⟩ := ev_exists.mp ((steady.axial.and g.sm).mono
    fun h => h.1.J_mv h.2.continuous s z)
  obtain ⟨i, e⟩ := ev_and.mp r
  have m : Ev (s*t ∈ Icc 0 horizon) := by
    filter_upwards [a, i] with _ a i using
      ⟨mul_nonneg a.1 i.1, (mul_le_of_le_one_right a.1 i.2).trans a.2⟩
  have t1 : t ≲[fee] 1 := range_bound i .rfl
  refine Budget.Bound.trans (.of_ev_eq (e.mono fun h => congrArg (· - f z) h)) ?_
  ugrow [g.lip (steady.mem b (s*t)) b, steady.move b m, t1, steady.mild.cost b]

omit [Pace] in
lemma step_error {s z : Hy ℝ} (a : Ev (s ∈ Icc 0 horizon)) (b : Ev (z ∈ strip)) :
    Y Rudder.now.v s z - z - s*Rudder.now.v z ≲[fee] s^2 := by
  have e : Ev (Y Rudder.now.v s z - z - s*Rudder.now.v z =
      s*(J Rudder.now.v Rudder.now.v s z - Rudder.now.v z)) := by
    filter_upwards [steady.axial, b] with _ c b
    rw [mul_sub, J_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => c.Y_vel t b) ((c.smooth.continuous.comp (c.Y_ct z)).intervalIntegrable _ _)]
    simp
  ugrow [e, avg_error steady.mild a b]

end

namespace Trial
variable {g : Hy Metric} {T : Hy ℝ} {i j k : Hy ℤ} (h : Trial g T) {p : Hy (V 3)}
include h

omit [AstroSize] in
private lemma fault0 (s : Ev (Step T i k))
    (a : Ev (dur i k ∈ Icc 0 horizon)) (b : Ev (dur k j ∈ Icc 0 horizon)) (hp : Shell p) :
    fault g i j k p ≲[fee] M^(1.02:ℝ) := by
  let z : Hy ℝ := lat p
  let z' : Hy ℝ := Y Rudder.now.v (dur i k) z
  let q : Hy (V 3) := mark g i k p
  have mem : Ev (z ∈ strip) := .of_forall (lat_mem p)
  have err : dur i k ^ 2 ≲[fee] M^(1.02:ℝ) := by price [step_dur s]
  have angle : lat q - z' ≲[fee] M^(1.02:ℝ) := by
    have m := (h.observe lat_law s hp).val
    dsimp only [smul_eq_mul] at m
    have e : Ev (lat q - z' =
        (lat q - z - dur i k * Rudder.now.v z) - (z' - z - dur i k * Rudder.now.v z)) :=
      .of_forall (by intro; abel)
    ugrow [e, m, err, step_error a mem]
  have gain_step : gain g i k p - prediction i k p ≲[fee] M^(1.02:ℝ) := by
    have m := (h.observe ln_law s hp).val
    dsimp only [smul_eq_mul] at m
    unfold gain prediction model
    have e : Ev (ln q - ln p - dur i k * model (dur i k) p =
        (ln q - ln p - dur i k * Rudder.now.r z) -
        dur i k * (model (dur i k) p - Rudder.now.r z)) := .of_forall (by intro; ring)
    unfold model at e
    ugrow [e, m, err, avg_error r_mild a mem]
  let f : Hy (ℝ → ℝ) := J Rudder.now.v Rudder.now.r (dur k j)
  have e : Ev (fault g i j k p = (gain g i k p - prediction i k p) +
      dur k j * (f (lat q) - f z')) := by
    filter_upwards [steady.axial, r_mild.sm, hp.ne] with _ c r ne
    have u : lat (aim g i k p) = lat q := congrArg (fun x => x 2) (Valid.aim_dir i k ne)
    dsimp only [fault, prediction, model, f, z', z]
    rw [dur_add i k j, c.J_add r.continuous, u]
    ring
  have lip := (steady.mildJ r_mild b).lip (.of_forall (lat_mem q))
    (steady.mem mem (dur i k))
  ugrow [lip, angle, gain_step, e, range_bound b steady.time]

/-- Profit beyond tick in zeroth norm → profit with derivatives by interpolation. -/
private lemma local_fault (s : Ev (Step T i k))
    (a : Ev (Journey T i k)) (b : Ev (Journey T k j)) (c : Ev (Journey T i j))
    (hp : Shell p) :
    AllJetAt fee (tick * M^(1/200:ℝ)) (fault g i j k) p := by
  refine (AllJetAt.interp (A:=M^(1.02:ℝ)) (B:=1) (θ:=1/200)
    ?_ ?_ (by norm_num) (by norm_num)).mono (by price [tick_size])
  · intro x near
    ugrow [h.fault0 s (a.mono Journey.time) (b.mono Journey.time) (hp.halo near)]
  · intro x near
    have hx := hp.halo near
    unfold fault gain
    jgrow [h.increment ln_law s hx, tick_size, M_tiny, h.aim_jet a _ hx,
      prediction_probe (b.mono Journey.time) _ (h.aim_image hx i k),
      prediction_probe (c.mono Journey.time) _ hx]

/-- Averaged error between energy and on-axis prediction. -/
theorem compare (s : Ev (Journey T i j)) (hp : Shell p) :
    AllJetAt fee (dur i j * M^(1/200:ℝ)) (gain g i j - prediction i j) p := by
  intro n
  let f : Hy (ℕ → V 3 → ℝ) := fun m => splice g i j (atStep i m)
  have step : ∀ m : Hy ℕ, Ev (0 ≤ m) → Ev (m < count i j) →
      JetAt fee n (tick * M^(1/200:ℝ)) (f (m+1) - f m) p := by
    intro m _ a
    let k : Hy ℤ := atStep i m
    let l : Hy ℤ := atStep i (m+1)
    have t : Ev (Journey T i k ∧ Step T k l ∧ Journey T k l ∧ Journey T l j ∧ Journey T k j) := by
      filter_upwards [s, a, tick_size.2] with _ s a p
      exact ⟨s.sub p.le (s.range a.le).1 (s.range a.le).2 le_rfl,
        s.step a, s.part p.le (Nat.le_succ _) a,
        s.sub p.le le_rfl (s.range a).1 (s.range a).2,
        s.sub p.le le_rfl (s.range a.le).1 (s.range a.le).2⟩
    simp only [ev_and] at t
    obtain ⟨d, u, b, c, e⟩ := t
    refine ((h.aim_jet d _ hp).comp_left
      (h.local_fault u b c e (h.aim_image hp i k)) n).congr ?_
    filter_upwards [h.valid, d, b, hp.ne] with _ v d b ne
    filter_upwards [eventually_ne_nhds ne] with q ne
    change splice g i j l q - splice g i j k q = fault g k j l (aim g i k q)
    rw [splice, splice, fault, v.aim_gain d.fst d.snd b.snd ne,
      v.aim_cocycle d.fst d.snd b.snd ne]
    abel
  refine ((telescope (.of_forall (Nat.zero_le _)) step).mono (.of_ev_eq ?_)).congr ?_
  · filter_upwards [s] with _ s
    rw [Nat.sub_zero, s.total, mul_assoc]
  · filter_upwards [h.valid, s, hp.ne] with _ v s ne
    filter_upwards [eventually_ne_nhds ne] with q ne
    simp [f, s.last, show atStep i 0 = i by simp [atStep], splice, prediction, dur_self, v.gain_self i ne, v.aim_self i ne]

lemma gain_probe (s : Ev (Journey T i j)) : Probe (gain g i j) := by
  intro p hp
  have d := s.mono Journey.time
  refine (((h.compare s hp).mono (by price [range_bound d steady.time])).add
    (prediction_probe d _ hp)).congr (.of_forall (.of_forall fun p => (sub_add_cancel ..).symm))

lemma inverse_probe (s : Ev (Journey T i j)) :
    Probe (fun p => Real.exp (-gain g i j p)) := by
  intro p hp n
  have d : Ev (0 ≤ gain g i j p) := by
    filter_upwards [s, h.path, hp.ne] with _ s t ne using
      (mul_nonneg s.time.1 (by norm_num)).trans (t.lower s.fst s.snd s.le ne)
  exact (JPrice.exp ((h.gain_probe s _ hp).neg n) .rfl).mono (by aprice [d])

theorem view_probe (s : Ev (Journey T i j)) : Probe (view ∘ mark g i j) := by
  intro p hp
  have r : AllJetAt fee 1 (fun p => (rad p)⁻¹) p :=
    hp.of_smooth fun _ ne => (contDiffAt_rad ne).inv (rad_eq_zero.not.mpr ne)
  refine (((h.aim_jet s _ hp).comp_left (dir_probe _ (h.aim_image hp i j))).prodMk
    ((r.mul (h.inverse_probe s _ hp)).mono (by ugrow []))).congr ?_
  filter_upwards [h.valid, hp.ne] with _ v ne
  filter_upwards [eventually_ne_nhds ne] with q ne
  simp only [Function.comp_apply, view, Valid.aim_dir i j ne, v.gain_rad i j ne, mul_inv, Real.exp_neg]

theorem view_test (n : ℕ) : ∃ a : ℝ, Ev (ViewTest g T n (d ^ (-a))) := by
  obtain ⟨a, w⟩ := save (fun x : ℤ × ℤ × V 3 => Journey T x.1 x.2.1 ∧ InBand x.2.2)
    (fun x => jnorm n (view ∘ mark g x.1 x.2.1) x.2.2) (fun _ => 1)
    (fun x hx => (h.view_probe (ev_and.mp hx).1 _ (by aprice [(ev_and.mp hx).2]) n).bound)
  simp only [abs_one, mul_one] at w
  have b : Ev (2 * -Real.log m ≤ horizon) := by price []
  refine ⟨a, ?_⟩
  filter_upwards [w, b, tick_size.2] with _ w b t i j hi hj le r p hp
  exact w (i, j, p) ⟨⟨hi, hj, le, dur_nonneg le t.le, by rw [dur_time]; exact r.trans b⟩, hp⟩

/-! ### Early time costs -/

def span [UIdx] : ℝ := 5 * chi * Real.log N

def fee_exp [UIdx] : ℝ := Real.exp (span * (c 160:ℝ))

attribute [local price_def] Ray.height Years.N Years.alpha Years.chi span fee_exp

section
omit h [Rudder] [Book] [Clearance] [RudderOK] [AstroSize]

omit [Pace] [PaceOK] in
lemma height_tiny : height⁻¹ ≺[fee] M := by price []

omit [Pace] [PaceOK] in
lemma fee_exp_small : fee_exp ^ 2 ≺[fee] height := by price []

lemma early_room :
    Ev (EarlyMark 0 ∧ ∀ i, EarlyMark i → Fits (M ^ (-1.005:ℝ)) i ∧
      dur i 0 ∈ Icc 0 horizon ∧ dur i 0 ≤ span) := by
  obtain ⟨q, b⟩ := PaceOK.speed
  have a : Ev (0 < sigma ∧ 0 ≤ span ∧ span ≤ horizon ∧
      span ≤ sigma * M^(-1.005:ℝ)) := by price [b]
  filter_upwards [a] with _ a
  have e : time 0 = 0 := by simp [Yard.time]
  refine ⟨⟨le_rfl, by rw [e, mul_zero]; exact a.2.1⟩, ?_⟩
  intro i si
  rw [dur_time, e, sub_zero]
  have p : 0 ≤ time i := mul_nonneg (by exact_mod_cast si.1) Real.pi_pos.le
  exact ⟨(abs_of_nonneg p).trans_le (le_of_mul_le_mul_left (si.2.trans a.2.2.2) a.1),
    ⟨mul_nonneg a.1.le p, si.2.trans a.2.2.1⟩, si.2⟩

end

omit [RudderOK] [Clearance] [AstroSize] [Book] in
lemma early (si : Ev (EarlyMark i)) :
    Ev (Journey T i 0) := by
  filter_upwards [early_room, h.range, si] with _ r b si
  exact ⟨le_trans (r.2 i si).1 b, le_trans (r.2 0 r.1).1 b, si.1, (r.2 i si).2.1⟩

omit h [AstroSize] [Book] [PaceOK] [Clearance] [Sparse] [RudderOK] [Pace] in
private lemma growth_mono [UIdx] {i j : ℤ} {g : Metric} {a b : ℝ}
    (s : Growth g Rudder.now i j a) (le : a ≤ b) : Growth g Rudder.now i j b :=
  fun p hp v => (s p hp v).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr le)
    ((sq_nonneg _).trans (normsq_lo ..)))

private lemma early_growth (si : Ev (EarlyMark i)) (sj : Ev (EarlyMark j)) (hp : Shell p) :
    Ev (Growth g Rudder.now i j (span * (c 160:ℝ)) ∧
      gain g i j p ≤ span * (c 160:ℝ)) := by
  have d : Ev (0 ≤ horizon⁻¹ ∧ horizon⁻¹ ≤ (c 160:ℝ)) := by price []
  filter_upwards [si, sj, h.early si, h.early sj, h.path, hp.ne, early_room, d]
    with _ si sj a b t ne e d
  have hi := (e.2 i si).2.2
  have hj := (e.2 j sj).2.2
  have pos := a.time.1.trans hi
  have eq := dur_add i j 0
  rcases le_total j i with le|le
  · have s := t.future a.fst b.fst le
    have upper : dur i j ≤ span := by linarith only [eq, hi, b.time.1]
    exact ⟨growth_mono s.growth (mul_le_mul upper d.2 d.1 pos),
      (s.log _ ne).trans (mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg _))⟩
  · have s := t.past a.fst b.fst le
    have neg : dur i j ≤ 0 := by rw [dur_flip]; exact neg_nonpos.mpr (dur_nonneg le t.tick_pos.le)
    have lower : -dur i j ≤ span := by linarith only [eq, hj, a.time.1]
    exact ⟨growth_mono s.growth (by rw [mul_neg, ← neg_mul]; gcongr),
      (s.log _ ne).trans ((mul_nonpos_of_nonpos_of_nonneg neg (by norm_num)).trans
        (mul_nonneg pos (Nat.cast_nonneg _)))⟩

lemma early_size (si : Ev (EarlyMark i)) (sj : Ev (EarlyMark j)) (hp : Shell p) :
    Ev (rad (mark g i j p) ≤ height ∧ ‖D (mark g i j) p‖ ≤ height) := by
  obtain ⟨gr, er⟩ := ev_and.mp (h.early_growth si sj hp)
  have ne := h.valid.and hp.ne
  have r : Ev (rad (mark g i j p) ≤ rad p * fee_exp) := by
    filter_upwards [er, ne] with _ b v
    rw [v.1.gain_rad i j v.2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) (rad_nonneg _)
  price [stretch_cost gr hp (ne.mono fun x => x.1.ne i j x.2), r, hp, fee_exp_small]

end Trial

end Journey

/-! ## Finite type of the model angular shear -/

/-- Geometric factor in the axial shear (diagonal components).
Here `e` is the spherical-gradient vector of latitude sine. -/
def geom (i : Fin 3) (p : V 3) :=
  e p i ^ 2 - (1-lat p ^ 2)/2 * (1-dir p i ^ 2)

def shearShape (f : ℝ → ℝ) (i : Fin 3) (p : V 3) :=
  f (lat p) * geom i p / rad p

section
variable [Request] [Design] [Scene] {p : Hy (V 3)}

lemma Mild.shape {f : Hy (ℝ → ℝ)} (h : Mild fee f) (i : Fin 3) :
    Probe (shearShape f i) := by
  intro p hp
  unfold shearShape geom
  jgrow [h.probe p hp, (e_probe p hp).apply i, lat_probe p hp,
    (dir_probe p hp).apply i, rad_probe p hp, (show rad p ≐ 1 from hp)]

/-- Taylor upper bound at a single tiny scale. -/
private lemma short_value (hp : Shell p) {r : Hy ℝ} (tiny : r ≺[fee] 1)
    {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (V 3 → F)} (h : Probe f)
    (at_p : jnorm n f p ≺[fee] r^n)
    {q : Hy (V 3)} (near : ‖q-p‖ ≲[fee] r) :
    ‖f q‖ ≺[fee] r^n := by
  induction n generalizing q F with
  | zero =>
    have s := h.lip hp (hp.halo (near.trans_strict tiny))
    simp only [pow_zero] at *
    vgrow! [Ev.of_forall (norm_le_jnorm 0 f p), at_p, s, tiny, near]
  | succ n ih =>
    have ex : Ev (∀ x ∈ segment ℝ p q, ContDiffAt ℝ 1 f x) := by
      refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
      have sx : Shell x := hp.halo (b:=fee)
        (by ugrow [tiny, near, hx.mono norm_sub_le_of_mem_segment])
      simpa using (h _ sx 1).cd
    have w : Ev (∃ x ∈ segment ℝ p q,
        ‖f q - f p‖ ≤ ‖fderiv ℝ f x‖ * ‖q-p‖) := by
      filter_upwards [ex] with _ c
      have k : IsCompact (segment ℝ p q) := by
        rw [segment_eq_image]
        exact isCompact_Icc.image (by fun_prop)
      obtain ⟨x, hx, b⟩ := k.exists_isMaxOn
        ⟨_, left_mem_segment ..⟩
        (f:=fun y => ‖fderiv ℝ f y‖) (fun y hy =>
          ((c y hy).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt)
      exact ⟨x, hx, (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => (c y hy).differentiableAt one_ne_zero) (fun _ hy => b hy)
        (left_mem_segment ..) (right_mem_segment ..)⟩
    obtain ⟨x, d⟩ := ev_exists.mp w
    obtain ⟨m, b⟩ := ev_and.mp d
    simp only [pow_succ] at at_p ⊢
    have a : ‖fderiv ℝ f x‖ ≺[fee] r^n :=
      ih (fun _ s => (h _ s).fderiv)
        (by ugrow [tiny, at_p, Ev.of_forall (jnorm_fderiv_le (k:=n) (f:=f) (x:=p)),
          Ev.of_forall (jnorm_nonneg n (fderiv ℝ f) p)])
        (by ugrow [near, m.mono norm_sub_le_of_mem_segment])
    vgrow! [a, b, at_p, near, Ev.of_forall (norm_le_jnorm (n+1) f p)]

private local instance : Nonempty (Shift fee) := by
  obtain ⟨r, t, p⟩ := fee.exists_eps
  exact ⟨⟨r, p, t⟩⟩

omit [Request] [Design] [Scene] in
lemma geom_pole_comp (p : V 3) : geom 2 p = (1-lat p ^ 2)^2/2 := by
  simp [geom, e, pole, lat]
  ring

private lemma axial_shift {w : Hy ℝ} (hp : Shell p) (reg : 1 - lat p ^ 2 ≐[fee] 1)
    (tiny : w ≺[fee] 1) :
    ∃ q : Hy (V 3), Shell q ∧ ‖q-p‖ ≲[fee] w ∧ lat q - lat p ≐[fee] w ∧ geom 2 q ≐[fee] 1 := by
  let q : Hy (V 3) := p + w • pole
  have e : Ev (q-p = w • pole) := .of_forall (by simp [q])
  have small : ‖q-p‖ ≲[fee] w := by vgrow [e]
  have near := small.trans_strict tiny
  have d : Ev (fderiv ℝ lat p (q-p) = (rad p)⁻¹ * (w * (1-lat p ^ 2))) := by
    filter_upwards [hp.ne, e] with _ ne h
    rw [lat_form ne, h, dotProduct_smul, dotProduct_comm, pole_dot]
    simp [Astro.e, pole, lat, pow_two]
  have a : lat q - lat p ≐[fee] w := by
    aprice [hp, d, tiny, reg, small, lat_probe.lin hp near]
  refine ⟨q, hp.halo near, small, a, ?_⟩
  have b : lat q ^ 2 - lat p ^ 2 ≺[fee] 1 := by
    simp only [sq_sub_sq]
    aprice [tiny, a, Ev.of_forall (abs_le.mpr (lat_mem p))]
  have c : (1 - lat q ^ 2) - (1 - lat p ^ 2) ≺[fee] 1 := by
    have i : Ev ((1 - lat q ^ 2) - (1 - lat p ^ 2) = -(lat q ^ 2 - lat p ^ 2)) :=
      .of_forall (by intro; ring)
    ugrow [b, i]
  simp only [geom_pole_comp]
  ugrow [c, reg]

omit [Request] [Design] [Scene] in
private lemma pole_dist {z : ℝ} (hz : |z| = 1) {p : V 3} (hp : p ≠ 0) :
    rad (dir p - z • pole)^2 = 2*z*(z-lat p) := by
  have sq : z^2 = 1 := by rw [← sq_abs, hz, one_pow]
  simp only [rad_sq, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, rad_eq_one.mp (rad_dir hp), dotProduct_comm (dir p) pole, pole_dot,
    lat, show pole 2 = 1 from rfl]
  linarith only [sq]

omit [Request] [Design] [Scene] in
private lemma meridian_point (p : V 3) (hp : p ≠ 0) (y : ℝ) (hy : |y| ≤ 1) :
    ∃ q : V 3, rad q = rad p ∧ lat q = y ∧ geom 1 q = -(1-y^2)/2 := by
  let n : V 3 := ![√(1-y^2), 0, y]
  have a : 0 ≤ 1-y^2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2)
  have r : rad n = 1 := by
    rw [rad_eq_one]
    simp [n, dotProduct, Fin.sum_univ_three, ← pow_two, Real.sq_sqrt a]
  have pos := rad_pos_iff.mpr hp
  refine ⟨rad p • n, by rw [rad_smul, abs_of_pos pos, r, mul_one], ?_⟩
  simp only [geom, e, lat, dir_smul pos, dir_eq r]
  exact ⟨rfl, by simp [pole, n]; ring⟩

private lemma pole_shift (hp : Shell p) {z : Hy ℝ} (hz : Ev (|z| = 1))
    (s : Shift fee) (near : z-lat p ≲[fee] s.w) :
    ∃ q : Hy (V 3), Shell q ∧ ‖q-p‖ ≲[fee] √(s.w) ∧
      lat q-z ≐[fee] s.w ∧ geom 1 q ≐[fee] s.w := by
  let y : Hy ℝ := z*(1-s.w)
  have hy : Ev (|y| ≤ 1) := by
    simp only [y, abs_mul]
    aprice [s.tiny, s.pos, hz]
  obtain ⟨q, b⟩ := ev_exists.mp ((hp.ne.and hy).mono fun h => meridian_point p h.1 y h.2)
  obtain ⟨r, g⟩ := ev_and.mp b
  have hq : Shell q := by aprice [hp, r]
  have a : lat q - z ≐[fee] s.w := by
    have e : Ev (lat q - z = - (z*s.w)) := by
      filter_upwards [g] with _ g
      rw [g.1]; unfold y; ring
    ugrow [e, hz]
  refine ⟨q, hq, ?_, a, ?_⟩
  · have p0 := (hz.and hp.ne).mono fun h => pole_dist h.1 h.2
    have q0 := (hz.and hq.ne).mono fun h => pole_dist h.1 h.2
    have u : ‖dir p - z • pole‖ ≲[fee] √(s.w) ∧ ‖dir q - z • pole‖ ≲[fee] √(s.w) := by
      have b : z - lat q ≐[fee] s.w := by
        ugrow [a, Ev.of_forall (neg_sub (lat q) z)]
      constructor
      · aprice [near, hz, p0, s.pos]
      · aprice [b, hz, q0, s.pos]
    have e : Ev (q-p = rad p • ((dir q - z • pole) - (dir p - z • pole))) := by
      filter_upwards [r] with _ r
      rw [sub_sub_sub_cancel_right, smul_sub, rad_smul_dir, ← r, rad_smul_dir]
    vgrow [e, u, (show rad p ≐ 1 from hp)]
  · have e : Ev (geom 1 q = (-s.w)*(2-s.w)/2) := by
      filter_upwards [g, hz] with _ g hz
      rw [g.2]; unfold y
      rw [mul_pow, ← sq_abs z, hz]; ring
    ugrow [e, s.tiny]

private lemma shape_order {f : Hy (ℝ → ℝ)} {z : Hy ℝ} (h : Mild fee f) (m : ℕ)
    (mem : Ev (z ∈ strip)) (big : Ev (Ahead (d^(c 145:ℝ)) f m z)) :
    ∃ n ≤ m, OrderAt fee n f z := by
  suffices b : ∃ j ≤ m, Ev (d ^ (c 145 : ℝ) < |iteratedDeriv j f z|) by
    obtain ⟨j, a, w⟩ := b
    obtain ⟨n, t, o⟩ := exists_order h mem (n:=j) (by price [w])
    exact ⟨n, t.trans a, o⟩
  induction m with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    filter_upwards [big] with _ w
    obtain ⟨n, a, b⟩ := w
    rwa [← Nat.eq_zero_of_le_zero a]
  | succ m ih =>
    by_cases w : Ev (d ^ (c 145 : ℝ) < |iteratedDeriv (m+1) f z|)
    · exact ⟨_, le_rfl, w⟩
    have v : Ev (Ahead (d^(c 145:ℝ)) f m z) := by
      filter_upwards [big, ev_not.mpr w] with _ b t
      obtain ⟨n, a, y⟩ := b
      rcases a.eq_or_lt with rfl|a
      · exact (t y).elim
      exact ⟨n, Nat.le_of_lt_succ a, y⟩
    obtain ⟨n, t, y⟩ := ih v
    exact ⟨n, Nat.le.step t, y⟩

theorem finite_shape {f : Hy (ℝ → ℝ)} (h : Mild fee f)
    (bulk : Ev (∀ z ∈ strip, Ahead (d^(c 145:ℝ)) f 4 z))
    (pole : Ev (∀ z, |z| = 1 → Ahead (d^(c 145:ℝ)) f 1 z))
    (hp : Shell p) :
    ¬ (∀ i, jnorm 4 (shearShape f i) p ≺[fee] 1) := by
  intro bad
  by_cases reg : 1 - lat p ^ 2 ≐[fee] 1
  · have mem : Ev (lat p ∈ strip) := .of_forall (lat_mem p)
    obtain ⟨n, le, o⟩ := shape_order h 4 mem (bulk.mono fun a => a _ (lat_mem p))
    obtain ⟨s, b, c⟩ := ((o.wide h mem).and (Shift.dominates (bad 2) 4)).exists
    obtain ⟨q, hq, r, t, g⟩ := axial_shift hp reg s.tiny
    have a := b _ (.of_forall (lat_mem q)) t
    have u := short_value hp s.tiny (h.shape 2) c r
    unfold shearShape at u
    have kn : s.w ^ 4 ≲[fee] s.w ^ n := by
      rcases le.eq_or_lt with rfl|k
      · exact .rfl
      exact (s.pow_lt k).bound
    apply u
    ugrow [a, g, kn, (show rad q ≐ 1 from hq)]
  · have x : ∃ z : Hy ℝ, Ev (|z| = 1) ∧ z - lat p ≺[fee] 1 := by
      by_cases a : 1-lat p ≺[fee] 1
      · exact ⟨1, .of_forall abs_one, a⟩
      refine ⟨-1, .of_forall (by simp), ?_⟩
      have e : Ev (1 - lat p ^ 2 = (-1-lat p)* -(1-lat p)) := .of_forall (by intro; ring)
      ugrow [reg, a, e, Ev.of_forall (abs_le.mpr (lat_mem p))]
    obtain ⟨z, hz, m⟩ := x
    have mem : Ev (z ∈ strip) := hz.mono fun a => abs_le.mp a.le
    obtain ⟨n, le, o⟩ := shape_order h 1 mem ((pole.and hz).mono fun a => a.1 _ a.2)
    obtain ⟨s, b, c, t⟩ := ((o.wide h mem).and ((Shift.dominates (bad 1) 2).and
      (Shift.dominates m 1))).exists
    simp only [pow_one] at t
    obtain ⟨q, hq, r, l, g⟩ := pole_shift hp hz s t.bound
    have a := b _ (.of_forall (lat_mem q)) l
    have u := short_value (n:=4) hp (by ugrow [s.tiny]) (h.shape 1) (by ugrow [c, s.pos]) r
    unfold shearShape at u
    have kn : s.w ≲[fee] s.w ^ n := by
      interval_cases n
      · simpa using s.tiny.bound
      · simp only [pow_one]; exact .rfl
    apply u
    ugrow [a, g, s.pos, kn, (show rad q ≐ 1 from hq)]

end

/-! ## Diagonal trace-free Hessian -/

section

def hess (f : V 3 → ℝ) (i : Fin 3) := pd i (pd i f)

variable {p : V 3} (i : Fin 3)

private lemma coord_near {f : V 3 → ℝ} (hf : ContDiffAt ℝ ∞ f p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
  ((hf.of_le (m:=1) (by simp)).eventually (by simp)).mono
    fun _ k => k.differentiableAt one_ne_zero

private lemma hess_mul {f g : V 3 → ℝ} (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    hess (f*g) i p = hess f i p * g p + 2 * pd i f p * pd i g p + f p * hess g i p := by
  have e : pd i (f*g) =ᶠ[𝓝 p] pd i f * g + f * pd i g := by
    filter_upwards [coord_near hf, coord_near hg] with _ a b using pd_mul a b
  have a := hf.differentiableAt (by simp)
  have b := hg.differentiableAt (by simp)
  have c := (hf.pd (m:=∞) i (by simp)).differentiableAt (by simp)
  have d := (hg.pd (m:=∞) i (by simp)).differentiableAt (by simp)
  unfold hess
  rw [(e.pd i).eq_of_nhds, pd_add (c.mul b) (a.mul d), pd_mul c b, pd_mul a d]
  ring

private lemma pd_chain {f : V 3 → ℝ} {g : ℝ → ℝ} {g'}
    (a : DifferentiableAt ℝ f p) (b : HasDerivAt g g' (f p)) :
    pd i (g ∘ f) p = pd i f p * g' :=
  (b.hasFDerivAt.comp p a.hasFDerivAt).pd

private lemma hess_chain {f : V 3 → ℝ} {g g' : ℝ → ℝ} {b}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ∀ x, HasDerivAt g (g' x) x)
    (d : HasDerivAt g' b (f p)) :
    hess (g ∘ f) i p = hess f i p * g' (f p) + pd i f p ^ 2 * b := by
  have e : pd i (g ∘ f) =ᶠ[𝓝 p] pd i f * (g' ∘ f) :=
    (coord_near hf).mono fun _ a => pd_chain i a (hg _)
  have a := hf.differentiableAt (by simp)
  have c := (hf.pd (m:=∞) i (by simp)).differentiableAt (by simp)
  unfold hess
  rw [(e.pd i).eq_of_nhds, pd_mul c (d.differentiableAt.comp p a),
    pd_chain i a d, Function.comp_apply]
  ring

def lag (f : V 3 → ℝ) (i : Fin 3) (p : V 3) :=
  2 * pd i rad p * pd i f p + rad p * (hess f i p + pd i f p ^ 2)

def proj (A : Fin 3 → V 3 → ℝ) (i : Fin 3) (p : V 3) :=
  A i p - (∑ k, A k p) / 2 * (rad p * hess rad i p)

def projected (f : V 3 → ℝ) := proj (lag f)

private lemma rad_pd (hp : p ≠ 0) : pd i rad p = dir p i := by
  rw [pd, fderiv_rad hp, dotProduct_single, mul_one]

private lemma rad_hess (hp : p ≠ 0) :
    hess rad i p = (rad p)⁻¹ * (1-dir p i ^ 2) := by
  let e : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have a : pd i rad =ᶠ[𝓝 p] e ∘ dir :=
    (eventually_ne_nhds hp).mono fun _ b => rad_pd i b
  rw [hess, (a.pd i).eq_of_nhds,
    (e.hasFDerivAt.comp p (differentiableAt_dir hp).hasFDerivAt).pd]
  change fderiv ℝ dir p _ i = _
  rw [fderiv_dir hp, dotProduct_single]
  simp [pow_two]

private lemma proj_rad (hp : p ≠ 0) : proj (hess rad) i p = 0 := by
  have a : ∑ k, dir p k ^ 2 = 1 := by
    simp only [pow_two]; exact rad_eq_one.mp (rad_dir hp)
  unfold proj
  simp_rw [rad_hess _ hp]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, a]
  rw [mul_inv_cancel_left₀ (rad_eq_zero.not.mpr hp)]
  norm_num

private lemma proj_linear {A B : Fin 3 → V 3 → ℝ} (hp : p ≠ 0)
    (a b : ℝ) (e : ∀ j, A j p = a * hess rad j p + b * B j p) :
    proj A i p = b * proj B i p := by
  suffices w : proj A i p = a * proj (hess rad) i p + b * proj B i p by
    rw [w, proj_rad i hp, mul_zero, zero_add]
  simp only [proj, e, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma projected_shear {g : Metric} {T : ℝ} {j k : ℤ}
    (v : Valid g T) (hj : Fits T j) (hk : Fits T k) (hp : p ≠ 0) :
    projected (gain g j k) i p =
      Real.exp (-gain g j k p) * shear (mark g j k) i i p := by
  let f := gain g j k
  have sm : ContDiffAt ℝ ∞ f p :=
    ((smooth_ln (v.ne j k hp)).comp p (v.smooth hj hk _ hp)).sub (smooth_ln hp)
  have id : rad ∘ mark g j k =ᶠ[𝓝 p] rad * (Real.exp ∘ f) :=
    (eventually_ne_nhds hp).mono fun _ => v.gain_rad j k
  change proj (lag f) i p = Real.exp (-f p) * proj (hess (rad ∘ mark g j k)) i p
  symm
  rw [Real.exp_neg, inv_mul_eq_iff_eq_mul₀ (Real.exp_pos _).ne']
  refine proj_linear i hp (Real.exp (f p)) _ fun l => ?_
  have same : hess (rad ∘ mark g j k) l p = hess (rad * (Real.exp ∘ f)) l p :=
    ((id.pd l).pd l).eq_of_nhds
  rw [same, hess_mul l (contDiffAt_rad hp) (Real.contDiff_exp.contDiffAt.comp p sm),
    pd_chain l (sm.differentiableAt (by simp)) (Real.hasDerivAt_exp _),
    hess_chain l sm Real.hasDerivAt_exp (Real.hasDerivAt_exp _), lag,
    Function.comp_apply]
  ring

private lemma hess_vert : hess (rad * lat) i p = 0 := by
  let b : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have e : rad * lat = (b : V 3 → ℝ) := funext fun q =>
    congrArg (fun p => p 2) (rad_smul_dir q)
  have d : pd i b = fun _ => b (Pi.single i 1) :=
    funext fun _ => b.hasFDerivAt.pd
  rw [e, hess, d, pd_const]

private lemma proj_lat (hp : p ≠ 0) :
    proj (fun j p => rad p * pd j lat p ^ 2) i p = geom i p / rad p := by
  have r := rad_eq_zero.not.mpr hp
  have id (j) : rad p * pd j lat p ^ 2 = (rad p)⁻¹ * (e p j)^2 := by
    rw [pd, lat_form hp, dotProduct_single, mul_one, mul_pow, pow_two (rad p)⁻¹,
      mul_assoc, mul_inv_cancel_left₀ r]
  have sum : ∑ j, (e p j)^2 = 1 - lat p ^ 2 := by
    simp only [pow_two]
    change e p ⬝ᵥ e p = _
    conv_lhs => rhs; rw [e]
    rw [dotProduct_sub, dotProduct_smul, e_perp hp, smul_zero, sub_zero, dotProduct_comm, pole_dot]
    simp [e, pole, lat]
  simp only [proj, id, ← Finset.mul_sum, sum, rad_hess i hp, mul_inv_cancel_left₀ r, geom]
  ring

private lemma projected_axis (hp : p ≠ 0) {f f' : ℝ → ℝ} {b}
    (s : ∀ x, HasDerivAt f (f' x) x) (d : HasDerivAt f' b (lat p)) :
    projected (f ∘ lat) i p = (b + f' (lat p)^2) * (geom i p / rad p) := by
  rw [← proj_lat i hp]
  refine proj_linear i hp (-(lat p * f' (lat p))) _ fun j => ?_
  have a := smooth_lat hp
  rw [lag, hess_chain j a s d, pd_chain j (a.differentiableAt (by simp)) (s _)]
  have e := (hess_mul j (contDiffAt_rad hp) a).symm.trans (hess_vert j)
  linear_combination f' (lat p) * e

lemma projected_avg (hp : p ≠ 0) {v r : ℝ → ℝ} (t : ℝ)
    (h : ContDiff ℝ ∞ (J v r t)) :
    projected (fun p => t * J v r t (lat p)) i p =
      t * shearShape (U v r t) i p := by
  let f := J v r t
  exact (projected_axis i hp
    (fun x => (h.differentiable (by simp) x).hasDerivAt.const_mul t)
    (f' := fun x => t * deriv f x)
    (((smD h).differentiable (by simp) _).hasDerivAt.const_mul t)).trans
    (by unfold shearShape U f; ring)

end

lemma Valid.shear_sm {g : Metric} {T : ℝ} {i j : ℤ} {p : V 3}
    (h : Valid g T) (hi : Fits T i) (hj : Fits T j) (hp : p ≠ 0) (a : Fin 3) :
    ContDiffAt ℝ ∞ (shear (mark g i j) a a) p := by
  have Hess (f : V 3 → ℝ) (sm : ContDiffAt ℝ ∞ f p) (i) :
      ContDiffAt ℝ ∞ (hess f i) p :=
    (sm.pd (m:=∞) i (by simp)).pd i (by simp)
  have m := Hess _ ((contDiffAt_rad (h.ne i j hp)).comp p (h.smooth hi hj _ hp))
  exact (m a).sub (((ContDiffAt.sum fun i _ => m i).div_const _).mul
    ((contDiffAt_rad hp).mul (Hess _ (contDiffAt_rad hp) a)))

/-! ## Transfer finite type -/

variable [Request] [Design] [Scene]

private lemma projected_pair {p : Hy (V 3)} {f g : Hy (V 3 → ℝ)} {ε : Hy ℝ}
    (hp : Shell p) (h : PairAt fee 6 ε f g p p) (i : Fin 3) :
    PairAt fee 4 ε (projected f i) (projected g i) p p := by
  have r (n) : PairAt fee n ε rad rad p p := .refl (rad_probe _ hp n)
  have c (b : ℝ) : PairAt fee 4 ε (fun _ => b) (fun _ => b) p p :=
    .refl (.const (.const _))
  have l (j) : PairAt fee 4 ε (lag f j) (lag g j) p p := by
    have d := (h.pd j).of_le (by decide : 4 ≤ 5)
    unfold lag
    simp only [pow_two]
    exact (((c _).mul ((r _).pd j)).mul d).add
      ((r _).mul (((h.pd j).pd j).add (d.mul d)))
  unfold projected proj
  simp only [Fin.sum_univ_three, div_eq_mul_inv]
  exact (l i).sub (((((l _).add (l _)).add (l _)).mul (c _)).mul
    ((r _).mul (((r _).pd i).pd i)))

variable [Rudder] [Book] [Clearance] [RudderOK] [Sparse] [Pace] [PaceOK] [AstroSize]
namespace Trial
variable {g : Hy Metric} {T : Hy ℝ} {i j : Hy ℤ} {p : Hy (V 3)}
    (h : Trial g T)
include h

lemma shape_small (s : Ev (Journey T i j)) (lt : Ev (j < i)) (hp : Shell p)
    (a : Fin 3)
    (small : JetAt fee 4 height⁻¹ (shear (mark g i j) a a) p) :
    jnorm 4 (shearShape (U Rudder.now.v Rudder.now.r (dur i j)) a) p ≺[fee] 1 := by
  have err := (projected_pair hp
    (PairAt.mk_same (h.gain_probe s _ hp 6)
      (prediction_probe (s.mono Journey.time) _ hp 6)
      (h.compare s hp 6)) a).symm.sub_jet
  have w : JetAt fee 4 (1 * height⁻¹) (projected (gain g i j) a) p := by
    refine ((h.inverse_probe s _ hp 4).mul small (.const _)).congr ?_
    filter_upwards [s, h.valid, hp.ne] with _ s v ne
    exact (eventually_ne_nhds ne).mono fun _ => projected_shear a v s.fst s.snd
  have t : Ev (tick ≤ dur i j ∧ 0 < dur i j) := by
    filter_upwards [tick_size.2, lt] with _ b l
    refine ⟨?_, dur_pos b l⟩
    unfold dur
    exact le_mul_of_one_le_right b.le (by exact_mod_cast (by omega : (1:ℤ) ≤ i-j))
  let E : Hy ℝ := |dur i j * M^(1/200:ℝ)| + |1 * height⁻¹|
  have tiny : (dur i j)⁻¹ * E ≺[fee] 1 := by
    unfold E
    price [height_tiny, t, tick_size]
  suffices z : JetAt fee 4 ((dur i j)⁻¹ * E)
      (shearShape (U Rudder.now.v Rudder.now.r (dur i j)) a) p from
    z.bound.trans_strict tiny
  refine (((err.mono (B:=E) (by unfold E; ugrow [])).add
    (w.mono (by unfold E; ugrow []))).const_smul .rfl).congr ?_
  filter_upwards [hp.ne, t, (steady.mildJ r_mild (s.mono Journey.time)).sm] with _ ne pos sm
  filter_upwards [eventually_ne_nhds ne] with q ne
  rw [sub_add_cancel, smul_eq_mul, show projected (prediction i j) a q = _
    from projected_avg a ne _ sm, inv_mul_cancel_left₀ pos.2.ne']

theorem finite_test (s : Ev (Journey T i j)) (lt : Ev (j < i)) (hp : Shell p) :
    Ev (∃ (l : List (Fin 3)) (a b : Fin 3), l.length ≤ 4 ∧
      height⁻¹ ≤ |pds l (shear (mark g i j) a b) p|) := by
  by_contra bad
  have t := s.mono Journey.time
  refine finite_shape (steady.mildU r_mild t)
    ((Clearance.clear.and t).mono fun c => c.1.strip _ c.2)
    ((Clearance.clear.and t).mono fun c => c.1.pole _ c.2)
    hp (fun a => h.shape_small s lt hp a ?_)
  refine JetAt.of_bound (B:=max 1 ((Fintype.card (Fin 3) : ℕ) : ℝ)^4 * height⁻¹)
    (by ugrow []) ?_
  filter_upwards [s, h.valid, hp.ne, ev_not.mpr bad] with _ s v ne b
  have sm := (v.shear_sm s.fst s.snd ne a).of_le
    (m:=((4:ℕ) : ℕ∞ω)) (WithTop.coe_le_coe.mpr le_top)
  exact ⟨sm, jnorm_le_of_pds sm (fun l le =>
    le_of_not_ge (fun t => b ⟨l, a, a, le, t⟩))⟩

theorem early_test : Ev (EarlyTest g) := by
  have a : Ev (∀ k, EarlyMark k → 0 < k → ∀ p, InBand p →
      ∃ (l : List (Fin 3)) (i j : Fin 3), l.length ≤ 4 ∧
        height⁻¹ ≤ |pds l (shear (mark g k 0) i j) p|) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun si => ev_imp.mpr fun lt =>
      ev_forall.mpr fun _ => ev_imp.mpr fun p =>
        h.finite_test (h.early si) lt (by aprice [p])
  have b : Ev (∀ i j, EarlyMark i → EarlyMark j → ∀ p, InBand p →
      rad (mark g i j p) ≤ height ∧ ‖fderiv ℝ (mark g i j) p‖ ≤ height) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun si =>
      ev_imp.mpr fun sj => ev_forall.mpr fun _ => ev_imp.mpr fun p =>
        h.early_size si sj (by aprice [p])
  filter_upwards [a, b] with _ a b using
    ⟨a _, fun x y p hp => (b _ _ x y p hp).1,
      fun x y p hp => (b _ _ x y p hp).2⟩

end Trial

/-- Optical estimates for marked returns. -/
theorem markTheory [FlowTheory] [CrossTheory] : MarkTheory := by
  refine ⟨?_⟩
  intro g T c r range weight fit
  have h : Trial g T := {
    valid := (c.good.and r).mono fun p => valid p.1 p.2
    range := range
    fit := fit
    short := fun s => crossing c r s
  }
  exact ⟨c, r, h.rates weight, h.early_test, h.view_test⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Astro.markTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro

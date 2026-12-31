module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge.Spectrum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTropic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Angular synthesis plans and channel transmission

Internal proof for angular synthesis (ADS `isynth`).
Aim of the file: a small interaction-error bound (`Plan.gap_bound`) for
each pair of slice i (on the spectrum side of the parametrix) and
channel j (on the coefficients side).

* First we plan the weights and work out their allowances.
  For example, we will be able to use the fee `toll` for
  each packet, even in the low slice with many packets.
* Then we analyze one channel. First coarse controls: liftability,
  bandwidth, pricing. Then the interaction with a packet on the
  parametrix side. We use disjointness and pricing when possible;
  in the remaining, regular window we use the cloud estimates.
* Finally we deal with the slices themselves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KTropic ZoomCalc.ZMerge ZoomCalc.ZMove.Side ZoomCalc.ZRead KArith

section
open ZoomCalc

section
variable [Zoom] {x y : K} {p q a : ℝ}

structure Titer (p : ℝ) (x : K) : Prop where
  ok : ExpOK x
  exact : ExactPrice p x.exp

namespace Titer

theorem pos (h : Titer p x) : 0 < x.exp :=
  (K.exp_nonneg h.ok).lt_of_ne (Ne.symm (by zprice [h.exact]))

theorem zero : Titer 0 0 :=
  ⟨.zero, by rw [K.exp_zero]; zprice []⟩

theorem log (hy : 0 < y) (price : ExactPrice p y) : Titer p y.log :=
  ⟨.log y, by rw [K.exp_log hy]; exact price⟩

theorem neg (h : Titer p x) : Titer (-p) (-x) :=
  ⟨(K.exp_pos_iff h.ok).mp h.pos, by rw [K.exp_neg h.ok h.pos]; exact h.exact.inv⟩

theorem add (h : Titer p x) (g : Titer q y) : Titer (p+q) (x+y) :=
  ⟨h.ok.add g.ok, by rw [K.exp_add h.ok g.ok]; exact h.exact.mul g.exact⟩

theorem sub (h : Titer p x) (g : Titer q y) : Titer (p-q) (x-y) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

private theorem mul_upper (h : Titer p x) (ha : 0 < a) :
    ExpOK (K.real a * x) ∧ Price (a*p) (K.real a * x).exp := by
  have g (r : ℝ) (lt : r < a*p) : K.real a * x < (mon r).log := by
    obtain ⟨s, rfl⟩ : ∃ s, r = a*s := ⟨_, (mul_div_cancel₀ r ha.ne').symm⟩
    calc K.real a * x
      _ < K.real a * (mon s).log := mul_lt_mul_of_pos_left
        ((K.price_exp_iff h.ok).mp h.exact.price _ ((mul_lt_mul_iff_right₀ ha).mp lt))
        (by zprice +sign [ha])
      _ = _ := by rw [K.log_mon, K.log_mon, map_mul]; ring
  obtain ⟨r, lt⟩ := exists_lt (a*p)
  have ok := expOK_iff.mpr ⟨_, (g _ lt).le⟩
  exact ⟨ok, (K.price_exp_iff ok).mpr g⟩

private theorem mul_pos (h : Titer p x) (ha : 0 < a) : Titer (a*p) (K.real a * x) := by
  obtain ⟨ok, v⟩ := h.mul_upper ha
  obtain ⟨ok', v'⟩ := h.neg.mul_upper ha
  simp only [mul_neg] at ok' v'
  have pos := (K.exp_pos_iff ok).mpr ok'
  rw [K.exp_neg ok pos] at v'
  exact ⟨ok, by zprice [pos, v, v']⟩

theorem mul (h : Titer p x) (a : ℝ) : Titer (a*p) (K.real a * x) := by
  rcases lt_trichotomy 0 a with g|rfl|g
  · exact h.mul_pos g
  · simpa using zero
  · simpa using h.neg.mul_pos (neg_pos.mpr g)

end Titer
end

variable [Request] [Design]

section
variable [Block]

theorem logPower_exact (a : ℝ) : ExactPrice 0 (logPower a) := by
  simpa [logPower] using ((Titer.log K.logSize_pos .logSize).mul a).exact

theorem logPower_add (a b : ℝ) : logPower (a+b) = logPower a * logPower b := by
  unfold logPower
  rw [map_add, add_mul, K.exp_add (logPower_ok _) (logPower_ok _)]

@[simp] theorem logPower_zero : logPower 0 = 1 := by simp [logPower]

theorem logPower_huge {a : ℝ} (ha : 0 < a) (D : ℝ) :
    K.real D ≤ logPower a := by
  have d := K.log_lt_log (by zprice +sign [Real.exp_pos (D/a)])
    (K.real_lt_logSize (Real.exp (D/a)))
  rw [K.log_real, Real.log_exp] at d
  have h : K.real D < K.real a * K.logSize.log :=
    calc
      _ = K.real a * K.real (D/a) := by rw [←map_mul, mul_div_cancel₀ D ha.ne']
      _ < _ := mul_lt_mul_of_pos_left d (by zprice +sign [ha])
  exact h.le.trans ((le_add_of_nonneg_right zero_le_one).trans
    (K.add_one_le_exp (logPower_ok _)))

theorem logPower_pow (a : ℝ) (m : ℕ) : logPower a ^ m = logPower (a*m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, logPower_add]

end

/-- Schedule. Frequencies go through d^-(1+e), with a tightening of
the weights after d^-(1+g). `pin` is the target price. -/
structure Plan where
  repair : Bool
  e : ℝ
  g : ℝ
  r : ℝ
  s : ℝ
  t : ℝ
  pin : ℝ
  r_one : 1 ≤ r
  rg : r ≤ 1+g
  geGap : g < e
  e_le : e ≤ a₁
  s_one : 1 ≤ s
  t_pos : 0 < t
  admit : s*g+20 ≤ pin
  abundant : repair = true → c 59.4 ≤ s*(2*Mem.satGap)

def basePlan : Plan where
  repair := false
  e := a₁/8
  g := a₁/16
  r := 1+a₁/32
  s := 1
  t := Jj/(10*a₁)
  pin := 100
  r_one := by price []
  rg := by price []
  geGap := by price []
  e_le := by price []
  s_one := le_rfl
  t_pos := by price []
  admit := by price []
  abundant := by simp

def repairPlan {r e : ℝ} (h : baseTier ≤ r) (g : r < 1+e) (e_le : e ≤ a₁) :
    Plan where
  repair := true
  e := e
  g := r-1
  r := r
  s := c 59.5
  t := c 62 / (e-(r-1))
  pin := c 59.9
  r_one := by price [h]
  rg := by price []
  geGap := by price [g]
  e_le := e_le
  s_one := by price []
  t_pos := by price [g]
  admit := by price [h, g, e_le]
  abundant := by intro; price []

namespace Plan
variable (P : Plan)

theorem g_nn : 0 ≤ P.g := by price [P.r_one, P.rg]

theorem e_pos : 0 < P.e := P.g_nn.trans_lt P.geGap

theorem re : P.r < 1+P.e := by price [P.rg, P.geGap]

theorem r_light : P.r < 1.25 := by price [P.re, P.e_le]

def depth : ℕ := ⌈P.s+P.t+1⌉₊

def ε : ℝ := 0.001 / P.depth

def endpoint : ℝ := P.s*P.e+P.t*(P.e-P.g)

theorem depth_ge : P.s+P.t+1 ≤ P.depth := Nat.le_ceil _

theorem ε_pos : 0 < P.ε := by
  unfold ε; price [P.depth_ge, P.s_one, P.t_pos]

theorem ε_mul : P.ε*P.depth = (0.001 : ℝ) :=
  div_mul_cancel₀ _ (by price [P.depth_ge, P.s_one, P.t_pos])

variable [Block]

def sat (i : K) := P.repair && satellite i

def W : K → K := downWeight (K.real P.s) (K.real P.t) (last P.g)

def slack := logPower P.ε

/-- Log-small factor in the frequency scale. We ask that the inverse
to power `depth` (a huge but fixed number here) should still be a modest
power of log. -/
def squeeze := P.slack⁻¹ ^ 2

def n (i : K) := P.squeeze * dy i / mon 1

abbrev tape := chanZ P.e

theorem zero : 0 ∈ P.tape.set := zero_chanZ P.e_pos.le
theorem top : last P.e ∈ P.tape.set :=
  mem_chanZ.mpr ⟨last_int _, last_nonneg P.e_pos.le, le_rfl⟩
theorem elbow : last P.g ∈ P.tape.set :=
  mem_chanZ.mpr ⟨last_int _, last_nonneg P.g_nn, last_mono P.geGap.le⟩

theorem sat_patch : Patch P.tape.set (fun i => P.sat i = true) :=
  ((Patch.const (P.repair = true)).and (patch_sat _)).congr fun _ _ =>
    Bool.and_eq_true_iff.symm

theorem slack_pos : 0 < P.slack := logPower_pos _
theorem slack_exact : ExactPrice 0 P.slack := logPower_exact _
theorem slack_huge (D : ℝ) : K.real D ≤ P.slack := logPower_huge P.ε_pos _

theorem slack_pow : P.slack ^ P.depth = logPower 0.001 := by
  rw [slack, logPower_pow, P.ε_mul]

theorem squeeze_pos : 0 < P.squeeze := pow_pos (inv_pos.mpr P.slack_pos) _
theorem squeeze_exact : ExactPrice 0 P.squeeze := by
  unfold squeeze; zprice [P.slack_exact]

variable {i j : K} {p : ℝ}

theorem little (hi : i ∈ P.tape.set) : P.n i * width i = P.squeeze := by
  unfold n width; field_simp [(mon_pos 1).ne', (dy_pos hi).ne']

theorem n_scale (hi : i ∈ P.tape.set) : Scale (P.n i) := by
  unfold n
  constructor
  · zprice +sign [P.squeeze_exact, P.squeeze_pos, dy_low hi, dy_pos hi]
  · zprice [P.squeeze_exact, dy_price hi, P.e_le]

theorem np (hi : i ∈ P.tape.set) : 0 < P.n i := (P.n_scale hi).pos

theorem n_mono (hj : j ∈ P.tape.set) (h : i ≤ j) : P.n i ≤ P.n j :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (dy_mono (dy_OK hj) h) P.squeeze_pos.le)
    (mon_pos 1).le

theorem lifts_n : LiftsOn P.n P.tape.set := by
  unfold n
  exact ((LiftsOn.const _).mul (lifts_dy _)).div (.const _) fun _ _ => (mon_pos _).ne'

theorem n_zero_price : Price (-P.r) (P.n 0) := by
  rw [n, dy_zero]
  zprice [P.squeeze_exact, P.r_one]

theorem n_top_exact : ExactPrice (-(1+P.e)) (P.n (last P.e)) := by
  rw [n]
  zprice [P.squeeze_exact, dy_last_exact P.e]

/-- Negative log-weight before log-two factor. -/
def stair (i : K) := K.real P.s*i + K.real P.t * max 0 (i-last P.g)

def expo (i : K) := -P.stair i * K.log 2

theorem rs : 1 ≤ K.real P.s := by simpa using K.real_strictMono.monotone P.s_one

theorem rt : 0 ≤ K.real P.t := by zprice +sign [P.t_pos]

theorem expo_le (hi : i ∈ P.tape.set) : P.expo i ≤ 0 := by
  apply mul_nonpos_of_nonpos_of_nonneg _ log_two_pos.le
  exact neg_nonpos.mpr (add_nonneg (mul_nonneg (zero_le_one.trans P.rs)
    (mem_chanZ.mp hi).2.1) (mul_nonneg P.rt (le_max_left ..)))

theorem expo_ok (hi : i ∈ P.tape.set) : ExpOK (P.expo i) :=
  .of_nonpos (P.expo_le hi)

theorem W_le (hi : i ∈ P.tape.set) : P.W i ≤ 1 :=
  (K.exp_le_exp .zero (P.expo_le hi)).trans_eq K.exp_zero

theorem lifts_W : LiftsOn P.W P.tape.set := by
  show LiftsOn (fun i => (P.expo i).exp) _
  exact LiftsOn.exp (by unfold expo stair; zread) (fun _ hi => P.expo_ok hi)

/-- The dyadic-price exponent: valuation of inverse dyadic. -/
structure Loc (i : K) (p : ℝ) : Prop where
  mem : i ∈ P.tape.set
  dy_exact : ExactPrice (-p) (dy i)

theorem loc (hi : i ∈ P.tape.set) : ∃ p, P.Loc i p := by
  obtain ⟨p, h⟩ := exists_exact (dy_pos hi).ne'
  exact ⟨-p, hi, by rw [neg_neg]; exact h⟩

theorem loc_elbow : P.Loc (last P.g) P.g := ⟨P.elbow, dy_last_exact _⟩

namespace Loc
variable {P}

theorem nonneg (h : P.Loc i p) : 0 ≤ p := by zprice [dy_low h.mem, h.dy_exact]
theorem le (h : P.Loc i p) : p ≤ P.e := by zprice [dy_price h.mem, h.dy_exact]

theorem n_exact (h : P.Loc i p) : ExactPrice (-(1+p)) (P.n i) := by
  unfold n; zprice [P.squeeze_exact, h.dy_exact]

theorem monotone {q : ℝ} (h : P.Loc i p) (g : P.Loc j q) (v : i ≤ j) : p ≤ q := by
  zprice +sign [h.n_exact, g.n_exact, P.np h.mem, P.n_mono g.mem v]

theorem titer (h : P.Loc i p) : Titer (-p) (i*K.log 2) :=
  ⟨dy_OK h.mem, h.dy_exact⟩

theorem crest (h : P.Loc i p) :
    Titer (-max 0 (p-P.g)) (max 0 (i-last P.g) * K.log 2) := by
  rcases le_total i (last P.g) with v | v
  · rw [max_eq_left (sub_nonpos.mpr (h.monotone P.loc_elbow v)),
      max_eq_left (sub_nonpos.mpr v), neg_zero, zero_mul]
    exact .zero
  rw [max_eq_right (sub_nonneg.mpr (P.loc_elbow.monotone h v)),
    max_eq_right (sub_nonneg.mpr v), sub_mul, neg_sub, ← neg_sub_neg]
  exact h.titer.sub P.loc_elbow.titer

theorem budget (h : P.Loc i p) :
    Titer (P.s*p+P.t*max 0 (p-P.g)) (P.expo i) := by
  have a := (h.titer.mul P.s).add (h.crest.mul P.t)
  rw [expo, stair, neg_mul, add_mul, mul_assoc, mul_assoc (K.real P.t)]
  rw [mul_neg, mul_neg, ← neg_add] at a
  simpa only [neg_neg] using a.neg

theorem W_exact (h : P.Loc i p) :
    ExactPrice (P.s*p+P.t*max 0 (p-P.g)) (P.W i) := h.budget.exact

end Loc

theorem wp (hi : i ∈ P.tape.set) : 0 < P.W i :=
  let ⟨_, h⟩ := P.loc hi
  h.budget.pos

theorem W_log (hi : i ∈ P.tape.set) : (P.W i).log = P.expo i :=
  K.log_exp (P.expo_ok hi) (P.wp hi)

theorem W_price (hi : i ∈ P.tape.set) : Price 0 (P.W i) := by
  zprice +sign [P.wp hi, P.W_le hi]

theorem W_target (hi : i ∈ P.tape.set) (h : Price (-P.r) (P.n i)) :
    Low (P.pin-20) (P.W i) := by
  obtain ⟨p, g⟩ := P.loc hi
  have v : p ≤ P.g := by zprice [h, g.n_exact, P.rg]
  have w := g.W_exact
  rw [max_eq_left (sub_nonpos.mpr v), mul_zero, add_zero] at w
  zprice [w, P.admit, mul_le_mul_of_nonneg_left v (zero_le_one.trans P.s_one)]

theorem W_top (hi : i ∈ P.tape.set) (h : Price 0 (width i * P.n (last P.e))) :
    Price P.endpoint (P.W i) := by
  obtain ⟨p, g⟩ := P.loc hi
  unfold width at h
  have : p = P.e := by zprice [g.le, g.dy_exact, h, P.n_top_exact]
  subst p
  have w := g.W_exact
  rw [max_eq_right (sub_nonneg.mpr P.geGap.le)] at w
  exact w.price

theorem W_sat (hi : i ∈ P.tape.set) (s : P.sat i = true) :
    Price (c 59.4) (P.W i) := by
  obtain ⟨r, t⟩ := Bool.and_eq_true_iff.mp s
  obtain ⟨p, g⟩ := P.loc hi
  have v : 2*Mem.satGap ≤ p := by zprice [g.dy_exact, sat_high hi t]
  zprice [g.W_exact, P.abundant r, mul_le_mul_of_nonneg_left v (zero_le_one.trans P.s_one),
    P.t_pos]

/-! ## Geometric decay allowances

We aim to preserve geometric decay in |i-j| **after** the weights.
For j≥i we have plenty of room. For j<i the fee may be tiny but we know
the worst decay exponent. Lemmas `due_fwd`, `due_rev`.
-/

def decay (i j : K) := min (P.n i / P.n j) (P.n j / P.n i)

def due (i j : K) := P.decay i j * (P.W i / P.W j)

theorem decay_pos (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) :
    0 < P.decay i j :=
  lt_min (div_pos (P.np hi) (P.np hj)) (div_pos (P.np hj) (P.np hi))

theorem due_pos (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) :
    0 < P.due i j :=
  mul_pos (P.decay_pos hi hj) (div_pos (P.wp hi) (P.wp hj))

theorem decay_fwd (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) (h : i ≤ j) :
    P.decay i j = P.n i / P.n j :=
  min_eq_left (div_le_div₀ (P.np hj).le (P.n_mono hj h) (P.np hi) (P.n_mono hj h))

theorem decay_rev (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) (h : j ≤ i) :
    P.decay i j = P.n j / P.n i :=
  (min_comm ..).trans (P.decay_fwd hj hi h)

theorem log_ratio (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) :
    (P.n i / P.n j).log = (i-j)*K.log 2 := by
  have g : P.n i / P.n j = dy i / dy j := by
    rw [n, n, div_div_div_cancel_right₀ (mon_pos 1).ne',
      mul_div_mul_left _ _ P.squeeze_pos.ne']
  rw [g, K.log_div (dy_pos hi).ne' (dy_pos hj).ne', dy_log hi, dy_log hj, sub_mul]

theorem log_due (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) :
    (P.due i j).log = (P.decay i j).log + (P.expo i - P.expo j) := by
  rw [due, K.log_mul (P.decay_pos hi hj).ne'
      (div_pos (P.wp hi) (P.wp hj)).ne',
    K.log_div (P.wp hi).ne' (P.wp hj).ne', P.W_log hi, P.W_log hj]

private theorem one_of_log {x : K} (p : 0 < x) (h : 0 ≤ x.log) : 1 ≤ x :=
  (K.exp_zero.symm.trans_le (K.exp_le_exp (.log _) h)).trans_eq (K.exp_log p)

theorem due_fwd (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) (h : i ≤ j) :
    1 ≤ P.due i j := by
  have m : max 0 (i-last P.g) ≤ max 0 (j-last P.g) :=
    max_le_max le_rfl (sub_le_sub_right h _)
  have v : j-i ≤ P.stair j - P.stair i := by
    unfold stair; karith [m * P.rt, h * P.rs]
  apply one_of_log (P.due_pos hi hj)
  rw [P.log_due hi hj, P.decay_fwd hi hj h, P.log_ratio hi hj]
  unfold expo; karith [v * log_two_pos]

theorem due_rev (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) (h : j ≤ i) :
    1 ≤ P.due i j * (P.n i / P.n j)^P.depth := by
  have d : K.real P.s + K.real P.t + 1 ≤ P.depth := by
    simpa using K.real_strictMono.monotone P.depth_ge
  have m : max 0 (i-last P.g) ≤ max 0 (j-last P.g) + (i-j) := by
    apply max_le
    · exact add_nonneg (le_max_left ..) (sub_nonneg.mpr h)
    · karith [le_max_right 0 (j-last P.g)]
  have v : (i-j)+(P.stair i-P.stair j) ≤ P.depth*(i-j) := by
    unfold stair; karith [m * P.rt, h * d]
  have z := pow_pos (div_pos (P.np hi) (P.np hj)) P.depth
  apply one_of_log (mul_pos (P.due_pos hi hj) z)
  rw [K.log_mul (P.due_pos hi hj).ne' z.ne',
    K.log_pow, P.log_due hi hj, P.decay_rev hi hj h, P.log_ratio hi hj, P.log_ratio hj hi]
  unfold expo; karith [v * log_two_pos]

/-! ## Allowances for an elementary interaction

Test frequency `x` in the packet for tape row `i`; source channel `j`.
-/

structure Test (i x : K) : Prop where
  mem : i ∈ P.tape.set
  one : 1 ≤ x
  le : x ≤ P.n i
  lead : i ≠ 0 → x = P.n i

/-- Fee as a function of frequency x. The ratio x/n(i) will help
with summability at i=0; we don't always have to exploit this ratio,
as the number of terms for this row is also bounded by order log. -/
def toll (i j x : K) :=
  P.due i j * (K.logSize⁻¹ + x / P.n i) / c 10

variable {x : K}

theorem test_main (hi : i ∈ P.tape.set) : P.Test i (P.n i) :=
  ⟨hi, (P.n_scale hi).one, le_rfl, fun _ => rfl⟩

variable {P}

theorem Test.pos (h : P.Test i x) : 0 < x := one_pos.trans_le h.one

theorem Test.scale (h : P.Test i x) : Scale x :=
  ⟨h.one, (P.n_scale h.mem).price.of_le h.pos.le h.le⟩

theorem toll_pos (h : P.Test i x) (hj : j ∈ P.tape.set) : 0 < P.toll i j x := by
  unfold toll; ktropic [P.due_pos h.mem hj, h.pos, P.np h.mem, K.logSize_pos]

theorem toll_low (h : P.Test i x) {a : ℝ}
    (v : Low a (P.due i j)) : Low a (P.toll i j x) := by
  unfold toll
  zprice +sign [h.pos, P.np h.mem, v, ExactPrice.logSize, K.logSize_pos]

theorem Test.cold (h : P.Test 0 x) : Price 0 (x*mon 1) := by
  have v := h.le
  rw [n, dy_zero] at v
  zprice +sign [h.pos, v, P.squeeze_exact]

theorem toll_abundant (h : P.Test i x) (hj : j ∈ P.tape.set) (s : P.sat j = true)
    (w : Price 0 (x*mon 1)) : Low (- (c 59.3 : ℝ)) (P.toll i j x) := by
  have a : Price 0 (dy i) := by
    by_cases z : i = 0
    · rw [z, dy_zero]; zprice []
    rw [h.lead z, n] at w
    zprice [w, P.squeeze_exact]
  have v : P.Loc i 0 := ⟨h.mem, by rw [neg_zero]; exact ⟨a, dy_low h.mem⟩⟩
  have e : ExactPrice 0 (P.W i) := by
    simpa [P.g_nn] using v.W_exact
  have d : Low 2 (P.decay i j) := by
    obtain ⟨p, g⟩ := P.loc hj
    rcases le_total i j with k|k
    · rw [P.decay_fwd h.mem hj k]
      zprice [v.n_exact, g.n_exact, g.le, P.e_le]
    · rw [P.decay_rev h.mem hj k]
      zprice [v.n_exact, g.n_exact, g.nonneg]
  apply toll_low h
  unfold due
  zprice [e, d, P.W_sat hj s, P.wp hj]

theorem toll_regular (h : P.Test i x) (hj : j ∈ P.tape.set) (w : Price 0 (x*width j)) :
    Low 0 (P.toll i j x) := by
  apply toll_low h
  rcases le_or_gt i j with k|k
  · zprice +sign [P.due_fwd h.mem hj k]
  have ne : i ≠ 0 := ((mem_chanZ.mp hj).2.1.trans_lt k).ne'
  rw [h.lead ne] at w
  have v : Price 0 (P.n i/P.n j) := by zprice [w, P.little hj, P.squeeze_exact]
  zprice +sign [P.due_rev h.mem hj k.le, v]

variable (P)

theorem due_depth (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) :
    1 ≤ P.due i j * (1 + (P.n i / P.n j)^P.depth) := by
  rcases le_total i j with k|k
  · exact one_le_mul_of_one_le_of_one_le (P.due_fwd hi hj k)
      (le_add_of_nonneg_right (pow_nonneg (div_pos (P.np hi) (P.np hj)).le _))
  · exact (P.due_rev hi hj k).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (P.due_pos hi hj).le)

end Plan

/-- Window adequate for regular-case estimates with budget `b`. -/
structure Fund [Block] (sat : Bool) (ℓ n x b : K) : Prop where
  pos : 0 < b
  low : Low 0 b
  soft : Price 0 (x*ℓ)
  high : sat = true → ¬ Price 0 (x*mon 1)
  near : x ≤ 16*n → x*ℓ ≤ 1 ∧
    ∃ ε, 0 < ε ∧ c 10.08 * logPower ε * (x*ℓ) ≤ b
  trace :
    (sat = false ∧ x*ℓ ≤ 1 ∧ c 10.08 * (hair + logPower (-1/5) * (x*ℓ)) ≤ b) ∨
    ∃ j D, Kernel.Localized j D ∧
      c 10.07 * K.real D * logPower (-1/5) * bonus x ℓ ^ 15 / (x*ℓ)^(2*j) ≤ b

namespace Plan
variable [Block] (P : Plan) {i j x : K}

theorem little_slack (hj : j ∈ P.tape.set) : P.n j * width j = P.slack⁻¹ ^ 2 :=
  P.little hj

theorem near_small (hj : j ∈ P.tape.set) (g : 0 < x) (k : x ≤ 16 * P.n j) :
    x * width j ≤ 1 := by
  ktropic [P.np hj, P.little_slack hj, width_pos hj, g, k, P.slack_huge (c 10)]

theorem due_near (h : P.Test i x) (hj : j ∈ P.tape.set) (k : x ≤ 16 * P.n j) :
    1 ≤ P.due i j * K.real (1+16^P.depth) ∧ P.n i ≤ 16 * P.n j := by
  have z : P.n i ≤ 16 * P.n j := by
    by_cases v : i = 0
    · rw [v]
      exact (P.n_mono hj (mem_chanZ.mp hj).2.1).trans (by karith [P.np hj])
    rw [h.lead v] at k; exact k
  simp only [map_add, map_one, map_pow, map_ofNat]
  refine ⟨(P.due_depth h.mem hj).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (pow_le_pow_left₀ (div_pos (P.np h.mem) (P.np hj)).le
      ((div_le_iff₀ (P.np hj)).mpr z) _) _) (P.due_pos h.mem hj).le), z⟩

theorem paid_near (h : P.Test i x) (hj : j ∈ P.tape.set) (k : x ≤ 16 * P.n j) :
    c 10.08 * P.slack * (x * width j) ≤ P.toll i j x / c 10.6 := by
  let D : ℝ := 1+16^P.depth
  obtain ⟨a, n⟩ := P.due_near h hj k
  change 1 ≤ P.due i j * K.real D at a
  have d : 0 < D := by unfold D; positivity
  unfold toll
  ktropic [P.slack_pos, h.pos, P.np h.mem, P.np hj, width_pos hj, P.little_slack hj,
    n, P.due_pos h.mem hj, d, a, K.logSize_pos, P.slack_huge (c 10.7 * D)]

theorem paid_cold (h : P.Test 0 x) (hj : j ∈ P.tape.set) :
    x * width j ≤ 1 ∧
      c 10.08 * (hair + logPower (-1/5)*(x*width j)) ≤ P.toll 0 j x / c 10.6 := by
  have k := (mem_chanZ.mp hj).2.1
  have n := P.n_mono hj k
  have z : logPower (-1/5) ≤ 1 := logPower_zero ▸ logPower_mono (by norm_num)
  refine ⟨P.near_small hj h.pos (h.le.trans (n.trans (by karith [P.np hj]))), ?_⟩
  unfold toll hair
  ktropic [h.pos, P.np h.mem, P.np hj, width_pos hj, P.little_slack hj, n,
    P.due_fwd h.mem hj k, K.logSize_pos, P.slack_huge (c 10.7), z, logPower_pos (-1/5)]

theorem depth_ratio (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) :
    1 ≤ P.due i j * (1 + (P.n i * width j)^P.depth * logPower 0.001 ^ 2) := by
  have g : P.n i / P.n j = P.n i * width j * P.slack^2 := by
    rw [div_eq_iff (P.np hj).ne', mul_assoc, mul_assoc, mul_comm (P.slack^2), ← mul_assoc
      (width j), mul_comm (width j), P.little_slack hj,
      inv_pow, inv_mul_cancel₀ (pow_pos P.slack_pos 2).ne', mul_one]
  have v := P.due_depth hi hj
  rwa [g, mul_pow, pow_right_comm, P.slack_pow] at v

private theorem reserve {z : ℝ} (hz : 0 < z) (D : ℝ) :
    K.real D * logPower (-z) ≤ 1 := by
  have v := logPower_huge hz D
  calc
    _ ≤ logPower z * logPower (-z) := mul_le_mul_of_nonneg_right v (logPower_pos _).le
    _ = _ := by rw [← logPower_add, add_neg_cancel, logPower_zero]

private theorem depth_pay (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) (D : ℝ) (d : 0 < D) :
    K.real D * logPower (-1/5) / (1 + (P.n i * width j)^P.depth) ≤
      P.toll i j (P.n i) / c 10.6 := by
  have v : K.real (c 10.8 * D) * (logPower (-1/5) * logPower 0.001^2) ≤ 1 := by
    rw [sq, ← logPower_add, ← logPower_add,
      show (-1/5+(0.001+0.001) : ℝ) = -0.198 by norm_num]
    exact reserve (by norm_num) _
  rw [toll, div_self (P.np hi).ne']
  have g : 1 ≤ logPower 0.001 := logPower_zero ▸ logPower_mono (by norm_num)
  ktropic [K.logSize_pos, d, v, g, logPower_pos (-1/5), P.due_pos hi hj, P.depth_ratio hi hj,
    pow_pos (mul_pos (P.np hi) (width_pos hj)) P.depth]

omit [Request] [Design] [Block] in
private theorem localize [S2.Peter] (m : ℕ) :
    ∃ D, 0 < D ∧ Kernel.Localized m D :=
  let ⟨D, d⟩ := Kernel.localization m
  ⟨max D 1, one_pos.trans_le (le_max_right ..), d _ (le_max_left ..)⟩

theorem paid_depth [S2.Peter] (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) :
    ∃ m D, Kernel.Localized m D ∧
      c 10.07 * K.real D * logPower (-1/5) * bonus (P.n i) (width j) ^ 15 /
        (P.n i * width j)^(2*m) ≤ P.toll i j (P.n i) / c 10.6 := by
  have p := mul_pos (P.np hi) (width_pos hj)
  have b := bonus_bounds (P.n_scale hi) (width j)
  rw [abs_of_pos (width_pos hj)] at b
  rcases le_total (P.n i * width j) 1 with k|k
  · obtain ⟨D, d, g⟩ := localize 0
    refine ⟨_, _, g, le_trans ?_ (P.depth_pay hi hj (c 10.4*D) (by price [d]))⟩
    rw [mul_zero, pow_zero]
    ktropic [P.np hi, width_pos hj, b, k, d, logPower_pos (-1/5), pow_pos p P.depth,
      pow_le_one₀ p.le k (n := P.depth)]
  · obtain ⟨D, d, g⟩ := localize (P.depth+1)
    refine ⟨_, _, g, le_trans ?_ (P.depth_pay hi hj (c 10.4*D) (by price [d]))⟩
    rw [mul_comm 2, pow_mul, pow_succ _ P.depth]
    ktropic [P.np hi, width_pos hj, b, k, d, logPower_pos (-1/5), one_le_pow₀ k (n := P.depth)]

theorem fund [S2.Peter] (h : P.Test i x) (hj : j ∈ P.tape.set)
    (soft : Price 0 (x * width j)) (high : P.sat j = true → ¬Price 0 (x*mon 1)) :
    Fund (P.sat j) (width j) (P.n j) x (P.toll i j x / c 10.6) where
  pos := by ktropic [toll_pos h hj]
  low := by zprice [toll_regular h hj soft]
  soft := soft
  high := high
  near k := ⟨P.near_small hj h.pos k, _, P.ε_pos, P.paid_near h hj k⟩
  trace := by
    by_cases z : i = 0
    · subst i
      exact .inl ⟨Bool.eq_false_iff.mpr fun v => high v h.cold, P.paid_cold h hj⟩
    rw [h.lead z]
    exact .inr (P.paid_depth h.mem hj)

theorem away (h : P.Test i x) (hj : j ∈ P.tape.set) (big : ¬Price 0 (x * width j)) :
    ¬ x ≤ 16*P.n j :=
  fun k => big (.of_le (by zprice []) (mul_pos h.pos (width_pos hj)).le
    (P.near_small hj h.pos k))

end Plan
end

/-!
# Channel transmission

Internal proof for angular synthesis (ADS `isynth`).
A packet of the parametrix on the output of one channel.
-/

section
open ZoomCalc

attribute [local zread] ZMerge.reads_sum
variable [Request] [Design] [Block]

/-- Direction in the moving frame. -/
def back (x : KS2) (k a : K) := KS2.rotate (rot k a)⁻¹ x

/-- Rotation geometry interface; internal. -/
class Orientation : Prop where
  lifts_back : LiftsOn (fun p => back p.1 p.2.1 p.2.2) (Set.univ ×ˢ pitchZ.set ×ˢ Set.univ)
  round_back (x : KS2) {k} : k ∈ pitchZ.set → Round x k (back x k)

/-- Signal to play at one channel. -/
def wire (f : KS2 → K) (k a : K) := f (normal k a)

/-- Limitation on spectral support. -/
def Range (n b : K) := Leg b ∧ b ≤ 4*n

abbrev Plays (n : K) := Thin (Range n)

structure Note (n : K) (f : KS2 → K) : Prop where
  plays : Plays n f
  vol (x : KS2) : |f x| ≤ 1

structure Live (C : Channel) (sat : Bool) (ℓ : K) : Prop extends C.Valid sat ℓ where
  lifts : LiftsOn (fun p => C.core p.1 p.2) (pitchZ.set ×ˢ Set.univ)
  pos_width : 0 < ℓ
  price_width : Price 1 ℓ
  low_width : Low 1.25 ℓ

variable {C : Channel} {sat : Bool} {n t ℓ b : K} {f g : KS2 → K}
variable {y z : K → K → K}

theorem wire_lifts (l : Lifts f) : NodeLifts (wire f) := by
  unfold NodeLifts wire; zread [l, lifts_normal]

theorem plays_stock (h : Scale n) (p : Plays n f) : Stock f :=
  p.mono fun b hb r => mem_ticks.mpr ⟨hb.2, hb.1,
    r.2.trans (cutoff_big (p := -1.25) (by zprice [h.price]) (by norm_num))⟩

theorem plays_even [KS2.Peter] (p : Plays n f) (x : KS2) : f (-x) = f x :=
  (p.mono (Q := Leg) fun _ _ r => r.1).even x

theorem Note.price (u : Note n f) : Price 0 f :=
  price_pi_iff.mpr fun x => by zprice +sign [u.vol x]

/-- Radiation from nodes apart from auxiliary output. -/
def direct (C : Channel) (y : K → K → K) (x : KS2) :=
  nodeAvg (fun k a => y k a * C.core k (back x k a))

theorem send_def (C : Channel) (y : K → K → K) :
    C.send y = direct C y + C.aux y := rfl

namespace Live

theorem send_add (v : Live C sat ℓ) (s : K) (l : NodeLifts y) (m : NodeLifts z) :
    C.send (s • y + z) = s • C.send y + C.send z := by
  have d : direct C (s • y + z) = s • direct C y + direct C z := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, direct, nodeAvg, smul_eq_mul]
    zmerge pitchZ; intro _ _; zmerge spinZ; intro _ _; karith
  rw [send_def, send_def, send_def, d, v.aux_linear _ _ _ l m, smul_add]
  exact add_add_add_comm ..

theorem send_zero (v : Live C sat ℓ) : C.send 0 = 0 := by
  have l : NodeLifts 0 := LiftsOn.const _
  simpa using v.send_add 1 l l

theorem send_mul (v : Live C sat ℓ) (s : K) (l : NodeLifts y) :
    C.send (s • y) = s • C.send y := by
  have m : NodeLifts 0 := LiftsOn.const _
  simpa [v.send_zero] using v.send_add s l m

end Live

def Bright (y : K → K → K) : Prop :=
  ∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, |y k a| ≤ 1

theorem Note.bright (u : Note n f) : Bright (wire f) := fun _ _ _ _ => u.vol _

variable [GenericTheory] [IntegrationTheory]

theorem joint_send [Orientation]
    {X R P Q : Type} [Reps X R] [Reps P Q] {C : X → Channel}
    {U : Set X} {V : Set P} {x : P → X} {y : P → K → K → K}
    (j : Channel.Joint C U) (xl : LiftsOn x V) (m : Set.MapsTo x V U)
    (l : LiftsOn (fun p => y p.1 p.2.1 p.2.2) (V ×ˢ pitchZ.set ×ˢ spinZ.set))
    (r : ∀ p ∈ V, ∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, Price 0 (y p k a)) :
    LiftsOn (fun p => (C (x p.1)).send (y p.1) p.2) (V ×ˢ Set.univ) := by
  simp only [send_def, Pi.add_apply]
  refine LiftsOn.add ?_ (j.aux V x y xl m l r)
  unfold direct nodeAvg
  zread [j.core, l, xl, Orientation.lifts_back]; all_goals zside [m]

theorem price_node {p : ℝ} (l : NodeLifts y)
    (v : ∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, Price p (y k a)) :
    Price p (nodeAvg y) := by
  unfold NodeLifts at l
  exact price_avg pitchZ_mass (by zread [l]; zside)
    fun k hk => price_avg spinZ_mass (by zread [l]; zside [hk]) (v k hk)

section Integration

variable [KS2.Peter] [KBridgeTheory]
variable {F : K → K → KS2 → K} {P : K → Prop} {a : K → K}

def JointNodes (F : K → K → KS2 → K) :=
  LiftsOn (fun p => F p.1 p.2.1 p.2.2) (pitchZ.set ×ˢ spinZ.set ×ˢ Set.univ)

theorem thin_node (l : JointNodes F)
    (v : ∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, Thin P (F k a)) :
    Thin P (fun x => nodeAvg (fun k t => F k t x)) := by
  unfold JointNodes at l
  unfold nodeAvg
  exact thin_sum (by zread [l]; zside)
    (fun k hk => thin_sum (by zread [l]; zside [hk]) (v k hk))

theorem filter_node (l : JointNodes F) (m : LiftsOn a rack.set) (x : KS2) :
    filterBy a (fun x => nodeAvg (fun k t => F k t x)) x =
      nodeAvg (fun k t => filterBy a (F k t) x) := by
  unfold JointNodes at l
  unfold nodeAvg
  rw [filter_sum m]
  · exact integralZ_congr fun k hk => filter_sum m (by zread [l]; zside [hk]) x
  zread [l]; zside

omit [KBridgeTheory] in
theorem JointNodes.filter (l : JointNodes F) (m : LiftsOn a rack.set) :
    JointNodes (fun k t => filterBy a (F k t)) := by
  unfold JointNodes at *
  have g := lifts_filter_arg (s := pitchZ.set ×ˢ spinZ.set) (a := fun _ => a)
    (f := fun p => F p.1 p.2) (by zread [m]; zside) (by zread [l]; zside)
  zread [g]; zside

end Integration

section
variable [Orientation]

/-- Apply a node-wise rotation. -/
def swung (F : K → K → KS2 → K) (k a : K) (x : KS2) := F k a (back x k a)

omit [GenericTheory] [IntegrationTheory] in
theorem JointNodes.swung {F : K → K → KS2 → K} (l : JointNodes F) :
    JointNodes (swung F) := by
  unfold JointNodes at *
  unfold Forge.swung
  zread [l, Orientation.lifts_back]; all_goals zside

/-- The node profiles of the direct radiation. -/
def lamp (C : Channel) (y : K → K → K) (k a : K) (x : KS2) :=
  y k a * C.core k (back x k a)

omit [GenericTheory] [IntegrationTheory] in
theorem Live.lamp_joint (v : Live C sat ℓ) (l : NodeLifts y) : JointNodes (lamp C y) := by
  unfold NodeLifts at l
  unfold JointNodes Forge.lamp
  zread [v.lifts, l, Orientation.lifts_back]; all_goals zside

theorem tiny_price (h : Tiny ℓ f) (w : Low 1.25 ℓ) :
    Price (-1.25) f := by
  obtain ⟨F, l, d, rfl⟩ := h.packets
  refine price_pi_iff.mpr fun x => ?_
  change Price _ (nodeAvg (fun k a => F k a (back x k a)))
  refine price_node ?_ fun k hk a ha => (lint_price w (d k hk a ha)).apply _
  unfold NodeLifts; zread [l, Orientation.lifts_back]; all_goals zside

end

abbrev loss : ℝ := -(c 59 : ℝ)

namespace Live

omit [GenericTheory] [IntegrationTheory] in
theorem core_price (v : Live C sat ℓ) {k} (hk : k ∈ pitchZ.set) :
    Price loss (C.core k) := by
  cases sat
  · obtain ⟨B, h, d⟩ := v.ord rfl
    zprice [clean_price v.low_width h (d k hk)]
  · obtain ⟨B, h, d⟩ := v.sat_profile rfl
    obtain ⟨_, _, _, c, w, l, e⟩ := d k hk
    rw [e]
    zprice [clean_price v.low_width h c, wide_price (by zprice []) w, l.price]

section
variable [Orientation]

theorem aux_price (v : Live C sat ℓ) (l : NodeLifts y) (u : Bright y) :
    Price loss (C.aux y) := by
  cases sat
  · obtain ⟨_, _, p, q, e⟩ := v.aux_ord rfl y l u
    rw [e]
    zprice [tiny_price p v.low_width, tiny_price q (by zprice [])]
  · exact (v.aux_sat rfl y l u).price

theorem send_price (v : Live C sat ℓ) (l : NodeLifts y) (u : Bright y) :
    Price loss (C.send y) := by
  rw [send_def]
  refine Price.add (price_pi_iff.mpr fun x => ?_) (v.aux_price l u)
  unfold direct
  refine price_node ?_ ?_
  · unfold NodeLifts at *
    zread [v.lifts, l, Orientation.lifts_back]; all_goals zside
  · intro k hk a ha
    zprice +sign [v.core_price hk, u k hk a ha]

end

variable [KS2.Peter]

omit [GenericTheory] [IntegrationTheory] in
theorem core_thin (v : Live C sat ℓ) {k} (hk : k ∈ pitchZ.set) :
    Thin (reach ℓ) (C.core k) :=
  thin_band v.pos_width (by zprice [v.price_width]) (v.band k hk)

omit [GenericTheory] [IntegrationTheory] in
theorem aux_thin (v : Live C sat ℓ) (l : NodeLifts y) (u : Bright y) :
    Thin (reach ℓ) (C.aux y) := by
  cases sat
  · obtain ⟨_, _, p, q, e⟩ := v.aux_ord rfl y l u
    rw [e]
    exact (thin_band v.pos_width (by zprice [v.price_width]) p.band).add
      (thin_one v.price_width (q.band _ (by zprice [])))
  · exact thin_one v.price_width (v.aux_sat rfl y l u).reg

variable [Orientation] [KBridgeTheory]

theorem send_thin_of {P : K → Prop} (v : Live C sat ℓ) (l : NodeLifts y)
    (c : ∀ k ∈ pitchZ.set, Thin P (C.core k)) (d : Thin P (C.aux y)) :
    Thin P (C.send y) := by
  rw [send_def]
  refine Thin.add ?_ d
  exact thin_node (v.lamp_joint l) fun k hk a _ =>
    ((c k hk).rotate (rot k a)⁻¹).smul (y k a)

theorem send_thin (v : Live C sat ℓ) (l : NodeLifts y) (u : Bright y) :
    Thin (reach ℓ) (C.send y) :=
  v.send_thin_of l (fun _ => v.core_thin) (v.aux_thin l u)

theorem send_leg (v : Live C sat ℓ) (l : NodeLifts y) (u : Bright y) :
    Thin Leg (C.send y) :=
  v.send_thin_of l (fun k hk => thin_even (v.core_thin hk).lifts (v.even k hk))
    (thin_even (v.aux_thin l u).lifts (v.aux_even _ l))

end Live

omit [GenericTheory] [IntegrationTheory] in
theorem faint_zero (p : 0 < t) (h : Thin (reach ℓ) f) (big : ¬Price 0 (t*ℓ)) :
    filterBy (reed t 0) f = 0 :=
  filter_zero (fun b hb d u => by
    have r := h.support (label hb) u
    unfold reach at r
    zprice +sign [p, (reed_support p d).1, big, r])

omit [GenericTheory] [IntegrationTheory] in
theorem quiet_zero (p : 0 < t) (h : Plays n f) (high : ¬ t ≤ 16*n)
    {a : K → K} (vanish : ∀ b, reed t 0 b = 0 → a b = 0) :
    filterBy a f = 0 :=
  filter_zero (fun b hb d u => high (by
    karith [(h.support (label hb) u).2, (reed_support p (mt (vanish b) d)).1, p]))

omit [GenericTheory] [IntegrationTheory] in
theorem key_zero (p : 0 < t) (h : Plays n f) (high : ¬ t ≤ 16*n) :
    filterBy (key t) f = 0 :=
  quiet_zero p h high fun _ e => by rw [key, e, zero_mul]

variable [KS2.Peter] [KBridgeTheory] [Orientation]

/-- Packet miss.

Difference between (1) what we get by letting the channel broadcast f
and then applying the parametrix packet and (2) what we get by simply
taking the corresponding packet of f. -/
def miss (t : K) (C : Channel) (f : KS2 → K) (x : KS2) :=
  filterBy (reed t 0) (C.send (wire f)) x - filterBy (key t) f x

theorem Live.miss_zero (v : Live C sat ℓ) (u : Note n f)
    (p : 0 < t) (big : ¬Price 0 (t*ℓ)) (high : ¬ t ≤ 16*n) (x : KS2) :
    miss t C f x = 0 := by
  rw [miss, faint_zero p (v.send_thin (wire_lifts u.plays.lifts) u.bright) big,
    key_zero p u.plays high, sub_self]

theorem Live.miss_price (v : Live C sat ℓ) (u : Note n f) (p : Scale t) (x : KS2) :
    Price (-(c 59.1 : ℝ)) (miss t C f x) := by
  have w := wire_lifts u.plays.lifts
  have a := (filter_price (lifts_reed p.pos 0) (v.send_thin w u.bright).lifts
    (modest_reed p 0).price (v.send_price w u.bright)).apply x
  have d := (filter_price (lifts_key p.pos) u.plays.lifts
    (modest_key p).price u.price).apply x
  unfold miss
  zprice [a, d]

/-! ## The regular window

Main estimate: `Fund.transmit`. For the channel (`Live`), signal
(`Note`) and packet (scale t), we want the miss bounded by slightly
more than the budget b, assuming the funding conditions.

* By `Fund.core`, the channel has a common model impulse for this packet.
  In body frame each core, after filtering, is close to that impulse
  evaluated on the height. Closeness here is in `Cost`, a spin average
  taken in the rotating frame, against an envelope (`gauze` below).
  We get the model from the common ground profile: when near, use
  `ground_shift` to take the one for the collapsed profile; when far,
  take the one for the profile itself. Either way, after full
  continuum convolution against the signal we get precisely the ordinary
  filter packet of the signal. For example, in that far case there's
  no spectral overlap and we get zero for both.
* Thus (`direct_gap`) the direct part of the channel radiation, after
  filtering, is close to a mesh rendering of the signal with this
  impulse. And that mesh rendering has high-price error (`render_price`)
  compared to the continuum convolution, by quadrature.
* Auxiliary contributions either vanish after filtering or are handled
  directly by the lint estimate and envelope.
-/

variable {x : KS2} {k : K}

section
omit [Orientation]

/-- Aggregate up to the pitch stage. -/
def mist (t : K) (x : KS2) (k : K) :=
  K.logSize⁻¹ * integralZ spinZ (veilNode t x k)

def gauze (t : K) (x : KS2) (k : K) :=
  2 * (veilPitch t x k + mist t x k)

omit [KS2.Peter] [KBridgeTheory] in
theorem mist_nn (p : Scale t) (x : KS2) (k : K) : 0 ≤ mist t x k := by
  refine mul_nonneg (inv_nonneg.mpr K.logSize_pos.le) ?_
  zmerge spinZ
  · exact fun _ _ => veilNode_nn p x k _
  · zread
  · zread [lifts_veilNode p x]

omit [KS2.Peter] [KBridgeTheory] in
theorem lifts_gauze (p : Scale t) (x : KS2) : Lifts (gauze t x) := by
  unfold gauze mist
  zread [lifts_veilPitch p x, lifts_veilNode p x]

theorem gauze_avg (p : Scale t) (x : KS2) : integralZ pitchZ (gauze t x) ≤ c 10.04 := by
  calc integralZ pitchZ (gauze t x)
    _ = 2 * (integralZ pitchZ (veilPitch t x) +
        K.logSize⁻¹ * nodeAvg (veilNode t x)) := by
      unfold nodeAvg
      zmerge pitchZ; exact fun _ _ => rfl
    _ ≤ 2 * (c 10.03 + K.logSize⁻¹ * (c 10.03 * K.logSize)) :=
      mul_le_mul_of_nonneg_left (add_le_add (veilPitch_avg p x)
        (mul_le_mul_of_nonneg_left (veilNode_avg p x)
          (inv_nonneg.mpr K.logSize_pos.le))) (by norm_num)
    _ ≤ _ := by ktropic [K.logSize_pos]

end

/-- Common model impulse for a channel. -/
structure Model (n t : K) (a : K → K) : Prop where
  modest : Modest a
  good {f : KS2 → K} : Plays n f → filterBy a f = filterBy (key t) f

def dome (a : K → K) (x : KS2) := impulse a (height x)

variable [S2.Peter] [ElemTheory] [Threshold]

namespace Fund

theorem ground (w : Fund sat ℓ n t b) (p : Scale t) (e : 0 < ℓ) (h : Ground ℓ f) :
    ∃ a, Model n t a ∧ ∀ x k, k ∈ pitchZ.set →
      Cost (back x k) (filterBy (reed t 0) f - dome a) (b * veilPitch t x k) := by
  by_cases near : t ≤ 16*n
  · refine ⟨_, ⟨modest_key p, fun _ => rfl⟩, fun x k hk => ?_⟩
    obtain ⟨v, _, ep, g⟩ := w.near near
    exact (ground_shift p e v h (Orientation.round_back x hk) ep).mono
      (mul_le_mul_of_nonneg_right g (veilPitch_nn p x k))
  obtain ⟨a, m, d, v⟩ := ground_kernel p e h
  change _ = dome a at v
  refine ⟨a, ⟨m, fun u =>
    (quiet_zero p.pos u near d).trans (key_zero p.pos u near).symm⟩,
    fun x k _ => ?_⟩
  rw [v, sub_self]
  exact .zero (mul_nonneg w.pos.le (veilPitch_nn p x k))

theorem veil [KmanTheory] (w : Fund sat ℓ n t b) (p : Scale t) (e : 0 < ℓ)
    (hk : k ∈ pitchZ.set) (h : Veil sat ℓ (vert k) f) (x : KS2) :
    Cost (back x k) (filterBy (reed t 0) f) (b * veilPitch t x k) := by
  have g := Orientation.round_back x hk
  rcases w.trace with ⟨rfl, s, v⟩|⟨j, D, d, v⟩
  · exact (veil_low p e s h g).mono (mul_le_mul_of_nonneg_right v (veilPitch_nn p x k))
  · exact (veil_depth p e h g d).mono (mul_le_mul_of_nonneg_right v (veilPitch_nn p x k))

end Fund

section
omit [S2.Peter] [ElemTheory] [Threshold] [KBridgeTheory]
theorem mist_cost (p : Scale t) (hk : k ∈ pitchZ.set) (l : Lifts f)
    (h : ∀ a, |filterBy (reed t 0) f (back x k a)| ≤
      (b * K.logSize⁻¹) * veilNode t x k a) :
    Cost (back x k) (filterBy (reed t 0) f) (b * mist t x k) := by
  have r := Orientation.round_back x hk
  have g := lifts_filter (lifts_reed p.pos 0) l
  refine ⟨by zread [g, r.lifts], ?_⟩
  unfold mist; rw [← mul_assoc]
  zmerge spinZ
  · exact fun _ _ => h _
  · zread [g, r.lifts]
  · zread [lifts_veilNode p x]
end

theorem lint_cost (p : Scale t) (e : 0 < ℓ) (hp : 0 < b) (hl : Low 0 b)
    (soft : Price 0 (t*ℓ)) (hk : k ∈ pitchZ.set) (h : Lint ℓ f) (x : KS2) :
    Cost (back x k) (filterBy (reed t 0) f) (b * mist t x k) :=
  mist_cost p hk h.lifts fun a =>
    lint_bound p e h soft (mul_pos hp (inv_pos.mpr K.logSize_pos))
      (by zprice [hl, ExactPrice.logSize]) ((Orientation.round_back x hk).axis a)

variable [KmanTheory]
namespace Fund

theorem clean (w : Fund sat ℓ n t b) (p : Scale t) (e : 0 < ℓ)
    {a : K → K} (hk : k ∈ pitchZ.set)
    (d : Cost (back x k) (filterBy (reed t 0) f - dome a) (b * veilPitch t x k))
    (h : Clean sat ℓ (vert k) f g) :
    Cost (back x k) (filterBy (reed t 0) g - dome a)
      (2*b*veilPitch t x k + b * mist t x k) := by
  obtain ⟨_, _, v, l, rfl⟩ := h
  rw [filter_add, filter_add, add_sub_right_comm, add_sub_right_comm, two_mul, add_mul]
  exact (d.add (w.veil p e hk v x)).add (lint_cost p e w.pos w.low w.soft hk l x)

omit [Threshold] in
theorem wide (w : Fund true ℓ n t b) (p : Scale t) (hk : k ∈ pitchZ.set)
    (h : Wide (mon 1) f) (x : KS2) :
    Cost (back x k) (filterBy (reed t 0) f) (b * mist t x k) :=
  mist_cost p hk h.smooth.liftsOn fun a =>
    wide_high p (mon_pos _) h (w.high rfl) (mul_pos w.pos (inv_pos.mpr K.logSize_pos))
      (by zprice [w.low, ExactPrice.logSize]) ((Orientation.round_back x hk).axis a)

omit [GenericTheory] [IntegrationTheory] [KBridgeTheory] [Orientation] [S2.Peter]
  [ElemTheory] [Threshold] [KmanTheory] in
theorem leak (w : Fund true ℓ n t b) (p : Scale t) (h : Leak f) :
    filterBy (reed t 0) f = 0 :=
  faint_zero p.pos (thin_one (.mon _) h.reg) (w.high rfl)

theorem core (w : Fund sat ℓ n t b) (p : Scale t) (v : Live C sat ℓ) :
    ∃ a, Model n t a ∧ ∀ x k, k ∈ pitchZ.set →
      Cost (back x k) (filterBy (reed t 0) (C.core k) - dome a) (b*gauze t x k) := by
  cases sat
  · obtain ⟨_, h, c⟩ := v.ord rfl
    obtain ⟨_, m, d⟩ := w.ground p v.pos_width h
    refine ⟨_, m, fun x k hk => (w.clean p v.pos_width hk (d x k hk) (c k hk)).mono ?_⟩
    unfold gauze; karith [w.pos * mist_nn p x k]
  · obtain ⟨_, h, c⟩ := v.sat_profile rfl
    obtain ⟨_, m, d⟩ := w.ground p v.pos_width h
    refine ⟨_, m, fun x k hk => ?_⟩
    obtain ⟨_, _, _, u, f, l, e⟩ := c k hk
    rw [e, filter_add, w.leak p l, add_zero, filter_add, add_sub_right_comm]
    exact ((w.clean p v.pos_width hk (d x k hk) u).add (w.wide p hk f x)).mono
      (by unfold gauze; karith)

end Fund

section Aux
omit [KmanTheory]

omit [KS2.Peter] [KBridgeTheory] [Orientation] [S2.Peter] [ElemTheory] [Threshold] in
theorem node_bound (l : NodeLifts y) (m : NodeLifts z)
    (h : ∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, |y k a| ≤ b * z k a) :
    |nodeAvg y| ≤ b * nodeAvg z := by
  unfold NodeLifts at *
  unfold nodeAvg; zmerge pitchZ
  · intro k hk; zmerge spinZ
    · exact h k hk
    · zread [l]; zside [hk]
    · zread [m]; zside [hk]
  · zread [l]; zside
  · zread [m]; zside

theorem tiny_bound (p : Scale t) (e : 0 < ℓ) (w : Price 1 ℓ) (hp : 0 < b) (hl : Low 0 b)
    (h : Tiny ℓ f) (x : KS2) :
    |filterBy (reed t 0) f x| ≤ b * c 10.04 := by
  by_cases s : Price 0 (t*ℓ)
  swap
  · rw [faint_zero p.pos (thin_band e (by zprice [w]) h.band) s, Pi.zero_apply, abs_zero]
    ktropic [hp]
  obtain ⟨F, l, d, v⟩ := h.packets
  change f = fun x => nodeAvg (fun k a => swung F k a x) at v
  have m := JointNodes.swung (F := F) l
  rw [v, filter_node m (lifts_reed p.pos _)]
  have r : 0 < b*K.logSize⁻¹ := mul_pos hp (inv_pos.mpr K.logSize_pos)
  calc
    _ ≤ b*K.logSize⁻¹ * nodeAvg (veilNode t x) := by
      apply node_bound
      · have n := m.filter (lifts_reed p.pos 0)
        unfold JointNodes at n
        unfold NodeLifts; zread [n]; zside
      · unfold NodeLifts; zread [lifts_veilNode p x]
      · intro k hk a ha
        have g := d k hk a ha
        change |filterBy _ (push k a _) x| ≤ _
        rw [filter_push g.lifts]
        exact lint_bound p e g s r (by zprice [hl, ExactPrice.logSize])
          ((Orientation.round_back x hk).axis a)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (veilNode_avg p x) r.le).trans
      (by ktropic [hp, K.logSize_pos])

theorem Fund.aux (w : Fund sat ℓ n t b) (p : Scale t) (v : Live C sat ℓ)
    (l : NodeLifts y) (u : Bright y) (x : KS2) :
    |filterBy (reed t 0) (C.aux y) x| ≤ 2 * (b * c 10.04) := by
  cases sat
  · obtain ⟨_, _, h, g, d⟩ := v.aux_ord rfl y l u
    rw [d, filter_add, Pi.add_apply, two_mul]
    exact (abs_add_le ..).trans (add_le_add
      (tiny_bound p v.pos_width v.price_width w.pos w.low h x)
      (tiny_bound p (mon_pos _) (.mon _) w.pos w.low g x))
  · rw [w.leak p (v.aux_sat rfl y l u), Pi.zero_apply, abs_zero]
    ktropic [w.pos]

end Aux

section Aggregate
omit [S2.Peter] [ElemTheory] [Threshold] [KmanTheory]

omit [KBridgeTheory] [KS2.Peter] [Orientation] in
theorem node_gap (l : NodeLifts y) (m : NodeLifts z) {q : K → K} (n : Lifts q)
    (h : ∀ k ∈ pitchZ.set, (∫ᶻ a, |y k a - z k a| ∂spinZ) ≤ b*q k) :
    |nodeAvg y - nodeAvg z| ≤ b * integralZ pitchZ q := by
  unfold NodeLifts at *
  unfold nodeAvg
  zmerge pitchZ
  · intro k hk
    refine le_trans ?_ (h k hk)
    zmerge spinZ
    · exact fun _ _ => le_rfl
    · zread [l, m]; all_goals zside [hk]
    · zread [l, m]; all_goals zside [hk]
  · zread [l, m]; all_goals zside
  · zread [n]

/-- Mesh approximation to continuum rendering with the model. -/
def render (y : K → K → K) (a : K → K) (x : KS2) :=
  nodeAvg (fun k t => y k t * impulse a (dp x (normal k t)))

variable {a : K → K}

omit [Orientation] in
theorem Model.render_price (m : Model n t a) (hn : Scale n) (u : Note n f) (x : KS2) :
    Price 0.5 (render (wire f) a x - filterBy (key t) f x) := by
  rw [← m.good u.plays]
  exact m.modest.quad (plays_stock hn u.plays) u.price (plays_even u.plays) x

theorem Live.direct_gap (v : Live C sat ℓ) (p : Scale t)
    (z : 0 < b) (l : NodeLifts y) (u : Bright y) (m : Model n t a)
    (h : ∀ k ∈ pitchZ.set, Cost (back x k)
      (filterBy (reed t 0) (C.core k) - dome a) (b*gauze t x k)) :
    |filterBy (reed t 0) (direct C y) x - render y a x| ≤ b * c 10.04 := by
  have g := v.lamp_joint l
  have d : direct C y = fun x => nodeAvg (fun k t => lamp C y k t x) := rfl
  rw [d, filter_node g (lifts_reed p.pos _)]
  have l₁ : NodeLifts (fun k s => filterBy (reed t 0) (lamp C y k s) x) := by
    have q := g.filter (lifts_reed p.pos 0)
    unfold JointNodes at q
    unfold NodeLifts
    zread [q]; zside
  have l₂ : NodeLifts (fun k s => y k s * impulse a (dp x (normal k s))) := by
    unfold NodeLifts at *
    zread [l, lifts_impulse m.modest.lifts, lifts_dp, lifts_normal]
    exact fun _ _ => abs_le.mp (dp_abs ..)
  refine (node_gap l₁ l₂ (lifts_gauze p x) ?_).trans
    (mul_le_mul_of_nonneg_left (gauze_avg p x) z.le)
  intro k hk
  refine le_trans ?_ (h k hk).le
  unfold NodeLifts at *
  zmerge spinZ
  · intro s hs
    have j : lamp C y k s = y k s • push k s (C.core k) := rfl
    rw [j, filter_mul, filter_push (v.core_thin hk).lifts, Pi.smul_apply, smul_eq_mul,
      ← (Orientation.round_back x hk).axis s, ← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (u k hk s hs)
  · zread [l₁, l₂]; all_goals zside [hk]
  · zread [(h k hk).lifts]

end Aggregate

theorem Fund.transmit (w : Fund sat ℓ n t b) (p : Scale t) (hn : Scale n)
    (v : Live C sat ℓ) (u : Note n f) (x : KS2) :
    |miss t C f x| ≤ b * c 10.6 := by
  obtain ⟨a, m, h⟩ := w.core p v
  have l := wire_lifts u.plays.lifts
  have k : |render (wire f) a x - filterBy (key t) f x| ≤ b := by
    zprice +sign [w.pos, w.low, m.render_price hn u x]
  rw [miss, send_def, filter_add, Pi.add_apply, add_sub_right_comm]
  refine (abs_add_le ..).trans ((add_le_add
    ((abs_sub_le _ (render (wire f) a x) _).trans (add_le_add
      (v.direct_gap p w.pos l u.bright m (h x)) k))
    (w.aux p v l u.bright x)).trans ?_)
  ktropic [w.pos]

theorem Plan.transmit (P : Plan) {i j : K} (h : P.Test i t) (hj : j ∈ P.tape.set)
    (v : Live C (P.sat j) (width j)) (u : Note (P.n j) f) (x : KS2) :
    |miss t C f x| ≤ P.toll i j t := by
  have pos := toll_pos h hj
  by_cases big : ¬Price 0 (t*width j)
  · rw [v.miss_zero u h.pos big (P.away h hj big), abs_zero]; exact pos.le
  by_cases high : P.sat j = true → ¬Price 0 (t*mon 1)
  · exact ((P.fund h hj (not_not.mp big) high).transmit h.scale (P.n_scale hj) v u x).trans
      (div_mul_cancel₀ _ (by zprice [])).le
  push Not at high
  zprice +sign [v.miss_price u h.scale x, pos, toll_abundant h hj high.1 high.2]

end

/-!
# Slices of the angular spectrum

Internal proof for angular synthesis (ADS `isynth`).
Bandpass partition and summation of the elementary interaction bound.
-/

open ZoomCalc

attribute [local zread] ZMerge.reads_sum
variable [Request] [Design] [Block]

namespace Plan
variable (P : Plan)

/-- Band symbol for slice i (with the Funk division). -/
def slice (i b : K) :=
  if i = 0 then min 1 b * cut (b/P.n 0) * tap b else reed (P.n i) 0 b

def tooth (i b : K) := P.slice i b * KS2.legendre b 0

variable {i b : K}

theorem slice_zero (b : K) :
    P.slice 0 b = min 1 b * cut (b/P.n 0) * tap b := ite_eq_left rfl

theorem slice_main (h : i ≠ 0) : P.slice i = reed (P.n i) 0 := funext fun _ => ite_eq_right h

theorem tooth_main (h : i ≠ 0) : P.tooth i = key (P.n i) := by
  unfold tooth key; rw [P.slice_main h]

theorem slice_target (hi : i ∈ P.tape.set) (h : P.slice i b ≠ 0) (v : Price (-P.r) b) :
    Price (-P.r) (P.n i) := by
  by_cases z : i = 0
  · rw [z]; exact P.n_zero_price
  rw [P.slice_main z] at h
  zprice +sign [v, P.np hi, (reed_support (P.np hi) h).1]

section
variable [KS2.Peter]

theorem lifts_slices :
    LiftsOn (fun p => P.slice p.1 p.2) (P.tape.set ×ˢ rack.set) := by
  have h : Patch (P.tape.set ×ˢ rack.set) (fun p => p.1 = 0) :=
    Patch.eq (by zread) (.const _) (fun _ v => (mem_chanZ.mp v.1).1) (fun _ _ => .zero)
  unfold slice
  refine h.ite ?_ ?_
  · zread [lifts_cut, lifts_tap]
    · exact (P.np P.zero).ne'
    · exact fun _ v => v.1.2
  · zread [lifts_reeds 0, P.lifts_n]
    · exact fun _ v => v.1.1
    · exact fun _ v => ⟨P.np v.1.1, v.1.2⟩

theorem lifts_teeth :
    LiftsOn (fun p => P.tooth p.1 p.2) (P.tape.set ×ˢ rack.set) := by
  unfold tooth; zread [P.lifts_slices, lifts_legendre]
  exact fun _ h => ⟨h.2, by constructor <;> norm_num⟩

theorem lifts_slice (hi : i ∈ P.tape.set) : LiftsOn (P.slice i) rack.set := by
  zread [P.lifts_slices]; zside [hi]

theorem lifts_tooth (hi : i ∈ P.tape.set) : LiftsOn (P.tooth i) rack.set := by
  zread [P.lifts_teeth]; zside [hi]

theorem slice_supp (hi : i ∈ P.tape.set) (h : P.slice i b ≠ 0) :
    Leg b ∧ b ≤ 2*P.n i := by
  by_cases z : i = 0
  · subst i; rw [slice_zero] at h
    refine ⟨tap_leg (right_ne_zero_of_mul h), le_of_not_gt fun g => ?_⟩
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
      (cut_high ((le_div_iff₀ (P.np hi)).mpr g.le))
  rw [P.slice_main z] at h
  exact ⟨reed_leg h, (reed_support (P.np hi) h).2.le⟩

theorem tooth_supp (hi : i ∈ P.tape.set) (h : P.tooth i b ≠ 0) :
    Leg b ∧ b ≤ 2*P.n i :=
  P.slice_supp hi (left_ne_zero_of_mul h)

theorem slice_price (hb : b ∈ rack.set) (i : K) : Price (-2) (P.slice i b) := by
  by_cases z : i = 0
  · rw [z, slice_zero]
    have w : Price 0 (min 1 b) :=
      Price.of_le (by zprice []) (le_min zero_le_one (label hb).1) (min_le_left ..)
    zprice [w, cut_price (b/P.n 0), tap_price hb]
  rw [P.slice_main z, reed_zero]
  zprice [pass_price (b/P.n i), tap_price hb]

theorem tooth_zero (hb : b ∈ rack.set) (e : Leg b) (p : 1 ≤ b) :
    P.tooth 0 b = cut (b/P.n 0) := by
  rw [tooth, slice_zero, min_eq_left p, one_mul, mul_assoc, tap,
    inv_mul_cancel₀ (legendre_on hb e), mul_one]

end

theorem leg_two (hb : b ∈ rack.set) (e : Leg b) (p : b ≠ 0) : 2 ≤ b := by
  karith [IntK.add_one_le .zero e (half_pos ((label hb).1.lt_of_ne (Ne.symm p)))]

/-! ## Telescoping along the tape -/

abbrev pad := ticks (last P.e + 1)

theorem lifts_n_pad : LiftsOn P.n P.pad.set := by
  have o : Ok (last P.e) := dy_OK P.top
  unfold n pad
  zread [ticks_lifts o.next]
  exact (mon_pos _).ne'

theorem np_pad (hi : i ∈ P.pad.set) : 0 < P.n i :=
  (P.np P.zero).trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (dy_mono (by
        have o : Ok (last P.e) := dy_OK P.top
        exact ExpOK.of_le o.next (mul_le_mul_of_nonneg_right
          (mem_ticks.mp hi).2.2 log_two_pos.le))
      (mem_ticks.mp hi).2.1) P.squeeze_pos.le) (mon_pos _).le)

theorem n_succ (hi : i ∈ P.tape.set) : P.n (i+1) = 2*P.n i := by
  rw [n, dy_next (dy_OK hi), n]; ring

private def prim (b i : K) := min 1 i * cut (2*(b/P.n i))

private theorem prim_lifts (b : K) : LiftsOn (P.prim b) P.pad.set := by
  unfold prim; zread [lifts_cut, P.lifts_n_pad]
  exact fun _ hi => (P.np_pad hi).ne'

private theorem prim_zero (b : K) : P.prim b 0 = 0 := by simp [prim]

private theorem prim_succ (hi : i ∈ P.tape.set) (b : K) :
    P.prim b (i+1) = cut (b/P.n i) := by
  rw [prim, min_eq_left, one_mul, P.n_succ hi]
  · congr 1; field_simp
  karith [(mem_chanZ.mp hi).2.1]

theorem tooth_sum [KS2.Peter] [IntegrationTheory] (hb : b ∈ rack.set) (e : Leg b)
    (p : b ≠ 0) (low : b ≤ P.n (last P.e)) :
    (∫ᶻ i, P.tooth i b ∂P.tape) = 1 := by
  calc (∫ᶻ i, P.tooth i b ∂P.tape)
    _ = P.prim b (last P.e + 1) - P.prim b 0 := by
      refine (integralZ_congr ?_).trans
        (ticks_tele (last_int _) (last_nonneg P.e_pos.le) (P.prim_lifts b))
      intro i hi; dsimp only
      rw [P.prim_succ hi]
      by_cases z : i = 0
      · rw [z, P.prim_zero, sub_zero]
        exact P.tooth_zero hb e (by karith [leg_two hb e p])
      obtain ⟨w, g, _⟩ := mem_chanZ.mp hi
      have k : 1 ≤ i := by
        simpa using IntK.add_one_le .zero w (g.lt_of_ne (Ne.symm z))
      rw [prim, min_eq_left k, one_mul, P.tooth_main z, key_even hb e]; rfl
    _ = 1 := by
      rw [P.prim_zero, P.prim_succ P.top, sub_zero, cut_low]
      exact (div_le_one (P.np P.top)).mpr low

variable {j : K}

private def crew (a b : K) := min 1 (b/a) + 2*(1-min 1 (a/b))

private theorem crew_low {a b : K} (p : 0 < b) (h : b ≤ a) : crew a b = b/a := by
  rw [crew, min_eq_right ((div_le_one (p.trans_le h)).mpr h),
    min_eq_left ((one_le_div p).mpr h), sub_self, mul_zero, add_zero]

private theorem crew_high {a b : K} (p : 0 < a) (h : a ≤ b) : crew a b = 3-2*(a/b) := by
  rw [crew, min_eq_left ((one_le_div p).mpr h),
    min_eq_right ((div_le_one (p.trans_le h)).mpr h)]
  karith

private theorem decay_rec (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set) :
    P.decay i j = crew (P.n i) (P.n (j+1)) - crew (P.n i) (P.n j) := by
  rcases le_or_gt i j with k|k
  · have h := P.n_mono hj k
    rw [P.decay_fwd hi hj k, crew_high (P.np hi) h, P.n_succ hj,
      crew_high (P.np hi) (h.trans (show P.n j ≤ 2*P.n j by karith [P.np hj]))]
    rw [mul_comm 2, div_mul_eq_div_div]
    karith
  · have h : j + 1 ≤ i :=
      IntK.add_one_le (mem_chanZ.mp hj).1 (mem_chanZ.mp hi).1 k
    have p : 0 < P.n (j+1) := by rw [P.n_succ hj]; karith [P.np hj]
    rw [P.decay_rev hi hj k.le, crew_low p (P.n_mono hi h),
      crew_low (P.np hj) (P.n_mono hi k.le), P.n_succ hj, mul_div_assoc]
    karith

theorem lifts_decay (hi : i ∈ P.tape.set) : LiftsOn (P.decay i) P.tape.set := by
  unfold decay
  zread [P.lifts_n]
  · exact fun _ hj => (P.np hj).ne'
  · exact (P.np hi).ne'

theorem decay_sum [IntegrationTheory] (hi : i ∈ P.tape.set) :
    integralZ P.tape (P.decay i) ≤ 3 := by
  have l : LiftsOn (fun j => crew (P.n i) (P.n j)) P.pad.set := by
    unfold crew
    zread [P.lifts_n_pad]
    · exact (P.np hi).ne'
    · exact fun _ hj => (P.np_pad hj).ne'
  refine ((integralZ_congr fun _ hj => P.decay_rec hi hj).trans
    (ticks_tele (last_int _) (last_nonneg P.e_pos.le) l)).trans_le ?_
  have g := P.n_mono P.top (mem_chanZ.mp hi).2.2
  rw [crew_low (P.np P.zero) (P.n_mono hi (mem_chanZ.mp hi).2.1), P.n_succ P.top,
    crew_high (P.np hi) (g.trans (show _ ≤ 2*_ by karith [P.np P.top]))]
  karith [div_pos (P.np P.zero) (P.np hi),
    div_pos (P.np hi) (mul_pos (show (0:K)<2 by norm_num) (P.np P.top))]

/-! ## Packets at the lowest slice -/

abbrev bottom := steps (P.n 0)

def seek (k : K) := P.n 0 / dy k

theorem seek_test {k} (hk : k ∈ P.bottom.set) : P.Test 0 (P.seek k) where
  mem := P.zero
  one := (one_le_div (one_pos.trans_le (dy_ge hk))).mpr (dy_le_top (P.np P.zero) hk)
  le := div_le_self (P.np P.zero).le (dy_ge hk)
  lead h := (h rfl).elim

theorem seek_lifts : LiftsOn P.seek P.bottom.set :=
  (LiftsOn.const _).div (dy_lifts _) fun _ h => (one_pos.trans_le (dy_ge h)).ne'

variable [IntegrationTheory]

private theorem seek_reeds (b : K) :
    (∫ᶻ k, reed (P.seek k) 0 b ∂P.bottom) =
      (cut (b/P.n 0) - cut (b*dy (oct (P.n 0)+1) / P.n 0)) * tap b := by
  have l : LiftsOn (fun j => cut (b*dy j / P.n 0)) (ticks (oct (P.n 0)+1)).set := by
    zread [ticks_lifts (ok_oct (P.n 0)).next, lifts_cut]
    exact (P.np P.zero).ne'
  have h := tele (P.n_scale P.zero).one l
  rw [dy_zero, mul_one] at h
  rw [← neg_sub, ← h]
  unfold bottom
  zmerge (steps (P.n 0))
  intro j hj
  rw [reed_zero, pass, neg_sub, seek, div_div_eq_mul_div, dy_next (step_ok hj)]
  rw [← mul_div_assoc, mul_comm 2, mul_assoc]

variable [KS2.Peter]

theorem slice_seek (hb : b ∈ rack.set) :
    P.slice 0 b = ∫ᶻ k, reed (P.seek k) 0 b ∂P.bottom := by
  rw [slice_zero, seek_reeds]
  by_cases e : tap b = 0
  · simp [e]
  by_cases z : b = 0
  · simp [z]
  have two := leg_two hb (tap_leg e) z
  have g : 2 ≤ b*dy (oct (P.n 0)+1) / P.n 0 := by
    rw [le_div_iff₀ (P.np P.zero), dy_next (ok_oct _)]
    karith [lt_dy_oct (P.np P.zero), two * P.np P.zero,
      two * lt_dy_oct (P.np P.zero)]
  rw [cut_high g, sub_zero, min_eq_left (by karith [two]), one_mul]

theorem tooth_seek (hb : b ∈ rack.set) :
    P.tooth 0 b = ∫ᶻ k, key (P.seek k) b ∂P.bottom := by
  rw [tooth, P.slice_seek hb]
  zmerge P.bottom; exact fun _ _ => rfl

variable [GenericTheory] {f : KS2 → K}

private theorem seek_filter {a : K → K} {s : K → K → K}
    (l : Lifts f) (m : LiftsOn (fun p => s p.1 p.2) (P.bottom.set ×ˢ rack.set))
    (d : ∀ b ∈ rack.set, a b = ∫ᶻ k, s k b ∂P.bottom) (x : KS2) :
    LiftsOn (fun k => filterBy (s k) f x) P.bottom.set ∧
    filterBy a f x = ∫ᶻ k, filterBy (s k) f x ∂P.bottom := by
  unfold filterBy
  refine ⟨by zread [m, lifts_project l] <;> zside, ?_⟩
  rw [swap]
  · zmerge rack; intro b hb
    rw [d b hb]; zmerge P.bottom; exact fun _ _ => rfl
  zread [m, lifts_project l]; zside

/-- Slice error. -/
def gap (i : K) (C : Channel) (f : KS2 → K) (x : KS2) :=
  filterBy (P.slice i) (C.send (wire f)) x - filterBy (P.tooth i) f x

variable {C : Channel}

private theorem gap_seek (l : Lifts f) (m : Lifts (C.send (wire f))) (x : KS2) :
    LiftsOn (fun k => miss (P.seek k) C f x) P.bottom.set ∧
    P.gap 0 C f x = ∫ᶻ k, miss (P.seek k) C f x ∂P.bottom := by
  have r := P.seek_filter m (s := fun k => reed (P.seek k) 0)
    (by
      zread [lifts_reeds 0, P.seek_lifts]
      · zside
      · exact fun _ h => ⟨(P.seek_test h.1).pos, h.2⟩)
    (fun _ => P.slice_seek) x
  have s := P.seek_filter l (s := fun k => key (P.seek k))
    (by
      zread [lifts_keys, P.seek_lifts]
      · zside
      · exact fun _ h => ⟨(P.seek_test h.1).pos, h.2⟩)
    (fun _ => P.tooth_seek) x
  refine ⟨r.1.sub s.1, ?_⟩
  rw [gap, r.2, s.2]
  zmerge P.bottom; exact fun _ _ => rfl

variable [KBridgeTheory]

theorem gap_bound [Orientation] [S2.Peter] [ElemTheory] [Threshold] [KmanTheory]
    (hi : i ∈ P.tape.set) (hj : j ∈ P.tape.set)
    (v : Live C (P.sat j) (width j)) (u : Note (P.n j) f) (x : KS2) :
    |P.gap i C f x| ≤ P.due i j / c 9 := by
  by_cases z : i ≠ 0
  · rw [gap, P.slice_main z, P.tooth_main z]
    refine (P.transmit (P.test_main hi) hj v u x).trans ?_
    rw [toll, div_self (P.np hi).ne']
    ktropic [P.due_pos hi hj, one_lt_log]
  rw [not_ne_iff] at z; subst i
  have hn := P.n_scale hi
  obtain ⟨l, d⟩ := P.gap_seek u.plays.lifts
    (v.send_thin (wire_lifts u.plays.lifts) u.bright).lifts x
  calc |P.gap 0 C f x|
    _ ≤ P.due 0 j * (P.bottom.mass*K.logSize⁻¹ +
        ∫ᶻ k, (dy k)⁻¹ ∂P.bottom) / c 10 := by
      rw [d]
      zmerge P.bottom
      · intro k hk
        refine (P.transmit (P.seek_test hk) hj v u x).trans_eq ?_
        rw [toll, seek, div_right_comm, div_self hn.pos.ne', one_div, one_mul]
      · exact l
      · zread [dy_lifts (P.n 0)]
        · exact fun _ h => h
        · exact fun _ h => (one_pos.trans_le (dy_ge h)).ne'
        · zprice []
    _ ≤ P.due 0 j * (5*K.logSize*K.logSize⁻¹ + 2) / c 10 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (steps_mass hn.one hn.price)
          (inv_nonneg.mpr K.logSize_pos.le)) (dy_inv_sum hn.one)) (P.due_pos hi hj).le)
        (by ktropic [])
    _ ≤ _ := by ktropic [P.due_pos hi hj, K.logSize_pos]

/-- Tape target. -/
structure Aim (f : KS2 → K) : Prop where
  thin : Thin (Price (-P.r)) f
  leg : Thin Leg f
  price : Price P.pin f

omit [KBridgeTheory] in
theorem aim_bound (hi : i ∈ P.tape.set) (a : P.Aim f) (x : KS2) :
    |filterBy (P.slice i) f x| ≤ P.W i / c 9 := by
  by_cases w : Price (-P.r) (P.n i)
  · have h := (filter_price (P.lifts_slice hi) a.thin.lifts
      (fun _ hb => P.slice_price hb i) a.price).apply x
    zprice +sign [h, P.wp hi, P.W_target hi w]
  rw [filter_zero, Pi.zero_apply, abs_zero]
  · ktropic [P.wp hi]
  exact fun _ hb h s => w (P.slice_target hi h (a.thin.support (label hb) s))

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge

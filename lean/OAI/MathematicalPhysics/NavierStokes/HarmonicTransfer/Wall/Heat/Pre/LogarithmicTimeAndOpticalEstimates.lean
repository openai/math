module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.Green
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Heat.TwoSidedDuhamelOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Logarithmic time and optical estimates

The focusing column solve is on a long negative time interval, local
time scale `‖t‖`. We work in the time coordinate `r = -log (-t)`, so
the time scale becomes one. This file also sets up our integration
window: input and output on the entire log domain, maximum lag
chosen to span the whole original interval.
Here also: the kernel interface `Pair` for the log-time equation.
-/

open OAI.Analysis AsymptoticField.FourierTransform
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wall.Heat.Pre
open AsymptoticField Set FocusingFixedPoint
open scoped FastCol

variable [Scale]

/-- We use this common additive time domain for solving both factors. -/
def logs := {r : 𝓡 | ExpOK r ∧ ExpOK (-r)}

def s (r : 𝓡) := cexp (-r)

def tick (t : 𝓡) := -clog (-t)

variable {r v d t : 𝓡}

lemma open_logs : IsOpen logs :=
  isOpen_expOK.inter (isOpen_expOK.preimage continuous_neg)

lemma tick_mem (t : 𝓡) : tick t ∈ logs :=
  ⟨expOK_neg_clog _, neg_neg (clog (-t)) ▸ expOK_clog _⟩

lemma sub_logs (hr : r ∈ logs) (hv : v ∈ logs) : r - v ∈ logs :=
  ⟨hr.1.add hv.2, neg_sub r v ▸ hv.1.add hr.2⟩

lemma size_log (hr : r ∈ logs) : ‖r‖ ≤ 1 := by
  rcases le_total 0 r with h | h
  · exact hr.1.norm_le h
  rw [← norm_neg]
  exact hr.2.norm_le (neg_nonneg.mpr h)

lemma s_pos (hr : r ∈ logs) : 0 < s r :=
  cexp_pos hr.2 (by rw [neg_neg]; exact hr.1)

lemma s_anti (hr : r ∈ logs) (h : r ≤ v) : s v ≤ s r :=
  cexp_le_cexp hr.2 (neg_le_neg h)

lemma s_sub (hr : r ∈ logs) (hd : d ∈ logs) :
    s (r - d) = s r * cexp d := by
  unfold s
  rw [neg_sub', sub_neg_eq_add, cexp_add hr.2 hd.1]

lemma s_tick (ht : t < 0) : s (tick t) = -t := by
  rw [s, tick, neg_neg, cexp_clog (neg_pos.mpr ht)]

lemma norm_s_tick (ht : t < 0) : ‖s (tick t)‖ = ‖t‖ := by rw [s_tick ht, norm_neg]

lemma reg_s : RegularOn s logs :=
  RegularOn.id.neg.cexp fun _ hr => hr.2

lemma der_s (hr : r ∈ logs) : HasDerivAt s (-s r) r := by
  simpa only [mul_neg_one] using! (hasDerivAt_cexp hr.2).comp r (hasDerivAt_neg _)

lemma jet_s (hr : r ∈ logs) : JetBound (testBall 1) s r ‖s r‖ :=
  (JetBound.id (size_log hr) (fun _ h => h)).neg.cexp hr.2 le_rfl

lemma norm_s_diff_le (hr : r ∈ logs) (hv : v ∈ logs) (h : r ≤ v) :
    ‖s r - s v‖ = ‖v - r‖ * ‖s r‖ := by
  have hdiff := sub_nonneg.mpr (s_anti hr h)
  apply le_antisymm
  · rw [← norm_mul]
    apply AsymptoticField.norm_mono hdiff
    have := cexp_tangent hr.2 hv.2
    unfold s
    linarith only [this]
  have hlow : (v - r) * s r ≤ ((v - r) + 1) * (s r - s v) := by
    have := cexp_tangent hv.2 hr.2
    unfold s
    linarith only [this]
  rw [← norm_mul]
  refine (AsymptoticField.norm_mono (mul_nonneg (sub_nonneg.mpr h) (s_pos hr).le) hlow).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <|
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (size_log (sub_logs hv hr)) norm_one.le)

lemma norm_s_diff (hr : r ∈ logs) (hv : v ∈ logs) :
    ‖s r - s v‖ = ‖r - v‖ * max ‖s r‖ ‖s v‖ := by
  rcases le_total r v with h | h
  · rw [max_eq_left (AsymptoticField.norm_mono (s_pos hv).le (s_anti hr h)),
      norm_s_diff_le hr hv h, norm_sub_rev v]
  rw [max_eq_right (AsymptoticField.norm_mono (s_pos hr).le (s_anti hv h)), norm_sub_rev,
    norm_s_diff_le hv hr h]

lemma norm_lag_one (hr : r ∈ logs) (hv : v ∈ logs) (h : ‖s v‖ < ‖s r‖) :
    ‖r - v‖ = 1 := by
  have e := norm_s_diff hr hv
  have h' : ‖-(s v)‖ < ‖s r‖ := by rwa [norm_neg]
  rw [sub_eq_add_neg (s r), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h'.ne',
    norm_neg, max_eq_left h.le] at e
  exact mul_left_eq_self₀.mp e.symm |>.resolve_right (norm_ne_zero_iff.mpr (s_pos hr).ne')

lemma jet_s_lag (hr : r ∈ logs) (hd : d ∈ logs) :
    JetBound (testBall 1) (fun u => s u - s (u - d)) r ‖s r - s (r - d)‖ := by
  rw [s_sub hr hd, ← mul_one_sub, norm_mul]
  apply ((jet_s hr).mul (JetBound.const (1 - cexp d))).congr
  filter_upwards [open_logs.mem_nhds hr] with u hu
  rw [s_sub hu hd, mul_one_sub]

lemma cap_small : chart.B⁻¹ < 1 := inv_lt_one_of_one_lt₀ chart.one_lt_B

lemma cap_pos : 0 < chart.B⁻¹ := inv_pos.mpr (zero_lt_one.trans chart.one_lt_B)

private lemma tiny_expOK (h : ‖r‖ < 1) : ExpOK r :=
  ExpOK.one.mono (col_lt zero_le_one (h.trans_eq norm_one.symm)).le

def time : Tile 𝓡 where
  dom := logs
  cap := testBall chart.B⁻¹
  cap_mem := by
    exact continuous_norm.continuousAt.eventually (ge_mem_nhds (norm_zero.trans_lt cap_pos))
  nonempty := ⟨_, tick_mem 0⟩
  step := by
    intro r v hr hv t ht
    have h : ‖t • v‖ < 1 := by
      rw [norm_smul]
      exact ((mul_le_of_le_one_left (norm_nonneg _) ht).trans hv).trans_lt cap_small
    exact ⟨hr.1.add (tiny_expOK h), by
      rw [neg_add]
      exact hr.2.add (tiny_expOK (norm_neg _ |>.trans_lt h))⟩

lemma dawn_big : 1 < ‖Dawn‖ := by tfast

lemma span_pos : 0 < clog Dawn := by
  refine lt_of_not_ge fun h => dawn_big.not_ge ?_
  simpa only [cexp_clog (cpowN_pos _), cexp_zero, norm_one] using norm_cexp_mono ExpOK.zero h

def endLag : Side → 𝓡
  | .past => clog Dawn
  | .future => -clog Dawn

lemma endLag_mem (b) : endLag b ∈ logs := by
  cases b
  · exact ⟨expOK_clog _, expOK_neg_clog _⟩
  · exact ⟨expOK_neg_clog _, neg_neg (clog Dawn) ▸ expOK_clog _⟩

lemma interval_logs (b) : uIcc 0 (endLag b) ⊆ logs := by
  intro d hd
  rcases mem_uIcc.mp hd with h | h
  · exact ⟨(endLag_mem _).1.mono h.2, ExpOK.of_nonpos (neg_nonpos.mpr h.1)⟩
  · exact ⟨ExpOK.of_nonpos h.2, (endLag_mem _).2.mono (neg_le_neg h.1)⟩

def frame : Window where
  src := time
  dst := time
  freq := ‖K‖
  width := 1
  lags := logs
  stop := endLag
  freq_pos := by rw [norm_cpowN]; positivity
  width_pos := zero_lt_one
  cap_le := Subset.rfl
  cap_width := fun _ hv => le_trans hv cap_small.le
  open_lags := open_logs
  sub := interval_logs
  short := fun b => size_log (endLag_mem b)
  lands := sub_logs

abbrev box := time.prod zTile

lemma lag_logs {b} : frame.interval b ⊆ logs := interval_logs b

lemma past (hd : d ∈ frame.interval .past) : 0 ≤ d := by
  change d ∈ uIcc 0 (clog Dawn) at hd
  rw [uIcc_of_le span_pos.le] at hd
  exact hd.1

lemma future (hd : d ∈ frame.interval .future) : d ≤ 0 := by
  change d ∈ uIcc 0 (-clog Dawn) at hd
  rw [uIcc_of_ge (neg_nonpos.mpr span_pos.le)] at hd
  exact hd.2

lemma future_small (hr : r ∈ logs) :
    ‖s (r - frame.stop .future)‖ < ‖s r‖ := by
  change ‖s (r - endLag .future)‖ < _
  rw [s_sub hr (endLag_mem .future), norm_mul]
  refine mul_lt_of_lt_one_right (norm_pos_iff.mpr (s_pos hr).ne') ?_
  rw [endLag, cexp_neg (expOK_clog _) (expOK_neg_clog _), cexp_clog (cpowN_pos _), norm_inv]
  exact inv_lt_one_of_one_lt₀ dawn_big

def seam (r : 𝓡) := ThroughLayer.Overlap (-s r)

lemma seam_anti (hv : v ∈ logs) (h : v ≤ r) : seam r → seam v :=
  fun g => ThroughLayer.Overlap.mono g (neg_le_neg (s_anti hv h))

lemma seam_big (h : seam r) : ‖Dawn‖ ≤ ‖s r‖ := by
  rw [← norm_neg (s r)]
  exact ThroughLayer.stopClock.size_le (ThroughLayer.Overlap.adjacent h).lt_frozen.le

lemma past_seam (hr : r ∈ logs) (h : 1 < ‖s r‖) :
    seam (r - frame.stop .past) := by
  apply ThroughLayer.Overlap.of_le
  change -(s (r - endLag .past)) ≤ _
  rw [s_sub hr (endLag_mem .past), endLag, cexp_clog (cpowN_pos _)]
  apply neg_le_neg
  apply le_mul_of_one_le_left (cpowN_pos _).le
  exact (col_lt (s_pos hr).le (norm_one.trans_lt h)).le

/-! ## Radial factors -/

def gap := ns (-1)

lemma gap_pos : 0 < gap := cpowN_pos _

lemma ngap_pos : 0 < ‖gap‖ := norm_pos_iff.mpr gap_pos.ne'

lemma gap_small : ‖gap‖ < 1 := by tfast

lemma gap_tiny : ‖Dawn‖ ^ 2 * (‖S‖ * ‖gap‖ ^ 2) < 1 := by tfast

def root (r : 𝓡) := csqrt (csqrt (Qcut + s r))

lemma base_pos (hr : r ∈ logs) : 0 < Qcut + s r :=
  add_pos (cpowN_pos _) (s_pos hr)

lemma root_pos (hr : r ∈ logs) : 0 < root r :=
  csqrt_pos.mpr (csqrt_pos.mpr (base_pos hr))

lemma root_sq (hr : r ∈ logs) : root r ^ 2 = csqrt (Qcut + s r) :=
  sq_csqrt (csqrt_pos.mpr (base_pos hr)).le

lemma root_four (hr : r ∈ logs) : root r ^ 4 = Qcut + s r := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, root_sq hr, sq_csqrt (base_pos hr).le]

lemma nroot_four (hr : r ∈ logs) :
    ‖root r‖ ^ 4 = max ‖Qcut‖ ‖s r‖ := by
  rw [← norm_pow, root_four hr]
  exact norm_add_of_nonneg (cpowN_pos _).le (s_pos hr).le

lemma nroot_le (hr : r ∈ logs) (hv : v ∈ logs) (h : ‖s r‖ ≤ ‖s v‖) :
    ‖root r‖ ≤ ‖root v‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (norm_nonneg _)
  rw [nroot_four hr, nroot_four hv]
  exact max_le_max le_rfl h

/-- Positive unit coefficient and order index; will depend on the angular harmonic. -/
structure Mode where
  n : ℕ
  c : 𝓡
  order : n ≠ 0
  pos : 0 < c
  unit : ‖c‖ = 1

namespace Mode

variable (m : Mode)

def amp := csqrt (m.c * S * csqrt Qcut)

lemma ampArg : 0 < m.c * S * csqrt Qcut :=
  mul_pos (mul_pos m.pos (cpowN_pos _)) (csqrt_pos.mpr (cpowN_pos _))

lemma amp_pos : 0 < m.amp := csqrt_pos.mpr m.ampArg

/-- Radial scale in the log time equation. -/
def R (r : 𝓡) := m.amp * s r / root r

lemma R_pos (hr : r ∈ logs) : 0 < m.R r :=
  div_pos (mul_pos m.amp_pos (s_pos hr)) (root_pos hr)

lemma nR_pos (hr : r ∈ logs) : 0 < ‖m.R r‖ :=
  norm_pos_iff.mpr (m.R_pos hr).ne'

private lemma csqrt_div {x y : 𝓡} (hx : 0 < x) (hy : 0 < y) :
    csqrt (x / y) = csqrt x / csqrt y := by
  apply (sq_eq_sq₀ (csqrt_nonneg _) (div_nonneg (csqrt_nonneg _) (csqrt_nonneg _))).mp
  rw [sq_csqrt (div_pos hx hy).le, div_pow, sq_csqrt hx.le, sq_csqrt hy.le]

lemma R_sq (hr : r ∈ logs) :
    m.R r ^ 2 = s r ^ 2 * (m.c * stiff (-s r)) := by
  rw [R, div_pow, mul_pow, amp, sq_csqrt m.ampArg.le, root_sq hr,
    stiff, sub_neg_eq_add, csqrt_div (cpowN_pos _) (base_pos hr)]
  ring

lemma nR_four (hr : r ∈ logs) :
    ‖m.R r‖ ^ 4 = ‖m.amp‖ ^ 4 * (‖s r‖ ^ 3 * min (‖s r‖ / ‖Qcut‖) 1) := by
  have h : 0 < ‖s r‖ := norm_pos_iff.mpr (s_pos hr).ne'
  have h' : 0 < ‖Qcut‖ := norm_pos_iff.mpr (cpowN_pos _).ne'
  rw [R, norm_div, norm_mul, div_pow, mul_pow, nroot_four hr]
  rcases le_total ‖s r‖ ‖Qcut‖ with l | l
  · rw [max_eq_left l, min_eq_left ((div_le_one h').mpr l)]
    ring
  rw [max_eq_right l, min_eq_right ((one_le_div h').mpr l), mul_one,
    div_eq_iff h.ne']
  ring

lemma nR_lt (hr : r ∈ logs) (hv : v ∈ logs) (h : ‖s r‖ < ‖s v‖) :
    ‖m.R r‖ < ‖m.R v‖ := by
  have hs : 0 < ‖s r‖ := norm_pos_iff.mpr (s_pos hr).ne'
  have hq : 0 < ‖Qcut‖ := norm_pos_iff.mpr (cpowN_pos _).ne'
  apply (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [m.nR_four hr, m.nR_four hv]
  apply mul_lt_mul_of_pos_left _ (pow_pos (norm_pos_iff.mpr m.amp_pos.ne') _)
  exact mul_lt_mul (pow_lt_pow_left₀ h hs.le (by decide))
    (min_le_min (div_le_div_of_nonneg_right h.le hq.le) le_rfl) (by positivity) (by positivity)

lemma nR_le (hr : r ∈ logs) (hv : v ∈ logs) (h : ‖s r‖ ≤ ‖s v‖) :
    ‖m.R r‖ ≤ ‖m.R v‖ := by
  rcases h.lt_or_eq with h | h
  · exact (m.nR_lt hr hv h).le
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (norm_nonneg _)
  rw [m.nR_four hr, m.nR_four hv, h]

/-- Size of P. Each factor solve should gain this much at frequency k. -/
def load (r k : 𝓡) := ‖m.R r‖ * max (‖k‖ ^ m.n) ‖gap‖

lemma load_pos (hr : r ∈ logs) (k) : 0 < m.load r k :=
  mul_pos (m.nR_pos hr) (ngap_pos.trans_le (le_max_right ..))

lemma seam_load (hr : r ∈ logs) (hs : ‖s r‖ = ‖Dawn‖)
    (k) (hk : ‖k‖ ≤ chart.B / ‖Dawn‖) : m.load r k < 1 := by
  change ‖k‖ ≤ ‖B‖ / _ at hk
  have amp4 : ‖m.amp‖ ^ 4 = ‖S‖ ^ 2 * ‖Qcut‖ := by
    rw [← norm_pow, amp, show 4 = 2 * 2 by rfl, pow_mul, sq_csqrt m.ampArg.le, mul_pow,
      sq_csqrt (cpowN_pos _).le, norm_mul, norm_pow, norm_mul, m.unit, one_mul]
  have g : ‖gap‖ ≤ ‖B‖ / ‖Dawn‖ := by tfast
  have kk : ‖k‖ ≤ 1 := hk.trans (by tfast)
  refine (mul_le_mul_of_nonneg_left (max_le
    ((pow_le_of_le_one (norm_nonneg _) kk m.order).trans hk) g)
    (norm_nonneg _)).trans_lt ?_
  apply (pow_lt_pow_iff_left₀ (by positivity) zero_le_one (by decide : (4 : ℕ) ≠ 0)).mp
  rw [one_pow, mul_pow, m.nR_four hr, hs, amp4]
  tfast

end Mode

/-! ## Symbol interface -/

/-- Kernel spec for either factor. Key support properties:
parabolic frequency cutoff in lag (`gate`); can't see sources
at smaller time scales (`advance`). -/
structure Kernel (m : Mode) extends Duhamel frame where
  jump : toDuhamel.Jump
  star_sym (b r d k) : star (sym b r d (-k)) = sym b r d k
  gate {r d k b} (hr : r ∈ logs) (hd : d ∈ frame.interval b) :
    sym b r d k ≠ 0 → ‖d‖ * m.load r k ≤ 1
  advance {r d b} (hr : r ∈ logs) (hd : d ∈ frame.interval b) :
    sym b r d ≠ 0 → ‖s r‖ ≤ ‖s (r - d)‖

/-- The two kernels and the factorization symbol (spectrally truncated).
`st` is purely retarded; first invert `∂r + 1 + q` with `st`,
then `∂r - q` with `un`. -/
structure Pair (m : Mode) where
  st : Kernel m
  un : Kernel m
  q : 𝓡 → 𝓡 → 𝓒
  family : TestOn q logs
  qjet {r : 𝓡} : r ∈ logs → ∀ k, JetBound (testBall ‖k‖) (q r) k (m.load r k)
  riccati {r k} : r ∈ logs → ‖k‖ ≤ frame.freq →
    dirDerivWithin univ 1 (fun v => q v k) r + q r k + q r k ^ 2 =
      (m.R r : 𝓒) ^ 2 * (((k : 𝓒) ^ m.n) ^ 2 + (gap : 𝓒) ^ 2)
  stable {r d b} (hr : r ∈ logs) (hd : d ∈ frame.interval b) (k) :
    st.dsym b r d k = -(st.sym b r d k + q r k * st.sym b r d k)
  unstable {r d b} (hr : r ∈ logs) (hd : d ∈ frame.interval b) (k) :
    un.dsym b r d k = q r k * un.sym b r d k
  retarded (r d : 𝓡) : st.sym .future r d = 0
  causal_low {r d k} : r ∈ logs → d ∈ frame.interval .future → m.load (r - d) k < 1 →
    un.sym .future r d k = 0

/-!
## Optical-distance symbols for the focusing column

`P` is instantaneous frequency (in log time), `x` the corresponding
Bessel argument. We prove in particular estimates on *differences*
of `x` across a fixed lag, for use in exponential factors.
-/

lemma reg_root : RegularOn root logs :=
  (((RegularOn.const _).add reg_s).csqrt (fun _ => base_pos)).csqrt
    (fun _ hr => csqrt_pos.mpr (base_pos hr))

lemma jet_root (hr : r ∈ logs) :
    JetBound (testBall 1) root r ‖root r‖ :=
  (((JetBound.const _).rel_add (jet_s hr) (cpowN_pos _).le (s_pos hr).le).csqrt
    (base_pos hr) le_rfl).csqrt (csqrt_pos.mpr (base_pos hr)) le_rfl

lemma der_root (hr : r ∈ logs) :
    HasDerivAt root (-s r / (4 * root r ^ 3)) r := by
  have h := (hasDerivAt_csqrt (base_pos hr)).comp r
    (h := fun u => Qcut + s u) ((der_s hr).const_add Qcut)
  refine ((hasDerivAt_csqrt (csqrt_pos.mpr (base_pos hr))).comp r
    (h := fun u => csqrt (Qcut + s u)) h).congr_deriv ?_
  change (2 * root r)⁻¹ * _ = _
  rw [← root_sq hr]
  ring

lemma jet_shift (d y : 𝓡) : PositiveOrderJetBound (testBall 1) (fun r => r - d) y (testBall 1) := by
  simp only [sub_eq_add_neg]
  have h : 0 ∈ testBall 1 := norm_zero.trans_le zero_le_one
  exact (PositiveOrderJetBound.id h Subset.rfl).add_const _

-- Difference-of-powers factorization.
private def factor (a b : 𝓡) := (a ^ 2 + b ^ 2 + a * b) / ((a + b) * (a ^ 2 + b ^ 2))

private lemma base {a b : 𝓡} (ha : 0 < a) (hb : 0 < b) : 0 < a ^ 2 + b ^ 2 :=
  add_pos (pow_pos ha _) (pow_pos hb _)

private lemma den {a b : 𝓡} (ha : 0 < a) (hb : 0 < b) : 0 < (a + b) * (a ^ 2 + b ^ 2) :=
  mul_pos (add_pos ha hb) (base ha hb)

private lemma bounds {a b : 𝓡} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ factor a b ∧ factor a b ≤ a⁻¹ := by
  refine ⟨div_nonneg (add_nonneg (base ha hb).le (mul_nonneg ha.le hb.le)) (den ha hb).le, ?_⟩
  rw [factor, inv_eq_one_div, div_le_div_iff₀ (den ha hb) ha]
  linear_combination pow_nonneg hb.le 3

private lemma root_diff (hr : r ∈ logs) (hv : v ∈ logs) :
    root r ^ 3 - root v ^ 3 = (s r - s v) * factor (root r) (root v) := by
  rw [← add_sub_add_left_eq_sub (s r) (s v) Qcut, ← root_four hr, ← root_four hv]
  rw [factor, ← mul_div_assoc, eq_div_iff (den (root_pos hr) (root_pos hv)).ne']
  ring

private lemma factor_norm {a b : 𝓡} (ha : 0 < a) (hb : 0 < b) (h : ‖b‖ ≤ ‖a‖) :
    ‖factor a b‖ = ‖a‖⁻¹ := by
  have h2 : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h _
  have h3 : ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  rw [factor, norm_div, norm_mul, norm_add_of_nonneg (base ha hb).le (mul_nonneg ha.le hb.le),
    norm_add_of_nonneg (sq_nonneg _) (sq_nonneg _), norm_add_of_nonneg ha.le hb.le,
    norm_mul, norm_pow, norm_pow, max_eq_left h, max_eq_left h2, max_eq_left h3]
  have h' := norm_pos_iff.mpr ha.ne'
  field_simp

private lemma jet_factor {a b : 𝓡 → 𝓡} (ha : 0 < a r) (hb : 0 < b r)
    (ja : JetBound (testBall 1) a r ‖a r‖) (jb : JetBound (testBall 1) b r ‖b r‖) :
    JetBound (testBall 1) (fun u => factor (a u) (b u)) r ‖factor (a r) (b r)‖ := by
  unfold factor
  rw [norm_div]
  have ja₂ := ja.pow 2
  have jb₂ := jb.pow 2
  rw [← norm_pow] at ja₂ jb₂
  have j := ja₂.rel_add jb₂ (sq_nonneg _) (sq_nonneg _)
  exact (j.rel_add (ja.rel_mul jb) (base ha hb).le (mul_nonneg ha.le hb.le)).div
    ((ja.rel_add jb ha.le hb.le).rel_mul j) (den ha hb).ne' le_rfl

lemma jet_root_diff (hr : r ∈ logs) (hd : d ∈ logs) :
    JetBound (testBall 1) (fun u => root u ^ 3 - root (u - d) ^ 3) r
      ‖root r ^ 3 - root (r - d) ^ 3‖ := by
  have hv := sub_logs hr hd
  rw [root_diff hr hv]
  apply ((jet_s_lag hr hd).rel_mul
    (jet_factor (b := fun u => root (u - d)) (root_pos hr) (root_pos hv) (jet_root hr)
      ((jet_root hv).comp (f := fun u => u - d) (jet_shift d r)))).congr
  filter_upwards [open_logs.mem_nhds hr] with u hu using root_diff hu (sub_logs hu hd)

lemma root_inc (hr : r ∈ logs) (hv : v ∈ logs) (h : r ≤ v) :
    0 ≤ root r ^ 3 - root v ^ 3 ∧ root r ^ 3 - root v ^ 3 ≤ s r / root r := by
  rw [root_diff hr hv, div_eq_mul_inv]
  obtain ⟨hn, hl⟩ := bounds (root_pos hr) (root_pos hv)
  exact ⟨mul_nonneg (sub_nonneg.mpr (s_anti hr h)) hn,
    mul_le_mul (sub_le_self _ (s_pos hv).le) hl hn (s_pos hr).le⟩

abbrev radius (k : 𝓡) := max ‖k‖ ‖gap‖

lemma radius_pos (k) : 0 < radius k := ngap_pos.trans_le (le_max_right ..)

abbrev dirs (k : 𝓡) := testBall 1 ×ˢ testBall (radius k)

private lemma dirs_zero (k) : 0 ∈ dirs k :=
  ⟨norm_zero.trans_le zero_le_one, norm_zero.trans_le (radius_pos _).le⟩

lemma jet_fst (r k) : PositiveOrderJetBound (dirs k) Prod.fst (r, k) (testBall 1) :=
  (PositiveOrderJetBound.id (dirs_zero k) Subset.rfl).fst

lemma jet_snd (r k) : PositiveOrderJetBound (dirs k) Prod.snd (r, k) (testBall (radius k)) :=
  (PositiveOrderJetBound.id (dirs_zero k) Subset.rfl).snd

lemma jet_lag (r d k) : PositiveOrderJetBound (dirs k) (fun u => (u.1 - d, u.2)) (r, k) (dirs k) := by
  simp only [sub_eq_add_neg]
  exact ((jet_fst r k).add_const _).prod (jet_snd r k)

namespace Mode

variable (m : Mode)

def p (k : 𝓡) := csqrt ((k ^ m.n) ^ 2 + gap ^ 2)

private lemma rootable (k) : 0 < (k ^ m.n) ^ 2 + gap ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos gap_pos _)

lemma p_pos (k) : 0 < m.p k := csqrt_pos.mpr (m.rootable k)

lemma p_sq (k) : m.p k ^ 2 = (k ^ m.n) ^ 2 + gap ^ 2 :=
  sq_csqrt (m.rootable k).le

lemma p_neg (k) : m.p (-k) = m.p k := by
  rw [p, p, ← pow_mul, mul_comm, pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul]

omit [Scale] in
private lemma max_pow_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    max a b ^ n = max (a ^ n) (b ^ n) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h _)]
  rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h _)]

lemma np (k) : ‖m.p k‖ = max (‖k‖ ^ m.n) ‖gap‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← norm_pow, m.p_sq, norm_add_of_nonneg (by positivity) (by positivity),
    norm_pow, norm_pow, norm_pow, max_pow_aux (by positivity) (by positivity)]

lemma regular_p : Regular m.p :=
  (((RegularOn.id.pow m.n).pow 2).add (RegularOn.const _)).csqrt
    (fun _ _ => m.rootable _)

lemma jet_p (k) : JetBound (testBall (radius k)) m.p k ‖m.p k‖ := by
  apply (((JetBound.id (le_max_left ..) (fun _ h => h)).pow m.n |>.pow 2).add
    (JetBound.const _)).csqrt
  · exact m.rootable k
  rw [← m.p_sq, norm_pow, norm_pow, m.np k,
      max_pow_aux (norm_nonneg _) (norm_nonneg _) m.n]
  have hn := pow_nonneg (norm_nonneg k) m.n
  exact max_le
    (pow_le_pow_left₀ (le_max_of_le_left hn) (max_le_max le_rfl
      (pow_le_of_le_one ngap_pos.le gap_small.le m.order)) _)
    (pow_le_pow_left₀ ngap_pos.le (le_max_right ..) _)

def P (r k : 𝓡) := m.R r * m.p k

lemma nP (r k) : ‖m.P r k‖ = m.load r k := by rw [P, norm_mul, m.np]; rfl

lemma reg_R : RegularOn m.R logs :=
  ((RegularOn.const _).mul reg_s).div reg_root (fun _ hr => (root_pos hr).ne')

lemma reg_P : RegularOn (fun u => m.P u.1 u.2) (logs ×ˢ univ) :=
  (m.reg_R.comp RegularOn.id.fst (fun _ h => h.1)).mul
    (m.regular_p.comp RegularOn.id.snd (fun _ h => h.2))

lemma jet_R (hr : r ∈ logs) : JetBound (testBall 1) m.R r ‖m.R r‖ := by
  unfold R; rw [norm_div]
  exact ((JetBound.const _).rel_mul (jet_s hr)).div (jet_root hr) (root_pos hr).ne' le_rfl

lemma jet_P (hr : r ∈ logs) (k) :
    JetBound (dirs k) (fun u => m.P u.1 u.2) (r, k) ‖m.P r k‖ :=
  ((m.jet_R hr).comp (jet_fst r k)).rel_mul ((m.jet_p k).comp (jet_snd r k))

def coeff (k : 𝓡) := (4 / 3) * m.amp * m.p k

lemma coeff_pos (k) : 0 < m.coeff k :=
  mul_pos (mul_pos (by norm_num) m.amp_pos) (m.p_pos k)

lemma jet_coeff (r k) :
    JetBound (dirs k) (fun u => m.coeff u.2) (r, k) ‖m.coeff k‖ :=
  (JetBound.const _).rel_mul ((m.jet_p k).comp (jet_snd r k))

/-- Optical distance from the formal singularity. -/
def x (r k : 𝓡) := m.coeff k * root r ^ 3

lemma x_pos (hr : r ∈ logs) (k) : 0 < m.x r k :=
  mul_pos (m.coeff_pos k) (pow_pos (root_pos hr) _)

lemma reg_x : RegularOn (fun u => m.x u.1 u.2) (logs ×ˢ univ) :=
  ((RegularOn.const _).mul (m.regular_p.comp RegularOn.id.snd (fun _ h => h.2))).mul
    ((reg_root.comp RegularOn.id.fst (fun _ h => h.1)).pow _)

lemma jet_x (hr : r ∈ logs) (k) :
    JetBound (dirs k) (fun u => m.x u.1 u.2) (r, k) ‖m.x r k‖ := by
  unfold x
  rw [norm_mul, norm_pow]
  exact (m.jet_coeff _ _).mul (((jet_root hr).comp (jet_fst _ _)).pow _)

lemma jet_diff (hr : r ∈ logs) (hd : d ∈ logs) (k) :
    JetBound (dirs k) (fun u => m.x u.1 u.2 - m.x (u.1 - d) u.2) (r, k)
      ‖m.x r k - m.x (r - d) k‖ := by
  simp only [x, ← mul_sub]
  exact (m.jet_coeff _ _).rel_mul ((jet_root_diff hr hd).comp (jet_fst _ _))

lemma x_inc (hr : r ∈ logs) (hv : v ∈ logs) (h : r ≤ v) (k) :
    0 ≤ m.x r k - m.x v k ∧ m.x r k - m.x v k ≤ (4 / 3) * m.P r k := by
  obtain ⟨hn, hl⟩ := root_inc hr hv h
  rw [x, x, ← mul_sub]
  refine ⟨mul_nonneg (m.coeff_pos k).le hn,
    (mul_le_mul_of_nonneg_left hl (m.coeff_pos k).le).trans_eq ?_⟩
  rw [coeff, P, R]
  ring

lemma norm_diff (hr : r ∈ logs) (hv : v ∈ logs) (h : ‖s v‖ ≤ ‖s r‖) (k) :
    ‖m.x r k - m.x v k‖ = ‖r - v‖ * m.load r k := by
  rw [x, x, ← mul_sub, norm_mul, root_diff hr hv, norm_mul, norm_s_diff hr hv,
    max_eq_left h, factor_norm (root_pos hr) (root_pos hv) (nroot_le hv hr h),
    coeff, norm_mul, norm_mul, norm_div, norm_ofNat_col, norm_ofNat_col, ← m.nP, P, R,
    norm_mul, norm_div, norm_mul]
  ring

lemma gate (hr : r ∈ logs) (hd : d ∈ logs) (k) :
    ‖d‖ * m.load r k ≤ ‖m.x r k - m.x (r - d) k‖ := by
  have hv := sub_logs hr hd
  rcases le_total ‖s (r - d)‖ ‖s r‖ with h | h
  · rw [m.norm_diff hr hv h, sub_sub_cancel]
  rw [norm_sub_rev, m.norm_diff hv hr h, norm_sub_rev, sub_sub_cancel]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (m.nR_le hr hv h) (by positivity)) (norm_nonneg _)

lemma der_x (hr : r ∈ logs) (k) :
    HasDerivAt (fun r => m.x r k) (-m.P r k) r := by
  refine (((der_root hr).pow 3).const_mul _).congr_deriv ?_
  have := root_pos hr
  rw [P, R, coeff, Nat.cast_ofNat, show (3 - 1 : ℕ) = 2 from rfl]
  field_simp

lemma der_P (hr : r ∈ logs) (k) :
    HasDerivAt (fun r => m.P r k)
      (-m.P r k + m.P r k ^ 2 / (3 * m.x r k)) r := by
  refine ((((der_s hr).const_mul _).div (der_root hr)
    (root_pos hr).ne').mul_const _).congr_deriv ?_
  have := root_pos hr
  have ha := m.amp_pos
  have hp := m.p_pos k
  rw [P, R, x, coeff]
  field_simp
  ring

end Mode
end HarmonicTransfer.Wall.Heat.Pre

end

end OAI.MathematicalPhysics.NavierStokes

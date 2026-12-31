module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Phase
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Local
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation

/-!
# Energy estimate on the decaying wave

In the short wave argument of V §3 we use a phase-adapted weight instead
of literally lifting the velocity. Control three energies up to rescaled
time `R = 8m log N`.

* The phase energy estimates `V` by `W`, up to order `ε`. This pays
  for arbitrarily large fixed wave amplitude: `W` itself decays, and
  dissipative phase energy makes the nonlinear interactions affordable.
* Measuring two orders lower gives high accuracy on velocity increment,
  as in the mean computation in V.
* Ordinary Sobolev energy estimates `V`, capturing decay of high
  frequencies by the end of the interval. Weight this energy by
  `q = exp((3/8)(r-R))`. Differentiating costs `q'`, paid from
  dissipation by the dissipation gap at high frequency; the low frequencies
  are captured by the phase energy.

We bootstrap the sum with one Gronwall barrier of size `ε²`.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse
open Filter Set
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob
open scoped Real RealInnerProductSpace
open _root_.MeasureTheory
open scoped Topology
open SobolevSolution.Sob SobolevSolution

@[expose] public section

def duration (m : ℕ) (N : ℝ) := 8 * (m : ℝ) * Real.log N

/-- Diffusion time of the wave pulse, for order parameter `m`. -/
def time (m : ℕ) (N : ℝ) := N⁻¹ ^ 2 * duration m N

theorem time_pos {m : ℕ} (hm : 0 < m) {N : ℝ} (h : 1 < N) : 0 < time m N := by
  have := Real.log_pos h
  unfold time duration
  positivity

private theorem duration_small (m : ℕ) :
    Tendsto (fun N => N⁻¹ * duration m N) atTop (𝓝 0) := by
  simpa only [id_eq, duration, ← div_eq_inv_mul, mul_zero, mul_div_assoc] using
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (8 * (m : ℝ))

theorem time_small (m : ℕ) : Tendsto (time m) atTop (𝓝 0) := by
  unfold time
  simpa [sq, ← mul_assoc] using tendsto_inv_atTop_zero.mul (duration_small m)

end

namespace Estimate

/-! ## Barrier

Up to `R`, the rate `D = a + s + q` has bounded integral: these
terms respectively cover the error floor, leading wave decay
and the final-time layer needed to clean up the high frequencies.
Take the barrier `b` with logarithmic derivative `K(B) D`. Only
finiteness matters for `K`; the choice here matches the one-line
linear combination at the end of `grow`. `B` is allocated for
fixed constants, e.g. packet bounds and uniform product estimates.
-/

def K (B : ℝ) := (30 * B ^ 4 + 4 * B ^ 2 + 19 / 4) / 2
def C (B : ℝ) := 4 * B * Real.exp (K B * 6)

structure Clock (m : ℕ) (p : Phase) (B : ℝ) : Prop where
  order : 2 ≤ m
  big : 1 ≤ B
  small : C B * p.eps * (duration m p.N + 1) ≤ 1

variable {m : ℕ} {B : ℝ}

theorem clock (hm : 2 ≤ m) (hB : 1 ≤ B) :
    ∀ᶠ N in atTop, ∀ (p : Phase), p.N = N → Clock m p B := by
  have h := ((duration_small m).add tendsto_inv_atTop_zero).const_mul (C B)
  rw [add_zero, mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with N h p hp
  subst N
  refine ⟨hm, hB, ?_⟩
  rw [mul_assoc, mul_add p.eps, mul_one]
  exact h

namespace Clock

variable {p : Phase} (z : Clock m p B) {r : ℝ}

def R (_ : Clock m p B) := duration m p.N
def a := (z.R + 1)⁻¹
def q (r : ℝ) := Real.exp ((r - z.R) / (8 / 3))
def D (r : ℝ) := z.a + s r + z.q r

local notation "ε" => p.eps

def b (r : ℝ) :=
  4 * B * Real.exp (K B * (z.a * r + (1 - s r) + (8 / 3) * z.q r)) * ε

include z

theorem pos : 0 < B := one_pos.trans_le z.big
omit z in theorem k_pos (B : ℝ) : 0 < K B := by unfold K; positivity

theorem R_nonneg : 0 ≤ z.R := mul_nonneg (by positivity) (Real.log_nonneg p.one)
theorem Rp : 0 < z.R + 1 := add_pos_of_nonneg_of_pos z.R_nonneg one_pos
theorem ap : 0 < z.a := inv_pos.mpr z.Rp
theorem qp (r : ℝ) : 0 < z.q r := Real.exp_pos _
theorem q_le (hr : r ≤ z.R) : z.q r ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (by norm_num))

theorem q_zero : z.q 0 ≤ (ε ^ (m + 1)) ^ 2 := by
  rw [← pow_mul]
  have hm := z.order
  refine le_trans ?_ (pow_le_pow_of_le_one p.ep.le p.e1 (show _ ≤ 3 * m by omega))
  apply le_of_eq
  rw [q, Phase.eps, ← Real.exp_log p.pos, ← Real.exp_neg, ← Real.exp_nat_mul]
  congr 1
  unfold R duration
  push_cast
  ring

theorem qs (hr : 0 ≤ r) : z.q r * s r ≤ ε ^ 2 := by
  calc
    _ ≤ z.q 0 := by rw [q, s, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      refine z.q_zero.trans ?_
      exact pow_le_pow_left₀ (pow_nonneg p.ep.le _)
        (pow_le_of_le_one p.ep.le p.e1 (by omega)) _

theorem dq (r : ℝ) : HasDerivAt z.q ((3 / 8) * z.q r) r := by
  unfold q
  refine (((hasDerivAt_id' r).sub_const _).div_const (8 / 3)).exp.congr_deriv ?_
  ring

theorem ds_le (r : ℝ) : s r ≤ z.D r :=
  (le_add_of_nonneg_left z.ap.le).trans (le_add_of_nonneg_right (z.qp r).le)
theorem Dp (r : ℝ) : 0 < z.D r := (s_pos r).trans_le (z.ds_le r)
theorem D_le (hr : r ∈ Icc 0 z.R) : z.D r ≤ 3 :=
  (add_le_add (add_le_add (inv_le_one_of_one_le₀ (le_add_of_nonneg_left z.R_nonneg))
    (s_le hr.1)) (z.q_le hr.2)).trans_eq (by norm_num)

theorem bp (r : ℝ) : 0 < z.b r :=
  mul_pos (mul_pos (mul_pos (by norm_num) z.pos) (Real.exp_pos _)) p.ep

theorem lo (hr : 0 ≤ r) {x : ℝ} (hx : x ≤ 4) : x * B * ε ≤ z.b r := by
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hx z.pos.le).trans
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) z.pos.le)
      (Real.one_le_exp_iff.mpr (mul_nonneg (k_pos _).le ?_)))) p.ep.le
  exact add_nonneg (add_nonneg (mul_nonneg z.ap.le hr) (sub_nonneg.mpr (s_le hr)))
    (mul_nonneg (by norm_num) (z.qp r).le)

theorem hi (hr : r ≤ z.R) : z.b r ≤ C B * ε := by
  have := p.ep
  have := z.pos
  have := k_pos B
  unfold b C
  gcongr
  have ha : z.a * r ≤ 1 :=
    (inv_mul_le_one₀ z.Rp).mpr (hr.trans (le_add_of_nonneg_right zero_le_one))
  linarith only [ha, z.q_le hr, s_pos r]

theorem gain (hr : r ≤ z.R) : z.b r + B * s r ≤ B * z.D r := by
  have hb : z.b r ≤ z.a := (z.hi hr).trans (by
    rw [a, ← one_div, le_div_iff₀ z.Rp]
    exact z.small)
  rw [D, mul_add, mul_add]
  exact (add_le_add_left (hb.trans (le_mul_of_one_le_left z.ap.le z.big)) _).trans
    (le_add_of_nonneg_right (mul_nonneg z.pos.le (z.qp r).le))

theorem db (r : ℝ) :
    HasDerivAt (fun r => z.b r ^ 2) (2 * K B * z.D r * z.b r ^ 2) r := by
  have h := ((((hasDerivAt_id' r).const_mul z.a).fun_add ((ds r).const_sub 1)).fun_add
    ((z.dq r).const_mul (8 / 3))).const_mul (K B)
  unfold b D
  refine ((((h.exp.const_mul (4 * B)).mul_const ε).fun_pow 2).congr_deriv ?_)
  ring

/-- Cost of the low-frequency defect to raw Sobolev energy decay. -/
theorem bill (hr : 0 ≤ r) :
    z.q r * (z.b r + B * s r) ^ 2 ≤ 2 * z.D r * z.b r ^ 2 := by
  have hq : s r + z.q r ≤ z.D r := by rw [D, add_assoc]; exact le_add_of_nonneg_left z.ap.le
  have hs := s_pos r
  have hqp := z.qp r
  have he : B * ε ≤ z.b r := by simpa only [one_mul] using z.lo hr (x := 1) (by norm_num)
  have he' := pow_le_pow_left₀ (mul_nonneg z.pos.le p.ep.le) he 2
  linear_combination
    z.q r * sq_nonneg (z.b r - B * s r) +
    2 * B ^ 2 * s r * z.qs hr +
    2 * s r * he' +
    2 * z.b r ^ 2 * hq

/-! ## Energy growth -/

variable {c : ℝ} {v S T : Sobolev m R3} (w : Packet p c B S T)
  {V : ℝ → Sobolev m R3}

local notation "G" => Gauge.lift (p.G m)
local notation "L" => Gauge.lift (Gauge.soft (p.G m))

/-- Energy: phase error, mean residual, high frequencies. -/
def E (V : ℝ → Sobolev m R3) (r : ℝ) :=
  ‖G (V r - w.W r)‖ ^ 2 + ‖L (w.residual V r)‖ ^ 2 + z.q r * ‖V r‖ ^ 2

omit z in theorem phase {x : ℝ} (h : ‖G (V r - w.W r)‖ ≤ x) :
    ‖G (V r)‖ ≤ x + B * s r := by
  rw [← sub_add_cancel (V r) (w.W r), map_add]
  exact (norm_add_le ..).trans (add_le_add h (w.W_le r))

theorem split (h : z.E w V r ≤ z.b r ^ 2) :
    ‖G (V r - w.W r)‖ ≤ z.b r ∧ ‖L (w.residual V r)‖ ≤ z.b r ∧
      z.q r * ‖V r‖ ^ 2 ≤ z.b r ^ 2 := by
  unfold E at h
  have hl := (le_add_of_nonneg_right (mul_nonneg (z.qp r).le (sq_nonneg _))).trans h
  exact ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans hl) (z.bp r).le,
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans hl) (z.bp r).le,
    le_trans (le_add_of_nonneg_left (by positivity)) h⟩

theorem init (hv : ‖v‖ ≤ B) (h : V 0 = ε • (v + S)) :
    z.E w V 0 < z.b 0 ^ 2 := by
  have hB := z.pos
  have he := p.ep
  have hy : ‖G (V 0 - w.W 0)‖ ≤ 2 * B * ε := by
    rw [h, smul_add, add_sub_assoc, Packet.W, s, neg_zero, Real.exp_zero, one_smul, map_add,
      two_mul, add_mul]
    refine (norm_add_le ..).trans (add_le_add ?_ w.seed)
    rw [map_smul, norm_smul, Real.norm_of_nonneg he.le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((p.G_H _).trans hv) he.le
  have hg := phase w hy
  have hg' : ‖G (V 0)‖ ≤ 3 * B := by
    simp [s] at hg
    linear_combination hg + 2 * B * p.e1
  have hv₀ : ε ^ (m + 1) * ‖V 0‖ ≤ 3 * B * ε := by
    refine (mul_le_mul_of_nonneg_left (p.H_G _) (by positivity)).trans ?_
    rw [← mul_assoc, pow_succ', mul_assoc ε, ← mul_pow, p.eN, one_pow, mul_one, mul_comm ε]
    exact mul_le_mul_of_nonneg_right hg' he.le
  have hr : w.residual V 0 = 0 := by simp [Packet.residual, s]
  rw [E, hr, map_zero, norm_zero, sq (0 : ℝ), mul_zero, add_zero]
  linear_combination pow_le_pow_left₀ (norm_nonneg _) hy 2 +
    ‖V 0‖ ^ 2 * z.q_zero + pow_le_pow_left₀ (by positivity) hv₀ 2 +
    pow_le_pow_left₀ (by positivity) (z.lo le_rfl le_rfl) 2 +
    3 * sq_pos_of_pos (mul_pos hB he)

variable (halg : p.AlgebraBound m c B)
include halg

theorem grow (hr : r ∈ Icc 0 z.R) (he : Evolves ε V r (Pulse.flux c (V r)) 0)
    (h : z.E w V r ≤ z.b r ^ 2) :
    ∃ d, HasDerivAt (z.E w V) d r ∧ d ≤ 2 * K B * z.D r * z.b r ^ 2 := by
  have hB := z.pos
  have hd := z.Dp r
  have hq := z.qp r
  have hb := z.bp r
  obtain ⟨hy, hm, hhigh⟩ := z.split w h
  have hp := phase w hy
  have hg := hp.trans (z.gain hr.2)
  have hF : ‖G (w.tail (V r) r)‖ ≤ 2 * B ^ 2 * (z.b r * z.D r) := by
    calc
      _ ≤ _ := halg.sub (V r) (w.W r)
      _ ≤ B * z.b r * (B * z.D r + B * z.D r) := by
        gcongr
        exact (w.W_le _).trans (mul_le_mul_of_nonneg_left (z.ds_le r) hB.le)
      _ = _ := by ring
  -- Phase estimate. Nonlinearity is controlled in the phase gauge.
  have hf : ‖G (w.f r)‖ ≤ z.b r * z.D r :=
    (w.f_le hr.1).trans (mul_le_mul (z.lo hr.1 (by norm_num)) (z.ds_le r) (s_pos r).le hb.le)
  obtain ⟨d, dd, h⟩ := pairing (w.error he) p.ep.le (p.G m)
  have h₁ : d ≤ 2 * (2 * B ^ 2 * (z.b r * z.D r)) ^ 2 +
      2 * z.b r * (z.b r * z.D r) := by
    refine le_trans ((le_add_of_nonneg_right (by positivity)).trans h) ?_
    rw [Pi.sub_apply]
    gcongr
  -- Reading the mean.
  obtain ⟨u, du, hu⟩ := w.derivative he
  have dl := ((L).hasFDerivAt.comp_hasDerivAt r du).norm_sq
  have h₂ : ⟪L (w.residual V r), L u⟫ ≤
      z.b r * (z.b r * z.D r + 2 * B ^ 2 * (z.b r * z.D r)) := by
    refine (real_inner_le_norm ..).trans (mul_le_mul hm (hu.trans (add_le_add ?_ hF))
      (norm_nonneg _) hb.le)
    refine (mul_le_mul_of_nonneg_left hg p.ep.le).trans ?_
    rw [← mul_assoc, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [one_mul] using z.lo hr.1 (x := 1) (by norm_num)) hd.le

  -- High frequency decay: Sobolev estimate with a dissipation gap.
  obtain ⟨l, dl', hl⟩ := pairing_H he p.ep.le
  have h₃ : l + (3 / 8) * ‖V r‖ ^ 2 ≤
      2 * (B * (B * z.D r) * ‖V r‖) ^ 2 + (3 / 8) * (z.b r + B * s r) ^ 2 := by
    calc
      _ ≤ 2 * ‖Pulse.flux c (V r)‖ ^ 2 + (3 / 8) * ‖G (V r)‖ ^ 2 := by
        linear_combination hl + (3 / 8) * p.gap (V r)
      _ ≤ _ := by
        gcongr
        exact (halg.tame _).trans (by gcongr)
  -- Summation.
  refine ⟨_, (dd.add dl).add ((z.dq r).mul dl'), ?_⟩
  rw [Function.comp_apply]
  unfold K
  linear_combination h₁ + 2 * h₂ + z.q r * h₃ + (3 / 8) * z.bill hr.1 +
    (2 * B ^ 4 * z.D r ^ 2) * hhigh + (10 * B ^ 4 * z.D r * z.b r ^ 2) * z.D_le hr

/-! ## Bootstrap through duration and endpoint estimate -/

include w

theorem scaled (hv : ‖v‖ ≤ B) :
    let U := p.N • solution (ε ^ 2) (ε * c) (ε • (v + S)) z.R - (v + T)
    (z.R : EReal) < lifespan (ε ^ 2) (ε * c) (ε • (v + S)) ∧
      2 * ε * ‖U‖ + ‖L U‖ ≤ (6 * C B) * ε := by
  have hm := z.order
  let V := solution (ε ^ 2) (ε * c) (ε • (v + S))
  let lifespanT := lifespan (ε ^ 2) (ε * c) (ε • (v + S))
  have l := lwp ℝ (w := .polynomial m) hm (sq_pos_of_pos p.ep) (ε * c)
  have h (t : ℝ) (ht : t ∈ Icc 0 z.R) (hl : t < lifespanT) :
      z.E w V t ≤ z.b t ^ 2 := by
    let f r := z.E w V r - z.b r ^ 2
    have h₀ : f 0 < 0 := sub_neg.mpr (z.init w hv (l.solution_zero _))
    refine sub_nonpos.mp ((trap ht.1 ?_ h₀ ?_).trans h₀.le)
    · have hc : ContinuousOn V (Icc 0 t) := l.continuous hl
      have hq : Continuous z.q := by unfold q; fun_prop
      have hf : ContinuousOn (z.E w V) (Icc 0 t) := by
        unfold E Packet.W Packet.residual
        fun_prop
      exact hf.sub (fun r _ => (z.db r).continuousAt.continuousWithinAt)
    intro r hr hf
    obtain ⟨_, hd, he⟩ := z.grow w halg ⟨hr.1.le, hr.2.le.trans ht.2⟩
      (evolves_sol hm p.ep hr.1 ((EReal.coe_lt_coe_iff.mpr hr.2).trans hl))
      (sub_nonpos.mp hf.le)
    exact ⟨_, hd.sub (z.db r), sub_nonpos.mpr he⟩
  have hl : z.R < lifespanT := by
    refine l.continue_of_bound (p.N ^ m * (B * 3)) (fun t ht hl => ?_)
    have hg := (phase w (z.split w (h t ht hl)).1).trans (z.gain ht.2)
    exact (p.H_G _).trans (mul_le_mul_of_nonneg_left
      (hg.trans (mul_le_mul_of_nonneg_left (z.D_le ht) z.pos.le)) (pow_nonneg p.pos.le _))
  refine ⟨hl, ?_⟩
  have hr := z.R_nonneg
  have hq : z.q z.R = 1 := by simp [q]
  obtain ⟨-, hm, hv'⟩ := z.split w (h _ ⟨hr, le_rfl⟩ hl)
  rw [hq, one_mul] at hv'

  let U := p.N • V z.R - (v + T)
  have he := p.ep
  have hp := p.pos
  have hh : ε * ‖U‖ ≤ z.b z.R + z.b z.R := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) he.le).trans ?_
    rw [mul_add, norm_smul, Real.norm_of_nonneg hp.le, ← mul_assoc, p.eN, one_mul]
    refine add_le_add (le_of_sq_le_sq hv' (z.bp _).le) ?_
    linear_combination ε * norm_add_le v T + ε * hv + ε * w.target +
      z.lo hr (x := 2) (by norm_num)
  have hs : s z.R ^ 2 ≤ ε := by
    have h := z.qs hr
    rw [hq, one_mul] at h
    exact (pow_le_of_le_one (s_pos _).le (s_le hr) (by decide)).trans
      (h.trans (pow_le_of_le_one he.le p.e1 (by decide)))
  have hm' : ‖L U‖ ≤ z.b z.R + z.b z.R := by
    have hJ : ‖L w.J‖ ≤ B := ((p.G m).soft_le _).trans w.fast
    have h₀ : V 0 = ε • (v + S) := l.solution_zero _
    have e : U = w.residual V z.R + (S + (w.J - T) - s z.R ^ 2 • w.J) := by
      rw [Packet.residual, h₀, smul_sub p.N, smul_smul, mul_comm p.N, p.eN]
      unfold U; module

    rw [e, map_add, map_sub, map_add, map_smul]
    refine (norm_add_le ..).trans (add_le_add hm ((norm_sub_le ..).trans ?_))
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    refine (add_le_add
      ((norm_add_le ..).trans (add_le_add w.low_seed w.low_J))
      (mul_le_mul hs hJ (norm_nonneg _) he.le)).trans ?_
    linear_combination z.lo hr (x := 3) (by norm_num)
  change 2 * ε * ‖U‖ + ‖L U‖ ≤ _
  linear_combination 2 * hh + hm' + 6 * z.hi le_rfl

end Clock
end Estimate

/-- Uniform endpoint estimate for one wave pulse under the packet assumptions. -/
public theorem packet_end {k : ℕ} {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∀ (p : Phase), p.N = N →
    ∀ {c : ℝ}, p.AlgebraBound (k + 2) c B →
    ∀ {v S T : Sobolev (k + 2) R3}, ‖v‖ ≤ B → Packet p c B S T →
    let t := time (k + 2) N
    let U := solution 1 c (v + S) t - (v + T)
    (t : EReal) < lifespan 1 c (v + S) ∧ ‖U‖ ≤ C ∧
      ‖HartleySpace.toWeight (.polynomial k) U‖ ≤ C * N⁻¹ := by
  have hk : 2 ≤ k + 2 := by omega
  use 6 * Estimate.C B
  filter_upwards [Estimate.clock hk hB] with N hN p hp c ha v S T hv w
  subst N
  let z := hN p rfl
  obtain ⟨hl, hu⟩ := z.scaled w ha hv
  have hr : Resize 1 c (p.eps ^ 2) (p.eps * c) p.eps (p.eps ^ 2) 1 :=
    ⟨one_pos, p.ep.ne', sq_pos_of_pos p.ep, one_pos, by ring, by ring⟩
  rw [← rescale_one hk p.eps, hr.lifespan_iff hk] at hl
  rw [← rescale_one hk p.eps, hr.solution_eq hk 0 z.R_nonneg hl, rescale_one hk,
    smul_smul, mul_comm p.N, p.eN, one_smul] at hu
  intro t U
  refine ⟨hl, ?_, (p.recover U).trans hu⟩
  refine le_of_mul_le_mul_right (le_trans ?_ hu) p.ep
  exact le_add_of_le_of_nonneg (by
    rw [mul_comm ‖U‖]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left p.ep.le one_le_two)
      (norm_nonneg _)) (norm_nonneg _)

end OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse

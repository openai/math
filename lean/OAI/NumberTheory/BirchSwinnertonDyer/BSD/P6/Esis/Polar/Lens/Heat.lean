module
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
Mellin transform and angular generating function for Gaussian theta sums.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Set Filter MeasureTheory Complex
open scoped Real Topology

namespace Lens

structure Beam (ι : Type*) where
  c : ι → ℂ
  point : ι → ℂ

namespace Beam

def wave (t : ℝ) (w z : ℂ) : ℂ :=
  exp (π * (-t * (‖z‖ : ℂ)^2 + 2 * w * z))

variable {ι : Type*} (A : Beam ι)

def particle (m : ℕ) (t : ℝ) (w : ℂ) (i : ι) : ℂ :=
  A.c i * A.point i ^ m * wave t w (A.point i)

def theta (m : ℕ) (t : ℝ) (w : ℂ) : ℂ :=
  ∑' i, A.particle m t w i

def light (m : ℕ) (s : ℂ) (i : ι) : ℂ :=
  A.c i * A.point i ^ m / (‖A.point i‖ : ℂ)^(s + m)

theorem wave_bound (k : ℕ) {T : ℝ} (hT : 0 < T) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ), T ≤ t → ∀ (w : ℂ), ‖w‖ ≤ B → ∀ z : ℂ,
      ‖wave t w z‖ * (t * ‖z‖^2)^k ≤ K := by
  refine ⟨Real.exp (π * (2*B^2/T)) * k.factorial, by positivity, ?_⟩
  intro t ht w hw z
  have hp := hT.trans_le ht
  have hb : (w*z).re ≤ T * ‖z‖^2 / 4 + B^2/T := calc
    _ ≤ ‖w*z‖ := re_le_norm _
    _ ≤ B * ‖z‖ := by rw [norm_mul]; gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [sq_nonneg (T * ‖z‖ - 2*B)]
  rw [wave, norm_exp, mul_assoc 2, ← ofReal_pow, ← ofReal_neg, ← ofReal_mul]
  have y : 0 ≤ t * ‖z‖^2 := by positivity
  rw [re_ofReal_mul, add_re, ofReal_re, two_mul, add_re,
    ← div_le_iff₀ (show 0 < (k.factorial:ℝ) by positivity), mul_div_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ y k)
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hh : -t * ‖z‖^2 + ((w*z).re + (w*z).re) ≤ 2*B^2/T - t*‖z‖^2/2 := by
    rw [mul_div_assoc 2]
    linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖z‖)]
  nlinarith [Real.two_le_pi, mul_le_mul_of_nonneg_left hh Real.pi_pos.le]

def weight (s : ℝ) (i : ι) := ‖A.c i‖ / ‖A.point i‖ ^ s

def flux (s : ℝ) := ∑' i, A.weight s i

lemma weight_nn (s i) : 0 ≤ A.weight s i := by unfold weight; positivity

lemma flux_nn (s) : 0 ≤ A.flux s := tsum_nonneg (A.weight_nn s)

variable [Zero ι] {m : ℕ}

structure Decay : Prop where
  zero (i) : A.point i = 0 ↔ i = 0
  summable (s : ℝ) : 2 < s → Summable (A.weight s)

def center (m : ℕ) := A.c 0 * 0^m

open scoped Classical in
def disk (m : ℕ) (i : ι) := if i = 0 then A.center m else 0

lemma disk_sum (m) : HasSum (A.disk m) (A.center m) := by
  rw [show A.center m = A.disk m 0 by simp [disk]]
  exact hasSum_single _ (fun i hi => by simp [disk,hi])

variable {A}

lemma Decay.particle_zero (h : A.Decay) (m t w) :
    A.particle m t w 0 = A.center m := by
  simp [particle,center,(h.zero _).mpr rfl,wave]

def order (m k : ℕ) : ℝ := ((2*k:ℕ) : ℝ) - m

lemma order_gt {m k} (h : m+2 < 2*k) : 2 < order m k := by
  rw [order,lt_sub_iff_add_lt,add_comm]
  exact_mod_cast h

lemma bound (m k : ℕ) {T : ℝ} (hT : 0 < T) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Beam ι), A.Decay → ∀ t, T ≤ t → ∀ w, ‖w‖ ≤ B → ∀ i,
      ‖A.particle m t w i - A.disk m i‖ ≤ A.weight (order m k) i * (K / t^k) := by
  obtain ⟨K,hK,e⟩ := wave_bound k hT B
  refine ⟨K,hK,fun A h t ht w hw i => ?_⟩
  have hp := hT.trans_le ht
  rcases eq_or_ne i 0 with rfl|hi
  · rw [h.particle_zero,disk,_root_.ite_eq_left rfl,sub_self,norm_zero]
    exact mul_nonneg (A.weight_nn ..) (by positivity)
  rw [disk,_root_.ite_eq_right hi,sub_zero,particle,norm_mul,norm_mul,norm_pow,weight,order]
  have hx := norm_pos_iff.mpr (mt (h.zero i).mp hi)
  rw [Real.rpow_sub hx, Real.rpow_natCast, Real.rpow_natCast]
  have eb : ‖wave t w (A.point i)‖ ≤ K / (t * ‖A.point i‖^2)^k :=
    (le_div_iff₀ (by positivity)).mpr (e t ht w hw (A.point i))
  refine (mul_le_mul_of_nonneg_left eb (by positivity)).trans_eq ?_
  rw [mul_pow, pow_mul]
  field_simp

theorem Decay.uniform (h : A.Decay) (m : ℕ) {T : ℝ} (hT : 0 < T) (B : ℝ) :
    ∃ u : ι → ℝ, Summable u ∧ ∀ t, T ≤ t → ∀ w, ‖w‖ ≤ B → ∀ i,
       ‖A.particle m t w i‖ ≤ u i := by
  let k := m+2
  obtain ⟨K,hK,e⟩ := bound (ι := ι) m k hT B
  refine ⟨_, ((h.summable _ (order_gt (m := m) (k := k) (by omega))).mul_right
    (K / T^k)).add (A.disk_sum m).summable.norm, fun t ht w hw i => ?_⟩
  refine (norm_le_norm_sub_add _ (A.disk m i)).trans (add_le_add_left ((e A h t ht w hw i).trans ?_) _)
  have := A.weight_nn (order m k) i
  gcongr

theorem Decay.particles (h : A.Decay) (m : ℕ) {t : ℝ} (ht : 0 < t) (w : ℂ) :
    Summable (A.particle m t w) := by
  obtain ⟨_, hs, e⟩ := h.uniform m ht ‖w‖
  exact hs.of_norm_bounded (e t le_rfl w le_rfl)

theorem Decay.cont (h : A.Decay) (m : ℕ) (w : ℂ) :
    ContinuousOn (fun t => A.theta m t w) (Ioi 0) := by
  intro t ht
  obtain ⟨T, hT, hTt⟩ := exists_between (show 0 < t from ht)
  obtain ⟨u, hs, e⟩ := h.uniform m hT ‖w‖
  have hc : ContinuousOn (fun t => A.theta m t w) (Ici T) :=
    continuousOn_tsum (by intro; unfold particle wave; fun_prop) hs
      (fun i t ht => e t ht w le_rfl i)
  exact (hc.continuousAt (Ici_mem_nhds hTt)).continuousWithinAt

omit [Zero ι] in
theorem particle_deriv (A : Beam ι) (m : ℕ) (t : ℝ) (i : ι) (w : ℂ) :
    HasDerivAt (fun w => A.particle m t w i) (2 * π * A.particle (m+1) t w i) w := by
  unfold particle wave
  convert! HasDerivAt.const_mul _ (HasDerivAt.cexp
    (((((hasDerivAt_id' w).const_mul 2).mul_const _).const_add _).const_mul (π:ℂ)))
    using 1
  rw [pow_succ]; ring

theorem Decay.deriv (h : A.Decay) (m : ℕ) {t : ℝ} (ht : 0 < t) (w : ℂ) :
    HasDerivAt (A.theta m t) (2 * π * A.theta (m+1) t w) w := by
  obtain ⟨B, hw⟩ := exists_gt ‖w‖
  have hw' : w ∈ Metric.ball (0:ℂ) B := by simpa
  obtain ⟨u, hs, e⟩ := h.uniform (m+1) ht B
  unfold theta
  rw [← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected (hs.mul_left ‖2*(π:ℂ)‖)
    Metric.isOpen_ball (convex_ball ..).isPreconnected
    (fun i y _ => A.particle_deriv m t i y) ?_ hw' (h.particles m ht w) hw'
  intro i y hy
  have hy' : ‖y‖ < B := by simpa using hy
  rw [norm_mul]
  gcongr; exact e t le_rfl y hy'.le i

open Asymptotics

lemma Decay.tail_sum (h : A.Decay) (m w) {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => A.particle m t w i - A.disk m i) (A.theta m t w - A.center m) :=
  (h.particles m ht w).hasSum.sub (A.disk_sum m)

lemma tail_bound {m k : ℕ} (hk : m+2 < 2*k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Beam ι), A.Decay → ∀ t, 1 ≤ t →
      ‖A.theta m t 0 - A.center m‖ ≤ A.flux (order m k) * K * t ^ (-(k:ℝ)) := by
  obtain ⟨K,hK,e⟩ := bound (ι := ι) m k zero_lt_one 0
  refine ⟨K,hK,fun A h t ht => ?_⟩
  have p := zero_lt_one.trans_le ht
  rw [Real.rpow_neg p.le, Real.rpow_natCast, mul_assoc, ← div_eq_mul_inv]
  exact (h.tail_sum m 0 p).norm_le_of_bounded
    ((h.summable _ (order_gt hk)).hasSum.mul_right _) (e A h t ht 0 (by simp))

lemma Decay.rapid (h : A.Decay) (m : ℕ) (r : ℝ) :
    (fun t => A.theta m t 0 - A.center m) =O[atTop] (· ^ r) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (-r) ((m:ℝ)+2))
  obtain ⟨hk,hk'⟩ := max_lt_iff.mp hk
  have hkm : m + 2 < k := by exact_mod_cast hk'
  obtain ⟨K,hK,e⟩ := tail_bound (ι := ι) (k := k) (m := m) (by omega)
  rw [isBigO_iff]
  refine ⟨A.flux (order m k)*K, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  exact (e A h t ht).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le ht (by linarith : -(k:ℝ) ≤ r)).trans (le_abs_self _))
    (mul_nonneg (A.flux_nn _) hK))

theorem Decay.mellin_sum [Countable ι] (h : A.Decay) (m : ℕ) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun i => Gammaℝ (s+m) * A.light m s i)
      (mellin (fun t => A.theta m t 0 - A.center m) ((s+m)/2)) := by
  have hp : 0 < (s+m).re := by simp; linarith [(m.cast_nonneg (α := ℝ))]
  refine (hasSum_mellin_pi_mul_sq (a := fun i => A.c i * A.point i ^ m)
    (r := fun i => ‖A.point i‖) hp ?_ ?_).congr_fun ?_
  · intro t ht
    refine (h.tail_sum m 0 ht).congr_fun fun i => ?_
    split_ifs with e
    · rw [(h.zero i).mp (norm_eq_zero.mp e), h.particle_zero,disk,_root_.ite_eq_left rfl,sub_self]
    · rw [disk,_root_.ite_eq_right (mt (h.zero i).mpr (mt norm_eq_zero.mpr e)),sub_zero,particle,wave]
      push_cast; ring_nf
  · refine (h.summable _ hs).congr fun i => ?_
    rw [weight,abs_of_nonneg (norm_nonneg _), norm_mul,norm_pow]
    rcases eq_or_ne (A.point i) 0 with e|e
    · rw [e,norm_zero,Real.zero_rpow hp.ne', Real.zero_rpow (by linarith : s.re ≠ 0)]
      simp
    have hi := norm_pos_iff.mpr e
    rw [add_re, natCast_re, Real.rpow_add hi, Real.rpow_natCast,
      mul_div_mul_right _ _ (by positivity)]
  · intro i
    rw [light, ← mul_div_assoc, abs_of_nonneg (norm_nonneg _)]

/-- Generating function identity implies inversion with harmonic-polynomial weight. -/
theorem theta_inversion {B : Beam ι} (hA : A.Decay) (hB : B.Decay) {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) {d r : ℂ}
    (e : ∀ w, A.theta 0 t w = d * B.theta 0 u (r*w)) (n : ℕ) :
    ∀ w, A.theta n t w = (d*r^n) * B.theta n u (r*w) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    intro w
    have h := hA.deriv n ht w
    rw [funext ih] at h
    have k := h.unique (((hB.deriv n hu _).comp w
      ((hasDerivAt_id' w).const_mul r)).const_mul (d*r^n))
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [k, pow_succ]
    ring

def pair {B : Beam ι} (m : ℕ) (hA : A.Decay) (hB : B.Decay)
    {D τ : ℂ} (hD : D ≠ 0) (hτ : τ ≠ 0)
    (e : ∀ t : ℝ, 0 < t → ∀ w, A.theta 0 (1/t) w = D * t * B.theta 0 t ((τ*t)*w)) : WeakFEPair ℂ where
    f := fun t => A.theta m t 0
    g := fun t => B.theta m t 0
    k := m+1
    ε := D * τ^m
    f₀ := A.center m
    g₀ := B.center m
    hf_int := (hA.cont m 0).locallyIntegrableOn measurableSet_Ioi
    hg_int := (hB.cont m 0).locallyIntegrableOn measurableSet_Ioi
    hk := by positivity
    hε := mul_ne_zero hD (pow_ne_zero _ hτ)
    hf_top := hA.rapid m
    hg_top := hB.rapid m
    h_feq := by
      intro t ht
      rw [theta_inversion hA hB (one_div_pos.mpr ht) ht (e t ht),
        ← Nat.cast_add_one, Real.rpow_natCast, ofReal_pow, mul_zero, smul_eq_mul]
      ring

end Beam
end Lens
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LogJet
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Basic

/-!
# Logarithms using p-power limits

Two log tools:

1. `logJet_mul`, `logJet_pow` for nilpotent inputs on ℚ-algebras.
   Proof: interpolate by a polynomial and differentiate.
2. `IsLog p x l` for integral inputs, with (p)-completion theory
   (`IsLog.exists_log`, uniqueness, error estimate, functoriality).
   Compatibility modulo (x−1)^n in `IsLog.dvd_sub_logJet`.
   For this last fact, compute the logarithm as limit of finite jets
   at x^(p^k) divided by p^k. Consecutive differences are (x−1)^n
   times a null sequence, by tool 1.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge

variable {R : Type*} [CommRing R]

open Polynomial

variable (h : NatUnits R)
include h

lemma NatUnits.torsionFree : IsAddTorsionFree R := by
  constructor
  intro n hn x y he
  change n • x = n • y at he
  rw [nsmul_eq_mul, nsmul_eq_mul] at he
  exact (h n hn).mul_left_cancel he

private lemma deriv_partial (f : R[X]) (n : ℕ) :
    f * derivative (logJet (n+1) f) =
      derivative f - (-1)^n * (f - 1)^n * derivative f := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : (-1 : R[X])^(n+1+1) * Ring.inverse ((n+1 : ℕ) : R[X]) =
        C ((-1 : R)^(n+1+1) * Ring.inverse ((n+1 : ℕ) : R)) := by
      rw [map_mul, map_pow, map_neg, map_one, map_inverse_natCast h]
    rw [logJet_succ, map_add, mul_add, ih, hi, derivative_C_mul, derivative_pow,
      Nat.add_sub_cancel, derivative_sub, derivative_one, sub_zero]
    rw [mul_assoc (C _), ← mul_assoc (C _), ← map_mul, mul_assoc _ (Ring.inverse _),
      Ring.inverse_mul_cancel _ (h _ (Nat.succ_ne_zero n)), mul_one,
      map_pow, map_neg, map_one]
    ring

lemma logJet_mul {n : ℕ} {x y : R}
    (hx : (x-1)^n = 0) (hy : (y-1)^n = 0) (hxy : (x*y-1)^n = 0) :
    logJet n (x*y) = logJet n x + logJet n y := by
  -- Vary y from 1 to y.
  let g : R[X] := C (y-1)*X + 1
  have hg : (g-1)^n = 0 := by unfold g; rw [add_sub_cancel_right, mul_pow, ← map_pow, hy, map_zero, zero_mul]
  obtain ⟨m,hm⟩ : IsNilpotent (C x*g - 1) := by
    rw [← sub_add_sub_cancel _ (C x), ← mul_sub_one, ← map_one C, ← map_sub]
    exact (Commute.all ..).isNilpotent_add
      ((Commute.all ..).isNilpotent_mul_left ⟨n,by rwa [map_one]⟩)
      ((show IsNilpotent (x-1) from ⟨n,hx⟩).map C)
  let k := max m n
  let H := logJet (k+1) (C x * g) - logJet (k+1) g
  have hd : derivative H = 0 := by
    have hu : IsUnit (C x*g) := by
      simpa using (show IsNilpotent (C x*g - 1) from ⟨m,hm⟩).isUnit_add_one
    apply hu.mul_left_cancel
    unfold H
    rw [derivative_sub, mul_sub, deriv_partial h,
      mul_assoc _ g, deriv_partial h, derivative_C_mul,
      pow_eq_zero_of_le (le_max_left m n) hm, pow_eq_zero_of_le (le_max_right _ _) hg]
    simp
  have := h.torsionFree
  have e : evalRingHom 1 H = evalRingHom 0 H := by
    rw [eq_C_of_derivative_eq_zero hd]; simp
  have hp := h.map (C : R →+* R[X])
  simp only [H, map_sub, map_logJet hp, map_mul] at e
  simp [g] at e
  have hk : n ≤ k+1 := (le_max_right _ _).trans (Nat.le_succ _)
  rw [logJet_eq hk hxy, logJet_eq hk hy, logJet_eq hk hx] at e
  exact sub_eq_iff_eq_add.mp e

lemma logJet_pow {n : ℕ} {x : R} (hx : (x-1)^n = 0) (m : ℕ) :
    logJet n (x^m) = m * logJet n x := by
  have hx' (m : ℕ) : (x^m-1)^n = 0 := by
    have hd := pow_dvd_pow_of_dvd (sub_one_dvd_pow_sub_one x m) n
    rwa [hx, zero_dvd_iff] at hd
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, logJet_mul h (hx' m) hx (by rw [← pow_succ]; apply hx'), ih,
      Nat.cast_succ, add_mul, one_mul]

lemma dvd_logJet_pow (n m : ℕ) (x : R) :
    (x-1)^n ∣ logJet n (x^m) - m * logJet n x := by
  let f := Ideal.Quotient.mk (Ideal.span {(x-1)^n})
  have he : (f x - 1)^n = 0 := by
    rw [← map_one f, ← map_sub, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change f _ = 0
  rw [map_sub, map_mul, map_natCast, map_logJet h, map_logJet h, map_pow,
    logJet_pow (h.map f) he, sub_self]

end BSD.Common.Hodge

namespace BSD.Common.Hodge

open Filter Topology InvertP

variable (p : Nat.Primes) {R S : Type*} [CommRing R] [CommRing S]

namespace IsLog

/-- `(x^(p^n)−1)/p^n`. -/
@[expose] def seq (x : R) (n : ℕ) : InvertP p R :=
  pp p (-n) * (algebraMap _ _ x ^ ((p : ℕ)^n) - 1)

/-- Slope at 1 of `seq`. -/
@[expose] def slope (x : R) (n : ℕ) : InvertP p R :=
  pp p (-n) * ∑ i ∈ Finset.range ((p : ℕ)^n), (algebraMap _ _ x)^i

end IsLog

/-- Witness to the value of the logarithm. -/
@[expose] def IsLog (x : R) (l : InvertP p R) : Prop :=
  Tendsto (IsLog.seq p x) atTop (𝓝 l)

namespace IsLog

lemma pow_eq (x : R) (n : ℕ) :
    (algebraMap _ _ x) ^ ((p : ℕ)^n) = 1 + pp p n * seq p x n := by
  rw [seq, pp_mul_cancel, add_sub_cancel]

lemma slope_mul (x : R) (n : ℕ) :
    slope p x n * (algebraMap _ _ x - 1) = seq p x n := by
  rw [slope, mul_assoc, geom_sum_mul, seq]

open Finset

private theorem geom_mul (x : R) (m n : ℕ) :
    ∑ i ∈ range (m*n), x^i =
      (∑ i ∈ range m, x^i) * ∑ i ∈ range n, (x^m)^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add, ← pow_mul]
    simp only [pow_add, ← mul_sum]
    rw [mul_comm (x ^ (m*n))]

lemma slope_succ (x : R) (n : ℕ) :
    slope p x (n+1) = slope p x n * slope p (x ^ ((p : ℕ)^n)) 1 := by
  rw [slope, slope, slope, pow_succ, pow_one, geom_mul,
    show -(↑(n+1) : ℤ) = -n + -(1:ℕ) by omega, pp_add, map_pow]
  ring

lemma slope_one_sub (x : R) : ∃ y : R, slope p x 1 - 1 =
    pp p (-1) * algebraMap _ _ ((x-1)*y) := by
  have hd : x-1 ∣ (∑ i ∈ range (p : ℕ), x^i) - (p : R) := by
    simpa [sum_sub_distrib] using
      (Finset.dvd_sum (s := range (p : ℕ)) (fun i _ => sub_one_dvd_pow_sub_one x i))
  obtain ⟨y,hy⟩ := hd
  refine ⟨y, ?_⟩
  rw [← hy, map_sub, map_sum, map_natCast, mul_sub, slope, pow_one,
    ← pp_one, ← pp_add, neg_add_cancel, pp_zero]
  simp only [Nat.cast_one, map_pow]

lemma slope_add (x : R) (n m : ℕ) :
    slope p x (n+m) = slope p x n * slope p (x ^ ((p : ℕ)^n)) m := by
  rw [slope, slope, slope, pow_add, geom_mul,
    show -(↑(n+m) : ℤ) = -n + -(m:ℤ) by omega, pp_add, map_pow]
  ring

lemma slope_norm (x : R) (n : ℕ) : ‖slope p x n‖ ≤ rad p (-n) := by
  rw [norm_le_rad]
  refine ⟨∑ i ∈ range ((p : ℕ)^n), x^i, ?_⟩
  simp [slope]
private lemma norm_one_of_sub {z : InvertP p R} {k : ℕ} (h : ‖z-1‖ ≤ rad p k) :
    ‖z‖ ≤ 1 := by
  rw [← sub_add_cancel z 1]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  exact max_le (h.trans ((rad_anti p).antitone (Int.natCast_nonneg k) |>.trans (rad_zero p).le))
    ((norm_le_one _).mpr ⟨1,map_one _⟩)


lemma slope_norm_sub {x : R} {k : ℕ} (hx : (p : R)^(k+1) ∣ x-1) (n : ℕ) :
    ‖slope p x n - 1‖ ≤ rad p k := by
  induction n with
  | zero =>
    simp [slope, pp_zero, (rad_pos p k).le]
  | succ n ih =>
    rw [slope_succ]
    obtain ⟨y,hy⟩ := slope_one_sub p (x ^ ((p : ℕ)^n))
    have he : ‖slope p (x ^ ((p : ℕ)^n)) 1 - 1‖ ≤ rad p k := by
      rw [hy, norm_pp_mul]
      refine (mul_le_mul_of_nonneg_left (norm_algebraMap_le_rad p
        (dvd_mul_of_dvd_left (hx.trans (sub_one_dvd_pow_sub_one _ _)) _)) (rad_pos ..).le).trans ?_
      rw [← rad_add, show -1 + (↑(k+1) : ℤ) = k by omega]
    rw [← sub_add_sub_cancel _ (slope p x n), ← mul_sub_one]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    exact max_le ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_one_of_sub p ih)).trans he)) ih

lemma grow {x : R} {N : ℕ} (hx : (p : R) ∣ x ^ ((p : ℕ)^N)-1) (k : ℕ) :
    (p : R)^(k+1) ∣ x ^ ((p : ℕ)^(N+k)) - 1 := by
  simpa only [pow_add, pow_mul, one_pow] using dvd_sub_pow_of_dvd_sub hx k

lemma slope_bound {x : R} {N : ℕ} (hx : (p : R) ∣ x ^ ((p : ℕ)^N)-1) (k : ℕ) :
    ‖slope p x (N+k)‖ ≤ rad p (-N) := by
  rw [slope_add]
  refine (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (slope_norm ..))
  exact norm_one_of_sub p (slope_norm_sub p (k := 0) (by simpa) _)

theorem exists_slope [IsPrecomplete (Ideal.span {(p : R)}) R]
    {x : R} {N : ℕ} (hx : (p : R) ∣ x ^ ((p : ℕ)^N)-1) :
    ∃ s, Tendsto (slope p x) atTop (𝓝 s) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε he
  have ht : Tendsto (fun k : ℕ => rad p (-N) * rad p k) atTop (𝓝 0) := by
    simpa using (tendsto_rad_natCast p).const_mul (rad p (-N))
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const he).exists
  refine ⟨N+k, fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [dist_eq_norm, slope_add, ← mul_sub_one]
  exact (norm_mul_le _ _).trans_lt ((mul_le_mul (slope_bound p hx k)
    (slope_norm_sub p (grow p hx k) m) (norm_nonneg _) (rad_pos ..).le).trans_lt hk)

lemma of_slope {x : R} {s : InvertP p R}
    (h : Tendsto (slope p x) atTop (𝓝 s)) :
    IsLog p x (s * (algebraMap _ _ x - 1)) := by
  refine (h.mul_const (algebraMap _ _ x - 1)).congr' (Eventually.of_forall ?_)
  exact slope_mul p x

theorem exists_log [IsPrecomplete (Ideal.span {(p : R)}) R]
    {x : R} {N : ℕ} (hx : (p : R) ∣ x ^ ((p : ℕ)^N)-1) :
    ∃ l, IsLog p x l := by
  obtain ⟨_,hs⟩ := exists_slope p hx
  exact ⟨_, of_slope p hs⟩

lemma seq_add (x : R) (n m : ℕ) :
    seq p x (n+m) = seq p x n * slope p (x ^ ((p : ℕ)^n)) m := by
  rw [← slope_mul, slope_add, ← slope_mul]
  ring

lemma seq_bound {x : R} {N : ℕ} (hx : (p : R) ∣ x ^ ((p : ℕ)^N)-1) (k : ℕ) :
    ‖seq p x (N+k)‖ ≤ rad p (1-N) := by
  rw [seq, norm_pp_mul, ← map_pow, ← map_one (algebraMap R (InvertP p R)), ← map_sub]
  refine (mul_le_mul_of_nonneg_left (norm_algebraMap_le_rad p (grow p hx k))
    (rad_pos ..).le).trans ?_
  rw [← rad_add, show -(↑(N+k) : ℤ) + (↑(k+1) : ℤ) = 1-N by omega]

variable {p} {x y : R} {l m : InvertP p R}

lemma unique [IsHausdorff (Ideal.span {(p : R)}) R] (h : IsLog p x l) (h' : IsLog p x m)
    (hp : IsRegular (p : R)) : l = m :=
  have := InvertP.t2Space p hp
  tendsto_nhds_unique h h'

lemma error (h : IsLog p x l) {N : ℕ} (hx : (p : R) ∣ x ^ ((p : ℕ)^N)-1) (k : ℕ) :
    ‖seq p x (N+k) - l‖ ≤ rad p (1-N+k) := by
  rw [norm_sub_rev]
  unfold IsLog at h
  apply le_of_tendsto ((h.sub_const _).norm)
  filter_upwards [eventually_ge_atTop (N+k)] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [seq_add, ← mul_sub_one, rad_add]
  exact (norm_mul_le ..).trans (mul_le_mul (seq_bound p hx k)
    (slope_norm_sub p (grow p hx k) m) (norm_nonneg _) (rad_pos ..).le)

lemma norm_le (h : IsLog p x l) {N : ℕ} (hx : (p : R) ∣ x ^ ((p : ℕ)^N)-1) :
    ‖l‖ ≤ rad p (1-N) := by
  unfold IsLog at h
  apply le_of_tendsto h.norm
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact seq_bound p hx m

lemma integral (h : IsLog p x l) (hx : (p : R) ∣ x ^ (p : ℕ)-1) :
    ∃ z, algebraMap R (InvertP p R) z = l := by
  apply (norm_le_one _).mp
  have hu := h.norm_le (N := 1) (by simpa using hx)
  rwa [Nat.cast_one, sub_self, rad_zero] at hu

lemma congr (h : IsLog p x l) {N : ℕ} (hx : (p : R) ∣ x ^ ((p : ℕ)^N)-1) (k : ℕ) :
    ∃ a : R, algebraMap _ _ x ^ ((p : ℕ)^(N+k)) - 1 - (p : InvertP p R)^(N+k) * l =
      (p : InvertP p R)^(2*k+1) * algebraMap _ _ a := by
  obtain ⟨a,ha⟩ := (norm_le_rad ..).mp (h.error hx k)
  refine ⟨a, ?_⟩
  rw [pow_eq, add_sub_cancel_left, ← pp_natCast, ← mul_sub, ha,
    ← mul_assoc, ← pp_add]
  rw [show (↑(N+k) : ℤ) + (1-N+k) = (↑(2*k+1) : ℤ) by omega, pp_natCast]

lemma dvd_error {z : R} (h : IsLog p x (algebraMap _ _ z))
    {N : ℕ} (hx : (p : R) ∣ x ^ ((p : ℕ)^N)-1) (hp : IsRegular (p : R)) (k : ℕ) :
    (p : R)^(2*k+1) ∣ x ^ ((p : ℕ)^(N+k)) - 1 - (p : R)^(N+k)*z := by
  obtain ⟨a,ha⟩ := h.congr hx k
  exact ⟨a, injective p hp (by simpa using ha)⟩

lemma map (h : IsLog p x l) (f : R →+* S) :
    IsLog p (f x) (InvertP.map p f l) := by
  refine (((continuous_map p f).tendsto _).comp h).congr' (Eventually.of_forall ?_)
  intro n
  simp [seq, map_pp]

lemma tendsto_pp (p : Nat.Primes) (R : Type*) [CommRing R] :
    Tendsto (fun n : ℕ => pp p n (R := R)) atTop (𝓝 0) :=
  squeeze_zero_norm (fun _ => norm_pp_le _) (tendsto_rad_natCast p)

lemma tendsto_pow (h : IsLog p x l) :
    Tendsto (fun n : ℕ => algebraMap _ (InvertP p R) x ^ ((p : ℕ)^n)) atTop (𝓝 1) := by
  simp_rw [pow_eq]
  simpa only [zero_mul, add_zero] using ((tendsto_pp p R).mul h).const_add 1

lemma exists_dvd (h : IsLog p x l) (hp : IsRegular (p : R)) :
    ∃ N : ℕ, (p : R) ∣ x ^ ((p : ℕ)^N)-1 := by
  obtain ⟨N,hN⟩ := (Metric.tendsto_nhds.mp h.tendsto_pow _ (rad_pos p (↑(1:ℕ)))).exists
  refine ⟨N, ?_⟩
  rw [dist_eq_norm, ← map_pow, ← map_one (algebraMap R _), ← map_sub] at hN
  simpa using (norm_algebraMap_le_rad_iff p hp _ 1).mp hN.le

lemma one (p : Nat.Primes) (R : Type*) [CommRing R] :
    IsLog p (1:R) 0 := by
  unfold IsLog
  refine tendsto_const_nhds.congr' (Eventually.of_forall (fun n => ?_))
  simp [seq]

lemma mul (h : IsLog p x l) (h' : IsLog p y m) :
    IsLog p (x*y) (l+m) := by
  have ht := ((Filter.Tendsto.mul h h'.tendsto_pow).add h')
  rw [mul_one] at ht
  refine ht.congr' (Eventually.of_forall (fun n => ?_))
  rw [seq, seq, seq, map_mul, mul_pow]
  ring

lemma pow (h : IsLog p x l) (n : ℕ) :
    IsLog p (x^n) (n * l) := by
  induction n with
  | zero => simpa using one p R
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

section Exact

variable [IsAdicComplete (Ideal.span {(p : R)}) R]

lemma natUnits (p : Nat.Primes) (R : Type*) [CommRing R]
    [IsAdicComplete (Ideal.span {(p : R)}) R] :
    NatUnits (InvertP p R) :=
  letI := (padicHom p R).toAlgebra
  Hodge.natUnits ℚ_[p]

open Polynomial

/-- log truncated **after** powering. -/
private def jetSeq (p : Nat.Primes) (x : R) (k n : ℕ) : InvertP p R :=
  pp p (-n) * logJet k (algebraMap _ _ x ^ ((p : ℕ)^n))

private lemma tendsto_jetSeq (h : IsLog p x l) (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (jetSeq p x k) atTop (𝓝 l) := by
  obtain ⟨P,hP⟩ := dvd_logJet_sub hk (X : (InvertP p R)[X])
  rw [logJet_two, sub_eq_iff_eq_add] at hP
  have he (y : InvertP p R) : logJet k y = (y-1)^2 * P.eval y + (y-1) := by
    have hn := (natUnits p R).map (C : _ →+* (InvertP p R)[X])
    simpa [map_logJet hn] using congrArg (evalRingHom y) hP
  have ht := (((Filter.Tendsto.mul h (h.tendsto_pow.sub_const 1)).mul
    ((P.continuous.tendsto _).comp h.tendsto_pow)).add h)
  rw [sub_self, mul_zero, zero_mul, zero_add] at ht
  refine ht.congr' (Eventually.of_forall (fun n => ?_))
  simp only [Function.comp_apply, seq, jetSeq, he]
  ring

private lemma jetSeq_diff (h : IsLog p x l) (hp : IsRegular (p : R))
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ b : ℕ → InvertP p R, Tendsto b atTop (𝓝 0) ∧
      ∀ n, jetSeq p x k (n+1) - jetSeq p x k n =
        (algebraMap _ _ x-1)^k * b n := by
  have hn := (natUnits p R).map (C : _ →+* (InvertP p R)[X])
  obtain ⟨P,hP⟩ := dvd_logJet_pow hn k p X
  have he (y : InvertP p R) :
      logJet k (y ^ (p : ℕ)) - (p : InvertP p R) * logJet k y =
      (y-1)^k * P.eval y := by
    have he := congrArg (evalRingHom y) hP
    rw [map_sub, map_logJet hn, map_mul, map_logJet hn] at he
    simpa using he
  refine ⟨fun n => pp p (-1) * pp p n ^ (k-1) * slope p x n ^ k *
    P.eval (algebraMap _ _ x ^ ((p : ℕ)^n)), ?_, fun n => ?_⟩
  · obtain ⟨_,hx⟩ := h.exists_dvd hp
    obtain ⟨_,hs⟩ := exists_slope p hx
    have ht := ((((tendsto_pp p R).pow (k-1)).const_mul (pp p (-1))).mul (hs.pow k)).mul
      ((P.continuous.tendsto _).comp h.tendsto_pow)
    rw [zero_pow (by omega), mul_zero, zero_mul, zero_mul] at ht
    exact ht
  · let y := algebraMap _ (InvertP p R) x ^ ((p : ℕ)^n)
    have hy : y-1 = pp p n * (slope p x n * (algebraMap _ _ x-1)) := by
      unfold y; rw [pow_eq, add_sub_cancel_left, slope_mul]
    have hs : pp p (-(n : ℤ)) =
        pp p (-(↑(n+1) : ℤ)) * (p : InvertP p R) := by
      rw [← pp_one, ← pp_add, show -(↑(n+1) : ℤ)+1 = -n by omega]
    rw [jetSeq, jetSeq, pow_succ, pow_mul, hs, mul_assoc, ← mul_sub,
      he y, hy, mul_pow, ← mul_assoc, ← mul_assoc]
    have hk' : pp p n ^ k = pp p n * pp p n (R := R) ^ (k-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hk', ← mul_assoc, ← pp_add,
      show -(↑(n+1) : ℤ) + n = -1 by omega]
    unfold y
    rw [mul_pow]
    ring

/-- Exact compatibility with log on nilpotent thickenings. This does *not*
require the image of the principal ideal to be p-adically closed. -/
theorem dvd_sub_logJet (h : IsLog p x l) (hp : IsRegular (p : R)) (n : ℕ) :
    (algebraMap _ _ x - 1)^n ∣ l - logJet n (algebraMap _ _ x) := by
  have := t2Space p hp
  let k := max n 2
  obtain ⟨b,hb,he⟩ := h.jetSeq_diff hp k (le_max_right ..)
  have hs : Summable b :=
    (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero b).mpr
      (by rwa [Nat.cofinite_eq_atTop])
  have ht := hs.hasSum.tendsto_sum_nat.mul_const
    ((algebraMap _ (InvertP p R) x - 1)^k)
  simp only [sum_mul, mul_comm (b _) _, ← he, sum_range_sub] at ht
  have eq := tendsto_nhds_unique ((h.tendsto_jetSeq k (le_max_right ..)).sub_const _) ht
  simp only [jetSeq, Nat.cast_zero, neg_zero, pp_zero, one_mul, pow_zero, pow_one] at eq
  rw [← sub_add_sub_cancel l (logJet k (algebraMap _ _ x)), eq]
  exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow _ (le_max_left ..)) _)
    (dvd_logJet_sub (le_max_left ..) _)

end Exact
end IsLog
end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer

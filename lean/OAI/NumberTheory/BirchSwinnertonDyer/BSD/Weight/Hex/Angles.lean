module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Wt
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Trace bounds imply weight bounds

The spectral ingredient for Hex: a bound on traces of powers gives a bound on
each eigenvalue. We take a subsequence of powers so all phases align.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex

open Filter Module Module.End
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private lemma radial (z : ℂ) : ∃ u : Circle, (‖z‖ : ℂ) * u = z := by
  by_cases h : z = 0
  · exact ⟨1, by simp [h]⟩
  exact ⟨⟨z / ‖z‖, by
    change dist _ 0 = 1
    simp [h]⟩, by
    change (‖z‖ : ℂ) * (z / ‖z‖) = z
    rw [mul_div_cancel₀ _ (by simpa)]⟩

private lemma angle {I : Type} [Finite I] (z : I → ℂ) :
    ∃ᶠ n : ℕ in atTop, ∀ i, ‖z i‖ ^ n / 2 ≤ (z i ^ n).re := by
  choose u hu using fun i => radial (z i)
  have h : ∀ᶠ v : I → Circle in 𝓝 1, ∀ i, 1/2 < (v i : ℂ).re := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun v : I → Circle => (v i : ℂ).re) := by fun_prop
    exact (hc.tendsto 1).eventually (eventually_gt_nhds (by simp; norm_num))
  refine ((mapClusterPt_one_atTop_pow u).frequently h).mono ?_
  intro n h i
  rw [show z i ^ n = ((‖z i‖ : ℂ) * u i)^n by rw [hu], mul_pow,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← Circle.coe_pow]
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (h i).le (by positivity)

private lemma roots_spec (f : End ℂ V) (z : ℂ) :
    z ∈ f.charpoly.roots ↔ z ∈ spectrum ℂ f :=
  (Polynomial.mem_roots f.charpoly_monic.ne_zero).trans
    (mem_spectrum_iff_isRoot_charpoly f z).symm

/-- When all spectral values have nonnegative real part, the real part of
one is at most the modulus of the trace. -/
private lemma re_le (f : End ℂ V) (hf : ∀ z ∈ spectrum ℂ f, 0 ≤ z.re)
    (z : ℂ) (hz : z ∈ spectrum ℂ f) :
    z.re ≤ ‖LinearMap.trace ℂ V f‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ((roots_spec _ _).mpr hz)
  rw [ht, Multiset.sum_cons, Complex.add_re]
  refine le_add_of_nonneg_right ?_
  change 0 ≤ Complex.reAddGroupHom t.sum
  rw [map_multiset_sum]
  refine Multiset.sum_nonneg ?_
  rintro _ hx
  obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.mp hx
  refine hf _ ((roots_spec _ _).mp ?_)
  rw [ht]
  exact Multiset.mem_cons.mpr (.inr hz')

/-- Along a subsequence there is essentially no cancellation in the trace. -/
public lemma aligned_trace (f : End ℂ V) :
    ∃ᶠ n : ℕ in atTop, ∀ z ∈ spectrum ℂ f, ‖z‖ ^ n / 2 ≤ ‖LinearMap.trace ℂ V (f^n)‖ := by
  classical
  have heq : spectrum ℂ f = (f.charpoly.roots.toFinset : Set ℂ) := by
    ext z; simp only [Finset.mem_coe, Multiset.mem_toFinset, roots_spec]
  have : Finite (spectrum ℂ f) := by rw [heq]; infer_instance
  refine ((angle ((↑) : spectrum ℂ f → ℂ)).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro n ⟨h, hn⟩ z hz
  refine (h ⟨z, hz⟩).trans (re_le _ ?_ (z^n) (spectrum.pow_mem_pow _ _ hz))
  rw [spectrum.map_pow_of_pos _ hn]
  rintro _ ⟨w, hw, rfl⟩
  exact (show 0 ≤ ‖w‖ ^ n / 2 by positivity).trans (h ⟨w, hw⟩)

private lemma rate {a b c : ℝ} (hb : 0 < b)
    (h : ∃ᶠ n : ℕ in atTop, a^n ≤ c * b^n) : a ≤ b := by
  by_contra! hlt
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hb).mpr hlt)
  obtain ⟨n, hle, hgt⟩ := (h.and_eventually (ht.eventually (eventually_gt_atTop c))).exists
  rw [div_pow] at hgt
  exact hle.not_gt ((lt_div_iff₀ (by positivity)).mp hgt)

/-- Powered-weight estimate, suited to bounds on discrepancy squared. -/
public lemma sq_rate (f : End ℂ V)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hf : ∀ n : ℕ, 0 < n →
      (a^n * ‖LinearMap.trace ℂ V (f^n)‖)^2 ≤ c * b^n)
    (z : ℂ) (hz : z ∈ spectrum ℂ f) :
    (a * ‖z‖)^2 ≤ b := by
  refine rate (c := 4*c) hb ?_
  refine ((aligned_trace f).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro n ⟨h, hn⟩
  calc _ = 4 * (a^n * (‖z‖^n/2))^2 := by ring
       _ ≤ 4 * (a^n * ‖LinearMap.trace ℂ V (f^n)‖)^2 := by gcongr; exact h z hz
       _ ≤ _ := by rw [mul_assoc 4 c]; gcongr; exact hf n hn

/-- Hex lower bound. `f` is meant to act on a relative middle cohomology
group, and `z` to occur in degree `d` on one factor. Taking the power `r`
before choosing Frobenius costs the epsilon here. -/
public lemma lower_via_trace (d r q : ℕ) (eps c : ℝ)
    (hr : 0 < r) (he : d+2 ≤ eps * r) (hq : 1 < q)
    (f : End ℂ V) (z : ℂ) (hz : z ≠ 0) (hs : z^r ∈ spectrum ℂ f)
    (hf : ∀ n : ℕ, 0 < n →
      (((q : ℝ)^n)^(d*r) * ‖LinearMap.trace ℂ V (f^n)‖)^2 ≤
        c * ((q : ℝ)^n)^(d*(r+1)+2)) :
    d - eps ≤ wt q z := by
  have q1 : 1 < (q : ℝ) := by exact_mod_cast hq
  have q0 : 0 < (q : ℝ) := zero_lt_one.trans q1
  have bound := sq_rate f ((q : ℝ)^(d*r)) ((q : ℝ)^(d*(r+1)+2)) c
    (by positivity) (by positivity) (fun n hn => by
      rw [pow_right_comm _ _ n, pow_right_comm _ (_+2) n]
      exact hf _ hn) _ hs
  rw [norm_pow] at bound
  have : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hb := Real.logb_le_logb_of_le q1 (by positivity) bound
  rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity)] at hb
  simp_rw [Real.logb_pow, Real.logb_self_eq_one q1] at hb
  push_cast at hb
  unfold wt
  apply le_of_mul_le_mul_right _ (show 0 < (r : ℝ) by positivity)
  linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Mellin

open Sums Real Filter Set
open scoped ContDiff Topology

def window := Icc (-3/4 : ℝ) (1/2)
lemma compact : IsCompact window := isCompact_Icc

def step (x : ℝ) := smoothTransition (4*x-1)
def cut (x : ℝ) := step (x+1) - step x

lemma cut_nonneg (x : ℝ) : 0 ≤ cut x :=
  sub_nonneg.mpr (smoothTransition.monotone (by linarith))

lemma cut_eq_zero {x : ℝ} (hx : x ∉ window) : cut x = 0 := by
  simp only [window, mem_Icc, not_and_or, not_le] at hx
  unfold cut step
  rcases hx with h|h
  · rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · rw [smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), sub_self]

lemma cut_contDiff : ContDiff ℝ ∞ cut :=
  (smoothTransition.contDiff.comp (by fun_prop)).sub (smoothTransition.contDiff.comp (by fun_prop))

def X (m : ℕ) : ℝ := exp (m+1)
def u (m : ℕ) : ℝ := (m+1 : ℝ)⁻¹

lemma X_ge (m : ℕ) : 2 ≤ X m := by
  unfold X; linarith [add_one_le_exp (m+1)]

lemma one_le_X (m : ℕ) : 1 ≤ X m := (by norm_num : (1 : ℝ) ≤ 2).trans (X_ge m)
lemma X_pos (m : ℕ) : 0 < X m := exp_pos _
lemma u_pos (m : ℕ) : 0 < u m := by unfold u; positivity
lemma u_le (m : ℕ) : u m ≤ 1 := inv_le_one_of_one_le₀ (by simp)

def wt (n m : ℕ) := cut (logAt (X m) n)

variable {n : ℕ}

lemma logAt_X (m : ℕ) (hn : 2 ≤ n) :
    logAt (X m) n = log n - (m+1) := by
  rw [logAt, log_div (by positivity) (X_pos m).ne', X, log_exp]

lemma hasSum_wt (hn : 2 ≤ n) : HasSum (wt n) 1 := by
  let f (m : ℕ) := step (log n - m)
  have h₀ : f 0 = 1 := by
    have := log_le_log (by norm_num) (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    exact smoothTransition.one_of_one_le (by
      push_cast
      linarith [one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)])
  have hwt (m : ℕ) : wt n m = f m - f (m+1) := by
    rw [wt, logAt_X m hn, cut]
    simp [f, ← sub_sub]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun m => show 0 ≤ wt n m from cut_nonneg _) _).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (log n))]
    with m hm
  have hm' : f m = 0 := smoothTransition.zero_of_nonpos (by linarith)
  simp only [hwt, Finset.sum_range_sub', hm', h₀, sub_zero]

/-! ## Smooth tests

Uniform derivative bounds on the amplitude by compactness,
using the parameter u = 1/(m+1) in [0,1]. No singularity as
the cutoff confines x to [-3/4,1/2].
-/

def height (s : ℂ) : ℝ := 2 + |s.im|
lemma one_le_height (s : ℂ) : 1 ≤ height s := by unfold height; linarith [abs_nonneg s.im]
lemma height_pos (s : ℂ) : 0 < height s := by unfold height; positivity

def amp (p : ℝ × ℝ) (x : ℝ) : ℂ :=
  ↑(cut x / (1+p.1*x) * exp ((1-p.2)*x))

lemma amp_zero (p : ℝ × ℝ) {x : ℝ} (hx : x ∉ window) : amp p x = 0 := by
  simp [amp, cut_eq_zero hx]

lemma amp_joint {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 1) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry amp) (p,x) := by
  by_cases hx : x ∈ window
  · have hd : 0 < 1+p.1*x := by nlinarith [hp.1,hp.2,hx.1]
    unfold amp Function.uncurry
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp
    refine (((cut_contDiff.comp contDiff_snd).contDiffAt.div (by fun_prop) hd.ne').mul (by fun_prop))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt
      (compact.isClosed.isOpen_compl.mem_nhds hx)] with z hz using amp_zero _ hz

lemma amp_smooth {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 1) : ContDiff ℝ ∞ (amp p) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (amp_joint hp x).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma amp_iter {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 1) (x : ℝ) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦ iteratedDeriv j (amp z.1) z.2) (p,x) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using! (amp_joint hp x)
  | succ j ih =>
    simp_rw [iteratedDeriv_succ]
    apply ContDiffAt.clm_apply _ contDiffAt_const
    apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_snd (by simp)
    exact ContDiffAt.comp (f := fun z ↦ (z.1.1, z.2)) ((p,x),x) ih (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma amp_bound (a b : ℝ) (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ p ∈ (Icc 0 1 ×ˢ Icc a b), ∀ x, ‖iteratedDeriv j (amp p) x‖ ≤ C := by
  have h : IsCompact (((Icc 0 1 : Set ℝ) ×ˢ Icc a b) ×ˢ window) :=
    (isCompact_Icc.prod isCompact_Icc).prod compact
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn
    (fun z hz ↦ (amp_iter hz.1.1 z.2 j).continuousAt.continuousWithinAt)
  refine ⟨max C 1, by positivity, fun p hp x ↦ ?_⟩
  by_cases hx : x ∈ window
  · exact (hC (p,x) ⟨hp,hx⟩).trans (le_max_left ..)
  · have hf : amp p =ᶠ[𝓝 x] 0 := by
      filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hx] with y hy using amp_zero p hy
    rw [hf.iteratedDeriv_eq, iteratedDeriv_const_zero, norm_zero]
    positivity

def osc (s : ℂ) (x : ℝ) : ℂ := Complex.exp (-Complex.I * s.im * x)

lemma osc_smooth (s : ℂ) : ContDiff ℝ ∞ (osc s) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

lemma osc_iter (s : ℂ) (j : ℕ) :
    iteratedDeriv j (osc s) = fun x ↦ (-Complex.I * s.im)^j * osc s x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    let z := -Complex.I * s.im
    have h := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul z).cexp.const_mul (z^j)).deriv
    simpa [osc, z, pow_succ, mul_comm, mul_left_comm, mul_assoc] using h

lemma osc_bound (s : ℂ) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (osc s) x‖ ≤ height s ^ j := by
  rw [osc_iter]
  simp [osc, Complex.norm_exp]
  exact pow_le_pow_left₀ (abs_nonneg _) (by unfold height; linarith) _

def ψ (m : ℕ) (s : ℂ) := amp (u m,s.re) * osc s

lemma ψ_smooth (m : ℕ) (s : ℂ) : ContDiff ℝ ∞ (ψ m s) :=
  (amp_smooth ⟨(u_pos m).le,u_le m⟩).mul (osc_smooth s)

lemma ψ_support (m : ℕ) (s : ℂ) : Function.support (ψ m s) ⊆ window :=
  fun _ hx ↦ by_contra fun hn ↦ hx (by simp [ψ, amp_zero _ hn])

lemma ψ_bound (a b : ℝ) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (m : ℕ) (s : ℂ), s.re ∈ Icc a b →
      ∀ j ≤ k, ∀ x, ‖iteratedDeriv j (ψ m s) x‖ ≤ height s ^ j * C := by
  choose C hC hb using amp_bound a b
  let D (j : ℕ) := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * C i
  have hd (j) : 0 ≤ D j := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hC _).le
  refine ⟨max (∑ j ∈ Finset.range (k+1), D j) 1, by positivity, fun m s hs j hj x ↦ ?_⟩
  have h := Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.trans (le_max_left ..)) (pow_nonneg (height_pos s).le _))
  have hu : (u m,s.re) ∈ Icc 0 1 ×ˢ Icc a b := ⟨⟨(u_pos m).le,u_le m⟩,hs⟩
  have hle : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  unfold D
  rw [ψ, iteratedDeriv_mul ((amp_smooth hu.1).contDiffAt.of_le hle)
    ((osc_smooth s).contDiffAt.of_le hle), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have := hC i
  gcongr
  · exact hb _ _ hu x
  · exact (osc_bound ..).trans (pow_le_pow_right₀ (one_le_height s) (Nat.sub_le ..))

lemma ψ_eq (m : ℕ) (s : ℂ) (x : ℝ) :
    ψ m s x = (cut x : ℂ) / (1+u m*x) * Complex.exp ((1-s) * x) := by
  unfold ψ amp osc
  rw [Pi.mul_apply]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  linear_combination (-(x:ℂ)) * Complex.re_add_im s

lemma ψ_identity (m : ℕ) (s : ℂ) (hn : 2 ≤ n) (c : ℂ) :
    (wt n m : ℂ) * (c * (n:ℂ)^(-s)) =
      (X m : ℂ) ^ (1-s) * u m * ((weight n : ℂ) * c * ψ m s (logAt (X m) n)) := by
  let x := logAt (X m) n
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : ((log n : ℝ) : ℂ) ≠ 0 := by
    have : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
    exact_mod_cast this.ne'
  have hu : (u m : ℂ) ≠ 0 := by exact_mod_cast (u_pos m).ne'
  have hden : (1:ℂ)+u m*x = u m*(log n : ℝ) := by
    norm_cast
    rw [show x = _ from logAt_X m hn, u]
    field_simp
    ring
  have hex : (X m : ℂ) ^ (1-s) * Complex.exp ((1-s)*x) =
      (n:ℂ) * (n:ℂ)^(-s) := by
    rw [show (n:ℂ) * (n:ℂ)^(-s) = (n:ℂ)^(1-s) by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hn0, Complex.cpow_one]]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (X_pos m).ne'),
      ← Complex.ofReal_log (X_pos m).le, ← Complex.exp_add, Complex.cpow_def_of_ne_zero hn0]
    congr 1
    have he := Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) n)
    rw [Complex.ofReal_natCast] at he
    rw [show x = _ from logAt_X m hn, X, log_exp, Complex.ofReal_sub, he]
    ring
  rw [ψ_eq, wt, weight, Complex.ofReal_div, Complex.ofReal_natCast, hden]
  field_simp
  linear_combination -(cut x : ℂ) * c * hex

/-! ## Blocks -/

variable (d : ℕ → ℂ)

def block (m : ℕ) (s : ℂ) :=
  ∑ n ∈ (finite_points (X_pos m) compact).toFinset, (wt n m : ℂ) * (d n * (n:ℂ)^(-s))

lemma diff_block (m : ℕ) : Differentiable ℂ (block d m) := by
  intro s
  apply DifferentiableAt.fun_sum
  intro n hn
  have hn' : 2 ≤ n := ((Set.Finite.mem_toFinset _).mp hn).1
  apply DifferentiableAt.const_mul
  exact ((differentiableAt_id.neg).const_cpow (.inl (by
    exact_mod_cast (show n ≠ 0 by omega)))).const_mul _

lemma block_eq (m : ℕ) (s : ℂ) :
    block d m s = (X m : ℂ) ^ (1-s) * u m * test d (X m) (ψ m s) := by
  rw [test_sum _ (X_pos m) compact (ψ_support m s), Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ ψ_identity m s (((Set.Finite.mem_toFinset _).mp hn).1) _

def first (s : ℂ) := ∑' m, block d m s

variable {d}

lemma agree (hd : ∀ n, n < 2 → d n = 0) {s A : ℂ}
    (hs : HasSum (fun n ↦ d n * (n:ℂ)^(-s)) A) : first d s = A := by
  let f (n : ℕ) := d n * (n:ℂ)^(-s)
  let g (n m : ℕ) := (wt n m : ℂ) * f n
  have hrow (n) : HasSum (g n) (f n) ∧ HasSum (fun m ↦ ‖g n m‖) ‖f n‖ := by
    rcases lt_or_ge n 2 with h|h
    · simp [g,f,hd _ h,hasSum_zero]
    · constructor
      · simpa [g] using (Complex.hasSum_ofReal.mpr (hasSum_wt h)).mul_right (f n)
      · simpa only [g, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (show 0 ≤ wt n _ from cut_nonneg _), one_mul]
          using (hasSum_wt h).mul_right ‖f n‖
  have habs : Summable (Function.uncurry g) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun n => (hrow n).2.summable,
        hs.summable.norm.congr (fun n => (hrow n).2.tsum_eq.symm)⟩
  have hb (m) : block d m s = ∑' n, g n m := by
    symm
    refine tsum_eq_sum fun n hn ↦ ?_
    rcases lt_or_ge n 2 with h|h
    · simp [g,f,hd _ h]
    · have hw : wt n m = 0 :=
        cut_eq_zero fun hw ↦ hn ((Set.Finite.mem_toFinset _).mpr ⟨h,hw⟩)
      simp [g,hw]
  rw [first, tsum_congr hb, habs.tsum_comm, tsum_congr (fun n ↦ (hrow n).1.tsum_eq)]
  exact hs.tsum_eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Mellin

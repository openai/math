module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Class
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sampling the prime diagonal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Music

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Abelian Choir Filter Set Real
open scoped Topology ComplexConjugate

open MeasureTheory Trace
open Sums (aggregate Rate)

lemma q_two (p : FinitePrime ℚ) : 2 ≤ (q p : ℝ) := Scan.q_two (goodQ_q ℚ) p

lemma q_pos (p : FinitePrime ℚ) : 0 < (q p : ℝ) := by linarith [q_two p]
lemma log_pos (p : FinitePrime ℚ) : 0 < log (q p) := Real.log_pos (by linarith [q_two p])

lemma L_tendsto : Tendsto L atTop atTop :=
  tendsto_log_atTop.atTop_div_const (by norm_num)

lemma tray_fin (R a b : ℝ) :
    {p : FinitePrime ℚ | log (q p) ∈ Icc (a*L R) (b*L R)}.Finite :=
  Scan.Clip.icc.finite_pre (goodQ_q ℚ)

def tray (R a b : ℝ) := (tray_fin R a b).toFinset

variable {R a b : ℝ}

lemma mem_tray {p : FinitePrime ℚ} :
    p ∈ tray R a b ↔ log (q p) ∈ Icc (a*L R) (b*L R) := Finite.mem_toFinset _

lemma primes_tray (R : ℝ) : primes R = tray R 5.5 6.5 := by
  have e : band R = (tray R 5.5 6.5 : Set _) := by
    ext p; simp only [band, _root_.Set.mem_ofPred, Finset.mem_coe, mem_tray, abs_le, mem_Icc]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  unfold primes
  rw [e, _root_.dite_eq_left (Finset.finite_toSet _)]
  simp

def pitch (R : ℝ) (p : FinitePrime ℚ) : ℝ := log (q p) / L R
def toll (R : ℝ) (p : FinitePrime ℚ) := weight R p * pitch R p

def run (R a b : ℝ) (g : ℝ → ℝ) (f : Table) : ℂ :=
  ∑ p ∈ tray R a b, ↑(toll R p * g (pitch R p)) * f p

open Scan in
private lemma fee (hab : a ≤ b) (g : ℝ → ℝ) (f : Table) (z : ℂ) (h : 0 < L R) :
    disc q f z (Icc (a*L R) (b*L R)) (fun t => ↑(t*exp (-t))* (g (t/L R) : ℂ)) =
      (L R : ℂ)^2 * (run R a b g f - z * (∫ x in a..b, x*g x : ℝ)) := by
  have nz : (L R : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [disc, mul_sub]
  congr 1
  · rw [finsum_mem_eq_finite_toFinset_sum _ (tray_fin ..), run, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [exp_neg, exp_log (q_pos p), toll, weight, pitch]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div]
    field_simp
  · rw [mul_left_comm _ z]
    congr 1
    have it (t : ℝ) :
        ↑(exp t) * (↑(t*exp (-t)) * (g (t/L R) : ℂ)) =
          ↑(L R * (t/L R * g (t/L R))) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, exp_neg]
      congr 1
      field_simp
    simp_rw [it]
    rw [integral_complex_ofReal, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right hab h.le),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div (fun x => x*g x) h.ne']
    rw [mul_div_cancel_right₀ _ h.ne', mul_div_cancel_right₀ _ h.ne', smul_eq_mul,
      ← mul_assoc, ← sq, Complex.ofReal_mul, Complex.ofReal_pow]

open Scan in
lemma runs (ha : 0 < a) (hb : a ≤ b) {g : ℝ → ℝ} (hg : BoundedVariationOn g (Icc a b))
    {f : Table} {z : ℂ} {c : ℝ} (h : Rate (aggregate q f) 0 0 z c) :
    Tendsto (fun R => run R a b g f) atTop (𝓝 (z * (∫ x in a..b, x*g x : ℝ))) := by
  obtain ⟨η, hη, he⟩ := exists_between (saving_pos h.Z_nonneg)
  obtain ⟨C, _, bd⟩ := weight_log.weighted (goodQ_q ℚ) h hη he
  obtain ⟨V, hV⟩ := (hg.indicator ordConnected_Icc).exists_variationBound
  have t := L_tendsto.const_mul_atTop ha
  have tend : Tendsto (fun R => C * exp (-η*(a*L R)) * V) atTop (𝓝 0) := by
    have t' := tendsto_exp_atBot.comp (t.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))
    simpa using (t'.const_mul C).mul_const V
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ tend)
  filter_upwards [L_tendsto.eventually (eventually_ge_atTop 1),
    t.eventually (eventually_ge_atTop (log 2))] with R hl ht
  have hl' : 0 < L R := zero_lt_one.trans_le hl
  let J := Icc (a*L R) (b*L R)
  let w := J.indicator fun t => (g (t/L R) : ℂ)
  have m : Monotone (fun x => x / L R) := fun x y h => div_le_div_of_nonneg_right h hl'.le
  have hv : VariationBound w (Ici (a*L R)) V := by
    refine ((hV.comp_mono m).ofReal.mono_set (subset_univ _)).congr fun t _ => ?_
    simp [w, J, indicator, le_div_iff₀ hl', div_le_iff₀ hl', apply_ite Complex.ofReal]
  have off : ∀ᶠ t in atTop, w t = 0 := by
    filter_upwards [eventually_gt_atTop (b*L R)] with t ht
    exact indicator_of_notMem (show t ∉ J from fun h => ht.not_ge h.2) _
  have e := bd _ ht w off _ hv
  simp_rw [w, J, ← indicator_mul_right _ (fun t => (↑(t*exp (-t)) : ℂ))] at e
  rw [disc_indicator measurableSet_Icc, inter_eq_self_of_subset_right Icc_subset_Ici_self,
    fee hb _ _ _ hl', norm_mul, norm_pow, Complex.norm_real, norm_of_nonneg hl'.le] at e
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hl)).trans e

structure Ticket (a b : ℝ) (g : ℝ → ℝ) (mass : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ b
  bv : BoundedVariationOn g (Icc a b)
  eq : (∫ x in a..b, x*g x) = mass

lemma Ticket.runs {g : ℝ → ℝ} {m : ℝ} (t : Ticket a b g m)
    {f : Table} {z : ℂ} {c : ℝ} (h : Rate (aggregate q f) 0 0 z c) :
    Tendsto (fun R => run R a b g f) atTop (𝓝 (z*m)) := by
  rw [← t.eq]
  exact Music.runs t.pos t.le t.bv h

lemma panel : Ticket 5.5 6.5 (·⁻¹) 1 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have p (x : ℝ) (h : x ∈ Icc 5.5 6.5) : 0 < x := by linarith [h.1]
    have anti : AntitoneOn (·⁻¹) (Icc (5.5:ℝ) 6.5) := fun _ h _ _ => inv_anti₀ (p _ h)
    exact (anti.variationBound zero_le_one
      (fun x h => (inv_pos.mpr (p x h)).le)
      (fun x h => inv_le_one_of_one_le₀ (by linarith [h.1]))).bv
  · rw [intervalIntegral.integral_congr (g := fun _ => 1) ?_, intervalIntegral.integral_const]
    · norm_num
    · rw [uIcc_of_le (by norm_num)]
      exact fun x hx => mul_inv_cancel₀ (by linarith [hx.1])

lemma panel_eq (hl : 0 < L R) (f : Table) :
    run R 5.5 6.5 (·⁻¹) f = ∑ p ∈ primes R, weight R p * f p := by
  rw [run, primes_tray]
  refine Finset.sum_congr rfl fun p _ => ?_
  have nz : pitch R p ≠ 0 := (div_pos (log_pos p) hl).ne'
  rw [toll, mul_assoc, mul_inv_cancel₀ nz, mul_one]

lemma weighted {f : Table} {z : ℂ} {c : ℝ} (h : Rate (aggregate q f) 0 0 z c) :
    Tendsto (fun R => ∑ p ∈ primes R, weight R p * f p) atTop (𝓝 z) := by
  have t := panel.runs h
  rw [Complex.ofReal_one, mul_one] at t
  refine t.congr' ?_
  filter_upwards [L_tendsto.eventually (eventually_gt_atTop 0)] with R hR using panel_eq hR f

lemma one_rate : Rate (aggregate q (1 : Table)) 0 0 1 0 := by
  let := choices ℚ
  have h := Scan.whole_rate (K := ℚ) univ_mem le_rfl
  rw [indicator_univ] at h
  let F := standard ℚ
  have e (n) : {v : FinitePrime ℚ | q v = n} = F.index '' {v | F.q v = n} := by
    ext p
    obtain ⟨v, rfl⟩ := F.index.surjective p
    simp [F.q_eq]
  have eq : aggregate q (1 : Table) = aggregate F.q 1 := by
    funext n
    rw [aggregate, e, finsum_mem_image F.index.injective.injOn]
    rfl
  rw [eq]
  exact h

lemma total :
    Tendsto (fun R => ∑ p ∈ primes R, weight R p) atTop (𝓝 1) := by
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto 1).comp (weighted one_rate)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Music

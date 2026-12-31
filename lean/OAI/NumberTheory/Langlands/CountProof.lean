module

public import OAI.NumberTheory.Langlands.EulerData.CountTest
import OAI.NumberTheory.Langlands.EulerData.CountBounds
import OAI.Analysis.Langlands.TransformMajorant
import OAI.Analysis.Langlands.FourierBasic
import OAI.NumberTheory.Langlands.ArchAlt
import OAI.NumberTheory.Langlands.LFuncDigamma
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Construction and estimate of counting tests
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Analysis.Langlands
open Complex

variable {K : Type} [Field K] [NumberField K]

open MeasureTheory Function
open scoped ComplexConjugate ContDiff

@[expose] public def modulate (h : ℝ → ℂ) (T : ℝ) (x : ℝ) : ℂ := exp (I * ↑(-T) * x) * h x

private lemma prime_zero (D : EulerData K) {h : ℝ → ℂ}
    (hs : ∀ x ∈ support h, |x| < Real.log 2) (T : ℝ) (p) :
    D.primeTerm (modulate h T) p = 0 := by
  have hmin : Real.log 2 ≤ primeTimeK p := by
    apply le_trans _ (le_mul_of_one_le_left p.1.logNorm_pos.le
      (show 1 ≤ ((p.2 : ℕ) : ℝ) by exact_mod_cast p.2.pos))
    exact Real.log_le_log (by norm_num)
      (by exact_mod_cast Nat.succ_le_iff.mpr p.1.one_lt_q)
  have he : h (primeTimeK p) = 0 := by
    by_contra hn
    exact (hmin.trans (le_abs_self _)).not_gt (hs _ hn)
  simp [primeTerm, modulate, he]

private lemma norm_tsum_le_of_sum_norm_le {ι : Type} {f : ι → ℂ} {B : ℝ}
    (h : ∀ s : Finset ι, ∑ i ∈ s, ‖f i‖ ≤ B) : ‖∑' i, f i‖ ≤ B := by
  have hs := summable_of_sum_le (fun i ↦ norm_nonneg _) h
  exact (norm_tsum_le_tsum_norm hs).trans (le_of_tendsto' hs.hasSum h)

private lemma pole_bound (h : ℝ → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type} [Field F] [NumberField F] {D : EulerData F}
      {b : ℝ → ℕ}, D.CountParams b → ∀ T,
      ‖poleTerms b (modulate h T)‖ ≤ C * D.shifts.card := by
  let B (r : ℝ) := ∫ x, Real.exp (r * x) * ‖h x‖
  let A := B (-1/2) + B (1/2)
  have hA : 0 ≤ A := by unfold A B; positivity
  refine ⟨A, hA, ?_⟩
  intro F _ _ D b hp T
  have hl (z : ℂ) : ‖laplace (modulate h T) z‖ ≤ B z.re := by
    simpa [B, modulate, norm_exp] using norm_laplace_le (modulate h T) z
  calc
    _ ≤ D.shifts.card * A := by
      unfold poleTerms
      apply norm_tsum_le_of_sum_norm_le
      intro s
      calc
        _ ≤ ∑ τ ∈ s, (b τ : ℝ) * A := by
          apply Finset.sum_le_sum
          intro τ _
          rw [norm_mul, norm_natCast]
          gcongr
          refine (norm_add_le _ _).trans ?_
          simpa [A] using add_le_add (hl (-1/2 - I * τ)) (hl (1/2 - I * τ))
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          gcongr
          exact_mod_cast hp.pole_le s
    _ = _ := mul_comm ..

private lemma arch_eq (h : ℝ → ℂ) (μ : ℂ) (T : ℝ) :
    archDist μ (modulate h T) = archDist (μ + I * T) h := by
  unfold modulate
  rw [archDist_exp_mul]
  simp

open Set

public lemma _root_.OAI.NumberTheory.Langlands.archDist_error {h : ℝ → ℂ} (hm : Measurable h)
    {A : ℝ} (hl : ∀ x, ‖h x - h 0‖ ≤ A * |x|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : ℂ, 0 ≤ μ.re →
      ‖archDist μ h + (Real.log (2 + ‖μ‖) : ℂ) / 2 * h 0‖ ≤ C := by
  obtain ⟨B,hB,hb⟩ := digammaℝ_sub_log_bound (δ := 1/2) (by norm_num)
  let J μ x := archKernel (1/2+μ) x * (h x - h 0)
  refine ⟨(1 + B)*‖h 0‖ + ∫ x in Ioi 0, ‖J 0 x‖, by positivity, fun μ hμ ↦ ?_⟩
  have hy (z : ℂ) (hz : 0 ≤ z.re) : 1/2 ≤ (1/2+z).re := by simpa
  have hz (z : ℂ) (hz : 0 ≤ z.re) : 0 < (1/2+z).re := (hy z hz).trans_lt' (by norm_num)
  have hi (z) (h' : 0 ≤ re z) := archIntegrable_of_pos (hz z h') hm hl
  let l (z : ℂ) := (Real.log (2 + ‖z‖) : ℂ) / 2
  rw [archDist_eq (hz _ hμ) (hi _ hμ), add_comm, ← add_assoc, ← add_mul, ← sub_eq_add_neg]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) ?_
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (l (1/2+μ)) _).trans
    refine add_le_add ?_ ((norm_sub_rev ..).le.trans (hb _ (hy _ hμ)))
    unfold l
    rw [← sub_div, ← ofReal_sub, norm_div, norm_real, Real.norm_eq_abs, norm_ofNat]
    apply (div_le_div_of_nonneg_right (abs_log_two_add_norm_sub_le ..) (by norm_num)).trans
    rw [norm_sub_rev, add_sub_cancel_right]
    norm_num
  · have hj (z) (h' : 0 ≤ re z) : IntegrableOn (J z) (Ioi 0) :=
      (archIntegrable_iff (hz z h')).mp (hi z h')
    refine (norm_integral_le_integral_norm (J μ)).trans
      (integral_mono_ae (hj _ hμ).norm (hj 0 le_rfl).norm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold J
    rw [norm_mul, norm_mul, norm_archKernel _ hx, norm_archKernel _ hx]
    exact mul_le_mul_of_nonneg_right (archDensity_anti hx (by simpa using hy μ hμ)) (norm_nonneg _)

private theorem multiset_error {s : Multiset ℂ} {f : ℂ → ℂ} {g : ℂ → ℝ}
    {A : ℝ} {c : ℂ} (h : ∀ z ∈ s, ‖f z + (g z : ℂ) / 2 * c‖ ≤ A) :
    ‖(s.map f).sum + ((s.map g).sum : ℂ) / 2 * c‖ ≤ A * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ofReal_add,
      Nat.cast_add, Nat.cast_one]
    rw [add_div, add_mul, add_add_add_comm, mul_add, mul_one, add_comm _ A]
    exact (norm_add_le ..).trans (add_le_add (h z (by simp)) (ih (fun x hx ↦ h x (by simp [hx]))))

private lemma half_error {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : ∀ x ∈ support h, |x| < Real.log 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type} [Field F] [NumberField F] {D : EulerData F}
      {b : ℝ → ℕ}, D.CountParams b → ∀ T,
      ‖D.half (modulate h T) + D.countWeight T / 2 * h 0‖ ≤ C * D.shifts.card := by
  obtain ⟨A,hA⟩ := hd.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨C,hC,he⟩ := archDist_error hd.continuous.measurable (A := A)
    (fun x ↦ by simpa [dist_eq_norm] using hA.dist_le_mul x 0)
  refine ⟨C,hC, ?_⟩
  intro F _ _ D b hp T
  have h0 : modulate h T 0 = h 0 := by simp [modulate]
  simp only [half, prime_zero D hs, tsum_zero, h0, arch_eq, countWeight, ofReal_add]
  rw [zero_sub, add_div, add_mul, add_add_add_comm, neg_add_cancel, zero_add]
  exact multiset_error (fun μ hm ↦ he _ (by simpa using hp.shifts_nonneg μ hm))

/-- Refined estimate for the counting test. -/
public theorem modulate_error {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : ∀ x ∈ support h, |x| < Real.log 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type} [Field F] [NumberField F] {D : EulerData F}
      {b : ℝ → ℕ}, D.CountParams b → ∀ T,
      ‖poleTerms b (modulate h T) - D.trace (modulate h T) - D.countWeight T * h 0‖ ≤
        C * D.shifts.card := by
  let g (x : ℝ) := conj (h (-x))
  have gd : ContDiff ℝ ∞ g := conjCLE.contDiff.comp (hd.comp contDiff_id.neg)
  have gc : HasCompactSupport g :=
    (hc.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)
  have gs (x) (hx : x ∈ support g) : |x| < Real.log 2 := by
    have he : h (-x) ≠ 0 := by simpa [mem_support, g] using hx
    simpa using hs (-x) he
  obtain ⟨A,hA,h₁⟩ := half_error hd hc hs
  obtain ⟨B,hB,h₂⟩ := half_error gd gc gs
  obtain ⟨C,hC,h₃⟩ := pole_bound h
  refine ⟨C + (A+B), by positivity, ?_⟩
  intro F _ _ D b hp T
  rw [add_mul, sub_sub]
  refine (norm_sub_le ..).trans (add_le_add (h₃ hp _) ?_)

  have he : (fun x ↦ conj (modulate h T (-x))) = modulate g T := by
    funext x
    simp [modulate, ← exp_conj, g]
  rw [trace, he, add_mul, ← add_halves (D.countWeight T : ℂ), add_mul, add_add_add_comm]
  refine (norm_add_le ..).trans (add_le_add (h₁ hp _) ?_)
  rw [← norm_conj]
  simpa [g, map_ofNat] using h₂ hp T

public theorem modulate_contDiff {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (T : ℝ) :
    ContDiff ℝ ∞ (modulate h T) :=
  ((contDiff_const.mul ofRealCLM.contDiff).cexp).mul hd

public theorem modulate_compact {h : ℝ → ℂ} (hc : HasCompactSupport h) (T : ℝ) :
    HasCompactSupport (modulate h T) := hc.mul_left

public theorem modulate_angFT (h : ℝ → ℂ) (T t : ℝ) :
    angFT (modulate h T) t = angFT h (t - T) :=
  angFT_exp_smul h (-T) t

public theorem countTest : CountTest := by
  obtain ⟨h, hd, hc, hs, hh, hh'⟩ := exists_angFT_bump (r := Real.log 2) (by positivity)
  obtain ⟨C,hC,he⟩ := modulate_error hd hc hs
  refine ⟨C / Real.log 2 + ‖h 0‖ + 1, by positivity, ?_⟩
  intro F _ _ D b hp T
  refine ⟨modulate h T, modulate_contDiff hd T, modulate_compact hc T, ?_, ?_, ?_⟩
  · intro t; rw [modulate_angFT]; exact (hh _).1
  · intro t ht; rw [modulate_angFT]; exact hh' _ ht
  · have hw := countWeight_nonneg hp.conductor_ge_one T
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hw)
    rw [add_mul]
    apply (norm_le_norm_sub_add _ ((D.countWeight T : ℂ) * h 0)).trans
    rw [norm_mul, norm_real, Real.norm_of_nonneg hw, mul_comm _ ‖h 0‖]
    apply add_le_add_left
    apply (he hp T).trans
    calc
      _ = C / Real.log 2 * (D.shifts.card * Real.log 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (card_le_countWeight hp.conductor_ge_one T)
        (by positivity)

end OAI.NumberTheory.Langlands.EulerData

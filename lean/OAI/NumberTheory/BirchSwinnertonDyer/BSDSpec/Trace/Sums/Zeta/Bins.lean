module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta.Probe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Count
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Complex.ExponentialBounds


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta

open BSD BSD.P1 BSD.Common Real MeasureTheory
open Set hiding center

def height (K : Type) [Field K] [NumberField K] (T ξ : ℝ) : ℝ :=
  log |(NumberField.discr K : ℝ)| + Module.finrank ℚ K * log (3+T+|ξ|)

lemma log_discr_nn (K : Type) [Field K] [NumberField K] :
    0 ≤ log |(NumberField.discr K : ℝ)| :=
  log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))

lemma one_le_lg {T : ℝ} (hT : 1 ≤ T) (ξ : ℝ) : 1 ≤ log (3+T+|ξ|) :=
  (le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9, abs_nonneg ξ])

namespace Probe

variable {D : ℝ} (p : Probe D) (K : Type) [Field K] [NumberField K]

def H := height K p.T p.ξ

lemma rank_le : Module.finrank ℚ K ≤ p.H K :=
  (le_mul_of_one_le_right (by positivity) (one_le_lg p.T1 _)).trans
    (le_add_of_nonneg_left (log_discr_nn K))

lemma H1 : 1 ≤ p.H K := by
  apply le_trans _ (p.rank_le K)
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)

lemma d_le {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (r : Irr Gal(K/ℚ)) : r.d ≤ p.H K := by
  apply le_trans _ (p.rank_le K)
  norm_cast
  rw [← IsGalois.card_aut_eq_finrank, ← Irr.sum_d_sq]
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Finset.single_le_sum (f := fun s : Irr Gal(K/ℚ) ↦ s.d ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))

/-- Target scale. -/
def bill := p.H K * p.scale / √p.X

lemma bill0 : 0 ≤ p.bill K := by
  have := p.scale0
  have := p.H1 K
  unfold bill
  positivity

private lemma translate (x : ℝ) :
    log |(NumberField.discr K : ℝ)| + Module.finrank ℚ K * log (2+|p.ξ-x|) ≤
      5 * p.H K * (p.roll x)^(1/4:ℝ) := by
  have h := p.one_le_roll x
  have hT := p.T1
  have hl : log (2+|p.ξ-x|) ≤ log (3+p.T+|p.ξ|) + log (p.roll x) := by
    rw [← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    have he : p.T * p.roll x = 2 * p.T + |x| := by unfold roll; field_simp
    nlinarith [abs_sub p.ξ x, abs_nonneg p.ξ]
  have hq := Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 1/4)
  have := p.H1 K
  calc
    _ ≤ p.H K + Module.finrank ℚ K * log (p.roll x) := by
      rw [H, height, add_assoc, ← mul_add]
      gcongr
    _ ≤ p.H K * p.roll x ^ (1/4:ℝ) +
        p.H K * (p.roll x ^ (1/4:ℝ) / (1/4)) := by
      have := log_nonneg h
      gcongr
      · exact le_mul_of_one_le_right (by positivity) hq
      · exact p.rank_le K
      · exact log_le_rpow_div (by positivity) (by norm_num)
    _ = _ := by ring

private lemma count (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K]
      [IsGalois ℚ K] (r : Irr Gal(K/ℚ)) (p : Probe D) (x : ℝ) (s : Finset ℝ),
      (∀ y ∈ s, |y - (p.ξ-x)| ≤ 1) →
      ∑ y ∈ s, (mult r y : ℝ) ≤ C * p.H K * (p.roll x)^(1/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := mult_count
  refine ⟨5*C, by positivity, fun K _ _ _ r p x s hs ↦ ?_⟩
  apply le_trans (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ r.d by exact_mod_cast r.d_pos))
  apply (Finset.single_le_sum (f := fun r : Irr Gal(K/ℚ) ↦
    (r.d : ℝ) * ∑ y ∈ s, (mult r y : ℝ)) (fun _ _ ↦ by positivity) (Finset.mem_univ r)).trans
  exact (h K _ s hs).trans
    ((mul_le_mul_of_nonneg_left (p.translate K x) hC.le).trans_eq (by ring))

private def slope (x : ℝ) := p.roll x ^ (-(3/4):ℝ)

private lemma slopes (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Probe D) (k : ℕ) (a u : Fin k → ℝ),
      Apart a (fun i ↦ a i + 1) → (∀ i, u i ∈ Icc (a i) (a i + 1)) →
        ∑ i, p.slope (u i) ^ 2 ≤ C * p.T := by
  let w (t : ℝ) := (1 + ‖t‖)^(-(3/2):ℝ)
  have hi : Integrable w := integrable_one_add_norm (by norm_num)
  have hw (t) : 0 ≤ w t := by unfold w; positivity
  refine ⟨(∫ t, w t) + 1, add_pos_of_nonneg_of_pos (integral_nonneg hw) one_pos,
    fun p k a u ha hu ↦ ?_⟩
  have := p.T1
  have hi' := hi.comp_div (show p.T ≠ 0 by positivity)
  calc
    _ ≤ ∑ i, ∫ t in Ioc (a i) (a i + 1), w (t/p.T) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h (t : ℝ) (ht : t ∈ Ioc (a i) (a i + 1)) :
          p.slope (u i) ^ 2 ≤ w (t/p.T) := by
        have h := p.one_le_roll (u i)
        rw [slope, ← rpow_mul_natCast (by positivity),
          show -(3/4:ℝ) * (2:ℕ) = -(3/2) by norm_num]
        refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
        have hu := hu i
        rw [roll, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < p.T)]
        field_simp
        rw [show |t| = max t (-t) from abs_eq_max_neg]
        rcases le_total t (-t) with h'|h' <;> [rw [max_eq_right h']; rw [max_eq_left h']] <;>
          linarith [ht.1, ht.2, hu.1, hu.2, neg_le_abs (u i), le_abs_self (u i)]
      simpa [volume_real_Ioc] using setIntegral_mono_on (integrable_const _)
        hi'.integrableOn measurableSet_Ioc h
    _ ≤ ∫ t, w (t/p.T) := ha.sum_integral_le hi' (fun _ ↦ hw _)
    _ ≤ _ := by
      rw [Measure.integral_comp_div, abs_of_pos (by positivity), smul_eq_mul, mul_comm]
      gcongr
      linarith

lemma stripes (hD : 1 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : Type) [Field K] [NumberField K]
      [IsGalois ℚ K] (r : Irr Gal(K/ℚ)) (p : Probe D) (s : Finset ℝ),
      ∑ y ∈ s, mult r y * ‖stripe p.f (p.ξ-y)‖ ≤ A * p.H K * p.scale := by
  obtain ⟨B,hB,hs⟩ := slopes D
  obtain ⟨C,hC,hc⟩ := count D
  refine ⟨C * √B * (15 * √(1+D) * exp D), by positivity, fun K _ _ _ r p s ↦ ?_⟩
  -- For finitely many sampled zeros, take just finitely many bins.
  obtain ⟨k,a,ha,he⟩ := finite_cells zero_lt_one
    (s.image (fun y ↦ p.ξ-y)).finite_toSet.isCompact
  choose u hu hmax using fun (i : Fin k) ↦ isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show a i ≤ a i + 1 by linarith)) p.stripe_cont.norm.continuousOn
  let z := fun i ↦ s.filter (fun y ↦ p.ξ-y ∈ Ioc (a i) (a i + 1))
  have := p.H1 K
  have := p.R0
  calc
    _ ≤ ∑ i, (∑ y ∈ z i, (mult r y : ℝ)) * ‖stripe p.f (u i)‖ := by
      simp only [z, Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      obtain ⟨i,hi⟩ := he _ (Finset.mem_image_of_mem _ hy)
      refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ by split <;> positivity)
        (Finset.mem_univ i))
      rw [_root_.ite_eq_left hi]
      exact mul_le_mul_of_nonneg_left (hmax i (Ioc_subset_Icc_self hi)) (by positivity)
    _ ≤ C * p.H K * ∑ i, p.slope (u i) * (p.roll (u i) * ‖stripe p.f (u i)‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := p.one_le_roll (u i)
      rw [← mul_assoc (p.slope _), slope, ← rpow_add_one (by positivity),
        show -(3/4:ℝ) + 1 = 1/4 by norm_num, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (hc K r p (u i) (z i) (fun y hy ↦ ?_)) (by positivity)
      obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp hy
      rw [abs_le]
      constructor <;> linarith [(hu i).1, (hu i).2]
    _ ≤ C * p.H K * (√(B * p.T) * (15 * √(1+D) * exp D) * p.R) := by
      gcongr
      apply (p.sample ha hu (fun i ↦ by have := p.one_le_roll (u i); unfold slope; positivity)).trans
      gcongr; exact hs _ _ _ _ ha hu
    _ = _ := by rw [sqrt_mul hB.le, scale]; ring

end Probe

def zeros {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (r : Irr Gal(K/ℚ)) {D : ℝ} (p : Probe D) : ℝ :=
  (∑' s, (signedOrder r s : ℂ) * p.test s).re

lemma zeros_bound {D : ℝ} (hD : 1 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∀ (K : Type) [Field K] [NumberField K]
      [IsGalois ℚ K] (r : Irr Gal(K/ℚ)) (p : Probe D),
      |zeros r p| ≤ B * p.bill K := by
  obtain ⟨A,hA,h⟩ := Probe.stripes hD
  refine ⟨2*A, by positivity, fun K _ _ _ r p ↦ ?_⟩
  have hs := summable_of_sum_le (fun y ↦ by dsimp; positivity) (h K r p)
  unfold zeros
  have hrng : Function.support (fun s ↦ (signedOrder r s : ℂ) * p.test s) ⊆ Set.range center := by
    intro s hs
    by_contra h
    exact hs (by simp [signedOrder_not_center r h])
  rw [← center_injective.tsum_eq hrng]
  apply (Complex.abs_re_le_norm _).trans
  refine (tsum_of_norm_bounded (hs.hasSum.mul_left (2/√p.X)) (fun y ↦ ?_)).trans ?_
  · rw [signedOrder_center, Int.cast_natCast, norm_mul, Complex.norm_natCast, mul_left_comm (2 / _)]
    exact mul_le_mul_of_nonneg_left (p.center_bound y) (by positivity)
  · exact (mul_le_mul_of_nonneg_left (hs.tsum_le_of_sum_le (h K r p)) (by positivity)).trans_eq
      (by unfold Probe.bill; ring)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta

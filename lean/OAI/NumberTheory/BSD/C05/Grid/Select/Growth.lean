module

import OAI.NumberTheory.BSD.C05.Grid.Select.Capacity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.BSD.C05.Grid.Select.Compare
public import OAI.NumberTheory.BSD.C05.Grid.Select.Loeb.Weight
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Width
public import OAI.NumberTheory.BSD.C04.Herm.Norm
import OAI.NumberTheory.BSD.C04.Herm.Det
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
open scoped Matrix
namespace OAI.NumberTheory.BSD.C05.Select


namespace Growth
private theorem subseq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hi : ∀ n, Integrable (f n) μ) (hn : ∀ n x, 0 ≤ f n x)
    (ht : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun i => f (φ i) x) atTop (𝓝 0) := by
  have hm : TendstoInMeasure μ f atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.tendsto_ofReal ht).congr (fun n => ?_)
    rw [ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hn n)), sub_zero,
      eLpNorm_one_eq_lintegral_enorm]
    exact lintegral_congr fun x => Real.enorm_of_nonneg (hn n x) |>.symm
    fun_prop
  obtain ⟨φ, hm, h⟩ := hm.exists_seq_tendsto_ae
  exact h.mono fun x hx => ⟨φ, hm.tendsto_atTop, hx⟩

/-- Normalized deficit small along sample-dependent subsequence. -/
private theorem dilute {P : Bool → OpenProb} (vol cap : ℕ → ∀ b, (P b).Ω → ℝ)
    (cmp : ∀ n, Compare P (vol n))
    (lane : ∀ n x, vol n false x = cap n false x)
    (step : ∀ n x, vol n true x ≤ cap n true x)
    (hi : ∀ n, Integrable (cap n true) (P true).μ)
    {J : ℝ} (ht : ∀ b, Tendsto (fun n => ∫ x, cap n b x ∂(P b).μ) atTop (𝓝 J)) :
    ∀ᵐ x ∂(P true).μ, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun i => cap (φ i) true x - vol (φ i) true x) atTop (𝓝 0) := by
  have hn n x := sub_nonneg.mpr (step n x)
  refine subseq (f := fun n x => cap n true x - vol n true x)
    (fun n => (hi n).sub ((cmp n).integrable true)) hn ?_
  have hz := (ht true).sub (ht false)
  rw [sub_self] at hz
  refine squeeze_zero (fun n => integral_nonneg (hn n)) (fun n => ?_) hz
  rw [integral_sub (hi n) ((cmp n).integrable true), ← funext (lane n)]
  exact sub_le_sub_left (cmp n).le _

variable {ι : Bool → Type} [∀ b, Finite (ι b)]

private def r (n : ℕ) : ℝ := n + 1
private theorem r_pos n : 0 < r n := by unfold r; positivity
private theorem tendsto_inv : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) :=
  by simpa [r] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private theorem dilution_one (c : Bool)
    (hc : Continuous (Herm.delta : Herm (ι c) ℝ → ℝ)) (g : Herm (ι c) ℝ) :
    Tendsto (fun n => (r n • (1 : Herm (ι c) ℝ) + g).delta / r n ^ Nat.card (ι c))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun n => 1 + (r n)⁻¹ • g) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := 1)).add (tendsto_inv.smul_const g)
  rw [← Herm.delta_one (ι := ι c)] -- rewrites ℝ.one only
  apply (hc.tendsto _ |>.comp ht).congr
  intro n
  rw [Function.comp_apply, ← inv_smul_smul₀ (r_pos n).ne' (1 : Herm (ι c) ℝ),
    smul_inv_smul₀ (r_pos n).ne', ← smul_add, Herm.delta_smul (inv_nonneg.mpr (r_pos n).le),
    inv_pow, div_eq_inv_mul]

private theorem pd_ae (c : Bool) (hc : Continuous (Herm.delta : Herm (ι c) ℝ → ℝ))
    (g : Herm (ι c) ℝ) :
    ∀ᶠ n in atTop, (r n • (1 : Herm (ι c) ℝ) + g).PD := by
  filter_upwards [(dilution_one c hc g).eventually (lt_mem_nhds zero_lt_one)] with n hn
  by_contra h
  rw [Herm.delta_of_not h, zero_div] at hn
  exact lt_irrefl _ hn

private lemma delta_mul (W : DWidth ι) (c : Bool) :
    W.delta = (W c).delta * (W (!c)).delta := by
  cases c
  · rfl
  · exact mul_comm ..

private def atWidth (ι : Bool → Type) (c : Bool) (m n : ℕ) : DWidth ι :=
  fun d => r (if d = c then n else m) • (1 : Herm (ι d) ℝ)

private def scaled (c : Bool) (m n : ℕ) (g : DWidth ι) : ℝ :=
  (atWidth ι c m n + g).delta / r n ^ Nat.card (ι c)

private lemma scaled_eq (c : Bool) (m n : ℕ) (g : DWidth ι) :
    scaled c m n g =
      ((r n • (1 : Herm (ι c) ℝ) + g c).delta / r n ^ Nat.card (ι c)) *
        (r m • (1 : Herm (ι (!c)) ℝ) + g (!c)).delta := by
  rw [scaled, delta_mul _ c, div_mul_eq_mul_div]
  simp [atWidth]

private lemma estimate (c : Bool)
    (hc : Continuous (Herm.delta : Herm (ι c) ℝ → ℝ)) :
    ∃ C : ℝ, ∀ (n : ℕ) (g : DWidth ι),
      |(r n • (1 : Herm (ι c) ℝ) + g c).delta| ≤
        C * (r n * (1 + ‖g‖)) ^ Nat.card (ι c) := by
  obtain ⟨C,hC⟩ := homogeneous_bound hc (fun h => Herm.delta_smul h.le)
    (‖(1 : Herm (ι c) ℝ)‖ + 1)
  refine ⟨C, fun n g => hC _ _ (mul_pos (r_pos n) (by positivity)) ?_⟩
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (r_pos n).le, add_mul]
  refine add_le_add ?_ ((norm_le_pi_norm g c).trans ?_)
  · rw [mul_comm (r n)]
    gcongr
    exact le_mul_of_one_le_right (r_pos n).le (by simp)
  · rw [one_mul]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (by simp [r]))

private lemma dominate (hc : ∀ c, Continuous (Herm.delta : Herm (ι c) ℝ → ℝ))
    (c : Bool) (m : ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ n (g : DWidth ι),
      |scaled c m n g| ≤ C * (1 + ‖g‖) ^ k := by
  obtain ⟨C,hC⟩ := estimate c (hc c)
  obtain ⟨D,hD⟩ := estimate (!c) (hc _)
  refine ⟨C * D * r m ^ Nat.card (ι (!c)), Nat.card (ι c) + Nat.card (ι (!c)), fun n g => ?_⟩
  rw [scaled_eq, div_mul_eq_mul_div, abs_div, abs_mul,
    abs_of_pos (pow_pos (r_pos n) _), div_le_iff₀ (pow_pos (r_pos n) _)]
  refine (mul_le_mul (hC n g) (hD m g) (abs_nonneg _) ((abs_nonneg _).trans (hC n g))).trans_eq ?_
  rw [pow_add, mul_pow, mul_pow]
  ring

private lemma limit (hc : ∀ c, Continuous (Herm.delta : Herm (ι c) ℝ → ℝ))
    {P : OpenProb} {g : P.Ω → DWidth ι} (hg : Continuous g) (hp : P.AllPow g)
    (c : Bool) (m : ℕ) :
    (∀ n, Integrable (fun x => scaled c m n (g x)) P.μ) ∧
    Tendsto (fun n => ∫ x, scaled c m n (g x) ∂P.μ) atTop
      (𝓝 (∫ x, (r m • (1 : Herm (ι (!c)) ℝ) + g x (!c)).delta ∂P.μ)) := by
  obtain ⟨C,k,hk⟩ := dominate hc c m
  have hm n : AEStronglyMeasurable (fun x => scaled c m n (g x)) P.μ := by
    simp only [scaled_eq]
    exact ((((hc c).comp (continuous_const.add ((continuous_apply c).comp hg))).div_const
      _).mul ((hc _).comp (continuous_const.add ((continuous_apply _).comp hg)))).aestronglyMeasurable
  refine ⟨fun n => hp.integrable (hm n) (fun x => hk n _),
    tendsto_integral_of_dominated_convergence _ hm ((hp k).const_mul C)
      (fun n => .of_forall fun _ => hk n _) (.of_forall fun x => ?_)⟩
  simp only [scaled_eq]
  simpa using (dilution_one c (hc c) (g x c)).mul_const
    ((r m • (1 : Herm (ι (!c)) ℝ) + g x (!c)).delta)

variable (hc : ∀ c, Continuous (Herm.delta : Herm (ι c) ℝ → ℝ))
include hc

private lemma grow (g : DWidth ι) (v : DWidth ι → ℝ)
    (hd : Monotone (fun U : DWidth ι => U.delta - v U))
    (ht : ∀ c m, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun i => scaled c m (φ i) g -
        v (atWidth ι c m (φ i) + g) / r (φ i) ^ Nat.card (ι c)) atTop (𝓝 0))
    (W : DWidth ι) (hp : W.PD) (c : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : DWidth ι, U.PD ∧ U (!c) = W (!c) ∧ 1 - ε < v U / U.delta := by
  obtain ⟨m, hm⟩ := (pd_ae (!c) (hc _) (g (!c) - W (!c))).exists
  obtain ⟨φ,hφ,h₁⟩ := ht c m
  let big n := atWidth ι c m n + g
  let U n : DWidth ι := fun b => if b = c then big n b else W b
  have same n : U n c = r n • (1 : Herm (ι c) ℝ) + g c := by simp [U,big,atWidth]
  have diff n : U n (!c) = W (!c) := by simp [U]
  have h₂ : Tendsto (fun n => (U n).delta / r n ^ Nat.card (ι c)) atTop
      (𝓝 (W (!c)).delta) := by
    simp_rw [delta_mul _ c, diff, same, ← div_mul_eq_mul_div]
    simpa using (dilution_one c (hc c) (g c)).mul_const (W (!c)).delta
  have casesB (b) : b = c ∨ b = (!c) := by cases c <;> cases b <;> simp
  have hu n : U n ≤ big n := by
    intro b
    rcases casesB b with h|h <;> subst b
    · simp [U]
    · rw [diff]
      simpa [big, atWidth, ← add_sub_assoc, sub_nonneg] using hm.nonneg
  obtain ⟨i,hi,hpi⟩ := ((h₁.eventually_lt ((h₂.comp hφ).const_mul ε)
    (mul_pos hε (hp _).delta_pos)).and (hφ.eventually (pd_ae c (hc _) (g c)))).exists
  have hp' : (U (φ i)).PD := by
    intro b
    rcases casesB b with h|h <;> subst b
    · rwa [same]
    · rw [diff]; exact hp _
  refine ⟨_,hp',diff _,?_⟩
  rw [scaled, ← sub_div, Function.comp_apply, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right (pow_pos (r_pos _) _)] at hi
  rw [lt_div_iff₀ (show 0 < (U (φ i)).delta from mul_pos (hp' false).delta_pos (hp' true).delta_pos)]
  linarith only [lt_of_le_of_lt (hd (hu (φ i))) hi]

/-- Growth criterion. Volumes are functions of effective width; `cmp` compares
them at fixed actual width. -/
theorem ae {P : Bool → OpenProb} {g : ∀ b, (P b).Ω → DWidth ι}
    (hg : ∀ b, Continuous (g b)) (hp : ∀ b, (P b).AllPow (g b))
    (law : ∀ (c : Bool) (W : Herm (ι c) ℝ),
      ∫ x, (W + g true x c).delta ∂(P true).μ =
      ∫ x, (W + g false x c).delta ∂(P false).μ)
    (vol : ∀ b, (P b).Ω → DWidth ι → ℝ)
    (cmp : ∀ U, Compare P (fun b x => vol b x (U + g b x)))
    (lane : ∀ x U, vol false x U = U.delta)
    (step : ∀ x U, vol true x U ≤ U.delta)
    (mono : ∀ x, Monotone (fun U : DWidth ι => U.delta - vol true x U)) :
    ∀ᵐ x ∂(P true).μ, ∀ W : DWidth ι, W.PD → ∀ (c : Bool) (ε : ℝ), 0 < ε →
      ∃ U : DWidth ι, U.PD ∧ U (!c) = W (!c) ∧ 1 - ε < vol true x U / U.delta := by
  refine Filter.Eventually.mono ?_ (fun x => grow hc (g true x) (vol true x) (mono x))
  refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun m => ?_
  have lim b := limit hc (hg b) (hp b) c m
  have hn n : 0 ≤ r n ^ Nat.card (ι c) := pow_nonneg (r_pos n).le _
  refine dilute (J := ∫ x, (r m • (1 : Herm (ι (!c)) ℝ) + g true x (!c)).delta ∂(P true).μ)
    (fun n b x => vol b x (atWidth ι c m n + g b x) / r n ^ Nat.card (ι c))
    (fun n b x => scaled c m n (g b x))
    (fun n => (cmp (atWidth ι c m n)).div (hn n))
    (fun n x => by rw [lane, scaled])
    (fun n x => div_le_div_of_nonneg_right (step x _) (hn n)) (lim true).1 ?_
  rintro (_|_)
  · rw [law (!c) (r m • (1 : Herm (ι (!c)) ℝ))]; exact (lim false).2
  · exact (lim true).2

end Growth
end OAI.NumberTheory.BSD.C05.Select

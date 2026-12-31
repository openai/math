module

public import OAI.NumberTheory.Langlands.AddCharacter.FourierOrdBall
import OAI.NumberTheory.Langlands.LocalScale
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.AdeleFourierBasic
import OAI.NumberTheory.Langlands.IsLocalSB.SBUltraInduction
import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra
import OAI.NumberTheory.Langlands.UltraSB
import Mathlib.MeasureTheory.Group.Integral

/-!
# Nonarchimedean Fourier inversion
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped SchwartzMap NNReal ENNReal

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]

namespace AddCharacter

section

variable (ψ : AddCharacter K)

theorem fourier_sub_right (f : K → ℂ) (a y : K) :
    ψ.fourier (fun x => f (x - a)) y = (ψ (a * y) : ℂ) * ψ.fourier f y := by
  unfold fourier fourierWith
  rw [← integral_add_left_eq_self _ a, ← integral_const_mul]
  simp only [add_sub_cancel_left, add_mul, AddCharacter.map_add, Circle.coe_mul, mul_assoc]

theorem fourier_modulate (f : K → ℂ) (a y : K) :
    ψ.fourier (fun x => (ψ (a * x) : ℂ) * f x) y = ψ.fourier f (y + a) := by
  simp only [fourier, fourierWith, mul_add, AddCharacter.map_add, Circle.coe_mul, mul_assoc,
    mul_comm a]

end

variable [IsUltrametricDist K] {ψ : AddCharacter K}

private structure Good (ψ : AddCharacter K) (c : ℝ) (f : K → ℂ) : Prop where
  sb : IsLocalSB f
  transform : IsLocalSB (ψ.fourier f)
  twice : ∀ x, ψ.fourier (ψ.fourier f) x = (c : ℂ) * f (-x)

private theorem Good.translate {c : ℝ} {f} (hf : Good ψ c f) (a : K) :
    Good ψ c (fun x => f (x - a)) := by
  refine ⟨hf.sb.comp_sub a, ?_, fun x => ?_⟩ <;>
    rw [funext (ψ.fourier_sub_right f a)]
  · left
    have hl : IsLocallyConstant (fun x => (ψ (a * x) : ℂ)) :=
      (ψ.locallyConstant_ultra.comp (fun z => (z : ℂ))).comp_continuous
        (continuous_const.mul continuous_id)
    exact ⟨hl.mul hf.transform.lc, hf.transform.compactSupport.mul_left⟩
  · rw [fourier_modulate, hf.twice, neg_add, sub_eq_add_neg]

open scoped Pointwise in
theorem _root_.OAI.NumberTheory.Langlands.addHaar_real_ordBall (μ : Measure K) [μ.IsAddHaarMeasure] (n : ℤ) :
    μ.real (ordBall K n) = (resCard K : ℝ) ^ (-n) * μ.real (integers K) := by
  let a := (uniformizer K : K)^n
  have ha : a ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
  have hn : ordInt a = n := by simp [a, ordInt_zpow]
  have hi : a • (integers K : Set K) = ordBall K n := by
    simpa only [coe_ordBall_zero, hn, add_zero] using! ordBall_image_mul ha 0
  rw [← hi, measureReal_def, measureReal_def, addHaar_modulus, ENNReal.toReal_mul,
    ENNReal.coe_toReal, coe_modulus_eq_zpow ha, hn]

theorem fourier_ordBall (hψ : ψ ≠ 1) (n : ℤ) :
    ψ.fourier ((ordBall K n : Set K).indicator 1) =
      (ψ.haar.real (ordBall K n) : ℂ) •
        (ordBall K (-ψ.conductor - n) : Set K).indicator 1 := by
  classical
  funext y
  refine (fourierWith_ordBall ψ.haar hψ n y).trans ?_
  simp [Set.indicator, mul_ite]

private def constant (ψ : AddCharacter K) :=
  (resCard K : ℝ) ^ ψ.conductor * ψ.haar.real (integers K) ^ 2

private theorem qpos (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    0 < (resCard K : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (one_lt_resCard K)

private theorem constant_pos (ψ : AddCharacter K) : 0 < constant ψ := by
  rw [constant, ← coe_ordBall_zero]
  have hm : 0 < ψ.haar.real (ordBall K 0) :=
    ENNReal.toReal_pos
      ((isOpen_ordBall K 0).measure_pos _ ⟨0, AddSubgroup.zero_mem _⟩).ne'
      (isCompact_ordBall K 0).measure_lt_top.ne
  have := qpos K
  positivity

private theorem vol_mul (ψ : AddCharacter K) (n : ℤ) :
    ψ.haar.real (ordBall K n) * ψ.haar.real (ordBall K (-ψ.conductor - n)) =
      constant ψ := by
  rw [addHaar_real_ordBall, addHaar_real_ordBall, constant, mul_mul_mul_comm,
    ← zpow_add₀ (qpos K).ne', sq, show -n + -(-ψ.conductor - n) = ψ.conductor by omega]

private theorem seed (hψ : ψ ≠ 1) (n : ℤ) :
    Good ψ (constant ψ) ((ordBall K n : Set K).indicator 1) := by
  classical
  have hs (n : ℤ) : IsLocalSB ((ordBall K n : Set K).indicator (1 : K → ℂ)) :=
    .indicator (isOpen_ordBall K n) (isCompact_ordBall K n) _
  refine ⟨hs n, ?_, fun x => ?_⟩
  · rw [fourier_ordBall hψ]; exact (hs _).smul _
  · rw [fourier_ordBall hψ, fourier_smul, fourier_ordBall hψ, smul_smul,
      ← Complex.ofReal_mul, vol_mul, sub_sub_cancel]
    simp [Set.indicator]

private theorem good_all (hψ : ψ ≠ 1) {f} (hf : IsLocalSB f) :
    Good ψ (constant ψ) f := by
  refine IsLocalSB.induction_coset ?_ ?_ ?_ ?_ hf
  · exact ⟨.zero, by rw [fourier_zero_fun]; exact .zero, by simp [fourier_zero_fun]⟩
  · rintro g h ⟨hg, hg', eg⟩ ⟨hh, hh', eh⟩
    refine ⟨hg.add hh, ?_, fun x => ?_⟩ <;> rw [ψ.fourier_add hg hh]
    · exact hg'.add hh'
    · rw [ψ.fourier_add hg' hh', Pi.add_apply, Pi.add_apply, eg, eh, mul_add]
  · rintro a g ⟨hg, hg', eg⟩
    refine ⟨hg.smul a, ?_, fun x => ?_⟩ <;> rw [fourier_smul]
    · exact hg'.smul a
    · rw [fourier_smul, Pi.smul_apply, Pi.smul_apply, eg, smul_eq_mul, smul_eq_mul, mul_left_comm]
  · intro s hs
    obtain ⟨n, -, sub⟩ := (nhds_basis_ordBall K).mem_iff.mp hs
    exact ⟨_, sub, isOpen_ordBall K n, (seed hψ n).translate⟩

theorem fourier_sb_ultra (hψ : ψ ≠ 1) {f} (hf : IsLocalSB f) : IsLocalSB (ψ.fourier f) :=
  (good_all hψ hf).transform

theorem selfDual_ultra (hψ : ψ ≠ 1) : ψ.SelfDual ψ.haar :=
  selfDual_of_inversion (μ := ψ.haar) (constant_pos ψ) fun _ hf => (good_all hψ hf).twice

theorem haar_real_integers (hψ : ψ ≠ 1) :
    ψ.haar.real (integers K) = Real.sqrt ((resCard K : ℝ) ^ (-ψ.conductor)) := by
  obtain ⟨f, hf, h0⟩ := exists_isLocalSB (0 : K)
  have e : ψ.fourier (ψ.fourier f) 0 = f (-0) := (selfDual_ultra hψ).2 _ hf 0
  rw [(good_all hψ hf).twice, neg_zero, h0, mul_one] at e
  have e' : constant ψ = 1 := by exact_mod_cast e
  unfold constant at e'
  have hz := zpow_ne_zero ψ.conductor (qpos K).ne'
  have : (resCard K : ℝ)^(-ψ.conductor) = ψ.haar.real (integers K)^2 := by
    apply mul_left_cancel₀ hz
    rw [e', zpow_neg, mul_inv_cancel₀ hz]
  rw [this, Real.sqrt_sq measureReal_nonneg]

theorem haar_integers_eq_one (hψ : ψ ≠ 1) (hc : ψ.conductor = 0) :
    ψ.haar (integers K) = 1 := by
  have h : ψ.haar (integers K) < ⊤ := by
    rw [← coe_ordBall_zero]
    exact (isCompact_ordBall K 0).measure_lt_top
  rw [← ENNReal.ofReal_toReal h.ne]
  simp [← measureReal_def, haar_real_integers hψ, hc]

theorem fourier_integers (hψ : ψ ≠ 1) (hc : ψ.conductor = 0) :
    ψ.fourier ((integers K : Set K).indicator 1) = (integers K : Set K).indicator 1 := by
  simpa [hc, coe_ordBall_zero, haar_real_integers hψ] using fourier_ordBall hψ 0

variable {ι : Type*} [Fintype ι]

theorem fourierVec_integers (hψ : ψ ≠ 1) (hc : ψ.conductor = 0) :
    ψ.fourierVec ({x : ι → K | ∀ i, x i ∈ integers K}.indicator 1) =
      {x | ∀ i, x i ∈ integers K}.indicator 1 := by
  classical
  let f : K → ℂ := (integers K : Set K).indicator 1
  have e : {x : ι → K | ∀ i, x i ∈ integers K}.indicator 1 =
      (fun x => ∏ i, f (x i)) := by
    funext x; simp [f, Set.indicator, Finset.prod_boole]
  rw [e, ψ.fourierVec_prod (fun _ => f), show ψ.fourier f = f from fourier_integers hψ hc]

theorem fourierVec_ultra (hψ : ψ ≠ 1) {f : (ι → K) → ℂ} (hf : IsLocalSB f) :
    IsLocalSB (ψ.fourierVec f) ∧ ∀ x, ψ.fourierVec (ψ.fourierVec f) x = f (-x) := by
  suffices IsLocalSB f ∧ _ from this.2
  let P (f : (ι → K) → ℂ) := IsLocalSB f ∧ IsLocalSB (ψ.fourierVec f) ∧
    ∀ x, ψ.fourierVec (ψ.fourierVec f) x = f (-x)
  refine IsLocalSB.induction_prod_ultra (P := P) ?_ ?_ ?_ ?_ hf
  · exact ⟨.zero, by rw [fourierVec_zero_fun]; exact .zero, by simp [fourierVec_zero_fun]⟩
  · rintro g h ⟨hg, hg', eg⟩ ⟨hh, hh', eh⟩
    refine ⟨hg.add hh, ?_, fun x => ?_⟩ <;> rw [ψ.fourierVec_add hg hh]
    · exact hg'.add hh'
    · rw [ψ.fourierVec_add hg' hh', Pi.add_apply, Pi.add_apply, eg, eh]
  · rintro a g ⟨hg, hg', eg⟩
    refine ⟨hg.smul a, ?_, fun x => ?_⟩ <;> rw [fourierVec_smul]
    · exact hg'.smul a
    · rw [fourierVec_smul, Pi.smul_apply, Pi.smul_apply, eg]
  · intro g hg
    refine ⟨.prod_ultra g hg, ?_, fun x => ?_⟩ <;> rw [fourierVec_prod]
    · exact .prod_ultra _ (fun i => fourier_sb_ultra hψ (hg i))
    · rw [ψ.fourierVec_prod (fun i => ψ.fourier (g i))]
      exact Finset.prod_congr rfl fun i _ => (selfDual_ultra hψ).2 _ (hg i) _

end AddCharacter
end OAI.NumberTheory.Langlands

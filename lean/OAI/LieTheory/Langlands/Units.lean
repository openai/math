module

public import OAI.LieTheory.Langlands.Local
public import OAI.LieTheory.Langlands.Deriv
public import OAI.NumberTheory.Langlands.LieUnits
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smoothness on units of a real algebra
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open LieAlg

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

attribute [local instance 100] LieRing.ofAssociativeRing

lemma isC_val : IsC n (Units.val : Aˣ → A) := by
  have := FiniteDimensional.complete ℝ A
  intro g
  simp only [Units.val_mul, exp_units]
  have h : ContDiff ℝ n (NormedSpace.exp : A → A) :=
    contDiff_iff_contDiffAt.mpr fun _ => (NormedSpace.exp_analytic _).contDiffAt
  exact contDiff_const.mul (h.comp
    (equivUnits A).toLinearEquiv.toLinearMap.toContinuousLinearMap.contDiff)

private lemma exists_plotAt_one :
    ∃ p : A → Aˣ, PlotAt ω p 1 ∧ ∀ᶠ y in 𝓝 1, (p y).val = y := by
  have := FiniteDimensional.complete ℝ A
  have hf : ContDiffAt ℝ ω (NormedSpace.exp : A → A) 0 :=
    (NormedSpace.exp_analytic _).contDiffAt
  have hd : HasFDerivAt NormedSpace.exp (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 :=
    hasFDerivAt_exp_zero
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let u := hf.localInverse hd hn
  have hu : ContDiffAt ℝ ω u 1 := by simpa using hf.to_localInverse hd hn
  refine ⟨fun y => exp ((equivUnits A).symm (u y)), plotAt_exp.comp
    ((equivUnits A).symm.toLinearEquiv.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp
      _ hu), ?_⟩
  simp only [exp_units, (equivUnits A).apply_symm_apply]
  rw [← NormedSpace.exp_zero]
  exact (hf.hasStrictFDerivAt' hd hn).eventually_right_inverse

lemma exists_plotAt_val (a : Aˣ) :
    ∃ p : A → Aˣ, PlotAt ω p a.val ∧ ∀ᶠ y in 𝓝 a.val, (p y).val = y := by
  obtain ⟨p, hp, he⟩ := exists_plotAt_one (A := A)
  rw [← Units.inv_mul a] at hp he
  refine ⟨fun y => a * p ((a⁻¹).val * y),
    (plotAt_const a).mul (hp.comp (contDiffAt_const.mul contDiffAt_id)), ?_⟩
  filter_upwards [((continuous_const.mul continuous_id').tendsto _).eventually he] with y hy
  simp only [Pi.mul_apply] at hy
  rw [Units.val_mul, hy, ← mul_assoc, Units.mul_inv, one_mul]

lemma plotAt_units {p : E → Aˣ} {x : E} :
    PlotAt n p x ↔ ContDiffAt ℝ n (fun y => (p y).val) x := by
  refine ⟨isC_val.comp_plotAt, fun h => ?_⟩
  obtain ⟨q, hq, he⟩ := exists_plotAt_val (p x)
  refine ((hq.of_le le_top).comp (f := fun y => (p y).val) h).congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt.eventually he] with y hy using Units.ext hy.symm

lemma isCAt_units {a : Aˣ} {f : A → E} :
    IsCAt n (fun x : Aˣ => f x) a ↔ ContDiffAt ℝ n f a.val := by
  refine ⟨fun h => ?_, fun h => (isC_val.isCAt _).postcomp h⟩
  obtain ⟨p, hp, he⟩ := exists_plotAt_val a
  have hpa : p a.val = a := Units.ext he.self_of_nhds
  rw [← hpa] at h
  refine (h.comp_plotAt (hp.of_le le_top)).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy using congrArg f hy.symm

lemma hasDerivAt_val_exp (X : LieAlg Aˣ) :
    HasDerivAt (fun t : ℝ => (exp (t • X)).val) (equivUnits A X) 0 := by
  have := FiniteDimensional.complete ℝ A
  simp only [exp_units, map_smul]
  have h : HasDerivAt (fun t : ℝ => t • (equivUnits A X)) (equivUnits A X) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (equivUnits A X)
  have hd : HasFDerivAt NormedSpace.exp (1 : A →L[ℝ] A) ((0 : ℝ) • equivUnits A X) := by
    rw [zero_smul]; exact hasFDerivAt_exp_zero
  exact hd.comp_hasDerivAt 0 h

lemma leftDeriv_val (a : Aˣ) (X : LieAlg Aˣ) :
    leftDeriv X Units.val a = a.val * equivUnits A X := by
  refine ((isC_val (n := ∞) |>.isCAt a).hasDerivAt (by simp) X).unique ?_
  exact (hasDerivAt_val_exp X).const_mul a.val

end OAI.LieTheory.Langlands

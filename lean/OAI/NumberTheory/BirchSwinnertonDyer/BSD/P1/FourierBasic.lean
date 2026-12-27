module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open MeasureTheory

/-- Real- or vector-valued test indexed by labels, each compactly supported and of
bounded variation. In applications the label set is often a finite Galois group. -/
structure BVTest {J E : Type*} [NormedAddCommGroup E] (f : J → ℝ → E) : Prop where
  compact (j : J) : HasCompactSupport (f j)
  bv (j : J) : BoundedVariationOn (f j) Set.univ

def mass {J : Type*} [Finite J] (f : J → ℝ → ℝ) (a : ℝ) : ℝ :=
  letI := Fintype.ofFinite J
  (Nat.card J : ℝ)⁻¹ * ∑ j, ∫ x, Real.exp (a * x) * f j x

lemma mass_def {J : Type*} [inst : Fintype J] (f : J → ℝ → ℝ) (a : ℝ) :
    mass f a = (Nat.card J : ℝ)⁻¹ * ∑ j, ∫ x, Real.exp (a * x) * f j x := by
  rw [show inst = Fintype.ofFinite J from Subsingleton.elim ..]
  rfl

section

variable {J E : Type*} [NormedAddCommGroup E]

/-- Squared L² norm, with probability measure on labels. -/
def l2Sq [Finite J] (f : J → ℝ → E) : ℝ :=
  letI := Fintype.ofFinite J
  (Nat.card J : ℝ)⁻¹ * ∑ j, ∫ x, ‖f j x‖ ^ 2

lemma l2Sq_def [inst : Fintype J] (f : J → ℝ → E) :
    l2Sq f = (Nat.card J : ℝ)⁻¹ * ∑ j, ∫ x, ‖f j x‖ ^ 2 := by
  rw [show inst = Fintype.ofFinite J from Subsingleton.elim ..]
  rfl

lemma l2Sq_def_real [Fintype J] (f : J → ℝ → ℝ) :
    l2Sq f = (Nat.card J : ℝ)⁻¹ * ∑ j, ∫ x, (f j x) ^ 2 := by
  simp [l2Sq_def]

lemma l2Sq_nonneg [Finite J] (f : J → ℝ → E) : 0 ≤ l2Sq f := by
  let := Fintype.ofFinite J
  rw [l2Sq_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

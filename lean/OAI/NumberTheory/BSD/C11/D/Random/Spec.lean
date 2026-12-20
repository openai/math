module

public import OAI.NumberTheory.BSD.C11.D.Random.Atlas
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C11.D
open HeckeWeil.AR ShaFiniteness Filter
open scoped Topology
open scoped BigOperators

variable {ι T : Type}

/-- Number of samples for a weight. -/
def sampleCount (m : ℕ+) (c : ℝ) : ℕ :=
  ⌊(m : ℕ)^2 * c⌋₊

abbrev Labels (w : ι → ℝ) (m : ℕ+) :=
  Σ i, Fin (sampleCount m (w i))

abbrev Samples (w : ι → ℝ) (T : Type) [AddCommGroup T] (m : ℕ+) :=
  Labels w m → grid T m

namespace Samples
variable [AddCommGroup T] {w : ι → ℝ} {m : ℕ+} {L : Type*} [CompleteLattice L]

def tests (F : ι → L) (s : Samples w T m) (b : T) : L :=
  ⨅ j, ⨅ (_ : (s j : T) = b), F j.1

theorem le_tests (F : ι → L) (s : Samples w T m) (b : T) (y : L) :
    y ≤ s.tests F b ↔ ∀ j, (s j : T) = b → y ≤ F j.1 := by
  simp [tests]

theorem tests_le (F : ι → L) (s : Samples w T m) (j : Labels w m) :
    s.tests F (s j) ≤ F j.1 :=
  (s.le_tests F _ _).mp le_rfl j rfl

end Samples

namespace Atlas

variable [Fintype ι] [DecidableEq ι] [AddCommGroup T] [Sites T]
  {X : Type} [AddCommGroup X] {C : Stage} [C.Full] {V : C.Obj}

/-- Specification at differentiability points of the call. -/
def EvalRandom (A : Atlas T X V) (x : X) (w : ι → ℝ) (F : ι → V.Cut) : Prop :=
  ∀ (t : ℝ), DifferentiableAt ℝ ((A.degree x).penalize (.ofFamily w F)).call t →
    ∀ d : ℕ+ → ℤ,
    Tendsto (fun m => (d m : ℝ) / (m : ℕ)^2) deep (𝓝 (-t)) →
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m in deep, ∀ H : Samples w T m → ℤ × T, (∀ s, (H s).1 = d m) →
        ∀ b : grid T m,
          (𝔼 s, dist
            (((A.wing ((m : ℕ) • x)).row (H s)).image (Samples.tests F s) b)
            (((A.degree x).penalize (.ofFamily w F)).strict t)) ≤ ε

end Atlas

class RandomEvalGap : Prop where
  eval {ι : Type} [Fintype ι] [DecidableEq ι]
      {T : Type} [AddCommGroup T] [Sites T]
      {X : Type} [AddCommGroup X] {C : Stage} [C.Full] {V : C.Obj}
      (A : Atlas T X V) (x : X) (w : ι → ℝ) (F : ι → V.Cut) :
    A.EvalRandom x w F

namespace Atlas
variable [RandomEvalGap]
variable [Fintype ι] [DecidableEq ι] [AddCommGroup T] [Sites T]
  {X : Type} [AddCommGroup X] {C : Stage} [C.Full] {V : C.Obj}

theorem eval_random (A : Atlas T X V) (x : X) (w : ι → ℝ) (F : ι → V.Cut) :
    A.EvalRandom x w F :=
  RandomEvalGap.eval A x w F

end Atlas

theorem sampleCount_le (m : ℕ+) (c : ℝ) :
    (sampleCount m c : ℝ) ≤ (m : ℕ)^2 * max c 0 :=
  le_trans (Nat.cast_le.mpr (Nat.floor_mono <|
      mul_le_mul_of_nonneg_left (le_max_left _ 0) (sq_nonneg _)))
    (Nat.floor_le (by positivity))

theorem lt_sampleCount_add (m : ℕ+) (c : ℝ) :
    (m : ℕ)^2 * max c 0 < (sampleCount m c : ℝ) + 1 := by
  rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
  exact max_lt (Nat.lt_floor_add_one _) (by positivity)

theorem deep.tendsto_sq : Tendsto (fun m : ℕ+ => ((m : ℕ) : ℝ)^2) deep atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp deep.tendsto_real

theorem tendsto_sampleCount (c : ℝ) :
    Tendsto (fun m => (sampleCount m c : ℝ) / (m : ℕ)^2) deep (𝓝 (max c 0)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (g := fun m : ℕ+ => max c 0 - 1 / (m : ℕ)^2) (fun m => ?_) (fun m => ?_)
  · simpa using (tendsto_const_nhds (x := max c 0)).sub
      ((tendsto_const_nhds (x := 1)).div_atTop deep.tendsto_sq)
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀' (by positivity)]
    exact (lt_sampleCount_add m c).le
  · exact (div_le_iff₀' (by positivity)).mpr (sampleCount_le m c)

variable [Fintype ι]

theorem sum_labels (w : ι → ℝ) (m : ℕ+) (f : ι → ℝ) :
    ∑ j : Labels w m, f j.1 = ∑ i, sampleCount m (w i) * f i := by
  simp [Labels, Fintype.sum_sigma]

theorem tendsto_sum_labels (w f : ι → ℝ) :
    Tendsto (fun m => (∑ j : Labels w m, f j.1) / (m : ℕ)^2)
      deep (𝓝 (∑ i, max (w i) 0 * f i)) := by
  simp only [sum_labels, Finset.sum_div]
  refine tendsto_finsetSum _ fun i _ => ((tendsto_sampleCount (w i)).mul_const (f i)).congr ?_
  intro m
  exact div_mul_eq_mul_div ..

theorem tendsto_card_labels (w : ι → ℝ) :
    Tendsto (fun m => (Fintype.card (Labels w m) : ℝ) / (m : ℕ)^2)
      deep (𝓝 (∑ i, max (w i) 0)) := by
  simpa using tendsto_sum_labels w (fun _ => 1)

theorem sum_labels_le (w f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (m : ℕ+) :
    ∑ j : Labels w m, f j.1 ≤ (m : ℕ)^2 * ∑ i, max (w i) 0 * f i := by
  rw [sum_labels, Finset.mul_sum]
  simp only [← mul_assoc]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sampleCount_le ..) (hf i)

end OAI.NumberTheory.BSD.C11.D

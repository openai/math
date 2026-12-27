module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Localize
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integer Kakeya approximation: definitions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube
open Set Filter MeasureTheory BoxIntegral
open scoped Topology

/-- Integer indicator. -/
def bit {α : Type*} (s : Set α) : α → ℤ := s.indicator (fun _ => 1)

abbrev Score (ι : Type) := (ι → ℝ) →ᵃ[ℝ] ℝ

lemma bit_congr {α : Type*} {s t : Set α} {x y : α}
    (h : x ∈ s ↔ y ∈ t) : bit s x = bit t y := by
  by_cases e : x ∈ s
  · simp [bit,e,h.mp e]
  · simp [bit,e,mt h.mpr e]

variable {ι : Type}

/-- Presented by a signed sum of n half-spaces.
Through this section we use upper-inclusive inequalities. -/
inductive Ridge : ℕ → ((ι → ℝ) → ℤ) → Prop
  | zero : Ridge 0 0
  | one (q : Score ι) (ne : q ≠ 0) : Ridge 1 (bit {x | 0 ≤ q x})
  | neg {n f} : Ridge n f → Ridge n (-f)
  | add {n m f g} : Ridge n f → Ridge m g → Ridge (n+m) (f+g)

variable {f : (ι → ℝ) → ℤ}
variable [Fintype ι]


lemma score_ae {q : Score ι} (h : q ≠ 0) :
    ∀ᵐ x ∂volume, q x ≠ 0 := by
  let S : AffineSubspace ℝ ℝ := {
    carrier := {0}
    smul_vsub_vadd_mem' := by simp +contextual
  }
  let T := S.comap q
  have n : T ≠ ⊤ := by
    intro e
    apply h
    ext x
    exact (show x ∈ T from by rw [e]; trivial)
  simp only [ae_iff,not_not,ne_eq]
  exact Measure.addHaar_affineSubspace volume T n

lemma Ridge.measurable {n} (h : Ridge n f) : Measurable f := by
  induction h with
  | zero => exact measurable_const
  | one q =>
    exact measurable_const.indicator
      (isClosed_le continuous_const q.continuous_of_finiteDimensional).measurableSet
  | neg _ h => exact h.neg
  | add _ _ h k => exact h.add k

lemma Ridge.ae {n} (h : Ridge n f) :
    ∀ᵐ x ∂volume, ∀ᶠ y in 𝓝 x, f y = f x := by
  induction h with
  | zero => simp
  | one q ne =>
    filter_upwards [score_ae ne] with x hx
    rcases lt_or_gt_of_ne hx with l|l
    · filter_upwards [q.continuous_of_finiteDimensional.continuousAt.eventually
        (gt_mem_nhds l)] with y (hy : q y < 0)
      simp [bit,l.not_ge,hy.not_ge]
    · filter_upwards [q.continuous_of_finiteDimensional.continuousAt.eventually
        (lt_mem_nhds l)] with y (hy : 0 < q y)
      simp [bit,l.le,hy.le]
  | neg _ h => exact h.mono fun _ hy => hy.mono fun _ => congrArg Neg.neg
  | add _ _ h k =>
    exact (h.and k).mono fun _ ⟨a,b⟩ => (a.and b).mono
      fun _ ⟨e,l⟩ => congrArg₂ (· + ·) e l


lemma clear (t : ι → ℝ) :
    ∀ᵐ x : ι → ℝ ∂volume, ∀ i, x i ≠ t i := by
  rw [ae_all_iff]
  intro i
  simp only [ae_iff,not_not,ne_eq]
  exact Measure.pi_eval_preimage_null (α:=fun _ => ℝ) (fun _ => volume) (s:={t i}) (i:=i) (measure_singleton _)

/-- Cost of disagreement. -/
def wrong (f g : (ι → ℝ) → ℤ) : ℝ := (prob ι).real {x | f x ≠ g x}

/-- Lower box through a vertex. -/
def lower (t : ι → ℝ) := bit {x | x ≤ t}

lemma lower_measurable (t : ι → ℝ) : Measurable (lower t) :=
  measurable_const.indicator measurableSet_Iic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube

module

public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
import OAI.NumberTheory.Langlands.Profile.MeanOps

/-! # Profile-weighted revenues -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open _root_.MeasureTheory TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (g : Profile G)

def income (f : TimeGroup G → ℝ) : ℝ :=
  ∫ z, g z * f z ∂kappa G

variable {f h : TimeGroup G → ℝ}

theorem income_integrable (hf : Continuous f) :
    Integrable (fun z => g z * f z) (kappa G) := g.integrable_smul_continuous hf

theorem income_add (hf : Continuous f) (hh : Continuous h) :
    income g (fun z => f z + h z) = income g f + income g h := by
  simp only [income, mul_add]
  exact integral_add (income_integrable g hf) (income_integrable g hh)

theorem income_sub (hf : Continuous f) (hh : Continuous h) :
    income g (fun z => f z - h z) = income g f - income g h := by
  simp only [income, mul_sub]
  exact integral_sub (income_integrable g hf) (income_integrable g hh)

theorem income_const (c : ℝ) : income g (fun _ => c) = c * g.mass := by
  rw [income, integral_mul_const, mul_comm]
  rfl

theorem income_mul (c : ℝ) (f : TimeGroup G → ℝ) :
    income g (fun z => c * f z) = c * income g f := by
  simp only [income, mul_left_comm (g _) c, integral_const_mul]

theorem income_mul' (f : TimeGroup G → ℝ) (c : ℝ) :
    income g (fun z => f z * c) = income g f * c := by
  simp only [income, ← mul_assoc, integral_mul_const]

theorem income_scale : income g TimeGroup.scale = g.moment := by
  simp [income, TimeGroup.scale, Profile.moment, mul_comm]

theorem income_sum {ι : Type} [Fintype ι] (f : ι → TimeGroup G → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    income g (fun z => ∑ i, f i z) = ∑ i, income g (f i) := by
  simp only [income, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => income_integrable g (hf i)

theorem income_mono (hf : Continuous f) (hh : Continuous h)
    (le : ∀ z ∈ Function.support g, f z ≤ h z) :
    income g f ≤ income g h :=
  integral_mono (income_integrable g hf) (income_integrable g hh) fun z => by
    by_cases e : g z = 0
    · simp [e]
    · exact mul_le_mul_of_nonneg_left (le z e) (g.nonneg _)

theorem income_concat (hf : Continuous f) (k : Profile G) :
    income (g + k) f = income g f + income k f := by
  simp only [income, Profile.add_apply, add_mul]
  exact integral_add (income_integrable g hf) (income_integrable k hf)

end OAI.NumberTheory.Langlands.ED.Mix

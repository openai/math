module

public import OAI.NumberTheory.Langlands.Fr.Ribbon
public import OAI.NumberTheory.Langlands.StepOn.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
Sum calculus. The sum includes multiplicities if the ribbon repeats cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {ι : Type}

namespace Ribbon

open MeasureTheory

variable [Fintype ι] [DecidableEq ι]
variable {α : Type} (r : Ribbon p ι α) (c : α → Cell p ι)
variable (f g : α → ι → ℝ)

/-- Expand the ribbon sum via occurrences. -/
lemma sum_slots (f : α → ι → ℝ) :
    r.sum c f = ∑ j : Fin r.steps.length, ∑ i ∈ (c r.steps[j]).pick, f r.steps[j] i := by
  suffices ∀ l : List α, (l.map (fun a => ∑ i ∈ (c a).pick, f a i)).sum =
      ∑ j : Fin l.length, ∑ i ∈ (c l[j]).pick, f l[j] i from this _
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [ih, Fin.sum_univ_succ]

lemma sum_add :
    r.sum c (fun a i => f a i + g a i) = r.sum c f + r.sum c g := by
  simp only [sum_slots, Finset.sum_add_distrib]

lemma sum_sub :
    r.sum c (fun a i => f a i - g a i) = r.sum c f - r.sum c g := by
  simp only [sum_slots, Finset.sum_sub_distrib]

lemma sum_mul_left (s : ℝ) :
    r.sum c (fun a i => s * f a i) = s * r.sum c f := by
  simp only [sum_slots, Finset.mul_sum]

lemma sum_mul_right (s : ℝ) :
    r.sum c (fun a i => f a i * s) = r.sum c f * s := by
  simp only [sum_slots, Finset.sum_mul]

lemma sum_zero : r.sum c (fun _ _ => 0) = 0 := by simp [sum_slots]

lemma sum_const (s : ℝ) :
    r.sum c (fun _ _ => s) = r.sum c (fun _ _ => 1) * s := by
  rw [← sum_mul_right]; simp

variable {r c f g}

lemma sum_mono (h : ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, f a i ≤ g a i) :
    r.sum c f ≤ r.sum c g := by
  rw [sum_slots, sum_slots]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum (h _ (List.getElem_mem _))

lemma sum_congr (h : ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, f a i = g a i) :
    r.sum c f = r.sum c g :=
  le_antisymm (sum_mono fun a ha i hi => (h a ha i hi).le)
    (sum_mono fun a ha i hi => (h a ha i hi).ge)

variable {w w' : ℝ → α → ι → ℝ}

lemma continuous_sum (r : Ribbon p ι α) (c : α → Cell p ι)
    (h : ∀ a i, Continuous (fun u => w u a i)) :
    Continuous (fun u => r.sum c (w u)) := by
  simp only [sum_slots]
  fun_prop

lemma integrable_sum {μ : Measure ℝ}
    (h : ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, Integrable (fun u => w u a i) μ) :
    Integrable (fun u => r.sum c (w u)) μ := by
  simp only [sum_slots]
  exact integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ (h _ (List.getElem_mem _))

lemma integral_sum {μ : Measure ℝ}
    (h : ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, Integrable (fun u => w u a i) μ) :
    ∫ u, r.sum c (w u) ∂μ = r.sum c (fun a i => ∫ u, w u a i ∂μ) := by
  simp only [sum_slots]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun _ _ => integral_finsetSum _ (h _ (List.getElem_mem _))
  · exact fun _ _ => integrable_finsetSum _ (h _ (List.getElem_mem _))

variable {rs : ℝ → Ribbon p ι α}

/-- Integrability needed for the bill. -/
def Billable (rs : ℝ → Ribbon p ι α) (c : α → Cell p ι) (w : ℝ → α → ι → ℝ) : Prop :=
  IntegrableOn (fun u => (rs u).sum c (w u)) (slit p)

lemma billable_of_continuous (hr : StepOn rs (slit p)) (c : α → Cell p ι)
    (h : ∀ a i, Continuous (fun u => w u a i)) :
    Billable rs c w := by
  obtain ⟨f, hf, he⟩ := hr.exists_simpleFunc
  have H : IntegrableOn (fun u => (rs u).sum c (w u))
      (⋃ r ∈ Set.range f, slit p ∩ f ⁻¹' {r}) := by
    rw [integrableOn_finite_biUnion hf.finite_range]
    intro r _
    refine ((continuous_sum r c h).integrableOn_Ioc.mono_set
      Set.inter_subset_left).congr_fun ?_ (measurableSet_Ioc.inter (f.measurableSet_fiber _))
    intro u hu
    dsimp only
    rw [← he hu.1, show f u = r from hu.2]
  exact H.mono_set (fun u hu => Set.mem_iUnion₂.mpr ⟨_, ⟨u, rfl⟩, hu, rfl⟩)

lemma bill_congr (h : ∀ u ∈ slit p, ∀ a ∈ (rs u).steps, ∀ i ∈ (c a).pick, w u a i = w' u a i) :
    bill rs c w = bill rs c w' :=
  setIntegral_congr_fun measurableSet_Ioc fun u hu => sum_congr (h u hu)

lemma bill_mono (hw : Billable rs c w) (hw' : Billable rs c w')
    (h : ∀ u ∈ slit p, ∀ a ∈ (rs u).steps, ∀ i ∈ (c a).pick, w u a i ≤ w' u a i) :
    bill rs c w ≤ bill rs c w' :=
  setIntegral_mono_on hw hw' measurableSet_Ioc fun u hu => sum_mono (h u hu)

lemma bill_add (hw : Billable rs c w) (hw' : Billable rs c w') :
    bill rs c (fun u a i => w u a i + w' u a i) = bill rs c w + bill rs c w' := by
  simp only [bill, sum_add]
  exact integral_add hw hw'

lemma bill_sub (hw : Billable rs c w) (hw' : Billable rs c w') :
    bill rs c (fun u a i => w u a i - w' u a i) = bill rs c w - bill rs c w' := by
  simp only [bill, sum_sub]
  exact integral_sub hw hw'

lemma bill_mul_left (s : ℝ) :
    bill rs c (fun u a i => s * w u a i) = s * bill rs c w := by
  simp only [bill, sum_mul_left, integral_const_mul]

lemma bill_zero : bill rs c (fun _ _ _ => 0) = 0 := by simp [bill, sum_zero]

end Ribbon
end OAI.NumberTheory.Langlands.Fr

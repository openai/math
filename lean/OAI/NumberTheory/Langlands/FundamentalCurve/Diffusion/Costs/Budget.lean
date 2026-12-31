module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating one-sided inequalities

A bookkeeping relation for integrals, phrased with minorants to reduce integrability
obligations in pointwise manipulation of budgets.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}

/-- c is paid for by density f (or an integrable minorant). -/
def Costs (μ : Measure α) (c : ℝ) (f : α → ℝ) : Prop :=
  ∃ u : α → ℝ, Integrable u μ ∧ c ≤ (∫ x, u x ∂μ) ∧ ∀ x, u x ≤ f x

namespace Costs

variable {c d : ℝ} {f g : α → ℝ}

theorem mono (h : Costs μ c f) (hd : d ≤ c) (hg : ∀ x, f x ≤ g x) :
    Costs μ d g :=
  h.imp fun _ ⟨hu, hc, hf⟩ => ⟨hu, hd.trans hc, fun x => (hf x).trans (hg x)⟩

theorem integral (hf : Integrable f μ) : Costs μ (∫ x, f x ∂μ) f :=
  ⟨f, hf, le_rfl, fun _ => le_rfl⟩

theorem zero : Costs μ 0 (fun _ => 0) := by
  simpa using integral (μ := μ) (f := fun _ => 0) (integrable_zero ..)

theorem bound (h : Costs μ c f) (hg : Integrable g μ) (hfg : ∀ x, f x ≤ g x) :
    c ≤ ∫ x, g x ∂μ := by
  obtain ⟨u, hu, hc, hf⟩ := h.mono le_rfl hfg
  exact hc.trans (integral_mono hu hg hf)

theorem add (h : Costs μ c f) (h' : Costs μ d g) :
    Costs μ (c+d) (fun x => f x + g x) := by
  obtain ⟨u, hu, hc, hf⟩ := h
  obtain ⟨v, hv, hd, hg⟩ := h'
  refine ⟨fun x => u x + v x, hu.add hv, ?_, fun x => add_le_add (hf x) (hg x)⟩
  rw [integral_add hu hv]
  exact add_le_add hc hd

theorem sum {ι : Type*} (s : Finset ι) {c : ι → ℝ} {f : ι → α → ℝ}
    (h : ∀ i ∈ s, Costs μ (c i) (f i)) :
    Costs μ (∑ i ∈ s, c i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (μ := μ))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pull (h : Costs μ c f) {p : β → α} (hp : MeasurePreserving p ν μ) :
    Costs ν c (fun y => f (p y)) := by
  obtain ⟨u, hu, hc, hf⟩ := h
  refine ⟨fun y => u (p y), (hp.integrable_comp hu.1).mpr hu, ?_, fun y => hf (p y)⟩
  rw [← integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hu.1), hp.map_eq]
  exact hc

theorem integral_prod [SFinite ν] [SFinite μ] {g : β → ℝ}
    (hf : Integrable f μ) (hg : Integrable g ν) :
    Costs (μ.prod ν) ((∫ x, f x ∂μ) * (∫ y, g y ∂ν)) (fun z => f z.1 * g z.2) := by
  rw [← integral_prod_mul]
  exact integral (hf.mul_prod hg)

end Costs
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

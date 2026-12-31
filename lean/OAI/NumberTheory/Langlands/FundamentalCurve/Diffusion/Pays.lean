module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Costs.Budget
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passing to the limit in prices

An approximate version of `Costs` adapted to reverse Fatou.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {f g : α → ℝ} {c d : ℝ}

/-- A limit from functions bounded above by an integrable one. -/
structure Approx (μ : Measure α) (u : ℝ → α → ℝ) (f : α → ℝ) : Prop where
  tendsto (x) : Tendsto (fun s => u s x) (𝓝[>] 0) (𝓝 (f x))
  dom : ∃ v : α → ℝ, Integrable v μ ∧ ∀ s, 0 < s → ∀ x, u s x ≤ v x

theorem Approx.const (h : Integrable f μ) : Approx μ (fun _ => f) f :=
  ⟨fun _ => tendsto_const_nhds, f, h, fun _ _ _ => le_rfl⟩

theorem Approx.add {u v} (h : Approx μ u f) (j : Approx μ v g) :
    Approx μ (fun s x => u s x + v s x) (fun x => f x + g x) where
  tendsto x := (h.tendsto x).add (j.tendsto x)
  dom := by
    obtain ⟨a,ha,hau⟩ := h.dom
    obtain ⟨b,hb,hbv⟩ := j.dom
    exact ⟨a+b, ha.add hb, fun s hs x => add_le_add (hau s hs x) (hbv s hs x)⟩

def Pays (μ : Measure α) (c : ℝ) (f : α → ℝ) : Prop :=
  ∃ u, Approx μ u f ∧ ∀ s, 0 < s → Costs μ c (u s)

theorem Pays.zero : Pays μ 0 (fun _ => 0) :=
  ⟨_, .const (integrable_zero ..), fun _ _ => Costs.zero⟩

theorem Pays.add (h : Pays μ c f) (j : Pays μ d g) :
    Pays μ (c+d) (fun x => f x + g x) := by
  obtain ⟨_,hu,h⟩ := h
  obtain ⟨_,hv,j⟩ := j
  exact ⟨_, hu.add hv, fun s hs => (h s hs).add (j s hs)⟩

theorem Pays.sum {ι : Type*} (s : Finset ι) {c : ι → ℝ} {f : ι → α → ℝ}
    (h : ∀ i ∈ s, Pays μ (c i) (f i)) :
    Pays μ (∑ i ∈ s, c i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Pays.zero (μ := μ))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Pays.add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pays.bound (h : Pays μ c f) (hg : Integrable g μ) (hfg : ∀ x, f x ≤ g x) :
    c ≤ ∫ x, g x ∂μ := by
  obtain ⟨u, hu, hc⟩ := h
  obtain ⟨s, _, hs0, hs⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hs' : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, .of_forall hs0⟩
  choose v hv he hd using fun n => (hc (s n) (hs0 n) : ∃ _, _)
  have hl : Tendsto (fun n => ∫ x, (v n ⊔ g) x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    obtain ⟨a, ha, hau⟩ := hu.dom
    refine tendsto_integral_of_dominated_convergence (fun x => ‖a x‖ + ‖g x‖)
      (fun n => ((hv n).sup hg).1) (ha.norm.add hg.norm) ?_ ?_
    · intro n
      refine .of_forall fun x => ?_
      have h := (hd n x).trans (hau _ (hs0 n) x)
      rw [Pi.sup_apply]
      simp only [Real.norm_eq_abs]
      rw [abs_le]
      constructor
      · exact le_max_of_le_right (by linarith [abs_nonneg (a x), neg_abs_le (g x)])
      · exact max_le (h.trans ((le_abs_self _).trans (by simp)))
          ((le_abs_self _).trans (by simp))
    · refine .of_forall fun x => ?_
      have hlim := ((hu.tendsto x).comp hs').max (tendsto_const_nhds (x := g x))
      rw [max_eq_right (hfg x)] at hlim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => le_sup_right) (fun n => sup_le_sup_right (hd n x) _)
  exact ge_of_tendsto' hl fun n =>
    (he n).trans (integral_mono (hv n) ((hv n).sup hg) le_sup_left)

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

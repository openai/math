module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Api
public import OAI.NumberTheory.Langlands.Search.ResponseDef
import OAI.NumberTheory.Langlands.Search.Response

/-! # Simplex response with band coordinate first -/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench
open MeasureTheory Search Pave

variable {g : ℕ}

private lemma proj :
    MeasurePreserving (fun (u : Fin (g+1) → ℝ) (i : Fin g) => u i.succ)
      (volume.restrict (Set.Icc 0 1)) (volume.restrict (Set.Icc 0 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp⟩
  simp only [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_snd.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (g+1) => volume.restrict (Set.Icc (0:ℝ) 1)) 0)

public lemma answer {a : ℝ} (ha : 0 ≤ a)
    (V : Fin (g+1) → ℝ) (hv : ∀ i, 0 < V i) (ht : V 0 ≤ 1) :
    response V a = V 0 / 2 * tail 1 (fun i : Fin g => (V i.succ)⁻¹) a := by
  rw [← responsePow_zero, responsePow_small _ _ _ 0 ha (fun i => (hv i).le) ⟨hv 0, ht⟩,
    Nat.cast_zero, zero_add]
  congr 1
  rw [responsePow, tail, ← (proj (g := g)).map_eq, integral_map proj.measurable.aemeasurable]
  · refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [Fin.sum_univ_succ]
    simp [div_eq_mul_inv, mul_comm]
  apply Continuous.aestronglyMeasurable
  fun_prop

public lemma continuous_tail (n : ℕ) (a : ℝ) :
    Continuous (fun r : Fin g → ℝ => tail n r a) :=
  continuous_parametric_integral_of_continuous (by unfold Function.uncurry; fun_prop) isCompact_Icc

/-- We may match a vanishing slope by taking arbitrarily large meters. -/
public lemma fill {a : ℝ} (ha : 0 ≤ a) {r : Fin g → ℝ} (hr : 0 ≤ r)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) {b} (hb : b < s / 2 * tail 1 r a) :
    ∃ V : Fin (g+1) → ℝ, (∀ i, 0 < V i) ∧ V 0 = s ∧
      (∀ i : Fin g, r i ≤ (V i.succ)⁻¹) ∧ b < response V a := by
  let f (x : ℝ) (i) := r i + x
  have h : Continuous (fun x => s / 2 * tail 1 (f x) a) :=
    continuous_const.mul ((continuous_tail ..).comp (by unfold f; fun_prop))
  have hb' : b < s / 2 * tail 1 (f 0) a := by simpa [f]
  obtain ⟨x,hx,e⟩ := (frequently_gt_nhds 0).and_eventually
    ((h.tendsto 0).eventually (lt_mem_nhds hb')) |>.exists
  let V : Fin (g+1) → ℝ := Fin.cases s (fun i => (f x i)⁻¹)
  have vp : ∀ i, 0 < V i :=
    Fin.cases hs (fun i => inv_pos.mpr (add_pos_of_nonneg_of_pos (hr i) hx))
  refine ⟨V,vp,rfl, fun i => ?_, ?_⟩
  · simpa [V,f] using hx.le
  rw [answer ha V vp hs']
  simpa [V] using e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench

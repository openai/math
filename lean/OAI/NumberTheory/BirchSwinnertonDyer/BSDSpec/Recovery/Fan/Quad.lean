module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Panel.Panel

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan

open MeasureTheory Complex Filter Set FP
open scoped Real Topology

private def pos (n i : ℕ) (t : ℝ) : ℝ :=
  (t + (min i (n - 1) : ℕ)) / n

private theorem pos_mem {n i : ℕ} (hn : 0 < n) {t} (ht : t ∈ Icc (0:ℝ) 1) :
    pos n i t ∈ Icc (0:ℝ) 1 := by
  have : 0 ≤ t := ht.1
  unfold pos
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact (add_le_add_left ht.2 _).trans (by exact_mod_cast (by omega : 1 + min i (n-1) ≤ n))

private def place (n i : ℕ) (z : ℂ) : ℂ :=
  (z + (min i (n - 1) : ℕ)) / n

private theorem place_real (n i : ℕ) (t : ℝ) :
    place n i t = pos n i t := by
  simp only [place, pos, ofReal_div, ofReal_add, ofReal_natCast]

private theorem reassemble {g : ℂ → ℂ}
    (h : ContinuousOn (fun t : ℝ => g t) (Icc 0 1)) {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.range n, (n:ℝ)⁻¹ • ∫ t : ℝ in 0..1, g (place n i t)) =
      ∫ t : ℝ in 0..1, g t := by
  have nz : (n:ℝ) ≠ 0 := by positivity
  refine (Finset.sum_congr rfl ?_).trans
    ((intervalIntegral.sum_integral_adjacent_intervals
      (μ := volume) (a := fun i => i / (n:ℝ)) (f := fun t => g t) ?_).trans (by simp [nz]))
  · intro i hi
    have hin := Finset.mem_range.mp hi
    simp_rw [place_real, pos, min_eq_left (by omega : i ≤ n-1)]
    rw [intervalIntegral.integral_comp_add_right (fun t => g ↑(t/n)),
      intervalIntegral.integral_comp_div (fun t => g ↑t) nz, inv_smul_smul₀ nz]
    simp [add_comm]
  · intro i hi
    apply ContinuousOn.intervalIntegrable (h.mono _)
    rw [uIcc_of_le (by gcongr; omega)]
    exact Icc_subset_Icc (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hi))

/-- FP quadrature. Need AC evaluation only on the segment. The unary budget
bounds log-size and reciprocal radius. -/
theorem quad {α : Type} [Code α] {g : α → ℂ → ℂ}
    (he : ∀ {β : Type} [Code β] {a : β → α} {t : β → ℝ},
      F a → AR t → (∀ y, t y ∈ Icc 0 1) → AC (fun y => g (a y) (t y)))
    {b : α → ℕ} (hb : F b)
    (hd : ∀ x t, t ∈ Icc (0:ℝ) 1 → ∀ z : ℂ, dist z t ≤ 1 / (b x + 1) →
      DifferentiableAt ℂ (g x) z ∧ ‖g x z‖ ≤ Real.exp (b x)) :
    AC (fun x => ∫ t : ℝ in 0..1, g x t) := by
  have h x : ContinuousOn (fun t : ℝ => g x t) (Icc 0 1) :=
    fun t ht => ((hd x t ht _ (by rw [dist_self]; positivity)).1.continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  let n x := 5 * (b x + 1)
  have hn : F n := by unfold n; with_reducible_and_instances fun_prop
  have hn0 x : 0 < n x := by unfold n; omega
  refine AF.congr ?_ (fun x => reassemble (h x) (hn0 x))
  refine AF.sum_range hn (AF.smul ?_ ?_)
  · with_reducible_and_instances fun_prop
  refine Panel.ac (g := fun x : α × ℕ => fun z => g x.1 (place (n x.1) x.2 z))
    ?_ (hb.comp (show F (Prod.fst : α × ℕ → α) by fun_prop)) ?_
  · simp_rw [place_real]
    apply he
    · fun_prop
    · unfold pos Panel.node; with_reducible_and_instances fun_prop
    · exact fun _ => pos_mem (hn0 _) (Panel.node_mem _ _)
  · rintro ⟨x,i⟩
    have disk (z : ℂ) (hz : z ∈ Metric.closedBall 0 5) :=
      hd x (pos (n x) i 0) (pos_mem (hn0 x) (by simp)) (place (n x) i z) (by
        rw [← place_real, dist_eq_norm, place, place, ofReal_zero, ← sub_div,
          zero_add, add_sub_cancel_right, norm_div, norm_natCast]
        refine (div_le_div_of_nonneg_right (mem_closedBall_zero_iff.mp hz)
          (by positivity : (0:ℝ) ≤ n x)).trans ?_
        unfold n; push_cast; apply le_of_eq; field_simp)
    refine ⟨fun z hz => DifferentiableAt.differentiableWithinAt ?_, fun z hz => (disk z hz).2⟩
    exact (disk z hz).1.comp z (show DifferentiableAt ℂ (place (n x) i) z by
      unfold place; fun_prop)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan

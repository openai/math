module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Weighted sum over sectors. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open MeasureTheory

variable {R : Arith} [GroupingEval R] {u v : R.Place}

theorem SectorOf.expand_ac (h : v.SectorOf u) :
    v.law.map (fun e => e.expand u) ≪ u.law := by
  intro S hS
  have h0 := Measure.absolutelyContinuous_of_le
    (Measure.restrict_le_self (μ := u.law) (s := {e | e.Picks v})) hS
  rw [h.eval.restrict_law, Measure.smul_apply, smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left
    (ENNReal.ofReal_pos.mpr (div_pos v.weight_pos u.weight_pos)).ne'

theorem SectorOf.ae_expand (h : v.SectorOf u) {P : u.Eval → Prop}
    (hp : ∀ᵐ e ∂u.law, P e) :
    ∀ᵐ e ∂v.law, P (e.expand u) :=
  ae_of_ae_map h.eval.continuous_expand.measurable.aemeasurable
    (h.expand_ac.ae_le hp)

theorem Groups.weight_integral {ι : Type} [Fintype ι] {v : ι → R.Place}
    (h : u.Groups v) {f : u.Eval → ℝ} (hf : Integrable f u.law) :
    u.weight * ∫ e, f e ∂u.law = ∑ i, (v i).weight * ∫ e, f (e.expand u) ∂(v i).law := by
  let S i := {e : u.Eval | e.Picks (v i)}
  have hs i : MeasurableSet (S i) := (h.sector i).eval.clopen.isOpen.measurableSet
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) :=
    fun _ _ hne => Set.disjoint_left.mpr fun {e} a b => hne ((h.unique_pick e).unique a b)
  have hu : ⋃ i, S i = Set.univ := Set.eq_univ_of_forall fun e =>
    Set.mem_iUnion.mpr (h.unique_pick e).exists
  rw [← setIntegral_univ (f := f), ← hu, integral_iUnion_fintype hs hd (fun _ => hf.integrableOn),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [S]
  rw [(h.sector i).eval.restrict_law, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal
      (div_pos (v i).weight_pos u.weight_pos).le, ← mul_assoc, mul_div_cancel₀ _ u.weight_pos.ne',
      integral_map (h.sector i).eval.continuous_expand.measurable.aemeasurable
        (hf.aestronglyMeasurable.mono_ac (h.sector i).expand_ac)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

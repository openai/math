module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit

/-! # Almost-everywhere logic through a grouping -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
open MeasureTheory

variable {R : Arith} [GroupingEval R] {u v : R.Place} {P : u.Eval → Prop}

theorem SectorOf.ae_expand_iff (h : v.SectorOf u) :
    (∀ᵐ e ∂v.law, P (e.expand u)) ↔ (∀ᵐ d ∂u.law, d.Picks v → P d) := by
  have hv : ENNReal.ofReal (v.weight / u.weight) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos v.weight_pos u.weight_pos)).ne'
  have he := (h.eval.continuous_expand.isClosedEmbedding h.eval.expand_injective).measurableEmbedding
  change _ ↔ ∀ᵐ d ∂u.law, d ∈ {e | e.Picks v} → P d
  rw [← ae_restrict_iff' h.eval.clopen.isOpen.measurableSet, h.eval.restrict_law]
  rw [← he.ae_map_iff, ae_iff, ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero]
  simp [hv]

theorem Groups.ae_iff_expand {ι : Type} {f : ι → R.Place} (h : u.Groups f) :
    (∀ᵐ e ∂u.law, P e) ↔ ∀ i, ∀ᵐ e ∂(f i).law, P (e.expand u) := by
  have := h.finite
  simp_rw [(h.sector _).ae_expand_iff]
  rw [← ae_all_iff]
  refine Filter.eventually_congr (.of_forall fun e => ?_)
  constructor
  · exact fun he _ _ => he
  · obtain ⟨i,hi,_⟩ := h.unique_pick e
    exact fun he => he i hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ReadsPull.PullSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
import OAI.NumberTheory.Langlands.LMS.AggregateRestrictSlot

/-!
# Good sections under pullback
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ReadsPull

open scoped Ac

variable {R : Arith} [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}] [LMS.HaveSections.{0,0}]
    {v : R.Place} {A B : Row R.B} {i : Mor A.bdl.obj B.bdl.obj}
    {r : v.system B → v.system A}

lemma good (hr : ReadsPull i r) {y : v.system B} (hy : v.sections.Good y) :
    v.sections.Good (r y) := by
  apply v.sections.complete
  intro ε hε
  have hp := Real.sqrt_pos.mpr (div_pos B.dim_pos A.dim_pos)
  obtain ⟨_, _, ⟨z, rfl, rfl⟩, _, h⟩ := v.sections_generatedBy.approx hy _ (div_pos hε hp)
  obtain ⟨u, hu⟩ := hr.lat z
  refine ⟨u.pt, u.good_pt, ?_⟩
  choose f hf using fun e : v.Eval =>
    hr.exists_slot_hom e.hom e.denseRange_hom (v.sections.rep y e)
  filter_upwards [v.sections.rep_slot (hr.slot y) hf] with e he
  rw [he, u.rep_pt]
  exact ((hf e).dist_le (hr.slot_hom e.hom e.denseRange_hom z u hu)).trans
    ((le_div_iff₀' hp).mp (h e))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ReadsPull

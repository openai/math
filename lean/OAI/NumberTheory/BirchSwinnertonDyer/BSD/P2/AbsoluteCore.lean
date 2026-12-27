module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteImpl


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory

variable {F L : Level}

/-- Positivity of cell mass. -/
lemma Level.mass_pos (F : Level) (v : Place F) : 0 < F.mass v := by
  refine div_pos ?_ (by exact_mod_cast F.degree_pos)
  norm_cast
  cases v with
  | finite v => exact Module.finrank_pos
  | infinite v => exact Module.finrank_pos

namespace AbsPlace

@[simp] lemma below_res (x : AbsPlace) (h : F ≤ L) :
    Level.below h (x.res L) = x.res F := by
  exact AbsoluteImpl.below_res x h

theorem massSpec : MassSpec μ := by
  exact AbsoluteImpl.massSpec

end AbsPlace

lemma Level.finite_base (F : Level) (v : Place ℚ) :
    {w : Place F | w.below ℚ = v}.Finite := by
  exact AbsPlace.AbsoluteImpl.finite_base F v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

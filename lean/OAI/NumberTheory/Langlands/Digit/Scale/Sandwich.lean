module

public import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
# Validity of step subquotients (for ordinary predicate exactness)
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Digit.Scale

open ArithmeticGeometry.Langlands
open Filter

/-- Every step intermediate submodule gives a valid lattice. Use, for
instance, with `U` the denominators, `V` the numerators, `W` a step graph,
on a product label. Does not require checking finite generation. -/
theorem valid_step {p : ℕ} [Fact p.Prime]
    {D : ℕ → Type} [∀ i, AddCommGroup (D i)] {s : Scale} {U V W : OShell p D}
    (u : s.Valid U) (v : s.Valid V)
    (h : ∀ᶠ i in s.l, StepOn (W i) (slit p) ∧
      ∀ x ∈ slit p, U i x ≤ W i x ∧ W i x ≤ V i x) :
    s.Valid W := by
  obtain ⟨a,b,_,hu,hv⟩ := u.pair v
  refine ⟨a,b,?_⟩
  filter_upwards [hu,hv,h] with i ui vi hi
  let ia := s.n i * a
  let ib := s.n i * b
  have wb : BetweenOn ia ib (W i) (-logP p) 0 := fun x hx =>
    ⟨(ui.2 hx).1.trans (hi.2 x hx).1,(hi.2 x hx).2.trans (vi.2 hx).2⟩
  refine ⟨⟨⟨_,_,wb⟩, fun _ => W i, fun _ => hi.1, fun _ _ h => ⟨_,_,wb h⟩, ?_⟩, wb⟩
  refine Eventually.of_forall fun x => ?_
  simp only [Geometry.rank, fiber, boxGap, boxOut_self, ENNReal.toReal_zero, add_zero]
  exact tendsto_const_nhds

end OAI.NumberTheory.Langlands.Digit.Scale

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Promotion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussHigh


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Coeff

variable {A B C : Coeff}

/-- Designation condition. -/
structure Designated (i : A ⟶ B) (p : B ⟶ C) : Prop where
  split : Nonempty (Matrix.Splitting i.matrix p.matrix)
  weights : C.DRWeights 0 0 ∨ A.DRWeights 1 1
  tag : (A.IsLow ∧ B.IsLow ∧ C.IsLow) ∨ Stamp i p

variable {i : A ⟶ B} {p : B ⟶ C}

theorem Stamp.designated (h : Stamp i p) : Designated i p :=
  ⟨h.split, .inl h.kTrivial.drWeights, .inr h⟩

namespace Designated

theorem zero (h : Designated i p) : i ≫ p = 0 := by
  obtain ⟨z⟩ := h.split
  exact hom_ext z.zero

/-- Stronger disjunction. -/
theorem cases (h : Designated i p) :
    C.DRWeights 0 0 ∨ (A.DRWeights 1 1 ∧ A.IsLow ∧ B.IsLow ∧ C.IsLow) := by
  rcases h.tag with hlo|hs
  · exact h.weights.imp_right (fun ha => ⟨ha,hlo⟩)
  · exact .inl hs.kTrivial.drWeights

theorem cartier (h : Designated i p) (a : A.IsLow) (b : B.IsLow) (c : C.IsLow) :
    Designated p.cartier i.cartier where
  split := h.split.map fun z => z.transpose
  weights := h.weights.symm.imp (fun hx => hx.cartier) (fun hx => hx.cartier)
  tag := .inl ⟨c.cartier,b.cartier,a.cartier⟩

end BSD.P4.Coeff.Designated

end OAI.NumberTheory.BirchSwinnertonDyer

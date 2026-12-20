module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Navigate

/-! # Fixed-generator identities in first ambient -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR

class Catalog : Prop where
  call {E : Curve} {g} (s : Stage E g) (basic : s.Basic)
      (f : Target E g) (good : f.Allowed s.W) (fits : f.Fits s.depth s.n)
      (u : ℝ) (hu : 0 ≤ u) :
    gap (f.val s.S) (anchor u) = f.call s.W u
  halves {E : Curve} {g} {W} (f : Target E g) (good : f.Allowed W) (pos : 0 < f.width) :
    ∃ a b : Target E g, a.Allowed W ∧ b.Allowed W ∧
      a.width = f.width / 2 ∧ b.width = f.width / 2 ∧
      (∀ u, f.call W u = a.call W u + b.call W u) ∧
      ∀ s : Stage E g, s.Basic → s.W = W → f.Fits s.depth s.n →
        f.val s.S = cadd (a.val s.S) (b.val s.S)

end OAI.NumberTheory.BSD.RADCOM.Find

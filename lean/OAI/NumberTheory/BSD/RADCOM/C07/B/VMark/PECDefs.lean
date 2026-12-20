module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.PlaceDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Sound
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords

/-!
# Pencil event cuts

Generally, we get cuts in a (bundle) pencil with good properties:
lex everywhere, flat on a tail (including after specialization,
the latter for the systems with specialized detection). We bundle
these conclusions together with the most commonly used facts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {T : Tower} {W : Coh}

abbrev specQ (F : Pen T W.C) (v : W.Place) (d : ℝ) (X : HMat ℕ → W.G.Cut) :
    Pen T W.C :=
  (F.red v d).quot (F.spec v d X)

variable [W.Coords] (F : Pen T W.C) (D : Set (HMat ℕ)) (X : HMat ℕ → W.G.Cut)

/-- Pencil event cut, on a tail of the domain. -/
structure PEC : Prop where
  subset : D ⊆ F.dom
  sound : (F.over D).Sound W.Bundle
  fine : (F.over D).gen.Fine
  lex : F.gen.LexCut X
  flat : (F.over D).gen.FlatCut X
  quotient : ((F.over D).gen.quot X).Fine

/-- Additional properties after specialization. -/
structure SpecPEC (v : W.Place) (d : ℝ) : Prop where
  fine : ((F.over D).red v d).Fine
  flat : ((F.over D).red v d).FlatCut (F.spec v d X)
  quotient : ((F.over D).specQ v d X).Fine

end OAI.NumberTheory.BSD.RADCOM.Pen

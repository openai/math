module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place

/-- Specialization as a lattice in the chosen window. -/
noncomputable def panel {W : Coh} (v : W.Place) (l u : ℝ)
    (A : W.C.Ob) (X : W.G.Cut) : W.C.Ob :=
  v.latticeOf l u A (v.winSpec l u A X)

end OAI.NumberTheory.BSD.RADCOM.Coh.Place

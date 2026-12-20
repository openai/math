module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Degree of the quotient bundle (for rational cuts). -/
def qdeg (W : Coh) (A : W.C.Ob) (U : W.G.Cut) : ℝ := W.d A - W.deg A U

/-- Upward lattice modification at a place, by target in its reduction.
The increase in `qdeg` measures the dual gap from specialization to target. -/
def Place.qmod {W : Coh} (v : W.Place) (h : ℝ) (A : W.C.Ob) (U : W.C.Cut) : W.C.Ob :=
  v.shift h (v.modif h A U)

end OAI.NumberTheory.BSD.RADCOM.Coh

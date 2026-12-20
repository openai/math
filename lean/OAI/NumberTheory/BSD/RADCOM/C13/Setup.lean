module
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Rotation
public import OAI.NumberTheory.BSD.RADCOM.ST.Full
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
public import OAI.NumberTheory.BSD.RADCOM.IsoSat.Defs

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13

variable {W : Coh} [W.Here] {Ps : GoodSet} [EvalTheory] {G : QGroup}

/-- Standing assumptions beyond the usual instances. -/
structure Setup (T : Tower) (D : Coh) [D.Here] (R : Rotation (W.evalBase Ps) G) : Prop where
  good {p} : p ∈ Ps → T.E.Good p
  aux {p} : p ∈ Ps → Curve.aux.Good p
  full : G.Full
  haar : R.Haar
  trace : R.Trace T.E.tr
  sat : D.IsoSat D.place

end OAI.NumberTheory.BSD.RADCOM.C13

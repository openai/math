module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Cyl.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Sum of two cylinders on generic fibres of bundles. -/
abbrev cyl (W : Coh) (A B : W.C.Ob) : W.G.Cut → W.G.Cut → W.G.Cut :=
  (W.η.ob A).cross (W.η.ob B)

end OAI.NumberTheory.BSD.RADCOM.Coh

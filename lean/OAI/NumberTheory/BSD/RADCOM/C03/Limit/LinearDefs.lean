module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras

/-!
# Linear limits

Linearity of the bundle limit data over a field demands just
linearity of the generic comparison map. Together with linearity
of the input and output coherent categories this ensures that
bundle arrows transport linearly, too.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}

/-- Abbreviation for linearity of the generic comparison. -/
abbrev Linear (L : Ultra U W V) (K : Type*) [Field K]
    [∀ i, (W i).G.Linear K] [V.G.Linear K] :=
  L.g.Linear K

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra

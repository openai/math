module

public import OAI.NumberTheory.HeckeWeil.Interp.Common
public import OAI.NumberTheory.HeckeWeil.AR.Arith

/-!
# Common geometry type
-/

@[expose] public section

namespace OAI.NumberTheory.HeckeWeil.Interp

open AR

/-- Arithmetic geometry using all degree-one primes. -/
abbrev Geo (K : Type) [Field K] [NumberField K] := Arith.{1} (ponWt K)

end OAI.NumberTheory.HeckeWeil.Interp

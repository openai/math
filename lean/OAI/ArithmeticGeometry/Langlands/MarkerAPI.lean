module

public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs

/-!
# Marked Galois induction

An auxiliary quadratic twist preserves hom-dimensions of a prescribed
finite list on inducing to ℚ. Requires only finite ramification. The
proof uses a fresh split prime where the twist ramifies at a single
place. For the algebraic lemma see `OAI.NumberTheory.Langlands.FRep.Marker`.
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

class MarkerAPI : Prop where
  exists_marker {k F : Type} [Field k] [CharZero k] [IsAlgClosed k]
      [Field F] [NumberField F] (e : ClosureHom ℚ F)
      {s : Set (FRep k (AbsGal F))} (hs : s.Finite)
      (hr : ∀ X ∈ s, X.FinitelyRamified) :
    ∃ χ : AbsGal F →* k, IsOpen (χ.ker : Set (AbsGal F)) ∧ χ^2 = 1 ∧
      ∀ X ∈ s, ∀ Y ∈ s, ((X.twist χ).galInd e).homDim ((Y.twist χ).galInd e) = X.homDim Y

end OAI.ArithmeticGeometry.Langlands

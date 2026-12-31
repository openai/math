module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare

/-!
Price screen and wire rod in the Years dictionary.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Emission

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}

variable (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)

lemma station_scene : (x.screen U F m).scene = x.scene U F m := rfl

lemma station_rod : (x.lot U F m).rod = x.rod m := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

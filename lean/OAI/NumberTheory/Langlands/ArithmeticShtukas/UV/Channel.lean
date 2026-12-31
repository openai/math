module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Step
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Escrow

/-!
# Unary receipt movement — an open channel on a face

Same requirement also on binary (though then not all fields
need to be used).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Emission PIT Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
variable {U : UFrame I} {V : UFrame J} {b : U.Branch V}
variable [Serre.Available.{0}]

abbrev castAt (K : Career s U W) (D : Face) : Career s U W := { K with f := D }

variable (K : Career s U W) (L : Career s V Y) (k : Calendar K.years b L.years)
variable (c : Tracks W Y) (D : Face)

abbrev scene := k.harbor D K.m L.m

/-- The channel operates at `D` (career faces of K,L themselves irrelevant). -/
structure Channel : Prop where
  deep : ∃ p q code, Primed U (x := K.years) p code D K.m ∧
    Primed V (x := L.years) q code D L.m ∧ k.Match K.m L.m ∧ Mirrors k p q
  left : (castAt K D).Runs
  right : (castAt L D).Runs
  step : Stereo.Step (castAt K D) (castAt L D) (scene K L k D) c

namespace Channel

variable {K L k c D} (h : Channel K L k c D)
include h

lemma valid {t : Buoy I B.N.op} :
    t.Valid (quay K D) → (t.reindex b.base).Valid (quay L D) :=
  h.step.escapes rfl t

lemma plug : (scene K L k D).Plugged := h.step.plugged

lemma solver [Solver] (Z : Type) [GeneralizedBooleanAlgebra Z] :
    UDeep (m := K.m) (n := L.m) (Feed.lens h.plug Z) :=
  let ⟨_, _, _, a, b, m, s⟩ := h.deep
  Solver.ulens a b m s _ _

end Channel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

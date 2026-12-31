module

public import OAI.NumberTheory.Langlands.MotionContact
public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.LField.Closure
public import OAI.NumberTheory.Langlands.TimeGroup.Arch
public import OAI.NumberTheory.Langlands.FinPlace.Prime
public import OAI.NumberTheory.Langlands.GaloisConjugations

/-!
# Contact measure at Artin levels
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.NumberField

/-- Artin calibration of contact at place points. -/
class ArtinContact (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] : Prop where
  prime (x : PlacePt K) (F : GField) (v : FinPlace F) (hv : x.place F.base = v) :
    x.contactOn (GalCompact.artin K F) = v.primeLambda
  arch (x : PlacePt K) (F : GField) (v : InfinitePlace F) (hv : x.place F.base = v) :
    ∃ c : F.G, ComplexEmbedding.IsConj v.embedding c ∧
      x.contactOn (GalCompact.artin K F) = TimeGroup.archLambda c

end OAI.NumberTheory.Langlands

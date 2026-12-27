module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.EndgameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Globalize

/-!
# Transfer of depth-kernel vanishing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

open Formal

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {C : P4.Context} (D : Sheet C)

lemma Atlas.vanish_any (A : Atlas K S) (J) (z : ℤ)
    (w : Place K) (M : FRep (GalAbs w.Completion)) (N : FRep (GalS K S))
    (t : Retract M (N.res (GalS.loc S A.ref w)))
    (v : IsZero ((A.laurentC .k D J N w).homology z)) :
    IsZero ((A.anyC .k D J w M).homology z) :=
  have p : IsZero ((A.anyC .k D J w (N.res (GalS.loc S A.ref w))).homology z) :=
    IsZero.of_mono (homologyMap (A.toAnyC .k D J N w).inv z) v
  IsZero.of_mono (t.map (A.anyFunctorC .k D J w ⋙ homologyFunctor _ _ z)).i p

lemma vanish_rational : (rational S).KVanishing D := by
  intro J live _ w M z hz
  obtain ⟨T, _, _, _, N, ⟨t⟩, _⟩ := globalize S (rational S).ref w M
  exact (rational T).vanish_any D J z w M N t
    (rational_depth_zero D live N w z hz)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

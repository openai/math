module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.P3RangeReach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.FormalRangeShapiro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.EndgameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Station.Stable


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K]
    {J : Finset ℝ}

namespace Atlas

variable (A : Atlas K S) (D : Sheet C) (J : Finset ℝ)

abbrev anyNatF (w : Place K) (i : ℤ) :
    FRep.incl _ ⋙ CRep.HFunctor ℤ _ i ⋙ D.PWC .f ⟶
      A.anyFunctorC .f D J w ⋙ HomologicalComplex.homologyFunctor _ _ i :=
  ⟨fun N => A.anyAlphaC .f D J w N i, fun _ _ f => (A.anyAlpha_naturalityC .f D J w f i).symm⟩

end Atlas

def formalReach (D : Sheet C) : Reach C where
  Reached A J w M a := Attains a (A.anyAlphaC .f D J w M)
  retract A J w M _ a t b :=
    (Pieces.retract t b (P := fun M => Attains a (A.anyAlphaC .f D J w M))).attains
      (A.anyNatF D J w) a (fun _ p => p)
  down A J w M a L sub live ha b := by
    rw [← funext (A.anyAlpha_omitC .f D sub w M)]
    exact b.comp ⟨fun i hi => (A.anyL w M).isIso_omitC .f D sub live i (by omega),
      fun i hi => (A.anyL w M).mono_omitC .f D sub live i (by omega)⟩
  rat _ _ _ _ _ _ b := b
  geo _ _ _ _ _ _ _ _ _ b := b
  transfer i h r J w N a room b := by
    replace b := ((rational _).attains_laurent_iffF ..).mpr b
    have := room.le
    refine ((geographic i h r).attains_laurent_iffF ..).mp (.mk' (fun z l => ?_) ?_)
    · exact (geographic.transfer_laurentC i h r N .f D J room.live z (by omega) w).2 (b.iso z l)
    · exact (geographic.transfer_laurentC i h r N .f D J room.live a (by omega) w).1 (b.mono a le_rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

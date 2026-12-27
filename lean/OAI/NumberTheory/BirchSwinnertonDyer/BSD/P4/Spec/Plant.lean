module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Plant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Menu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.StarsView

/-! # The analytic systems and paired complexes, for the common machine -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec.Ports
open scoped ENNReal

namespace BSD.P4.Spec
open Depth P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


open P3 OpenPort
open BSDSpec.Laurent

section

variable {P : Plaza} {L : Alphabet P} {C : Board L ℂ}

/-- Combination of a system and a paired functor. -/
abbrev plantOf (D : Dock C) {S : Finset Nat.Primes}
    (F : Entries S ⥤ Test ⥤ D.Obj) [F.Additive]
    (A : Entries S ⥤ Paired.Pair D.Obj ℤ) [A.Additive] :
    Plant menu S D where
  system := F
  star X Y f := Relative.act F X Y f
  ambient X := promote D (A.obj X)
  lane X Y f n := (Relative.act A X Y f).f n
  mask X _f h := promote D ((A.obj X).mask _ (Relative.act_sq A X h))

end

/-- The plant in our machine. -/
abbrev plant (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    Plant menu S (dock B.toContext) :=
  plantOf _ (starsView B S hs) (analytic B S hs)

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer

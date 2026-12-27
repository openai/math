module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Halyard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.HalyardProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Access
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
open _root_.CategoryTheory CategoryTheory Depth P3.Vol P3.Paired FlagBan OpenPort

variable {B : Basin} (d : Datum B) (F : Fleet B)

namespace InkPM

abbrev outside (c : Cove B) (a : c.Test) :=
  c.pmYs ⋙ Pond.evaluation _ _ _ a

abbrev layer (c : Cove B) (a : c.Test) : Entries c.S ⥤ InkPM B.toContext where
  obj x := star c x a
  map f := sliceCoeff c f a
  map_id x := hom_ext ((outside c a).map_id x)
  map_comp f g := hom_ext ((outside c a).map_comp f g)

instance (c : Cove B) (a : c.Test) : (layer c a).Additive where
  map_add := hom_ext (outside c a).map_add

variable {C : Type*} [Category* C] [Preadditive C]
    (J : InkPM B.toContext ⥤ C) [J.Additive]

lemma strung : (muster F J).Strung where
  id x a := (layer F.cove (a.rename F.route) ⋙ J).map_id x
  comp f g a := (layer F.cove (a.rename F.route) ⋙ J).map_comp f g
  add _ _ a := (layer F.cove (a.rename F.route) ⋙ J).map_add
  split f g h a := (slice_delivery F.cove f g h (a.rename F.route)).map (·.map J)

end InkPM

public theorem inkHalyard (S : Finset Nat.Primes) (hs : Guarded S)
    {D : Type*} [Category* D] [Abelian D]
    (H : EntCat (Ban ℂ B.R.P.up) ⥤ D) [H.Additive] :
    Halyard (analyticY d S hs) H := by
  unfold analyticY analyticYAdd
  rw [analyticLiftAdd_eq]
  let F := shortFleet B S hs
  change Halyard (((InkPM.archive F ⋙ Pair.mapFunctor ℤ (InkPM.flags d)) ⋙
    Pair.mapFunctor ℤ (lamp _)) ⋙ Pair.mapFunctor ℤ (entQ ℂ _)) H
  rewrite [regroup _ _ _ _ rfl, regroup _ _ _ _ rfl]
  apply (InkPM.muster F _).halyard H narrow_domain (narrow_le _)
  exact InkPM.strung ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant

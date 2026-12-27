module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Halyard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.HalyardProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.CompareProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Delivery

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Depth P3.Vol

variable {B : Basin} (F : Fleet B)

abbrev strands (a : Slice.Test (Rope.short F.P)) :=
  F.cove.pmYs ⋙ Pond.evaluation _ _ _ (a.rename F.route) ⋙ beam _

lemma strung : F.muster.Strung where
  id x a := (strands F a).map_id x
  comp f g a := (strands F a).map_comp f g
  add _ _ a := (strands F a).map_add
  split f g d a := (F.cove.delivery_star f g d (a.rename F.route)).map (·.map (beam _))

public theorem fleetHalyard (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S)
    {D : Type*} [Category* D] [Abelian D]
    (H : EntCat (Ban ℂ B.R.P.up) ⥤ D) [H.Additive] :
    Halyard (analytic B S hs) H := by
  unfold analytic
  rw [analyticAdd_eq]
  let F := shortFleet B S hs
  exact F.muster.halyard H narrow_domain (narrow_le _) (strung F)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

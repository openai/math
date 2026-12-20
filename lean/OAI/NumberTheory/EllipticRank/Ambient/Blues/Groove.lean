module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Wash
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Headliner

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open DeskTheory
namespace Production.Panel
variable {P : Production} {S : P.Shape} (F : P.Panel S)
  {B : P.Shape} (x : P.Ore B)

variable [PrismAPI]

lemma groove {k g s u v A}
    (m : Projects x (F.lot k) g)
    (stamp : (Flyer.single P.toScenery s u v A).Print (P.item k).sku P.tix)
    (cover : P.Curtained)
    {d} (ready : P.Attends x d) :
    F.dye x ((F.spool (.inr 0)).comp g) -
      F.belt A (F.dye x ((F.spool (.inl 0)).comp g)) ∈ F.wash d s := by
  intro j
  obtain ⟨i,r,h,y,b⟩ := F.active m stamp cover j
  let l := Flyer.single P.toScenery s u v A
  convert (P.shade s).carry y.flicker ((ready i).comp (fun a => l.flicker (r a))) using 1
  funext t
  simp only [dye,belt,Pi.sub_apply,b]
  exact (y.linear 0 (fun _ n => ite_eq_right n) _).symm

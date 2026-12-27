module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSpace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.GridMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.GmUnit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace Biext
variable {R : Type} [CommRing R] {G H : GS R} (P : Biext G H)

@[instance_reducible]
def hadd : Sch.fiberProd P.snd P.snd ⟶ P.space where
  app f x := (P.obj f).h.add x.val.1 x.val.2
  naturality i e x := (P.map_h i e x.property).symm

@[instance_reducible]
def hzero : H.space ⟶ P.space where
  app f := (P.obj f).h.zero
  naturality i e x := (P.map_h_zero i e x).symm

@[instance_reducible]
def hneg : P.space ⟶ P.space where
  app f := (P.obj f).h.neg
  naturality i e x := (P.map_h_neg i e x).symm

@[instance_reducible]
def hmul (n : ℤ) : P.space ⟶ P.space where
  app f := (P.obj f).h.mul n
  naturality i e x := (P.map_h_mul i e n x).symm

@[instance_reducible]
def vadd : Sch.fiberProd P.fst P.fst ⟶ P.space where
  app f x := (P.obj f).v.add x.val.1 x.val.2
  naturality i e x := (P.map_v i e x.property).symm

@[instance_reducible]
def vzero : G.space ⟶ P.space where
  app f := (P.obj f).v.zero
  naturality i e x := (P.map_v_zero i e x).symm

@[instance_reducible]
def vneg : P.space ⟶ P.space where
  app f := (P.obj f).v.neg
  naturality i e x := (P.map_v_neg i e x).symm

@[instance_reducible]
def vmul (n : ℤ) : P.space ⟶ P.space where
  app f := (P.obj f).v.mul n
  naturality i e x := (P.map_v_mul i e n x).symm

instance {S : Type} [CommRing S] (f : R →+* S) : MulAction Sˣ (P.space.pt f) :=
  (P.obj f).action

@[instance_reducible]
def action : (GS.Gm R).space.prod P.space ⟶ P.space where
  app f x := (GS.Gm.unit (a:=f)) x.1 • x.2
  naturality {_ _} _ _ {f _} i e x := (P.map_smul i e ((GS.Gm.unit (a:=f)) x.1) x.2).symm

@[instance_reducible]
def ratio : Sch.fiberProd P.proj P.proj ⟶ (GS.Gm R).space where
  app f x := (GS.Gm.unit (a:=f)).symm ((P.obj f).ratio x.val.1 x.val.2)
  naturality {_ _} _ _ {_ f} i e x := (GS.Gm.unit (a:=f)).injective
    (P.map_ratio i e (congrArg Prod.fst x.property) (congrArg Prod.snd x.property)).symm

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

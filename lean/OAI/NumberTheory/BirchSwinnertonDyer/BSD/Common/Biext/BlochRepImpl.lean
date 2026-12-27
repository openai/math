module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BlochRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSpace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext

open CategoryTheory
set_option autoImplicit false

variable {R : Type} [CommRing R] {G H : GS R} {ι : Type} [Finite ι]
  (P : Biext G H) (q : ι → H.pts R)

namespace Rep

/-- Tuple of the pairs (x,q j). -/
def pairs : G.space ⟶ Sch.pi (fun _ : ι => G.space.prod H.space) where
  app f x j := (x, H.map f rfl (q j))
  naturality _ h _ := funext fun _ => Prod.ext rfl (H.map_map_eq h _).symm

def proj : Sch.pi (fun _ : ι => P.space) ⟶ Sch.pi (fun _ : ι => G.space.prod H.space) :=
  Sch.piLift fun j => Sch.piπ _ j ≫ P.proj

abbrev model := Sch.fiberProd (pairs q) (proj P)

def equiv {S : Type} [CommRing S] (f : R →+* S) :
    P.BlochPt q f ≃ (model P q).pt f where
  toFun x := ⟨(x.base,x.frame),funext fun j => Prod.ext (x.fst j).symm (x.snd j).symm⟩
  invFun z := ⟨z.1.1,z.1.2,
    fun j => congrArg Prod.fst (congrFun z.2.symm j),
    fun j => congrArg Prod.snd (congrFun z.2.symm j)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Rep

theorem blochRepresentable_impl : P.BlochRepresentable q :=
  ⟨Sch.modelVia (Rep.model P q) (Rep.equiv P q) (fun _ _ _ => rfl)⟩

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

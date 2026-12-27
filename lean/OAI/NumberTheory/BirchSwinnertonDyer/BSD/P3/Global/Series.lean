module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.System


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P3.Global

universe r

open SharedCat

variable {I : Type} {R : Type r} [Ring R] (σ : Supports I R)
  {C : Type*} [Category* C]

structure Series where
  K (B : Block I) : CochainComplex (Mat (σ.R B.s)) ℤ
  lo : Block I → ℤ
  below (B : Block I) (j : ℤ) (h : j < lo B) : IsEmpty ((K B).X j)
  trans (A B : Block I) (h : Disjoint A.s B.s) :
    (σ.extend Set.subset_union_left).obj (K A) ⟶
      (σ.extend Set.subset_union_right).obj (K B)

namespace Series

variable {σ} (S : Series σ) [Abelian C]

def Positive : Prop := ∀ b, 0 ≤ S.lo b

@[instance_reducible]
def eval (B : Block I) : RObj (σ.R B.s) C ⥤ CochainComplex C ℤ where
  obj X := (X.eval.mapHomologicalComplex _).obj (S.K B)
  map f := ((RObj.evalMap f).mapHomologicalComplex _).app (S.K B)

@[instance_reducible]
def H (B : Block I) (j : ℤ) : RObj (σ.R B.s) C ⥤ C :=
  S.eval B ⋙ HomologicalComplex.homologyFunctor _ _ j

abbrev hw (W : RObj R C) (B : Block I) (j : ℤ) :=
  (S.H B j).obj (σ.on B.s W)

def transfer (A B : Block I) (h : Disjoint A.s B.s) (X : RObj (σ.R (A.s ∪ B.s)) C) :
    (S.eval A).obj (σ.res X Set.subset_union_left) ⟶
      (S.eval B).obj (σ.res X Set.subset_union_right) :=
  (X.eval.mapHomologicalComplex _).map (S.trans A B h)

variable (C) in
/-- Compatibility on cohomology for disjoint pairs
(not necessarily via the comparison maps). -/
class Bond : Prop where
  relate (A B : Block I) (h : Disjoint A.s B.s) (j : ℤ) :
    Nonempty
      (RObj.restrict (σ.incl Set.subset_union_left) ⋙ S.H (C := C) A j ≅
       RObj.restrict (σ.incl Set.subset_union_right) ⋙ S.H B j)

/-- Comparison along a link. -/
def linkH {X A Y : Block I} {M : σ.Mod X.s} {L : σ.Mod Y.s}
    (l : σ.Link X A Y M L) (h : Disjoint X.s Y.s) (j : ℤ) :
    (S.H X j).obj M ⟶ (S.H Y j).obj L :=
  let N := σ.res l.N (Set.union_subset_union_left Y.s Set.subset_union_left)
  (S.H X j).map l.f ≫
    HomologicalComplex.homologyMap (S.transfer X Y h N) j ≫ (S.H Y j).map l.g

end Series

namespace System

variable {σ} (S : System σ) [Abelian C]

@[instance_reducible]
def series : Series σ where
  K := S.K
  lo _ := 0
  below := S.below
  trans a b h := (S.trans a b h).hom

lemma positive : S.series.Positive := fun _ => le_rfl

instance : S.series.Bond C where
  relate a b h j := ⟨NatIso.ofComponents (S.transferH a b h j) fun f => by
    have e := congrArg (HomologicalComplex.homologyFunctor _ _ j).map
      (S.transfer_natural a b h f)
    rw [Functor.map_comp,Functor.map_comp] at e
    exact e.symm⟩

end System

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer

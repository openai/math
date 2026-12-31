module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf

/-!
# Component bookkeeping for complexes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

open CategoryTheory.Langlands

open Page

abbrev grade : Page → Bool
| left | right => false
| both => true

structure Lens {C : Ac} (X : Arrow C) where
  obj : Page → C
  leg : ∀ r, Mor (shape.eval (grade r) X) (obj r)

namespace Lens

open Page Lens

variable {C D : Ac} {X Y Z : Arrow C}
  {x : Lens X} {y : Lens Y} {z : Lens Z}
  {f : Mor X Y} {a : ∀ r, Mor (x.obj r) (y.obj r)}

def Via (x : Lens X) (y : Lens Y) (f : Mor X Y) (a : ∀ r, Mor (x.obj r) (y.obj r)) :=
  ∀ r, (shape.eval (grade r)).map f ≫ₐ y.leg r = x.leg r ≫ₐ a r

def Detects (y : Lens Y) : Prop :=
  ∀ {X} (f g : Mor X Y), (∀ r, (shape.eval (grade r)).map f ≫ₐ y.leg r =
    (shape.eval (grade r)).map g ≫ₐ y.leg r) → f = g

theorem Detects.eq (h : Detects y) {g b} (hf : x.Via y f a) (hg : x.Via y g b)
    (hab : ∀ r, a r = b r) : f = g :=
  h f g (fun r => by rw [hf r,hg r,hab])

theorem id (x : Lens X) : x.Via x (aid X) (fun _ => aid _) :=
  fun _ => by simp


theorem Via.seq {g b} (hf : x.Via y f a) (hg : y.Via z g b) :
    x.Via z (f ≫ₐ g) (fun r => a r ≫ₐ b r) :=
  fun r => by rw [AF.map_seq,Mor.seq_assoc,hg r,← Mor.seq_assoc,hf r,Mor.seq_assoc]

@[instance_reducible]
def map (F : AF C D) (x : Lens X) : Lens (Arrow.map F X) :=
  ⟨fun r => F (x.obj r),fun r => F.map (x.leg r)⟩

theorem Via.map (F : AF C D) (hf : x.Via y f a) :
    (x.map F).Via (y.map F) ((Arrow.map F).map f) (fun r => F.map (a r)) :=
  fun r => (F.map_seq _ _).symm.trans <| (congrArg F.map (hf r)).trans (F.map_seq _ _)

variable [Tensor C] [Tensor D]

@[instance_reducible]
def tensor (x : Lens X) (y : Lens Y) : Lens (X ⊗ₒ Y) :=
  ⟨fun r => x.obj r ⊗ₒ y.obj r,fun r => x.leg r ⊗ₐ y.leg r⟩

theorem Via.tensor {X' Y' : Arrow C} {x' : Lens X'} {y' : Lens Y'} {f' a'}
    (hf : x.Via y f a) (hf' : x'.Via y' f' a') :
    (x.tensor x').Via (y.tensor y') (f ⊗ₐ f') (fun r => a r ⊗ₐ a' r) :=
  fun r => by
    change (_ ⊗ₐ _) ≫ₐ (_ ⊗ₐ _) = (_ ⊗ₐ _) ≫ₐ _
    rw [tMap_seq_tMap,tMap_seq_tMap,hf r,hf' r]


theorem assoc (x : Lens X) (y : Lens Y) (z : Lens Z) :
    ((x.tensor y).tensor z).Via (x.tensor (y.tensor z)) (tAssoc X Y Z).hom
      (fun _ => (tAssoc _ _ _).hom) :=
  fun r => (tAssoc_nat (x.leg r) (y.leg r) (z.leg r)).symm

@[instance_reducible]
def one (C : Ac) [Tensor C] : Lens (tUnit (Arrow C)) :=
  ⟨fun _ => tUnit C,fun _ => aid _⟩

theorem unit (x : Lens X) :
    (x.tensor (one C)).Via x (tRUnit X).hom (fun _ => (tRUnit _).hom) :=
  fun r => (tRUnit_nat (x.leg r)).symm

theorem mul (F : TFun C D) (x : Lens X) (y : Lens Y) :
    ((x.map F.toAF).tensor (y.map F.toAF)).Via ((x.tensor y).map F.toAF)
      ((shape.mapT F).mul X Y).hom (fun _ => (F.mul _ _).hom) :=
  fun r => (F.mul_nat (x.leg r) (y.leg r)).symm

end Lens
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

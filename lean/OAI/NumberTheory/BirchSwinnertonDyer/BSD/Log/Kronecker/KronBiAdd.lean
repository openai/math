module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relabel

/-!
# Kronecker external product has the biadditive interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Log.Kronecker
open SharedCat Proj

variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)] {A B C D E T : Control R}

variable (K : Kronecker A B C)

/-- Kronecker external product. -/
@[instance_reducible]
def biAdd : BiAdd (Proj A) (Proj B) (Proj C) where
  obj := K.obj
  map := K.map
  map_id _ _ := K.map_id
  map_comp := K.map_comp
  map_add₁ := K.map_add₁
  map_add₂ := K.map_add₂


theorem biAdd_obj (X : Proj A) (Y : Proj B) : K.biAdd.obj X Y = K.obj X Y := rfl

theorem biAdd_map {X X' : Proj A} {Y Y' : Proj B} (f : X ⟶ X') (g : Y ⟶ Y') :
    K.biAdd.map f g = K.map f g := rfl

theorem biAdd_toFunctor : K.biAdd.toFunctor = K.functor := rfl

/-- Associativity. -/
@[instance_reducible]
def biAssoc (L : Kronecker B D E) (M : Kronecker C D T) (N : Kronecker A E T) :
    K.biAdd.Assoc L.biAdd M.biAdd N.biAdd where
  app x y z := (K.assoc M L N x y z).iso
  naturality := K.assoc_natural M L N

/-- Exchange (orientation of `BiAdd.Compare`: app points flipped to original). -/
@[instance_reducible]
def biSwap (L : Kronecker B A C) : K.biAdd.Compare L.biAdd.flip (𝟭 _) (𝟭 _) (𝟭 _) where
  app x y := (L.braid K y x).iso
  naturality f g := L.braid_natural K g f

/-- Right unit. -/
@[instance_reducible]
def biRUnit (r : Reindex A (fun i => i) C) : K.biAdd.right (one B) ≅ r.functor :=
  NatIso.ofComponents (fun X => (K.runit r X).iso) (fun f => K.runit_natural r f)

/-- Left unit. -/
@[instance_reducible]
def biLUnit (r : Reindex B (fun i => i) C) : K.biAdd.left (one A) ≅ r.functor :=
  NatIso.ofComponents (fun Y => (K.lunit r Y).iso) (fun f => K.lunit_natural r f)


variable {J : Type*} {f : J → I} {A' B' C' : Control (fun j => R (f j))}

/-- Kronecker products compatible with reindexing, including passing
to larger supports. -/
@[instance_reducible]
def biReindex (L : Kronecker A' B' C') (r : Reindex A f A') (s : Reindex B f B')
    (t : Reindex C f C') :
    K.biAdd.Compare L.biAdd r.functor s.functor t.functor where
  app _ _ := Iso.refl _
  naturality g h := by
    have := ((Category.id_comp _).trans (K.reindex_map L r s t g h)).trans
      (Category.comp_id _).symm
    exact this.symm

end BSD.Log.Kronecker

end OAI.NumberTheory.BirchSwinnertonDyer

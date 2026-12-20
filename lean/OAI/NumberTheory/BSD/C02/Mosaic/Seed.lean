module

public import OAI.NumberTheory.BSD.C02.Mosaic.Cover
public import OAI.NumberTheory.BSD.Cat.Gen.Tensor

/-!
# The shape tensor seed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

namespace Shape

open Inc

@[implicit_reducible]
def seed (F : Frame) : ShaFiniteness.AddSeed.{1,1} where
  Obj := Shape F
  nonempty := ⟨unit F⟩
  Hom := Hom
  id := identity
  comp g f := seq f g
  prod := Shape.sum
  fst x y := (inl x y).pr
  snd x y := (inr x y).pr
  inl x y := (inl x y).hom
  inr x y := (inr x y).hom
  id_comp := seq_id
  comp_id := id_seq
  assoc h g f := (seq_assoc f g h).symm
  add_comp _ _ _ := map_add _ _ _
  comp_add _ _ _ := by rw [map_add,LinearMap.add_apply]
  fst_inl x y := (inl x y).hom_pr
  fst_inr x y := (inr x y).disjoint (inl x y) (fun _ _ h => by cases h)
  snd_inl x y := (inl x y).disjoint (inr x y) (fun _ _ h => by cases h)
  snd_inr x y := (inr x y).hom_pr
  total := total

variable {F : Frame} {x y : Shape F}

def Inc.iso (e : Inc x y) (h : e.Onto) : (seed F).Iso x y where
  hom := e.hom
  inv := e.pr
  hom_inv := e.pr_hom h
  inv_hom := e.hom_pr

instance : (seed F).Tensor where
  obj := Shape.box
  unit := unit F
  map f g := cross f g
  assoc x y z := (assoc x y z).iso (assoc_surj x y z)
  braid x y := (braid x y).iso (braid_surj x y)
  unitLeft x := (leftUnit x).iso (leftUnit_surj x)
  unitRight x := (rightUnit x).iso (rightUnit_surj x)
  map_id := cross_identity
  map_comp _ _ _ _ := cross_seq ..
  add_map _ _ _ := by rw [map_add,LinearMap.add_apply]
  map_add _ _ _ := map_add _ _ _
  assoc_nat := assoc_nat
  braid_nat := braid_nat
  unitLeft_nat := left_natural
  unitRight_nat := right_natural
  pentagon x y z w := by
    have h := congrArg Inc.hom (Inc.pentagon x y z w).symm
    simp only [hom_trans, hom_box, hom_id, ← seq_assoc] at h
    exact h
  triangle x y := by
    have h := congrArg Inc.hom (Inc.triangle x y)
    simp only [hom_trans, hom_box, hom_id] at h
    exact h
  symmetry x y := by
    have h := congrArg Inc.hom (braid_braid x y)
    simp only [hom_trans, hom_id] at h
    exact h
  hexagon x y z := by
    have h := congrArg Inc.hom (Inc.hexagon x y z)
    simp only [hom_trans, hom_box, hom_id, ← seq_assoc] at h
    exact h

/-- Arrow between arrays given by a rational matrix (rows indexed by outputs). -/
def rational {I J : Slots} (a : Atom F) (M : Matrix J I ℚ) :
    Hom (array I a) (array J a) :=
  ∑ i : I, ∑ j : J, M j i • elementary i j (Atom.Move.refl a)

end Shape
end OAI.NumberTheory.BSD.C02.Mosaic

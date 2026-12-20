module

public import OAI.NumberTheory.BSD.Cat.SeedPair
public import OAI.NumberTheory.BSD.Cat.Gen.Tensor
public import OAI.NumberTheory.BSD.Cat.Exact
public import OAI.NumberTheory.BSD.C09.Chart.Prod
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

/-!
# Structural isomorphisms of seeds and model comparison

* Image of biproduct symmetries and shears.
* Distributivity in a tensor seed and its image.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.AddSeed

/-! ## Biproducts -/

variable {S : AddSeed} {G : Stage}

namespace Model
open Stage

variable (m : S.Model G)

theorem mapIso_prodComm (x y : S.Obj) :
    m.mapIso (S.prodComm x y) =
      (m.prodIso x y).trans ((Obj.prodComm _ _).trans (m.prodIso y x).symm) := by
  refine Obj.Iso.ext fun p => (m.prodIso y x).injective ?_
  simp only [Obj.Iso.trans_apply, Obj.Iso.apply_symm_apply, m.mapIso_apply]
  rw [S.prodComm_hom, m.prodIso_map_pair]
  rfl

theorem mapIso_prodAssoc (x y z : S.Obj) :
    m.mapIso (S.prodAssoc x y z) =
      ((m.prodIso (S.prod x y) z).trans <|
        ((m.prodIso x y).prod (.refl _)).trans <|
        (Obj.prodAssoc _ _ _).trans <|
        ((Obj.Iso.refl _).prod (m.prodIso y z).symm).trans <|
        (m.prodIso x (S.prod y z)).symm) := by
  refine Obj.Iso.ext fun p => (m.prodIso x (S.prod y z)).injective ?_
  simp only [Obj.Iso.trans_apply, Obj.Iso.apply_symm_apply, m.mapIso_apply]
  rw [S.prodAssoc_hom, m.prodIso_map_pair, Obj.Iso.prod_apply]
  congr 1
  · rw [m.map_comp]
    rfl
  · apply (m.prodIso y z).injective
    rw [Obj.Iso.apply_symm_apply, m.prodIso_map_pair, m.map_comp]
    rfl

theorem mapIso_shear_apply {x y : S.Obj} (f : x ⟶ₚ y) (p : m.obj (S.prod x y)) :
    m.prodIso x y (m.mapIso (S.shear f) p) =
      ((m.prodIso x y p).1, m.map f (m.prodIso x y p).1 + (m.prodIso x y p).2) := by
  rw [m.mapIso_apply, S.shear_hom, m.prodIso_map_pair, m.map_add, m.map_comp]
  rfl

end Model

/-! ## Distributivity -/

variable (S) [S.Tensor]

def distL (x y z : S.Obj) : x ⊗ₚ S.prod y z ≅ₚ S.prod (x ⊗ₚ y) (x ⊗ₚ z) :=
  (S.tensLeft x).prodIso y z

def distR (x y z : S.Obj) : S.prod x y ⊗ₚ z ≅ₚ S.prod (x ⊗ₚ z) (y ⊗ₚ z) :=
  (S.tensRight z).prodIso x y

theorem distL_hom (x y z : S.Obj) :
    (S.distL x y z).hom = S.pair (S.id x ⊗ₘₚ S.fst y z) (S.id x ⊗ₘₚ S.snd y z) := rfl

theorem distR_hom (x y z : S.Obj) :
    (S.distR x y z).hom = S.pair (S.fst x y ⊗ₘₚ S.id z) (S.snd x y ⊗ₘₚ S.id z) := rfl

namespace Model
open Stage

variable {S} [G.Tensor] (m : S.Model G) [m.Monoidal]

private theorem through_tensor {x y x' y' : S.Obj}
    {A B : G.Obj} (i : m.obj x ≅ₒ A) (j : m.obj y ≅ₒ B)
    (a : A ⟶ₒ m.obj x') (b : B ⟶ₒ m.obj y') (f : x ⟶ₚ x') (g : y ⟶ₚ y')
    (ha : a ∘ₒ i.hom = m.map f) (hb : b ∘ₒ j.hom = m.map g)
    (p : m.obj (x ⊗ₚ y)) :
    m.map (f ⊗ₘₚ g) p =
      (m.tensIso x' y').symm ((a ⊗ₕ b) (i.tens j (m.tensIso x y p))) := by
  apply (m.tensIso x' y').injective
  rw [Obj.Iso.apply_symm_apply]
  change ((m.tensIso x' y').hom ∘ₒ m.map (f ⊗ₘₚ g)) p = _
  rw [m.tensIso_nat, ← ha, ← hb, Obj.Hom.tens_comp]
  rfl

theorem mapIso_distL (x y z : S.Obj) :
    m.mapIso (S.distL x y z) =
      ((m.tensIso x (S.prod y z)).trans <|
       ((Obj.Iso.refl _).tens (m.prodIso y z)).trans <|
       ((m.obj x).tensLeft.prodIso (m.obj y) (m.obj z)).trans <|
       ((m.tensIso x y).symm.prod (m.tensIso x z).symm).trans <|
       (m.prodIso (x ⊗ₚ y) (x ⊗ₚ z)).symm) := by
  refine Obj.Iso.ext fun p => (m.prodIso (x ⊗ₚ y) (x ⊗ₚ z)).injective ?_
  simp only [Obj.Iso.trans_apply, Obj.Iso.apply_symm_apply, m.mapIso_apply]
  rw [S.distL_hom, m.prodIso_map_pair, Obj.Iso.prod_apply]
  congr 1
  · exact through_tensor m (.refl _) (m.prodIso y z) (m.obj x).id (Obj.fst ..)
      (S.id x) (S.fst y z) (m.map_id x).symm rfl p
  · exact through_tensor m (.refl _) (m.prodIso y z) (m.obj x).id (Obj.snd ..)
      (S.id x) (S.snd y z) (m.map_id x).symm rfl p

theorem mapIso_distR (x y z : S.Obj) :
    m.mapIso (S.distR x y z) =
      ((m.tensIso (S.prod x y) z).trans <|
       ((m.prodIso x y).tens (.refl _)).trans <|
       ((m.obj z).tensRight.prodIso (m.obj x) (m.obj y)).trans <|
       ((m.tensIso x z).symm.prod (m.tensIso y z).symm).trans <|
       (m.prodIso (x ⊗ₚ z) (y ⊗ₚ z)).symm) := by
  refine Obj.Iso.ext fun p => (m.prodIso (x ⊗ₚ z) (y ⊗ₚ z)).injective ?_
  simp only [Obj.Iso.trans_apply, Obj.Iso.apply_symm_apply, m.mapIso_apply]
  rw [S.distR_hom, m.prodIso_map_pair, Obj.Iso.prod_apply]
  congr 1
  · exact through_tensor m (m.prodIso x y) (.refl _) (Obj.fst ..) (m.obj z).id
      (S.fst x y) (S.id z) rfl (m.map_id z).symm p
  · exact through_tensor m (m.prodIso x y) (.refl _) (Obj.snd ..) (m.obj z).id
      (S.snd x y) (S.id z) rfl (m.map_id z).symm p

end Model
end OAI.NumberTheory.ShaFiniteness.AddSeed

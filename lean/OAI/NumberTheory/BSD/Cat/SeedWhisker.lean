module

public import OAI.NumberTheory.BSD.Cat.Gen.Tensor
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Whiskering generic isomorphisms of evaluated expressions

One has expressions with structural isomorphisms and their evaluation in a stage.
Transport tensor products of maps between their evaluations back to the evaluations
of the product expressions. The evaluated structural isomorphisms for tensor
are natural even with respect to these extra maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model
open Stage

variable {S : AddSeed} [S.Tensor] {G : Stage} [G.Tensor] (m : S.Model G) [m.Monoidal]
variable {x x' x'' y y' y'' z z' : S.Obj}

/-- Tensor of generic arrows in evaluated coordinates. -/
def tensMap (f : m.obj x ⟶ₒ m.obj x') (g : m.obj y ⟶ₒ m.obj y') :
    m.obj (x ⊗ₚ y) ⟶ₒ m.obj (x' ⊗ₚ y') :=
  (m.tensIso x' y').symm.hom ∘ₒ f ⊗ₕ g ∘ₒ (m.tensIso x y).hom

/-- Tensor of generic isomorphisms in evaluated coordinates. -/
def tensMapIso (f : m.obj x ≅ₒ m.obj x') (g : m.obj y ≅ₒ m.obj y') :
    m.obj (x ⊗ₚ y) ≅ₒ m.obj (x' ⊗ₚ y') :=
  (m.tensIso x y).trans ((f.tens g).trans (m.tensIso x' y').symm)

theorem tensMapIso_hom (f : m.obj x ≅ₒ m.obj x') (g : m.obj y ≅ₒ m.obj y') :
    (m.tensMapIso f g).hom = m.tensMap f.hom g.hom := rfl

/-! ## Coherence -/

section aux
variable {C : Stage} {A B A' B' : C.Obj}

/-- Square with vertical isomorphisms `i, j`. -/
private def Sqa (i : A ≅ₒ A') (j : B ≅ₒ B') (f : A ⟶ₒ B) (g : A' ⟶ₒ B') : Prop :=
  j.hom ∘ₒ f = g ∘ₒ i.hom

variable {i : A ≅ₒ A'} {j : B ≅ₒ B'} {f : A ⟶ₒ B} {g : A' ⟶ₒ B'}

private theorem Sqa.uniq (h : Sqa i j f g) {f' : A ⟶ₒ B} (h' : Sqa i j f' g) : f = f' :=
  (Obj.Hom.cancel_left j.bijective.1).mp (Eq.trans h (Eq.symm h'))

private theorem Sqa.pull (i : A ≅ₒ A') (j : B ≅ₒ B') (g : A' ⟶ₒ B') :
    Sqa i j (j.symm.hom ∘ₒ g ∘ₒ i.hom) g := by
  rw [Sqa, ← Obj.Hom.assoc, Obj.Iso.hom_symm_comp, Obj.Hom.id_comp]

private theorem Sqa.refl (f : A ⟶ₒ B) :
    Sqa (.refl _) (.refl _) f f := rfl

private theorem Sqa.id (i : A ≅ₒ A') :
    Sqa i i A.id A'.id := rfl

private theorem Sqa.comp {D D' : C.Obj} {k : D ≅ₒ D'} {f' : B ⟶ₒ D} {g' : B' ⟶ₒ D'}
    (h' : Sqa j k f' g') (h : Sqa i j f g) : Sqa i k (f' ∘ₒ f) (g' ∘ₒ g) := by
  unfold Sqa at *
  rw [← Obj.Hom.assoc, h', Obj.Hom.assoc, h, Obj.Hom.assoc]

private theorem Sqa.trans {D D' : C.Obj} {i' : A' ≅ₒ D} {j' : B' ≅ₒ D'} {k : D ⟶ₒ D'}
    (h : Sqa i j f g) (h' : Sqa i' j' g k) : Sqa (i.trans i') (j.trans j') f k := by
  unfold Sqa at *
  rw [Obj.Iso.trans_hom, Obj.Iso.trans_hom, Obj.Hom.assoc, h, ← Obj.Hom.assoc, h', Obj.Hom.assoc]

private theorem Sqa.tens [C.Tensor] {D D' E E' : C.Obj}
    {i' : D ≅ₒ D'} {j' : E ≅ₒ E'} {f' : D ⟶ₒ E} {g' : D' ⟶ₒ E'}
    (h : Sqa i j f g) (h' : Sqa i' j' f' g') :
    Sqa (i.tens i') (j.tens j') (f ⊗ₕ f') (g ⊗ₕ g') := by
  change j.hom ⊗ₕ j'.hom ∘ₒ _ = _ ∘ₒ i.hom ⊗ₕ i'.hom
  unfold Sqa at h h'
  rw [← Obj.Hom.tens_comp, ← Obj.Hom.tens_comp, h, h']

end aux

private theorem sq_tensMap (f : m.obj x ⟶ₒ m.obj x') (g : m.obj y ⟶ₒ m.obj y') :
    Sqa (m.tensIso x y) (m.tensIso x' y') (m.tensMap f g) (f ⊗ₕ g) :=
  .pull ..

theorem tensIso_tensMap (f : m.obj x ⟶ₒ m.obj x') (g : m.obj y ⟶ₒ m.obj y') :
    (m.tensIso x' y').hom ∘ₒ m.tensMap f g = f ⊗ₕ g ∘ₒ (m.tensIso x y).hom :=
  sq_tensMap ..

theorem tensMap_map (f : x ⟶ₚ x') (g : y ⟶ₚ y') :
    m.tensMap (m.map f) (m.map g) = m.map (f ⊗ₘₚ g) :=
  (sq_tensMap m ..).uniq (m.tensIso_nat f g)

theorem tensMapIso_mapIso (f : x ≅ₚ x') (g : y ≅ₚ y') :
    m.tensMapIso (m.mapIso f) (m.mapIso g) = m.mapIso (f.tens g) :=
  Obj.Iso.ext_hom (m.tensMap_map f.hom g.hom)

theorem tensMap_comp (f' : m.obj x' ⟶ₒ m.obj x'') (f : m.obj x ⟶ₒ m.obj x')
    (g' : m.obj y' ⟶ₒ m.obj y'') (g : m.obj y ⟶ₒ m.obj y') :
    m.tensMap (f' ∘ₒ f) (g' ∘ₒ g) = m.tensMap f' g' ∘ₒ m.tensMap f g := by
  apply (sq_tensMap m ..).uniq
  rw [Obj.Hom.tens_comp]
  exact (sq_tensMap m ..).comp (sq_tensMap m ..)

theorem tensMap_id (x y : S.Obj) :
    m.tensMap (m.obj x).id (m.obj y).id = (m.obj (x ⊗ₚ y)).id := by
  rw [← m.map_id x, ← m.map_id y, m.tensMap_map, S.id_tens_id, m.map_id]

theorem tensMapIso_trans (f : m.obj x ≅ₒ m.obj x') (f' : m.obj x' ≅ₒ m.obj x'')
    (g : m.obj y ≅ₒ m.obj y') (g' : m.obj y' ≅ₒ m.obj y'') :
    m.tensMapIso (f.trans f') (g.trans g') =
      (m.tensMapIso f g).trans (m.tensMapIso f' g') :=
  Obj.Iso.ext_hom (m.tensMap_comp f'.hom f.hom g'.hom g.hom)

theorem tensMapIso_refl (x y : S.Obj) :
    m.tensMapIso (.refl (m.obj x)) (.refl (m.obj y)) = .refl _ :=
  Obj.Iso.ext_hom (m.tensMap_id ..)

private theorem sq_assoc (x y z : S.Obj) :
    Sqa ((m.tensIso _ _).trans ((m.tensIso x y).tens (.refl _)))
      ((m.tensIso _ _).trans ((Obj.Iso.refl _).tens (m.tensIso y z)))
      (m.map (S.associator x y z).hom)
      ((m.obj x).assoc (m.obj y) (m.obj z)).hom :=
  Monoidal.assoc x y z

private theorem sq_braid (x y : S.Obj) :
    Sqa (m.tensIso x y) (m.tensIso y x)
      (m.map (S.braid x y).hom) ((m.obj x).braid (m.obj y)).hom :=
  Monoidal.braid x y

private theorem sq_left (x : S.Obj) :
    Sqa ((m.tensIso S.unit x).trans (m.unitIso.tens (.refl _))) (.refl _)
      (m.map (S.unitLeft x).hom) (m.obj x).unitLeft.hom :=
  Monoidal.unitLeft x

private theorem sq_right (x : S.Obj) :
    Sqa ((m.tensIso x S.unit).trans ((Obj.Iso.refl _).tens m.unitIso)) (.refl _)
      (m.map (S.unitRight x).hom) (m.obj x).unitRight.hom :=
  Monoidal.unitRight x

theorem tensMap_assoc (f : m.obj x ⟶ₒ m.obj x') (g : m.obj y ⟶ₒ m.obj y')
    (h : m.obj z ⟶ₒ m.obj z') :
    m.map (S.associator x' y' z').hom ∘ₒ m.tensMap (m.tensMap f g) h =
      m.tensMap f (m.tensMap g h) ∘ₒ m.map (S.associator x y z).hom := by
  have sl := (sq_tensMap m _ h).trans ((sq_tensMap m f g).tens (.refl h))
  have sr := (sq_tensMap m f _).trans ((Sqa.refl f).tens (sq_tensMap m g h))
  apply ((sq_assoc m ..).comp sl).uniq
  rw [Obj.assoc_nat]
  exact sr.comp (sq_assoc m ..)

theorem tensMap_braid (f : m.obj x ⟶ₒ m.obj x') (g : m.obj y ⟶ₒ m.obj y') :
    m.map (S.braid x' y').hom ∘ₒ m.tensMap f g =
      m.tensMap g f ∘ₒ m.map (S.braid x y).hom := by
  apply ((sq_braid m ..).comp (sq_tensMap m f g)).uniq
  rw [Obj.braid_nat]
  exact (sq_tensMap m g f).comp (sq_braid m ..)

theorem tensMap_unitLeft (f : m.obj x ⟶ₒ m.obj x') :
    m.map (S.unitLeft x').hom ∘ₒ m.tensMap (m.obj S.unit).id f =
      f ∘ₒ m.map (S.unitLeft x).hom := by
  apply ((sq_left m _).comp
    ((sq_tensMap m _ f).trans ((Sqa.id m.unitIso).tens (.refl f)))).uniq
  rw [Obj.unitLeft_nat]
  exact (Sqa.refl f).comp (sq_left m _)

theorem tensMap_unitRight (f : m.obj x ⟶ₒ m.obj x') :
    m.map (S.unitRight x').hom ∘ₒ m.tensMap f (m.obj S.unit).id =
      f ∘ₒ m.map (S.unitRight x).hom := by
  apply ((sq_right m _).comp
    ((sq_tensMap m f _).trans ((Sqa.refl f).tens (Sqa.id m.unitIso)))).uniq
  rw [Obj.unitRight_nat]
  exact (Sqa.refl f).comp (sq_right m _)

theorem tensMapIso_assoc (f : m.obj x ≅ₒ m.obj x') (g : m.obj y ≅ₒ m.obj y')
    (h : m.obj z ≅ₒ m.obj z') :
    (m.tensMapIso (m.tensMapIso f g) h).trans (m.mapIso (S.associator x' y' z')) =
      (m.mapIso (S.associator x y z)).trans (m.tensMapIso f (m.tensMapIso g h)) :=
  Obj.Iso.ext_hom (m.tensMap_assoc f.hom g.hom h.hom)

theorem mapIso_associator (x y z : S.Obj) :
    m.mapIso (S.associator x y z) =
      (((m.tensIso _ _).trans ((m.tensIso x y).tens (.refl _))).trans <|
       ((m.obj x).assoc (m.obj y) (m.obj z)).trans <|
       ((m.tensIso _ _).trans ((Obj.Iso.refl _).tens (m.tensIso y z))).symm) :=
  Obj.Iso.ext_hom ((sq_assoc m x y z).uniq (.pull ..))

theorem mapIso_braid (x y : S.Obj) :
    m.mapIso (S.braid x y) =
      (m.tensIso x y).trans (((m.obj x).braid (m.obj y)).trans (m.tensIso y x).symm) :=
  Obj.Iso.ext_hom ((sq_braid m x y).uniq (.pull ..))

theorem mapIso_unitLeft (x : S.Obj) :
    m.mapIso (S.unitLeft x) =
      (m.tensIso S.unit x).trans ((m.unitIso.tens (.refl _)).trans (m.obj x).unitLeft) :=
  Obj.Iso.ext_hom (sq_left m x)

theorem mapIso_unitRight (x : S.Obj) :
    m.mapIso (S.unitRight x) =
      (m.tensIso x S.unit).trans (((Obj.Iso.refl _).tens m.unitIso).trans (m.obj x).unitRight) :=
  Obj.Iso.ext_hom (sq_right m x)

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model

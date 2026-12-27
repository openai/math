module

public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.ConeLES
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated

/-!
# Cone models

Say that an object with a map in is identified as the cone of `f`.
This gives the induced strict functoriality and a long exact sequence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open _root_.CochainComplex CochainComplex mappingCone HomologicalComplex

variable {C : Type*} [Category* C]

/-- A model of the cone of `f` with second inclusion `g`. -/
structure ConeModel [Preadditive C] [HasBinaryBiproducts C]
    {A B D : CochainComplex C ℤ} (f : A ⟶ B) (g : B ⟶ D) where
  iso : D ≅ mappingCone f
  comm : g ≫ iso.hom = inr f

namespace ConeModel

section add

variable [Preadditive C] [HasBinaryBiproducts C]
  {A B D A' B' D' : CochainComplex C ℤ}
  {f : A ⟶ B} {g : B ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'}
  (s : ConeModel f g) (t : ConeModel f' g')

attribute [reassoc] comm

def standard (f : A ⟶ B) : ConeModel f (inr f) := ⟨Iso.refl _,Category.comp_id _⟩

@[reassoc]
lemma comm_inv : inr f ≫ s.iso.inv = g := by rw [← s.comm]; simp

variable (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ f')

def map : D ⟶ D' := s.iso.hom ≫ mappingCone.map f f' a b h ≫ t.iso.inv

@[reassoc]
lemma map_hom :
    s.map t a b h ≫ t.iso.hom = s.iso.hom ≫ mappingCone.map f f' a b h := by simp [map]

lemma map_eq (d : D ⟶ D') (hd : d ≫ t.iso.hom = s.iso.hom ≫ mappingCone.map f f' a b h) :
    s.map t a b h = d := by
  rw [← cancel_mono t.iso.hom,map_hom,hd]

@[reassoc]
lemma comp_map : g ≫ s.map t a b h = b ≫ g' := by
  rw [map,comm_assoc,inr_map_assoc,comm_inv]

lemma map_congr {a₁ : A ⟶ A'} {b₁ : B ⟶ B'} {h₁ : f ≫ b₁ = a₁ ≫ f'}
    (ha : a = a₁) (hb : b = b₁) : s.map t a b h = s.map t a₁ b₁ h₁ := by
  subst a₁ b₁; rfl

lemma map_id : s.map s (𝟙 _) (𝟙 _) (by simp) = 𝟙 _ := by
  rw [map,mappingCone.map_id,Category.id_comp,Iso.hom_inv_id]

@[reassoc]
lemma map_comp
    {A'' B'' D'' : CochainComplex C ℤ} {f'' : A'' ⟶ B''} {g'' : B'' ⟶ D''}
    (u : ConeModel f'' g'') (a' : A' ⟶ A'') (b' : B' ⟶ B'') (h' : f' ≫ b' = a' ≫ f'') :
    s.map t a b h ≫ t.map u a' b' h' =
      s.map u (a ≫ a') (b ≫ b') (by rw [← Category.assoc,h,Category.assoc,h',Category.assoc]) := by
  simp [map,mappingCone.map_comp _ _ _ _ _ h _ _ h']

lemma map_iso_inv
    (α : A ≅ A') (β : B ≅ B') (e : f ≫ β.hom = α.hom ≫ f') :
    s.map t α.hom β.hom e ≫ t.map s α.inv β.inv
      (by rw [← cancel_epi α.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← e,
        Category.assoc,Iso.hom_inv_id,Category.comp_id]) =
    𝟙 _ := by
  rw [map_comp]
  simp [map_id]

def mapIso (α : A ≅ A') (β : B ≅ B') (e : f ≫ β.hom = α.hom ≫ f') : D ≅ D' where
  hom := s.map t α.hom β.hom e
  inv := t.map s α.inv β.inv
      (by rw [← cancel_epi α.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← e,
        Category.assoc,Iso.hom_inv_id,Category.comp_id])
  hom_inv_id := map_iso_inv ..
  inv_hom_id := by
    rw [map_comp]
    simp [map_id]

instance [IsIso a] [IsIso b] : IsIso (s.map t a b h) :=
  inferInstanceAs (IsIso (s.mapIso t (asIso a) (asIso b) h).hom)

/-- A square with a diagonal induces a nullhomotopic cone map. -/
def mapNull (z : B ⟶ A') (ha : f ≫ z = a) (hb : z ≫ f' = b) : Homotopy (s.map t a b h) 0 :=
  let u := standard (𝟙 B)
  let i := s.map u f (𝟙 _) (by simp)
  let j := u.map t z b (by simp [hb])
  have hij : i ≫ 𝟙 _ ≫ j = s.map t a b h := by
    dsimp only [i,j]
    rw [Category.id_comp,map_comp]
    simp [ha]
  (Homotopy.ofEq hij.symm).trans
    ((((homotopyToZeroOfId B).compRight j).compLeft i).trans (Homotopy.ofEq (by simp)))

def rebase {A'' : CochainComplex C ℤ} (v : A'' ⟶ B)
    (α : A ≅ A'') (e : f = α.hom ≫ v) : ConeModel v g where
  iso := s.iso ≪≫ mappingCone.iso _ _ α (Iso.refl _) (by simpa)
  comm := by
    rw [Iso.trans_hom,comm_assoc,mappingCone.iso_hom,inr_map]
    simp

end add

section abelian

variable [Abelian C]
  {A B D A' B' D' : CochainComplex C ℤ}
  {f : A ⟶ B} {g : B ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'}
  (s : ConeModel f g) (t : ConeModel f' g')

def les : ComplexLES f g :=
  (mappingCone.les f).ofIso (fun _ => Iso.refl _) (fun _ => Iso.refl _)
    (fun i => (homologyFunctor _ _ i).mapIso s.iso.symm)
    (fun _ => by simp)
    (fun i => by
      rw [Iso.refl_hom,Category.id_comp]
      exact (congrArg (fun k => homologyMap k i) s.comm_inv.symm).trans (homologyMap_comp ..))

lemma δ_eq (i j) (h : i + 1 = j) :
    s.les.δ' i j h = homologyMap s.iso.hom i ≫ (mappingCone.les f).δ' i j h :=
  congrArg (homologyMap s.iso.hom i ≫ ·) (Category.comp_id _)

lemma ladder (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ f') :
    s.les.ComplexLadder t.les a b (s.map t a b h) where
  comm₁ i := by rw [← homologyMap_comp, ← homologyMap_comp,h]
  comm₂ i := by rw [← homologyMap_comp, ← homologyMap_comp,comp_map]
  comm₃' i j e := by
    rw [δ_eq,δ_eq, ← Category.assoc, ← homologyMap_comp,map_hom,homologyMap_comp,
      Category.assoc,(mappingCone.ladder _ _ _ _ h).comm₃',Category.assoc]

lemma ladder_eq (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ f')
    (d : D ⟶ D') (hd : d ≫ t.iso.hom = s.iso.hom ≫ mappingCone.map f f' a b h) :
    s.les.ComplexLadder t.les a b d := by
  rw [← s.map_eq t a b h d hd]; exact s.ladder ..

end abelian

end ConeModel

namespace LES

variable [Abelian C]
  {A B D A' B' D' : CochainComplex C ℤ}
  {f : A ⟶ B} {g : B ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'}

/-- Transport a complex LES by a triple of isomorphisms. -/
def isoComplex (l : ComplexLES f g) (a : A' ≅ A) (b : B' ≅ B) (d : D' ≅ D)
    (hf : f' ≫ b.hom = a.hom ≫ f) (hg : g' ≫ d.hom = b.hom ≫ g) :
    ComplexLES f' g' :=
  l.ofIso (fun i => homologyMapIso a.symm i) (fun i => homologyMapIso b.symm i)
    (fun i => homologyMapIso d.symm i)
    (fun i => by
      change homologyMap a.inv i ≫ _ = _ ≫ homologyMap b.inv i
      rw [← homologyMap_comp, ← homologyMap_comp]
      congr 1
      rw [← cancel_mono b.hom,Category.assoc,hf,Iso.inv_hom_id_assoc,
        Category.assoc,Iso.inv_hom_id,Category.comp_id])
    (fun i => by
      change homologyMap b.inv i ≫ _ = _ ≫ homologyMap d.inv i
      rw [← homologyMap_comp, ← homologyMap_comp]
      congr 1
      rw [← cancel_mono d.hom,Category.assoc,hg,Iso.inv_hom_id_assoc,
        Category.assoc,Iso.inv_hom_id,Category.comp_id])
end LES

namespace ConeModel

variable [Abelian C]
  {A B D X Y Z : CochainComplex C ℤ}
  {f : A ⟶ B} {g : B ⟶ D} {x : B ⟶ X} {y : D ⟶ Y} {z : D ⟶ Z}

/-- Octahedral LES. -/
def composeLES (s : ConeModel f x) (t : ConeModel (f ≫ g) y) (u : ConeModel g z) :
    ComplexLES (s.map t (𝟙 _) g (by simp)) (t.map u f (𝟙 _) (by simp)) :=
  (triangleLES (mappingConeCompTriangle f g)
    (HomotopyCategory.mappingConeCompTriangleh_distinguished f g)).isoComplex
      s.iso t.iso u.iso (map_hom ..) (map_hom ..)

variable {A' : CochainComplex C ℤ} {h : A' ⟶ D}
  (s : ConeModel f x) (t : ConeModel h y) (u : ConeModel g z)
  (α : A ≅ A') (w : f ≫ g = α.hom ≫ h)
  (a : A' ⟶ B) (ha : α.hom ≫ a = f)

include w ha in
lemma compose_right : h ≫ 𝟙 _ = a ≫ g := by
  rw [Category.comp_id,← cancel_epi α.hom,← w, ← Category.assoc,ha]

/-- Octahedral LES allowing the cone composing both arrows to
have an isomorphic source in place of `A`. -/
def composeLES' :
    ComplexLES (s.map t α.hom g w) (t.map u a (𝟙 _) (compose_right α w a ha)) := by
  let m := standard (f ≫ g)
  let e := m.mapIso t α (Iso.refl _) (by simpa)
  refine (composeLES s m u).isoComplex (Iso.refl _) e.symm (Iso.refl _) ?_ ?_
  · rw [Iso.refl_hom,Category.id_comp,Iso.symm_hom, ← cancel_mono e.hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change _ = _ ≫ m.map t α.hom (𝟙 _) _
    rw [map_comp]
    simp
  · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom, ← cancel_epi e.hom,Iso.hom_inv_id_assoc]
    change m.map t α.hom (𝟙 _) _ ≫ _ = _
    rw [map_comp]
    simp [ha]

end ConeModel
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer

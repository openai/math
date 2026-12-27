module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.FullSubcategory
import Mathlib.Algebra.BigOperators.Pi

/-!
# Transport through exact functors on categories of families

We often need to see that calculations made using images, subobject
operations, biproducts etc. pass through exact functors and through
rank ultralimits. Here is a common framework. An explicit relation
keeps track of choices of representatives up to isomorphism.
-/

@[expose] public section

noncomputable section

universe w v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {I : Type w} {C : I → Type u} {D : Type u'}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable [Category.{v'} D] [Abelian D]

/-- Setup for transport: an exact functor on a Serre class of families. -/
structure Transport (C : I → Type u) (D : Type u')
    [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)] [Category.{v'} D] [Abelian D] where
  /-- Admissible families. -/
  P : ObjectProperty (∀ i, C i)
  [serre : P.IsSerreClass]
  /-- Exact functor. -/
  F : P.FullSubcategory ⥤ D
  [leftExact : PreservesFiniteLimits F]
  [rightExact : PreservesFiniteColimits F]

namespace Transport

attribute [instance] serre leftExact rightExact

variable (R : Transport C D)

instance : R.F.Additive := R.F.additive_of_preserves_binary_products

/-- A representation of `A` by a family `X`. -/
structure Rep (X : ∀ i, C i) (A : D) where
  /-- The family is admissible. -/
  property : R.P X
  /-- The identification. -/
  iso : R.F.obj ⟨X, property⟩ ≅ A

/-- Canonical representation. -/
def canon (X : ∀ i, C i) (h : R.P X) : R.Rep X (R.F.obj ⟨X, h⟩) :=
  ⟨h, Iso.refl _⟩

namespace Rep

variable {R}
variable {X Y Z : ∀ i, C i} {A B E : D}
variable {x : R.Rep X A} {y : R.Rep Y B} {z : R.Rep Z E}

variable (x y)

/-- The representing family as an object. -/
@[instance_reducible]
def family : R.P.FullSubcategory := ⟨X, x.property⟩

@[simp] lemma family_obj : x.family.obj = X := rfl

/-- Change coordinates. -/
def trans (e : A ≅ B) : R.Rep X B :=
  ⟨x.property, x.iso ≪≫ e⟩

lemma trans_iso (e : A ≅ B) : (x.trans e).iso = x.iso ≪≫ e := rfl

/-- Family of arrows as a morphism. -/
def liftHom (f : ∀ i, X i ⟶ Y i) : x.family ⟶ y.family :=
  ⟨f⟩

opaque mapPacket (f : ∀ i, X i ⟶ Y i) :
    { g : A ⟶ B // g = x.iso.inv ≫ R.F.map (x.liftHom y f) ≫ y.iso.hom } :=
  ⟨_, rfl⟩

/-- Transport a family of arrows. -/
def map (f : ∀ i, X i ⟶ Y i) : A ⟶ B :=
  (x.mapPacket y f).1

lemma map_def (f : ∀ i, X i ⟶ Y i) :
    x.map y f = x.iso.inv ≫ R.F.map (x.liftHom y f) ≫ y.iso.hom :=
  (x.mapPacket y f).2

/-- Representation of an arrow. -/
structure Hom (f : ∀ i, X i ⟶ Y i) (a : A ⟶ B) : Prop where
  eq : x.map y f = a

lemma hom_iff (f : ∀ i, X i ⟶ Y i) (a : A ⟶ B) :
    x.Hom y f a ↔ x.map y f = a :=
  ⟨Hom.eq, Hom.mk⟩

lemma hom_map (f : ∀ i, X i ⟶ Y i) : x.Hom y f (x.map y f) := ⟨rfl⟩

/-- Families of cuts as cuts of families. -/
def liftSub : (∀ i, Subobject (X i)) ≃o Subobject x.family :=
  ((Subobject.ambientOrderIso x.family).trans (Subobject.evalPiOrderIso X)).symm

lemma liftSub_symm (S : Subobject x.family) : x.liftSub.symm S = S.ambient.evalPi := rfl

lemma liftSub_def (S : ∀ i, Subobject (X i)) :
    x.liftSub S = Subobject.fromAmbient x.family (Subobject.pi S) := rfl

opaque cutPacket (S : ∀ i, Subobject (X i)) :
    { T : Subobject A // T = ((x.liftSub S).fmap R.F).push x.iso.hom } :=
  ⟨_, rfl⟩

/-- Transport a family of cuts. -/
def cut (S : ∀ i, Subobject (X i)) : Subobject A :=
  (x.cutPacket S).1

lemma cut_def (S : ∀ i, Subobject (X i)) :
    x.cut S = ((x.liftSub S).fmap R.F).push x.iso.hom :=
  (x.cutPacket S).2

/-- Representation of a cut. -/
structure Sub (S : ∀ i, Subobject (X i)) (T : Subobject A) : Prop where
  eq : x.cut S = T

lemma sub_iff (S : ∀ i, Subobject (X i)) (T : Subobject A) :
    x.Sub S T ↔ x.cut S = T :=
  ⟨Sub.eq, Sub.mk⟩

lemma sub_cut (S : ∀ i, Subobject (X i)) : x.Sub S (x.cut S) := ⟨rfl⟩

/-! ### Calculus of represented arrows -/

variable {x y}
variable {f f' : ∀ i, X i ⟶ Y i} {a a' : A ⟶ B}
variable {g : ∀ i, Y i ⟶ Z i} {b : B ⟶ E}

lemma Hom.unique (h : x.Hom y f a) (h' : x.Hom y f a') : a = a' :=
  h.eq.symm.trans h'.eq

lemma Hom.eq_of (h : x.Hom y f a) (h' : x.Hom y f' a') (e : ∀ i, f i = f' i) :
    a = a' :=
  h.unique ((funext e).symm ▸ h')

lemma Hom.congr (h : x.Hom y f a) (e : ∀ i, f i = f' i) :
    x.Hom y f' a :=
  funext e ▸ h

lemma id (x : R.Rep X A) : x.Hom x (fun _ => 𝟙 _) (𝟙 _) := by
  rw [hom_iff, map_def]
  change _ ≫ R.F.map (𝟙 x.family) ≫ _ = _
  simp

lemma Hom.comp (h : x.Hom y f a) (k : y.Hom z g b) :
    x.Hom z (fun i => f i ≫ g i) (a ≫ b) := by
  rw [hom_iff, ← h.eq, ← k.eq, map_def, map_def, map_def]
  change _ ≫ R.F.map (x.liftHom y f ≫ y.liftHom z g) ≫ _ = _
  simp

lemma of_comp_mono (k : y.Hom z g b) [Mono b]
    (h : x.Hom z (fun i => f i ≫ g i) (a ≫ b)) : x.Hom y f a :=
  ⟨(cancel_mono b).mp (((x.hom_map y f).comp k).unique h)⟩

lemma of_epi_comp (h : x.Hom y f a) [Epi a]
    (k : x.Hom z (fun i => f i ≫ g i) (a ≫ b)) : y.Hom z g b :=
  ⟨(cancel_epi a).mp ((h.comp (y.hom_map z g)).unique k)⟩

lemma zero (x : R.Rep X A) (y : R.Rep Y B) : x.Hom y (fun _ => 0) 0 := by
  rw [hom_iff, map_def]
  change _ ≫ R.F.map (0 : x.family ⟶ y.family) ≫ _ = _
  simp

lemma Hom.add (h : x.Hom y f a) (k : x.Hom y f' a') :
    x.Hom y (fun i => f i + f' i) (a + a') := by
  rw [hom_iff, ← h.eq, ← k.eq, map_def, map_def, map_def]
  change _ ≫ R.F.map (x.liftHom y f + x.liftHom y f') ≫ _ = _
  simp

def mapAddHom (x : R.Rep X A) (y : R.Rep Y B) : (∀ i, X i ⟶ Y i) →+ (A ⟶ B) where
  toFun := x.map y
  map_zero' := (x.zero y).eq
  map_add' f g := ((x.hom_map y f).add (x.hom_map y g)).eq

lemma Hom.sub (h : x.Hom y f a) (k : x.Hom y f' a') :
    x.Hom y (fun i => f i - f' i) (a - a') := by
  rw [hom_iff, ← h.eq, ← k.eq]
  exact map_sub (x.mapAddHom y) f f'

lemma Hom.neg (h : x.Hom y f a) : x.Hom y (fun i => -f i) (-a) := by
  rw [hom_iff, ← h.eq]
  exact map_neg (x.mapAddHom y) f

lemma Hom.nsmul (h : x.Hom y f a) (n : ℕ) : x.Hom y (fun i => n • f i) (n • a) := by
  rw [hom_iff, ← h.eq]
  exact map_nsmul (x.mapAddHom y) n f

lemma Hom.zsmul (h : x.Hom y f a) (n : ℤ) : x.Hom y (fun i => n • f i) (n • a) := by
  rw [hom_iff, ← h.eq]
  exact map_zsmul (x.mapAddHom y) n f

lemma Hom.sum {J : Type*} {f : J → ∀ i, X i ⟶ Y i} {a : J → (A ⟶ B)}
    (s : Finset J) (h : ∀ j ∈ s, x.Hom y (f j) (a j)) :
    x.Hom y (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, a j) := by
  have e : (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, f j :=
    funext fun i => (Finset.sum_apply ..).symm
  rw [e, hom_iff]
  exact (map_sum (x.mapAddHom y) f s).trans (Finset.sum_congr rfl fun j hj => (h j hj).eq)

lemma Hom.comm (h : x.Hom y f a) :
    R.F.map (x.liftHom y f) ≫ y.iso.hom = x.iso.hom ≫ a := by
  rw [← h.eq, map_def, Iso.hom_inv_id_assoc]

lemma Hom.of_comm (h : R.F.map (x.liftHom y f) ≫ y.iso.hom = x.iso.hom ≫ a) :
    x.Hom y f a := by rw [hom_iff, map_def, h, Iso.inv_hom_id_assoc]

lemma Hom.mono (h : x.Hom y f a) [m : ∀ i, Mono (f i)] : Mono a := by
  rw [← h.eq, map_def]
  have : Mono (x.liftHom y f) := (R.P.mono_hom_iff _).mp ((Pi.mono_iff _).mpr m)
  infer_instance

lemma Hom.epi (h : x.Hom y f a) [m : ∀ i, Epi (f i)] : Epi a := by
  rw [← h.eq, map_def]
  have : Epi (x.liftHom y f) := (R.P.epi_hom_iff _).mp ((Pi.epi_iff _).mpr m)
  infer_instance

lemma Hom.isIso (h : x.Hom y f a) [∀ i, IsIso (f i)] : IsIso a :=
  (isIso_iff_mono_and_epi _).mpr ⟨h.mono, h.epi⟩

lemma Hom.inv (h : x.Hom y f a) [∀ i, IsIso (f i)] [IsIso a] :
    y.Hom x (fun i => inv (f i)) (inv a) := by
  apply of_comp_mono h
  simpa using y.id

lemma Hom.iso_inv {f : ∀ i, X i ≅ Y i} {a : A ≅ B}
    (h : x.Hom y (fun i => (f i).hom) a.hom) :
    y.Hom x (fun i => (f i).inv) a.inv := by simpa using h.inv

instance [∀ i, Mono (f i)] : Mono (x.map y f) := (x.hom_map y f).mono
instance [∀ i, Epi (f i)] : Epi (x.map y f) := (x.hom_map y f).epi
instance [∀ i, IsIso (f i)] : IsIso (x.map y f) := (x.hom_map y f).isIso

def mapIso (x : R.Rep X A) (y : R.Rep Y B) (e : ∀ i, X i ≅ Y i) : A ≅ B :=
  asIso (x.map y (fun i => (e i).hom))

lemma hom_mapIso (x : R.Rep X A) (y : R.Rep Y B) (e : ∀ i, X i ≅ Y i) :
    x.Hom y (fun i => (e i).hom) (x.mapIso y e).hom := ⟨rfl⟩

/-- Two representations differ by a canonical isomorphism. -/
def changeIso (x : R.Rep X A) (y : R.Rep X B) : A ≅ B :=
  x.iso.symm ≪≫ y.iso

lemma change (x : R.Rep X A) (y : R.Rep X B) :
    x.Hom y (fun _ => 𝟙 _) (x.changeIso y).hom := by
  rw [hom_iff, map_def]
  change _ ≫ R.F.map (𝟙 x.family) ≫ _ = _
  rw [R.F.map_id, Category.id_comp]
  rfl

lemma hom_trans (x : R.Rep X A) (e : A ≅ B) :
    x.Hom (x.trans e) (fun _ => 𝟙 _) e.hom := by
  simpa [changeIso, trans_iso] using x.change (x.trans e)

lemma iso_injective {y : R.Rep X A} (e : x.iso = y.iso) : x = y := by
  cases x
  cases y
  cases e
  rfl

/-- Equality of representations tested via identity. -/
lemma ext {y : R.Rep X A} (h : x.Hom y (fun _ => 𝟙 _) (𝟙 _)) : x = y := by
  apply iso_injective
  apply Iso.ext
  symm
  simpa [show x.liftHom y (fun _ => 𝟙 _) = 𝟙 x.family from rfl] using h.comm

lemma hom_id_iff {y : R.Rep X A} : x.Hom y (fun _ => 𝟙 _) (𝟙 _) ↔ x = y :=
  ⟨ext, by rintro rfl; exact x.id⟩

lemma ext_mono {x' : R.Rep X A} (h : x.Hom y f a) (h' : x'.Hom y f a) [Mono a] :
    x = x' := ext (of_comp_mono h' (by simpa using h))

lemma ext_epi {y' : R.Rep Y B} (h : x.Hom y f a) (h' : x.Hom y' f a) [Epi a] :
    y = y' := ext (of_epi_comp h (by simpa using h'))

lemma hom_iso (x : R.Rep X A) :
    (R.canon X x.property).Hom x (fun _ => 𝟙 _) x.iso.hom := by
  apply Hom.of_comm
  change R.F.map (𝟙 x.family) ≫ _ = 𝟙 _ ≫ _
  rw [R.F.map_id]

lemma Hom.trans_left (h : x.Hom y f a) (e : A ≅ E) :
    (x.trans e).Hom y f (e.inv ≫ a) := by
  apply of_epi_comp (x.hom_trans e)
  simpa using h

lemma Hom.trans_right (h : x.Hom y f a) (e : B ≅ E) :
    x.Hom (y.trans e) f (a ≫ e.hom) := by
  simpa using h.comp (y.hom_trans e)

lemma exists_along (e : ∀ i, X i ≅ Y i) (y : R.Rep Y B) :
    ∃ z : R.Rep X B, z.Hom y (fun i => (e i).hom) (𝟙 _) := by
  let f : X ⟶ Y := fun i => (e i).hom
  have : Mono f := (Pi.mono_iff _).mpr fun i => inferInstanceAs (Mono (e i).hom)
  let z := R.canon X (R.P.prop_of_mono f y.property)
  exact ⟨z.trans (z.mapIso y e), by simpa using (z.hom_mapIso y e).trans_left (z.mapIso y e)⟩

/-- Change coordinates on the representing family. -/
def along (y : R.Rep Y B) (e : ∀ i, X i ≅ Y i) : R.Rep X B :=
  (exists_along e y).choose

lemma hom_along (y : R.Rep Y B) (e : ∀ i, X i ≅ Y i) :
    (y.along e).Hom y (fun i => (e i).hom) (𝟙 _) :=
  (exists_along e y).choose_spec

end Rep

end Transport

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

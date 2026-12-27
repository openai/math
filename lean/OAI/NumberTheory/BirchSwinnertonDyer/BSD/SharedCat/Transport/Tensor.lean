module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Subobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Comparison
public import Mathlib.CategoryTheory.Pi.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Transport and tensor products
-/

@[expose] public section
noncomputable section

universe w v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {I : Type w} {C : I → Type u} {D : Type u'}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable [Category.{v'} D] [Abelian D]
variable [∀ i, MonoidalCategory (C i)] [MonoidalCategory D]
variable {R : Transport C D}

/-- Unit representation. -/
def unit (R : Transport C D) [R.P.IsMonoidal] [R.F.Monoidal] :
    R.Rep (fun _ => 𝟙_ _) (𝟙_ _) :=
  ⟨(𝟙_ R.P.FullSubcategory).property, asIso (η R.F)⟩

namespace Rep

variable [R.P.IsMonoidal]
variable {X Y Z T : ∀ i, C i} {A B E G : D}

section

variable [R.F.Monoidal]
variable (x : R.Rep X A) (y : R.Rep Y B) (z : R.Rep Z E)

opaque tensorPacket :
    { r : R.Rep (fun i => X i ⊗ Y i) (A ⊗ B) //
      r.iso.hom = (δ R.F x.family y.family ≫ (x.iso.hom ⊗ₘ y.iso.hom)) } :=
  ⟨⟨(x.family ⊗ y.family).property, asIso (δ R.F x.family y.family ≫
    (x.iso.hom ⊗ₘ y.iso.hom))⟩, rfl⟩

/-- Tensor representations. -/
protected def tensor : R.Rep (fun i => X i ⊗ Y i) (A ⊗ B) :=
  (x.tensorPacket y).1

lemma tensor_iso_hom : (x.tensor y).iso.hom =
    (δ R.F x.family y.family ≫ (x.iso.hom ⊗ₘ y.iso.hom)) :=
  (x.tensorPacket y).2

lemma leftUnitor_hom : (R.unit.tensor x).Hom x
    (fun _ => (λ_ _).hom) (λ_ _).hom := by
  apply Hom.of_comm
  rw [tensor_iso_hom]
  change R.F.map (λ_ x.family).hom ≫ _ =
    (δ R.F (𝟙_ _) _ ≫ (η R.F ⊗ₘ x.iso.hom)) ≫ _
  rw [δ_comp_η_tensorHom, assoc, assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rfl

lemma rightUnitor_hom : (x.tensor R.unit).Hom x
    (fun _ => (ρ_ _).hom) (ρ_ _).hom := by
  apply Hom.of_comm
  rw [tensor_iso_hom]
  change R.F.map (ρ_ x.family).hom ≫ _ =
    (δ R.F _ (𝟙_ _) ≫ (x.iso.hom ⊗ₘ η R.F)) ≫ _
  rw [δ_comp_tensorHom_η, assoc, assoc, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rfl

lemma associator_hom : ((x.tensor y).tensor z).Hom (x.tensor (y.tensor z))
    (fun _ => (α_ _ _ _).hom) (α_ _ _ _).hom := by
  apply Hom.of_comm
  rw [tensor_iso_hom, tensor_iso_hom, tensor_iso_hom, tensor_iso_hom]
  change R.F.map (α_ x.family y.family z.family).hom ≫
    δ R.F _ (y.family ⊗ z.family) ≫ _ =
    (δ R.F (x.family ⊗ y.family) _ ≫ _) ≫ _
  rw [assoc, ← whiskerRight_comp_tensorHom_assoc, δ_comp_δ_whiskerRight_assoc,
    associator_naturality, Iso.inv_hom_id_assoc, whiskerLeft_comp_tensorHom]

variable {x y z}
variable {w : R.Rep T G}
variable {f : ∀ i, X i ⟶ Y i} {a : A ⟶ B} {g : ∀ i, Z i ⟶ T i} {b : E ⟶ G}

protected lemma Hom.tensor (h : x.Hom y f a) (k : z.Hom w g b) :
    (x.tensor z).Hom (y.tensor w) (fun i => f i ⊗ₘ g i) (a ⊗ₘ b) := by
  apply Hom.of_comm
  rw [tensor_iso_hom, tensor_iso_hom]
  change R.F.map (x.liftHom y f ⊗ₘ z.liftHom w g) ≫ _ = _
  rw [← δ_natural_assoc, assoc, tensorHom_comp_tensorHom, h.comm, k.comm,
    tensorHom_comp_tensorHom]

lemma Hom.whiskerLeft (h : x.Hom y f a) (z : R.Rep Z E) :
    (z.tensor x).Hom (z.tensor y) (fun i => Z i ◁ f i) (E ◁ a) := by
  simpa using z.id.tensor h

lemma Hom.whiskerRight (h : x.Hom y f a) (z : R.Rep Z E) :
    (x.tensor z).Hom (y.tensor z) (fun i => f i ▷ Z i) (a ▷ E) := by
  simpa using h.tensor z.id

protected lemma Sub.tensor {S : ∀ i, Subobject (X i)} {L : ∀ i, Subobject (Y i)}
    {P : Subobject A} {Q : Subobject B} (h : x.Sub S P) (k : y.Sub L Q) :
    (x.tensor y).Sub (fun i => (S i).tensor (L i)) (P.tensor Q) :=
  (h.arrow.tensor k.arrow).image

end

lemma braiding_hom [∀ i, BraidedCategory (C i)] [BraidedCategory D] [R.F.Braided]
    (x : R.Rep X A) (y : R.Rep Y B) :
    (x.tensor y).Hom (y.tensor x) (fun _ => (β_ _ _).hom) (β_ _ _).hom := by
  apply Hom.of_comm
  rw [tensor_iso_hom, tensor_iso_hom]
  change R.F.map (β_ x.family y.family).hom ≫ _ = _
  rw [← cancel_epi (μ R.F x.family y.family), Functor.LaxBraided.braided_assoc, μ_δ_assoc,
    assoc, μ_δ_assoc, BraidedCategory.braiding_naturality]

end Rep

namespace Rep

variable [R.P.IsMonoidal] [R.F.Monoidal]
variable {J : Type*} {X Y : J → ∀ i, C i} {A B : J → D}

/-- Tensor representations along a list. -/
def tlist (x : ∀ j, R.Rep (X j) (A j)) :
    (s : List J) → R.Rep (fun i => tensorList (fun j => X j i) s) (tensorList A s)
  | [] => R.unit
  | j :: s => (x j).tensor (tlist x s)

variable {x : ∀ j, R.Rep (X j) (A j)} {y : ∀ j, R.Rep (Y j) (B j)}
variable {f : ∀ j i, X j i ⟶ Y j i} {a : ∀ j, A j ⟶ B j}

lemma tlist_map (h : ∀ j, (x j).Hom (y j) (f j) (a j)) (s : List J) :
    (tlist x s).Hom (tlist y s) (fun i => tensorList.map (fun j => f j i) s)
      (tensorList.map a s) := by
  induction s with
  | nil => exact R.unit.id
  | cons j s ih => exact (h j).tensor ih

variable [Finite J]

opaque tpiPacket (x : ∀ j, R.Rep (X j) (A j)) :
    { r : R.Rep (fun i => tensorPi (fun j => X j i)) (tensorPi A) //
      r = tlist x (tensorPi.indices J) } :=
  ⟨_, rfl⟩

/-- Tensor product of representations. -/
def tpi (x : ∀ j, R.Rep (X j) (A j)) :
    R.Rep (fun i => tensorPi (fun j => X j i)) (tensorPi A) :=
  (tpiPacket x).1

lemma tpi_def (x : ∀ j, R.Rep (X j) (A j)) :
    tpi x = tlist x (tensorPi.indices J) :=
  (tpiPacket x).2

lemma tpi_map (h : ∀ j, (x j).Hom (y j) (f j) (a j)) :
    (tpi x).Hom (tpi y) (fun i => tensorPi.map (fun j => f j i)) (tensorPi.map a) := by
  rw [tpi_def, tpi_def]
  exact tlist_map h _

lemma tensorAll {S : ∀ j i, Subobject (X j i)} {P : ∀ j, Subobject (A j)}
    (h : ∀ j, (x j).Sub (S j) (P j)) :
    (tpi x).Sub (fun i => Subobject.tensorAll fun j => S j i) (Subobject.tensorAll P) :=
  (tpi_map fun j => (h j).arrow).image

end Rep

/-! ### Instances and formulas -/

section Post

variable {E : Type*} [Category* E] [Abelian E] [MonoidalCategory E]
variable (G : D ⥤ E) [PreservesFiniteLimits G] [PreservesFiniteColimits G]

omit [MonoidalCategory D] [MonoidalCategory E] in
instance [R.P.IsMonoidal] : (R.post G).P.IsMonoidal :=
  inferInstanceAs R.P.IsMonoidal

variable [R.P.IsMonoidal]

instance [R.F.Monoidal] [G.Monoidal] : (R.post G).F.Monoidal :=
  (inferInstance : (R.F ⋙ G).Monoidal)

instance [∀ i, BraidedCategory (C i)] [BraidedCategory D] [BraidedCategory E]
    [R.F.Braided] [G.Braided] : (R.post G).F.Braided :=
  (inferInstance : (R.F ⋙ G).Braided)

namespace Rep

variable [R.F.Monoidal] [G.Monoidal]
variable {X Y : ∀ i, C i} {A B : D}

lemma post_η :
    (R.unit.post G).Hom (R.post G).unit (fun _ => 𝟙 _) (η G) := by
  apply Hom.of_comm
  change (R.F ⋙ G).map (𝟙 (𝟙_ _)) ≫ G.map (η R.F) ≫ η G = G.map (η R.F) ≫ η G
  erw [(R.F ⋙ G).map_id, id_comp]

lemma post_δ (x : R.Rep X A) (y : R.Rep Y B) :
    ((x.tensor y).post G).Hom ((x.post G).tensor (y.post G)) (fun _ => 𝟙 _) (δ G A B) := by
  apply Hom.of_comm
  rw [tensor_iso_hom]
  change (R.F ⋙ G).map (𝟙 (x.family ⊗ y.family)) ≫
    (G.map (δ R.F _ _) ≫ δ G _ _) ≫ (G.map x.iso.hom ⊗ₘ G.map y.iso.hom) =
    G.map (x.tensor y).iso.hom ≫ _
  erw [(R.F ⋙ G).map_id, id_comp, assoc, δ_natural, tensor_iso_hom, G.map_comp, assoc]

lemma post_tlist_δ {J : Type*} {X : J → ∀ i, C i} {A : J → D}
    (x : ∀ j, R.Rep (X j) (A j)) (s : List J) :
    ((tlist x s).post G).Hom (tlist (fun j => (x j).post G) s)
      (fun _ => 𝟙 _) (tensorList.δ G A s) := by
  induction s with
  | nil => exact post_η G
  | cons j s ih =>
    exact ((post_δ G (x j) (tlist x s)).comp (ih.whiskerLeft _)).congr (by simp [tensorList])

lemma post_tpi_δ {J : Type*} [Finite J] {X : J → ∀ i, C i} {A : J → D}
    (x : ∀ j, R.Rep (X j) (A j)) :
    ((tpi x).post G).Hom (tpi (fun j => (x j).post G))
      (fun _ => 𝟙 _) (tensorPi.δ G A) := by
  rw [tpi_def, tpi_def]
  exact post_tlist_δ G x _

end Rep

end Post

section Total

local instance : (⊤ : ObjectProperty (∀ i, C i)).IsMonoidal where
  prop_unit := trivial
  prop_tensor := by intros; trivial

variable (F : (∀ i, C i) ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [MonoidalCategory D] in
instance : (total F).P.IsMonoidal :=
  inferInstanceAs (⊤ : ObjectProperty (∀ i, C i)).IsMonoidal

instance [F.Monoidal] : (total F).F.Monoidal :=
  (inferInstance : ((⊤ : ObjectProperty (∀ i, C i)).ι ⋙ F).Monoidal)

instance [∀ i, BraidedCategory (C i)] [BraidedCategory D]
    [F.Braided] : (total F).F.Braided :=
  (inferInstance : ((⊤ : ObjectProperty (∀ i, C i)).ι ⋙ F).Braided)

end Total

section Eval

variable {i : I} {F : C i ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

omit [MonoidalCategory D] in
instance : (eval i F).P.IsMonoidal :=
  inferInstanceAs (total (Pi.eval C i ⋙ F)).P.IsMonoidal

instance [F.Monoidal] : (eval i F).F.Monoidal :=
  (inferInstance : (total (Pi.eval C i ⋙ F)).F.Monoidal)

instance [∀ i, BraidedCategory (C i)] [BraidedCategory D]
    [F.Braided] : (eval i F).F.Braided :=
  (inferInstance : (total (Pi.eval C i ⋙ F)).F.Braided)

namespace Rep

variable [F.Monoidal]
variable {X Y : ∀ i, C i} {A B : D}

lemma evalIso_unit_hom :
    (eval i F).unit.evalIso.hom = η F := by
  change F.map (𝟙 (𝟙_ _)) ≫ F.map (𝟙 (𝟙_ _)) ≫ η F = _
  simp

lemma evalIso_tensor_hom (x : (eval i F).Rep X A) (y : (eval i F).Rep Y B) :
    (x.tensor y).evalIso.hom =
      δ F (X i) (Y i) ≫ (x.evalIso.hom ⊗ₘ y.evalIso.hom) := by
  refine (tensor_iso_hom x y).trans ?_
  change (F.map (𝟙 (X i ⊗ Y i)) ≫ F.map (𝟙 (X i ⊗ Y i)) ≫ δ F (X i) (Y i)) ≫ _ = _
  simp
  rfl

lemma evalIso_tlist_hom {J : Type*} {X : J → ∀ i, C i} {A : J → D}
    (x : ∀ j, (eval i F).Rep (X j) (A j)) (s : List J) :
    (tlist x s).evalIso.hom = tensorList.δ F (fun j => X j i) s ≫
      tensorList.map (fun j => (x j).evalIso.hom) s := by
  induction s with
  | nil => exact evalIso_unit_hom.trans (comp_id _).symm
  | cons j s ih =>
    simp only [tlist, tensorList, evalIso_tensor_hom, ih, tensorList.δ, tensorList.map, assoc,
      whiskerLeft_comp_tensorHom]

lemma evalIso_tpi_hom {J : Type*} [Finite J] {X : J → ∀ i, C i} {A : J → D}
    (x : ∀ j, (eval i F).Rep (X j) (A j)) :
    (tpi x).evalIso.hom = tensorPi.δ F (fun j => X j i) ≫
      tensorPi.map (fun j => (x j).evalIso.hom) := by
  rw [tpi_def]
  exact evalIso_tlist_hom x _

end Rep

end Eval

section Single

variable {E : Type*} [Category* E] [Abelian E] [MonoidalCategory E]
variable (F : E ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Monoidal]

lemma functor_η :
    (functorObj F (𝟙_ _)).Hom (ofFunctor F).unit (fun _ => 𝟙 _) (η F) := by
  rw [← Rep.evalIso_unit_hom (C := fun _ => E) (i := ())]
  exact Rep.hom_iso _

lemma functor_δ (X Y : E) :
    (functorObj F (X ⊗ Y)).Hom ((functorObj F X).tensor (functorObj F Y))
      (fun _ => 𝟙 _) (δ F X Y) := by
  have h := Rep.evalIso_tensor_hom (functorObj F X) (functorObj F Y)
  change _ = δ F X Y ≫ (𝟙 _ ⊗ₘ 𝟙 _) at h
  rw [id_tensorHom_id, comp_id] at h
  rw [← h]
  exact Rep.hom_iso _

lemma functor_tpi_δ {J : Type*} [Finite J] (X : J → E) :
    (functorObj F (tensorPi X)).Hom (Rep.tpi (fun j => functorObj F (X j)))
      (fun _ => 𝟙 _) (tensorPi.δ F X) := by
  have h := Rep.evalIso_tpi_hom (fun j => functorObj F (X j))
  change _ = tensorPi.δ F X ≫ tensorPi.map (fun _ => 𝟙 _) at h
  rw [tensorPi.map_id, comp_id] at h
  rw [← h]
  exact Rep.hom_iso _

end Single

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.TensorMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Tensor

/-!
# Rank ultralimits: transport with tensor products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

open MonoidalCategory Transport.Rep
open Functor.LaxMonoidal Functor.OplaxMonoidal

section

variable [∀ i, MonoidalCategory (C i)] [U.Multiplicative]

namespace Ultra

instance : U.transport.P.IsMonoidal :=
  inferInstanceAs U.Bounded.IsMonoidal

variable [∀ i, TensorExact (C i)]

instance : U.transport.F.Monoidal := (inferInstance : U.Q.Monoidal)
instance [∀ i, BraidedCategory (C i)] : U.transport.F.Braided :=
  (inferInstance : U.Q.Braided)

lemma unit_refl : U.transport.unit = U.refl (𝟙_ _) :=
  iso_injective (Iso.ext (by rfl))

lemma tensor_refl (A B : U.UL) : (U.refl A).tensor (U.refl B) = U.refl (A ⊗ B) := by
  apply iso_injective
  apply Iso.ext
  rw [tensor_iso_hom]
  change 𝟙 _ ≫ (𝟙 A ⊗ₘ 𝟙 B) = 𝟙 _
  simp

lemma cut_tensor (A B : U.UL) (S : ∀ i, Subobject (A.rep i)) (T : ∀ i, Subobject (B.rep i)) :
    U.cut (A ⊗ B) (fun i => (S i).tensor (T i)) = (U.cut A S).tensor (U.cut B T) := by
  apply (U.sub_cut _ _).unique
  rw [← U.tensor_refl]
  exact (U.sub_cut _ S).tensor (U.sub_cut _ T)

end Ultra

end

namespace Transport.Rep

variable {U}
variable {X Y : ∀ i, C i} {A B : U.UL}
variable {x : U.Rep X A} {y : U.Rep Y B}

/-- Representation is canonical up to equality of representing families. -/
inductive OnNose {A : U.UL} : {X : ∀ i, C i} → U.Rep X A → Prop where
  | refl : OnNose (U.refl A)

lemma OnNose.rep (h : OnNose x) : A.rep = X := by cases h; rfl

lemma OnNose.rep_apply (h : OnNose x) (i) : A.rep i = X i := congrFun h.rep i

lemma Hom.arrow {f : ∀ i, X i ⟶ Y i} {a : A ⟶ B} (h : x.Hom y f a)
    (hx : OnNose x) (hy : OnNose y) :
    U.arrow A B (fun i => eqToHom (hx.rep_apply i) ≫ f i ≫ eqToHom (hy.rep_apply i).symm) = a := by
  cases hx
  cases hy
  exact (U.hom_arrow ..).eq_of h (by simp)

lemma Sub.ul_cut {S : ∀ i, Subobject (X i)} {P : Subobject A}
    (h : x.Sub S P) (hx : OnNose x) :
    U.cut A (fun i => (S i).pull (eqToHom (hx.rep_apply i))) = P := by
  cases hx
  exact (U.sub_cut ..).eq_of h (by simp)

variable [∀ i, MonoidalCategory (C i)] [U.Multiplicative] [∀ i, TensorExact (C i)]

lemma OnNose.unit : OnNose U.transport.unit := by
  rw [U.unit_refl]
  exact .refl

protected lemma OnNose.tensor (hx : OnNose x) (hy : OnNose y) : OnNose (x.tensor y) := by
  cases hx
  cases hy
  rw [U.tensor_refl]
  exact .refl

lemma OnNose.list {J : Type*} {X : J → ∀ i, C i} {A : J → U.UL}
    {x : ∀ j, U.Rep (X j) (A j)} (h : ∀ j, OnNose (x j)) (s : List J) :
    OnNose (tlist x s) := by
  induction s with
  | nil => exact OnNose.unit
  | cons j s ih => exact (h j).tensor ih

lemma OnNose.pi {J : Type*} [Finite J] {X : J → ∀ i, C i} {A : J → U.UL}
    {x : ∀ j, U.Rep (X j) (A j)} (h : ∀ j, OnNose (x j)) :
    OnNose (tpi x) := by
  rw [tpi_def]
  exact OnNose.list h _

end Transport.Rep

namespace Ultra

variable [∀ i, MonoidalCategory (C i)] [U.Multiplicative] [∀ i, TensorExact (C i)]
variable {J : Type*} [Finite J]

lemma tpi_refl (X : J → U.UL) : OnNose (tpi fun j => U.refl (X j)) :=
  .pi (fun _ => .refl)

lemma tensorPi_rep (X : J → U.UL) (i) :
    (tensorPi X).rep i = tensorPi (fun j => (X j).rep i) :=
  (U.tpi_refl X).rep_apply i

lemma tensorPi_map_arrow {X Y : J → U.UL} (f : ∀ j i, (X j).rep i ⟶ (Y j).rep i) :
    tensorPi.map (fun j => U.arrow (X j) (Y j) (f j)) =
      U.arrow _ _ (fun i => eqToHom (U.tensorPi_rep X i) ≫ tensorPi.map (fun j => f j i) ≫
        eqToHom (U.tensorPi_rep Y i).symm) :=
  ((tpi_map (fun j => U.hom_arrow _ _ (f j))).arrow (U.tpi_refl X) (U.tpi_refl Y)).symm

lemma tensorAll_cut {X : J → U.UL} (S : ∀ j i, Subobject ((X j).rep i)) :
    Subobject.tensorAll (fun j => U.cut (X j) (S j)) =
      U.cut _ (fun i => (Subobject.tensorAll fun j => S j i).pull (eqToHom (U.tensorPi_rep X i))) :=
  ((tensorAll (fun j => U.sub_cut _ (S j))).ul_cut (U.tpi_refl X)).symm

end Ultra

namespace Ultra

variable {A : Type*} [Category* A] (F : ∀ i, A ⥤ C i) (h : U.Lands F)

abbrev intoRep (X : A) : U.Rep (fun i => (F i).obj X) ((U.into F h).obj X) :=
  U.refl ((U.into F h).obj X)

lemma intoRep_map {X Y : A} (f : X ⟶ Y) :
    (U.intoRep F h X).Hom (U.intoRep F h Y)
      (fun i => (F i).map f) ((U.into F h).map f) :=
  U.hom_arrow ((U.into F h).obj X) ((U.into F h).obj Y) _

lemma intoRep_fmap {X : A} (S : Subobject X) :
    (U.intoRep F h X).Sub (fun i => S.fmap (F i)) (S.fmap (U.into F h)) := by
  rw [fmap_into]
  exact U.sub_cut ((U.into F h).obj X) _

variable [∀ i, MonoidalCategory (C i)] [U.Multiplicative] [∀ i, TensorExact (C i)]
  [MonoidalCategory A] [∀ i, (F i).Monoidal]

lemma intoRep_η :
    (U.intoRep F h (𝟙_ _)).Hom U.transport.unit (fun i => η (F i)) (η (U.into F h)) := by
  rw [unit_refl]
  exact U.hom_arrow ((U.into F h).obj (𝟙_ _)) (𝟙_ _) _

lemma intoRep_δ (X Y : A) :
    (U.intoRep F h (X ⊗ Y)).Hom ((U.intoRep F h X).tensor (U.intoRep F h Y))
      (fun i => δ (F i) X Y) (δ (U.into F h) X Y) := by
  unfold intoRep
  rw [tensor_refl]
  exact U.hom_arrow ..

lemma intoRep_tlist_δ {J : Type*} (X : J → A) (s : List J) :
    (U.intoRep F h (tensorList X s)).Hom (tlist (fun j => U.intoRep F h (X j)) s)
      (fun i => tensorList.δ (F i) X s) (tensorList.δ (U.into F h) X s) := by
  induction s with
  | nil => exact U.intoRep_η F h
  | cons j s ih => exact (U.intoRep_δ F h (X j) (tensorList X s)).comp (ih.whiskerLeft _)

lemma intoRep_tpi_δ {J : Type*} [Finite J] (X : J → A) :
    (U.intoRep F h (tensorPi X)).Hom (tpi (fun j => U.intoRep F h (X j)))
      (fun i => tensorPi.δ (F i) X) (tensorPi.δ (U.into F h) X) := by
  rw [tpi_def]
  exact intoRep_tlist_δ ..

end Ultra

namespace Transport.Rep

variable {U}
variable {J : Type*} {D : J → Type*} [∀ j, Category* (D j)] [∀ j, Abelian (D j)]
variable {V : Ultra D} {r : J → I} {F : ∀ j, C (r j) ⥤ D j}
  [∀ j, PreservesFiniteLimits (F j)] [∀ j, PreservesFiniteColimits (F j)]
  (h : U.Respects V r F)

variable {X Y : ∀ i, C i} {A B : U.UL}
variable {x : U.Rep X A} {y : U.Rep Y B}

/-- Map a representation along an exact family respecting bounded and null families. -/
def ulMap (x : U.Rep X A) :
    V.Rep (fun j => (F j).obj (X (r j))) ((U.map V r F h).obj A) :=
  ⟨((U.map V r F h).obj x.base).bounded, (U.map V r F h).mapIso x.baseIso⟩

lemma ulMap_refl (A : U.UL) : (U.refl A).ulMap h = V.refl ((U.map V r F h).obj A) :=
  iso_injective (Iso.ext ((U.map V r F h).map_id A))

lemma Hom.ulMap {f : ∀ i, X i ⟶ Y i} {a : A ⟶ B} (k : x.Hom y f a) :
    (x.ulMap h).Hom (y.ulMap h) (fun j => (F j).map (f (r j))) ((U.map V r F h).map a) := by
  apply Hom.of_comm
  change V.arrow ((U.map V r F h).obj x.base) ((U.map V r F h).obj y.base) _ ≫
    (U.map V r F h).map y.baseIso.hom = (U.map V r F h).map x.baseIso.hom ≫ _
  rw [← U.map_arrow, ← CategoryTheory.Functor.map_comp, k.base_comm, CategoryTheory.Functor.map_comp]

lemma Sub.ulMap {S : ∀ i, Subobject (X i)} {P : Subobject A} (k : x.Sub S P) :
    (x.ulMap h).Sub (fun j => (S (r j)).fmap (F j)) (P.fmap (U.map V r F h)) :=
  (k.arrow.ulMap h).image

variable [∀ i, MonoidalCategory (C i)] [U.Multiplicative] [∀ i, TensorExact (C i)]
  [∀ j, MonoidalCategory (D j)] [V.Multiplicative] [∀ j, TensorExact (D j)]
  [∀ j, (F j).Monoidal]

lemma ulMap_η :
    (U.transport.unit.ulMap h).Hom V.transport.unit (fun j => η (F j)) (η (U.map V r F h)) := by
  rw [U.unit_refl, V.unit_refl, ulMap_refl]
  exact V.hom_arrow ..

lemma ulMap_δ (x : U.Rep X A) (y : U.Rep Y B) :
    ((x.tensor y).ulMap h).Hom ((x.ulMap h).tensor (y.ulMap h))
      (fun j => δ (F j) _ _) (δ (U.map V r F h) A B) := by
  apply Hom.of_comm
  rw [tensor_iso_hom]
  let M := U.map V r F h
  change δ M x.base y.base ≫ 𝟙 _ ≫ (M.map x.baseIso.hom ⊗ₘ M.map y.baseIso.hom) =
    M.map (x.tensor y).iso.hom ≫ _
  rw [Category.id_comp, δ_natural, tensor_iso_hom]
  congr 2
  exact (Category.id_comp _).symm

lemma ulMap_tlist_δ {K : Type*} {X : K → ∀ i, C i} {A : K → U.UL}
    (x : ∀ k, U.Rep (X k) (A k)) (s : List K) :
    ((tlist x s).ulMap h).Hom (tlist (fun k => (x k).ulMap h) s)
      (fun j => tensorList.δ (F j) _ s) (tensorList.δ (U.map V r F h) A s) := by
  induction s with
  | nil => exact ulMap_η h
  | cons k s ih => exact ((x k).ulMap_δ h (tlist x s)).comp (ih.whiskerLeft _)

lemma ulMap_tpi_δ {K : Type*} [Finite K] {X : K → ∀ i, C i} {A : K → U.UL}
    (x : ∀ k, U.Rep (X k) (A k)) :
    ((tpi x).ulMap h).Hom (tpi (fun k => (x k).ulMap h))
      (fun j => tensorPi.δ (F j) _) (tensorPi.δ (U.map V r F h) A) := by
  rw [tpi_def, tpi_def]
  exact ulMap_tlist_δ ..

end Transport.Rep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

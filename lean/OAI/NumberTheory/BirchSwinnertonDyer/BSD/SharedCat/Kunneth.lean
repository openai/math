module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Thin
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Bichain.Quasi

/-!
# Exactness properties and Künneth for box

If X,Y have projective concentrated cohomology and
the product is exact fixing terms of Y and the cohomology
of X (or the symmetric condition), then likewise their
box has concentrated cohomology and cup is an isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive _root_.HomologicalComplex HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]

/-- Bundle the two preservation assertions. -/
def IsExactFunctor (F : A ⥤ B) : Prop :=
  PreservesFiniteLimits F ∧ PreservesFiniteColimits F

namespace IsExactFunctor

lemma auto (F : A ⥤ B) [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    IsExactFunctor F := ⟨inferInstance, inferInstance⟩

lemma iso {F G : A ⥤ B} (h : IsExactFunctor F) (e : F ≅ G) : IsExactFunctor G := by
  obtain ⟨_, _⟩ := h
  exact ⟨preservesFiniteLimits_of_natIso e, preservesFiniteColimits_of_natIso e⟩

variable [Abelian A] [Abelian B] {F : A ⥤ B} [F.Additive]

lemma ses (h : IsExactFunctor F)
    {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g) :
    IsSES (F.map f) (F.map g) := by
  obtain ⟨_, _⟩ := h
  exact e.map F

lemma of_ses
    (h : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}, IsSES f g → IsSES (F.map f) (F.map g)) :
    IsExactFunctor F :=
  ((Functor.exact_tfae F).out 1 4).mp (fun _ e => (h (ShortComplex.ShortExact.ses e)).shortExact)

lemma zero (h : ∀ X, IsZero (F.obj X)) : IsExactFunctor F := by
  refine of_ses ?_
  intro X Y Z f g e
  have := (h X).isIso (h Y) (F.map f)
  have := (h Y).isIso (h Z) (F.map g)
  refine ⟨⟨(h X).eq_of_src _ _, ?_⟩, inferInstance, inferInstance⟩
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  rw [(h Y).eq_of_tgt (kernel.ι _) 0, zero_comp]

lemma qi (h : IsExactFunctor F) {X Y : CochainComplex A ℤ} (f : X ⟶ Y)
    [QuasiIso f] : QuasiIso ((F.mapHomologicalComplex _).map f) := by
  obtain ⟨_,_⟩ := h
  infer_instance

end IsExactFunctor

namespace BiAdd

variable [Abelian A] [Abelian B] [Abelian C] (F : BiAdd A B C)
  {X X' X'' : CochainComplex A ℤ} {Y Y' Y'' : CochainComplex B ℤ}

def Flat₁ (X : CochainComplex A ℤ) : Prop :=
  ∀ i, IsExactFunctor (F.left (X.X i))

abbrev Flat₂ (Y : CochainComplex B ℤ) : Prop := F.flip.Flat₁ Y

lemma left_exact_iso {P Q} (h : IsExactFunctor (F.left P)) (e : P ≅ Q) :
    IsExactFunctor (F.left Q) := h.iso (F.toFunctor.mapIso e)

lemma flat₁_thin {i} (hx : Thin X i) (h : IsExactFunctor (F.left (X.X i))) :
    F.Flat₁ X := by
  intro j
  by_cases e : j = i
  · subst j; exact h
  exact .zero (F.isZero₁ (hx j e))

variable [CochainLower X] [CochainLower Y]
  [CochainLower X'] [CochainLower X''] [CochainLower Y'] [CochainLower Y'']

lemma box_ses₂ (h : F.Flat₁ X) {f : Y ⟶ Y'} {g : Y' ⟶ Y''} (e : IsSES f g) :
    IsSES (F.boxMap (𝟙 X) f) (F.boxMap (𝟙 X) g) := by
  refine Bichain.mapSES (.of_f fun i => .of_f fun j => ?_)
  rw [bicMap_f_f, bicMap_f_f, id_f]
  exact (h i).ses (e.f j)

lemma box_ses₁ (h : F.Flat₂ Y) {f : X ⟶ X'} {g : X' ⟶ X''} (e : IsSES f g) :
    IsSES (F.boxMap f (𝟙 Y)) (F.boxMap g (𝟙 Y)) := by
  refine Bichain.mapSES (.of_f fun i => .of_f fun j => ?_)
  rw [bicMap_f_f, bicMap_f_f, id_f]
  exact (h j).ses (e.f i)

lemma box_qi₂ (h : F.Flat₁ X) (f : Y ⟶ Y') [QuasiIso f] :
    QuasiIso (F.boxMap (𝟙 X) f) := by
  refine Bichain.quasiIso_vertical _ (fun i => ?_)
  have w : (F.bicMap (𝟙 X) f).f i =
      ((F.left (X.X i)).mapHomologicalComplex _).map f := by
    ext j
    rw [bicMap_f_f]; rfl
  rw [w]
  exact (h i).qi f

lemma box_qi₁ (h : F.Flat₂ Y) (f : X ⟶ X') [QuasiIso f] :
    QuasiIso (F.boxMap f (𝟙 Y)) := by
  have := F.flip.box_qi₂ h f
  rw [← quasiIso_iff_comp_right (F.boxMap f (𝟙 Y)) (F.boxFlip X' Y).hom,
    boxFlip_nat]
  infer_instance

lemma box_qi (h : F.Flat₁ X ∧ F.Flat₂ Y' ∨ F.Flat₂ Y ∧ F.Flat₁ X')
    (f : X ⟶ X') (g : Y ⟶ Y') [QuasiIso f] [QuasiIso g] :
    QuasiIso (F.boxMap f g) := by
  rcases h with ⟨h₁,h₂⟩|⟨h₂,h₁⟩
  · have := F.box_qi₂ h₁ g
    have := F.box_qi₁ h₂ f
    rw [← id_comp f, ← comp_id g, ← comp_boxMap]
    infer_instance
  · have := F.box_qi₁ h₂ f
    have := F.box_qi₂ h₁ g
    rw [← comp_id f, ← id_comp g, ← comp_boxMap]
    infer_instance

variable {i j n : ℤ}

lemma boxπ_ι (h : i+j=n) (thin : Thin X i ∨ Thin Y j) :
    F.boxπ X Y i j n h ≫ F.boxι X Y i j n h = 𝟙 _ := by
  refine boxι_ext _ _ _ (fun a b hab => ?_)
  by_cases e : a = i
  · subst a
    have eb : b = j := by omega
    subst b; simp
  rcases thin with tx | ty
  · exact (F.isZero₁ (tx a e) _).eq_of_src _ _
  · exact (F.isZero₂ _ (ty b (by omega))).eq_of_src _ _

@[simps]
def boxιIso (h : i+j=n) (thin : Thin X i ∨ Thin Y j) :
    F.obj (X.X i) (Y.X j) ≅ (F.box X Y).X n where
  hom := F.boxι X Y i j n h
  inv := F.boxπ X Y i j n h
  hom_inv_id := F.boxι_π ..
  inv_hom_id := F.boxπ_ι h thin

lemma thin_box (tx : Thin X i) (ty : Thin Y j) (h : i+j=n) :
    Thin (F.box X Y) n := by
  intro m hm
  exact (F.isZero₁ (tx (m-j) (by omega)) _).of_iso
    (F.boxιIso (sub_add_cancel m j) (.inr ty)).symm

omit [CochainLower X] [CochainLower Y] in
def KFlat (X : CochainComplex A ℤ) (Y : CochainComplex B ℤ) (i j : ℤ) : Prop :=
  IsExactFunctor (F.left (X.homology i)) ∧ F.Flat₂ Y ∨
    IsExactFunctor (F.right (Y.homology j)) ∧ F.Flat₁ X

variable [Projective (X.homology i)] [Projective (Y.homology j)]
  {Z : CochainComplex C ℤ}

theorem kunneth (hx : ThinH X i) (hy : ThinH Y j) (k : F.KFlat X Y i j)
    (p : F.box X Y ⟶ Z) [QuasiIso p] (h : i+j=n) :
    ThinH Z n ∧ ∀ μ, Cup p i j n h μ → IsIso μ := by
  obtain ⟨X', tx, ⟨ex⟩⟩ := Thin.exists_one (X.homology i) i
  obtain ⟨Y', ty, ⟨ey⟩⟩ := Thin.exists_one (Y.homology j) j
  have := tx.lower
  have := ty.lower
  have := Projective.of_iso ex.symm inferInstance
  have := Projective.of_iso ey.symm inferInstance
  obtain ⟨f, hf, _⟩ := tx.exists_qi hx ex
  obtain ⟨g, hg, _⟩ := ty.exists_qi hy ey
  have : QuasiIso (F.boxMap f g) := by
    apply box_qi
    rcases k with ⟨kx,ky⟩|⟨ky,kx⟩
    · exact .inl ⟨F.flat₁_thin tx (F.left_exact_iso kx ex.symm),ky⟩
    · exact .inr ⟨F.flip.flat₁_thin ty (F.flip.left_exact_iso ky ey.symm),kx⟩
  have t := F.thin_box tx ty h
  refine ⟨t.thinH.transfer (F.boxMap f g ≫ p), fun μ hm => ?_⟩
  let d := F.boxιIso (Y := Y') h (.inl tx)
  have w : (F.iso ex ey).hom ≫ μ =
      d.hom ≫ t.hIso.hom ≫ homologyMap (F.boxMap f g ≫ p) n :=
    (hm.rep hf hg).congr ((t.rep_map _).pre d.hom) (by simp [d])
  rw [← isIso_comp_left_iff (F.iso ex ey).hom, w]
  infer_instance

end BiAdd
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

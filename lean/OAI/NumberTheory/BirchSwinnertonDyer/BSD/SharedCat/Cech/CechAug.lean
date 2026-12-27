module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cech.CechZero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Attach

/-!
# Čech augmentations

For a cone s on a chart diagram, the augmentation is a map from the cone point
to the Čech complex, supported in Čech degree zero.

* `Cech.aug` for diagrams in complexes.
* `Cech.augObj` for diagrams in the base category.
-/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cech

open Chart HomologicalComplex

variable {I : Type w} [LinearOrder I] [Finite I] {C : Type u} [Category.{v} C]

section total

variable [Preadditive C] [HasLimitsOfShape (Discrete (Chart I)) C]
  {X Y : ChDiagram (Chart I) C}

/-- Augmentation to Čech total complex. -/
def aug (s : Cone X) : s.pt ⟶ (cech I).total X :=
  (cech I).attach X s.π.app (δ_cone X s)

@[reassoc]
lemma aug_π (s : Cone X) (n y) (hy : (cech I).deg y = 0) :
    (aug s).f n ≫ (cech I).totalπ X n n y = (s.π.app y).f n :=
  (cech I).attach_π X _ (δ_cone X s) n y hy

@[reassoc]
lemma aug_π_zero (s : Cone X) (n q y) (h : n ≠ q) :
    (aug s).f n ≫ (cech I).totalπ X n q y = 0 :=
  (cech I).attach_π_zero X _ (δ_cone X s) n q y h

lemma aug_naturality (s : Cone X) (t : Cone Y) (f : X ⟶ Y) (a : s.pt ⟶ t.pt)
    (h : ∀ y, a ≫ t.π.app y = s.π.app y ≫ f.app y) :
    a ≫ aug t = aug s ≫ (cech I).totalMap f :=
  (cech I).attach_naturality X _ (δ_cone X s) _ (δ_cone Y t) f a (fun y _ => h y)

lemma inc_vertex {y : Chart I} (hy : y.Vertex) (x) : (cech I).inc x y = 0 := by
  by_contra h
  have := (cech I).step h
  have := deg_zero.mpr hy
  have := deg_nonneg x
  omega

variable (X) in
/-- Evaluation via a vertex. Not canonical when the chart overlaps. -/
def project (y : Chart I) : (cech I).total X ⟶ X.obj y :=
  (cech I).take₀ X y.vertex (deg_zero.mpr y.vertex_vertex) (inc_vertex y.vertex_vertex) ≫
    X.map (homOfLE y.vertex_le)

variable (X) in
lemma project_f (y : Chart I) (n) :
    (project X y).f n =
      (cech I).totalπ X n n y.vertex ≫ (X.map (homOfLE y.vertex_le)).f n := rfl

variable (X) in
lemma project_f_vertex (y : Chart I) (n) (hy : y.Vertex) :
    (project X y).f n = (cech I).totalπ X n n y := by
  have h (x) (h : x = y) (f : x ⟶ y) :
      (cech I).totalπ X n n x ≫ (X.map f).f n = (cech I).totalπ X n n y := by
    subst x; rw [show f = 𝟙 y from Subsingleton.elim ..]; simp
  rw [project_f]
  exact h _ (hy.eq_of_le y.vertex_le) _

@[reassoc]
lemma aug_project (s : Cone X) (y : Chart I) :
    aug s ≫ project X y = s.π.app y := by
  rw [project, aug, Cell.attach_take₀_assoc, s.w]

@[reassoc]
lemma project_naturality (f : X ⟶ Y) (y : Chart I) :
    (cech I).totalMap f ≫ project Y y = project X y ≫ f.app y := by
  rw [project, Cell.totalMap_take₀_assoc, ← f.naturality, project, Category.assoc]

end total

variable {X Y : Chart I ⥤ C}

section object

variable [Preadditive C] [(cech I).HasCochain C] [HasZeroObject C]

/-- Augmentation to Čech cochain complex. -/
def augObj (s : Cone X) : (single C _ 0).obj s.pt ⟶ (cech I).cochain X :=
  mkHomFromSingle (lift X s) (by rintro _ rfl; exact lift_d X s)

lemma augObj_f (s : Cone X) :
    (augObj s).f 0 = (singleObjXSelf _ _ s.pt).hom ≫ lift X s :=
  mkHomFromSingle_f ..

lemma augObj_naturality (s : Cone X) (t : Cone Y) (f : X ⟶ Y) (a : s.pt ⟶ t.pt)
    (h : ∀ y, a ≫ t.π.app y = s.π.app y ≫ f.app y) :
    (single C _ 0).map a ≫ augObj t = augObj s ≫ (cech I).cochainMap f := by
  apply from_single_hom_ext
  rw [comp_f, comp_f, augObj_f, augObj_f, single_map_f_self,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
  congr 1
  apply Cell.π_ext
  intro y hy
  rw [Category.assoc, lift_π _ _ _ hy, Category.assoc, Cell.cochainMap_π,
    ← Category.assoc, lift_π _ _ _ hy]
  exact h y

end object

variable [Abelian C]

lemma homologyMap_augObj (s : Cone X) :
    homologyMap (augObj s) 0 = (singleObjHomologySelfIso _ 0 s.pt).hom ≫ sectionLift X s := by
  rw [augObj, CochainComplex.homologyMap_fromSingle]
  rfl

lemma quasiIsoAt_augObj (s : Cone X) :
    QuasiIsoAt (augObj s) 0 ↔ Nonempty (IsLimit s) := by
  rw [quasiIsoAt_iff_isIso_homologyMap, homologyMap_augObj,
    (sectionIsLimit X).nonempty_isLimit_iff_isIso_lift]
  change _ ↔ IsIso (sectionLift X s)
  constructor
  · intro; exact IsIso.of_isIso_comp_left (singleObjHomologySelfIso (.up ℤ) 0 s.pt).hom _
  · intro; infer_instance

lemma quasiIso_augObj (s : Cone X) :
    QuasiIso (augObj s) ↔ Nonempty (IsLimit s) ∧ ((cech I).cochain X).IsLE 0 := by
  rw [← quasiIsoAt_augObj, CochainComplex.isLE_iff]
  constructor
  · intro h
    refine ⟨inferInstance, fun i hi => (exactAt_iff_of_quasiIsoAt (augObj s) i).mp ?_⟩
    exact exactAt_single_obj _ _ _ _ hi.ne'
  · rintro ⟨h,hle⟩
    constructor
    intro i
    rcases lt_trichotomy i 0 with hi|rfl|hi
    · rw [quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ _ hi.ne)]
      exact CochainComplex.exactAt_of_isGE _ 0 i hi
    · exact h
    · rw [quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ _ hi.ne')]
      exact hle i hi

end Cech
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer

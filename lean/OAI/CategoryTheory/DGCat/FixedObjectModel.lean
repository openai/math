import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.SmallObject.Basic
import OAI.CategoryTheory.ModuleCat.FilteredColimit

/-!
Sphere and disk inclusions generate the model structure on categories with a fixed object set.
-/

namespace OAI.CategoryTheory.DGCat.FixedObjects.FilteredColimit

open OAI.Algebra.BigradedComplex Function BigradedDG BigradedDG.Subquotient _root_.CategoryTheory
  Limits
noncomputable section

open ModuleCat.FilteredColimit
variable {ι J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ FixedObjects ι)

@[implicit_reducible] def homDiagram (a b : ι) : J⥤ _root_.ModuleCat.{0} ℂ where
 obj i := ModuleCat.of ℂ ((F.obj i).homComplex a b)
 map f := ModuleCat.ofHom (Hom.homMap (F.map f) a b).map
 map_id i:= by ext x; exact Hom.congr_apply (F.map_id i) a b x
 map_comp f g:=by ext x; exact Hom.congr_apply (F.map_comp f g) ..

abbrev stageHom (i : J) (a b : ι) := (F.obj i).homComplex a b

abbrev colimitModule a b := (colimit (homDiagram F a b)).carrier

variable (a b : ι)

abbrev homSpace := colimitModule F a b

instance : AddCommGroup (homSpace F a b) :=
  inferInstanceAs (AddCommGroup (colimit (homDiagram F a b)).carrier)

instance : Module ℂ (homSpace F a b) :=
  inferInstanceAs (Module ℂ (colimit (homDiagram F a b)).carrier)

abbrev inclusionLinear (i) : (stageHom F i a b) →ₗ[ℂ] homSpace F a b :=
  ModuleCat.FilteredColimit.inclusion (homDiagram F a b) i

omit [IsFiltered J] in
@[simp] lemma inclusionLinear_natural {i j : J} (f : i⟶j) (x : (stageHom F i a b)) :
    inclusionLinear F a b j (Hom.homMap (F.map f) a b x) = inclusionLinear F a b i x :=
  transition_inclusion (homDiagram F a b) f x

def descLinear {T : Type} [AddCommGroup T] [Module ℂ T] (g : ∀ i : J, (stageHom F i a b) →ₗ[ℂ] T)
    (e : ∀ (i j : J) (f : i⟶j) x, g j (Hom.homMap (F.map f) a b x) = g i x) :
    homSpace F a b→ₗ[ℂ] T :=
  ModuleCat.FilteredColimit.desc (homDiagram F a b) g e

omit [IsFiltered J] in
lemma descLinear_apply {T : Type} [AddCommGroup T] [Module ℂ T]
    (g : ∀ i : J, (stageHom F i a b) →ₗ[ℂ] T) (e) i x :
    descLinear F a b g e (inclusionLinear F a b i x) = g i x :=
  desc_inclusion ..

private def degreeProj (k : Degree) :=
  descLinear F a b (fun i => (inclusionLinear F a b i).comp (((stageHom F i a b)).cx.proj k))
    (fun i j f x => by

 change inclusionLinear F a b j (((stageHom F j a b)).cx.proj k (Hom.homMap (F.map f) a b x)) = _
 rw [← hom_proj, inclusionLinear_natural]; rfl
 )

lemma exists_representative (x : homSpace F a b) : ∃ i y, inclusionLinear F a b i y = x := by
 obtain ⟨i, u, e⟩ := ModuleCat.FilteredColimit.exists_representative (homDiagram F a b) x; exact ⟨i, u, e⟩

omit [IsFiltered J] in
lemma degreeProj_apply i j x :
    degreeProj F a b i (inclusionLinear F a b j x) = inclusionLinear F a b j
      ((stageHom F j a b).cx.proj i x) :=
  descLinear_apply ..

@[implicit_reducible] def grading : Grading ℂ (homSpace F a b) where
 proj := degreeProj F a b
 proj_idempotent i x:= by obtain ⟨i',x,rfl⟩:=FilteredColimit.exists_representative F a b x; rw [degreeProj_apply,degreeProj_apply,(stageHom F i' a b).cx.proj_idempotent]
 proj_orthogonal i j x h:= by obtain ⟨k,x,rfl⟩:=FilteredColimit.exists_representative F a b x; rw [degreeProj_apply,degreeProj_apply,(stageHom F k a b).cx.proj_orthogonal i j x h,map_zero]
 spans p add gen x := by
   obtain ⟨i, x, rfl⟩ := FilteredColimit.exists_representative F a b x
   induction x using (stageHom F i a b).cx.toGrading.induction with
   | A x y k l=> rw [map_add]; exact add k l
   | H j x h => exact gen j _ (by rw [degreeProj_apply, (stageHom F i a b).cx.mem_component.mp h])

lemma inclusionLinear_degree i j (x) (h : x ∈ (stageHom F i a b).G j) :
    inclusionLinear F a b i x ∈ (grading F a b).component j :=
  (grading F a b).mem_component.mpr (Eq.trans (degreeProj_apply F a b j i x)
      (congrArg _ ((stageHom F i a b).cx.mem_component.mp h)))

private def differential :=
  descLinear F a b (fun i => (inclusionLinear F a b i).comp (stageHom F i a b).d) (fun i j f x => by
   change inclusionLinear F a b j ((stageHom F j a b).d _) = _
   rw [← (Hom.homMap (F.map f) a b).commute_d, inclusionLinear_natural]; rfl)

omit [IsFiltered J] in
lemma differential_apply i x :
    differential F a b (inclusionLinear F a b i x) = inclusionLinear F a b i
      ((stageHom F i a b).d x) :=
  descLinear_apply ..

def complexData : Complex ℂ (homSpace F a b) where
 toGrading := grading F a b
 d := differential F a b
 d_sq x:= by obtain ⟨i,x,rfl⟩:=FilteredColimit.exists_representative F a b x; rw [differential_apply,differential_apply,(stageHom F i a b).dd,map_zero]
 d_mem := by
   intro i x h; rw [← (grading F a b).mem_component.mp h]; obtain ⟨k, x, rfl⟩ := FilteredColimit.exists_representative F a b x
   change differential F a b (degreeProj F a b i (inclusionLinear F a b k x)) ∈ _
   rw [degreeProj_apply, differential_apply]
   exact inclusionLinear_degree F a b k _ _ ((stageHom F k a b).cx.d_mem
       (show (stageHom F k a b).cx.proj i x ∈ (stageHom F k a b).cx.component i from ⟨x, rfl⟩))

@[implicit_reducible] def homComplex := Cochain.bundle (complexData F a b)
attribute [local implicit_reducible] Cochain.bundle
@[implicit_reducible] def inclusionHom i :
    BigradedDG.Hom (stageHom F i a b) (homComplex F a b) where
 map := inclusionLinear F a b i
 preservesDegree _ _ := inclusionLinear_degree F a b _ _ _
 comm x := (differential_apply F a b i x).symm

variable (c : ι)

private def stageComp i : stageHom F i b c →ₗ[ℂ] stageHom F i a b→ₗ[ℂ] homSpace F a c :=
  (LinearMap.llcomp ℂ _ _ _ (inclusionLinear F a c i)).comp ((F.obj i).comp a b c).e

omit [IsFiltered J] in
private lemma stageComp_compatible i j (f : i⟶j) (x y) :
    stageComp F a b c j (transition (homDiagram F b c) f x) (transition (homDiagram F a b) f y) =
      stageComp F a b c i x y := by
 change inclusionLinear F a c j (((F.obj j).comp ..).e (Hom.homMap (F.map f) b c x)
     (Hom.homMap (F.map f) a b y)) = _
 rw [← Hom.map_comp, inclusionLinear_natural]; rfl

private def compLinear :=
  bilinearDesc (homDiagram F b c) (homDiagram F a b) (stageComp F a b c)
    (stageComp_compatible F a b c)

lemma compLinear_apply i x y :
    compLinear F a b c (inclusionLinear F b c i x) (inclusionLinear F a b i y) =
      inclusionLinear F a c i (((F.obj i).comp a b c).e x y) :=
  bilinearDesc_inclusion _ _ _ (stageComp_compatible F a b c) ..

lemma exists_common_stage (x : homComplex F a b) (y : homComplex F b c) :
    ∃ i u v, inclusionHom F a b i u = x ∧ inclusionHom F b c i v = y :=
  ModuleCat.FilteredColimit.exists_common_stage (homDiagram F a b) (homDiagram F b c) x y

lemma exists_graded_common_stage {k l : Degree} (x : homComplex F a b) (y : homComplex F b c)
    (e : x ∈ (homComplex F a b).G k) (f : y ∈ (homComplex F b c).G l) :
    ∃ i u v, u ∈ (stageHom F i a b).G k ∧ v ∈ (stageHom F i b c).G l ∧ inclusionHom F a b i u = x ∧
      inclusionHom F b c i v = y := by
 obtain ⟨i, u, v, rfl, rfl⟩ := FilteredColimit.exists_common_stage F a b c x y
 refine ⟨i, _, _, ⟨u, rfl⟩, ⟨v, rfl⟩, (hom_proj _ k u).trans
     ((homComplex F a b).cx.mem_component.mp e), (hom_proj _ l v).trans
     ((homComplex F b c).cx.mem_component.mp f)⟩

@[implicit_reducible] def comp :
    Pairing (homComplex F b c) (homComplex F a b) (homComplex F a c) where
 e := compLinear F a b c
 deg k l y x e f:= by obtain ⟨i,u,v,t,h,rfl,rfl⟩:= exists_graded_common_stage F a b c x y f e; erw [compLinear_apply]; exact (inclusionHom F a c i).preservesDegree (((F.obj i).comp a b c).deg h t)
 diff := by
   intro k y h x
   induction x using (homComplex F a b).cx.toGrading.induction with
   | A x z p q => rw [map_add,map_add,map_add,map_add,map_add,smul_add,p,q]; abel
   | H i x f =>
     obtain ⟨j, u, v, t, g, rfl, rfl⟩ := exists_graded_common_stage F a b c x y f h
     erw [compLinear_apply, differential_apply, ((F.obj j).comp a b c).diff g u, map_add, map_smul,
         differential_apply, differential_apply, compLinear_apply, compLinear_apply]
/-- The identity can be represented at any stage. -/
private def unit a :=
  inclusionLinear F a a (Classical.choice (IsFiltered.nonempty) ) ((F.obj _).unit a)

lemma exists_stage_unit : ∃ j : J, unit F a = inclusionLinear F a a j ((F.obj j).unit a) := by
  refine ⟨_, rfl⟩

lemma inclusionLinear_unit (i : J) : inclusionLinear F a a i ((F.obj i).unit a) = unit F a := by
 obtain ⟨j, t⟩ := exists_stage_unit F a; obtain ⟨k, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs i j
 rw [t, ← inclusionLinear_natural F a a f, ← inclusionLinear_natural F a a g, Hom.map_unit,
     Hom.map_unit]

theorem exists_common_stage_three (d : ι) (x : homComplex F a b) (y : homComplex F b c)
    (z : homComplex F c d) :
    ∃ j u v w, inclusionHom F a b j u = x ∧ inclusionHom F b c j v = y ∧ inclusionHom F c d j w =
      z :=
  ModuleCat.FilteredColimit.exists_common_stage_three (homDiagram F a b) (homDiagram F b c)
    (homDiagram F c d) x y z

lemma comp_inclusionHom i x y :
    (comp F a b c).e (inclusionHom F b c i x) (inclusionHom F a b i y) = inclusionHom F a c i
      (((F.obj i).comp a b c).e x y) :=
  compLinear_apply ..

lemma assoc (d) (z : homComplex F c d) (y : homComplex F b c) (x : homComplex F a b) :
    (comp F a c d).e z ((comp F a b c).e y x) = (comp F a b d).e ((comp F b c d).e z y) x := by
 obtain ⟨j, u, v, w, rfl, rfl, rfl⟩ := FilteredColimit.exists_common_stage_three F a b c d x y z
 rw [comp_inclusionHom, comp_inclusionHom, comp_inclusionHom, comp_inclusionHom, (F.obj j).assoc]

@[implicit_reducible] def obj : FixedObjects ι where
 homComplex := homComplex F
 comp := comp F
 unit := unit F
 unit_closed a:= by obtain ⟨j,t⟩:= exists_stage_unit F a; rw [t]; exact (inclusionHom F a a j).maps_cycles ((F.obj j).unit_closed a)
 comp_unit a b x:= by obtain ⟨j,u,rfl⟩:= FilteredColimit.exists_representative F a b x; erw [← inclusionLinear_unit F a j, compLinear_apply,(F.obj j).comp_unit]
 unit_comp a b x:= by obtain ⟨j,u,rfl⟩:= FilteredColimit.exists_representative F a b x; erw [← inclusionLinear_unit F b j, compLinear_apply,(F.obj j).unit_comp]
 assoc {a b c d} z y x := assoc F a b c d z y x

@[implicit_reducible] def inclusion (i : J) : F.obj i ⟶ obj F where
 homMap a b := inclusionHom F a b i
 map_comp {a b c} x y := (comp_inclusionHom F a b c i x y).symm
 map_unit a := inclusionLinear_unit F a i

lemma inclusion_natural (i j : J) (f : i⟶j) :
    F.map f ≫ FilteredColimit.inclusion F j = FilteredColimit.inclusion F i :=
  Hom.ext (fun _ _ x => inclusionLinear_natural _ _ _ f x)

@[implicit_reducible] def cocone : Cocone F where
 pt := obj F
 ι := {
    app := FilteredColimit.inclusion F
    naturality:= by intro i j f; exact Eq.trans (inclusion_natural F i j f) (Category.comp_id (FilteredColimit.inclusion F i)).symm }

variable (R : Cocone F)

def descHom a b : BigradedDG.Hom (homComplex F a b) (R.pt.homComplex a b) where
 map := descLinear F a b (fun i => (Hom.homMap (R.ι.app i) a b).map) (fun i j f x => Hom.congr_apply (R.w f) a b x)
 preservesDegree i x h := by

   rw [← (homComplex F a b).cx.mem_component.mp h]; obtain ⟨j, x, rfl⟩ := FilteredColimit.exists_representative F a b x
   erw [degreeProj_apply, descLinear_apply]; exact (Hom.homMap (R.ι.app j) a b).preservesDegree (show (stageHom F j a b).cx.proj i x ∈ (stageHom F j a b).cx.component i from ⟨x, rfl⟩)
 comm x:= by obtain ⟨j,x,rfl⟩:= FilteredColimit.exists_representative F a b x; erw [differential_apply, descLinear_apply,descLinear_apply]; exact (Hom.homMap (R.ι.app j) a b).comm x

lemma descHom_apply i x : descHom F R a b (inclusionHom F a b i x) = Hom.homMap (R.ι.app i) a b x :=
  descLinear_apply ..

@[implicit_reducible] def desc : obj F ⟶ R.pt where
 homMap := descHom F R
 map_comp {a b c} x y:= by obtain ⟨j,v,w,rfl,rfl⟩:=FilteredColimit.exists_common_stage F a b c y x; erw [compLinear_apply, descHom_apply, descHom_apply, descHom_apply]; exact Hom.map_comp (R.ι.app j) ..
 map_unit a:= by obtain ⟨j,t⟩:= exists_stage_unit F a; change descHom F R a a (unit F a)=_; rw [t]; erw [descHom_apply]; exact Hom.map_unit ..

def isColimit : IsColimit (FilteredColimit.cocone F) where
 desc := FilteredColimit.desc F
 fac s i := Hom.ext (fun a b x => descHom_apply F a b s i x)
 uniq:= fun s u h=> Hom.ext fun a b x => by obtain ⟨j,x,rfl⟩:= FilteredColimit.exists_representative F a b x; exact Eq.trans (Hom.congr_apply (h j) a b x) (descHom_apply F a b s j x).symm

end

end OAI.CategoryTheory.DGCat.FixedObjects.FilteredColimit

namespace OAI.CategoryTheory.DGCat.FixedObjects

open OAI.Algebra.BigradedComplex Function _root_.CategoryTheory BigradedDG BigradedDG.Subquotient
  Limits
noncomputable section

open Generators
variable {ι J : Type} {A B C : FixedObjects ι} (a b : ι) (i : Degree)
namespace SphereDisk

inductive Singleton : ι → ι → Degree→Type where
 | gen : Singleton a b i

@[implicit_reducible] def emptyGenerators (ι : Type) : Generators ι :=
  ⟨fun _ _ _ => Empty, fun _ _ _ => Empty⟩

@[implicit_reducible] def sphereGenerators : Generators ι := ⟨fun _ _ _ => Empty, Singleton a b i⟩

@[implicit_reducible] def diskGenerators : Generators ι := ⟨Singleton a b i, fun _ _ _ => Empty⟩

abbrev discrete (ι : Type) := (emptyGenerators ι).freeCategory

abbrev sphere := (sphereGenerators a b i).freeCategory

abbrev disk := (diskGenerators a b i).freeCategory

@[implicit_reducible] def fromDiscrete (A : FixedObjects ι) : discrete ι ⟶ A := Assignment.lift {
 element _ _ _ r := nomatch r
 cycle _ _ _ r := nomatch r }

instance (A : FixedObjects ι) : Subsingleton (discrete ι ⟶ A) :=
  ⟨fun f g => hom_ext f g (fun _ _ _ r => Empty.elim r) (fun _ _ _ r => Empty.elim r)⟩

def sphereGen : (sphere a b i).homComplex a b := generator (.cycle Singleton.gen)

lemma sphereGen_closed : sphereGen a b i ∈ ((sphere a b i).homComplex a b).cx.cycles i :=
  (sphereGenerators a b i).cycle_closed Singleton.gen

def diskGen : (disk a b i).homComplex a b := generator (.element Singleton.gen)

lemma diskGen_degree : diskGen a b i ∈ ((disk a b i).homComplex a b).G i :=
  generator_degree (Arrow.element (G := diskGenerators a b i) (i := i) Singleton.gen)

variable {a b i}

def ofCycle (x : (A.homComplex a b).cx.cycles i) : sphere a b i ⟶ A := Assignment.lift {
 element _ _ _ r := nomatch r
 cycle a b i r := by
   change Singleton _ _ _ a b i at r; cases r; exact x }

lemma ofCycle_apply (x : (A.homComplex a b).cx.cycles i) :
    Hom.homMap (ofCycle x) a b (sphereGen a b i) = x.val :=
  Assignment.lift_apply _ _

def ofElement (x : (A.homComplex a b).G i) : disk a b i⟶A := Assignment.lift {
 element a b i r:= by change Singleton _ _ _ a b i at r; cases r; exact x
 cycle _ _ _ r := nomatch r }

lemma ofElement_apply (x : (A.homComplex a b).G i) :
    Hom.homMap (ofElement x) a b (diskGen a b i) = x.val :=
  Assignment.lift_apply _ _

lemma sphere_ext {f g : sphere a b i⟶A} (e : Hom.homMap f a b (sphereGen a b i) =
      Hom.homMap g a b (sphereGen a b i)) :
    f = g :=
  hom_ext f g (fun _ _ _ r => Empty.elim r)
    (fun c d j r => by change Singleton a b i c d j at r; cases r; exact e)

lemma disk_ext {f g : disk a b i⟶A} (e : Hom.homMap f a b (diskGen a b i) =
      Hom.homMap g a b (diskGen a b i)) :
    f = g :=
  hom_ext f g (fun c d j r => by change Singleton a b i c d j at r; cases r; exact e)
    (fun _ _ _ r => Empty.elim r)

variable (a b i)

def boundaryInclusion : sphere a b (i+step)⟶ disk a b i :=
  ofCycle ⟨_, ((disk a b i).homComplex a b).cx.d_mem_cycles rfl (diskGen_degree a b i)⟩

variable [SmallCategory J] [IsFiltered J] (F : J⥤FixedObjects ι)
open FilteredColimit

lemma inclusion_eq_iff {j : J} (x y : stageHom F j a b) :
    inclusionHom F a b j x = inclusionHom F a b j y ↔ ∃ (k : J)(f : j⟶k),
      Hom.homMap (F.map f) a b x = Hom.homMap (F.map f) a b y :=
  ModuleCat.FilteredColimit.inclusion_eq_iff (homDiagram F a b) ..

lemma exists_graded_representative {x : FilteredColimit.homComplex F a b} (h : x ∈ (FilteredColimit.homComplex F a b).G i) :
    ∃ j u, u ∈ (stageHom F j a b).G i ∧ inclusionHom F a b j u = x := by
 obtain ⟨j, u, rfl⟩ := exists_representative F a b x
 exact ⟨j, _, ⟨u, rfl⟩, (hom_proj (inclusionHom F a b j) i u).trans
     ((FilteredColimit.homComplex F a b).cx.mem_component.mp h)⟩

lemma exists_cycle_representative {x : FilteredColimit.homComplex F a b} (h : x ∈ (FilteredColimit.homComplex F a b).cx.cycles i) :
    ∃ j u, u ∈ (stageHom F j a b).cx.cycles i ∧ inclusionHom F a b j u = x := by
 obtain ⟨j, u, r, rfl⟩ := exists_graded_representative a b i F (x := x) h.1
 let y := inclusionHom F a b j
 obtain ⟨k, f, e⟩ :=
   (inclusion_eq_iff a b F _ _).mp ((y.commute_d u).trans (show (FilteredColimit.homComplex F a b).d (y u) =
         0 from h.2) |>.trans y.map_zero.symm)
 refine ⟨k, Hom.homMap (F.map f) a b u, ⟨(Hom.homMap (F.map f) a b).preservesDegree r, ?_⟩,
     inclusionLinear_natural F a b f u⟩
 exact ((Hom.homMap (F.map f) a b).commute_d u).symm.trans (e.trans <| CochainMap.map_zero _)

abbrev homCocone (A : FixedObjects ι) := (coyoneda.obj (Opposite.op A)).mapCocone (cocone F)

private def isColimitOfRepresentatives (A : FixedObjects ι) (p : ∀ x : A⟶obj F, ∃ j v,
      x = v≫inclusion F j) (q : ∀ j (x y : A⟶F.obj j), x≫inclusion F j = y≫inclusion F j →
      ∃ (k : J)(f : j⟶k), x≫F.map f = y≫F.map f) :
    IsColimit (homCocone F A) :=
  Types.FilteredColimit.isColimitOf' _ _ p q

def isColimitDiscreteHom : IsColimit (homCocone F (discrete ι)) := isColimitOfRepresentatives F _
 (fun _ => ⟨Classical.choice IsFiltered.nonempty, fromDiscrete
       (F.obj (Classical.choice IsFiltered.nonempty)), Subsingleton.elim ..⟩)
 (fun j _ _ _ => ⟨j, 𝟙 _, Subsingleton.elim ..⟩)

def isColimitSphereHom : IsColimit (homCocone F (sphere a b i)) :=
  isColimitOfRepresentatives F _ (fun x => by
 obtain ⟨j, y, e, h⟩ :=
   exists_cycle_representative a b i F ((Hom.homMap x a b).maps_cycles (sphereGen_closed a b i))
 refine ⟨j, ofCycle ⟨y, e⟩, sphere_ext ?_⟩
 rw [comp_apply,ofCycle_apply]; exact h.symm ) (fun j x y e=> by
 obtain ⟨k, f, h⟩ := (inclusion_eq_iff a b F ..).mp (Hom.congr_apply e a b (sphereGen a b i))
 exact ⟨k, f, sphere_ext h⟩)

instance isFinitelyPresentable_discrete : IsFinitelyPresentable.{0} (discrete ι) := by
 refine isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr ⟨fun J _ _ => ?_⟩
 exact { preservesColimit := fun {F} => preservesColimit_of_preserves_colimit_cocone (isColimit F) (isColimitDiscreteHom F) }

instance isFinitelyPresentable_sphere : IsFinitelyPresentable.{0} (sphere a b i) := by
 refine isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr ⟨fun J _ _ => ?_⟩
 exact { preservesColimit := fun {F} => preservesColimit_of_preserves_colimit_cocone (isColimit F) (isColimitSphereHom a b i F) }

end SphereDisk

end

end OAI.CategoryTheory.DGCat.FixedObjects

namespace OAI.CategoryTheory.DGCat.FixedObjects

noncomputable section
open _root_.CategoryTheory MorphismProperty OAI.Algebra.BigradedComplex BigradedDG
  BigradedDG.Subquotient Function Limits

variable {ι : Type} {A B C : FixedObjects ι}
open Generators SphereDisk PathObject.AcyclicSurjection
namespace GeneratingCofibrations

abbrev weakEquivalences (ι : Type) : MorphismProperty (FixedObjects ι) :=
  fun _ _ f => ∀ a b, (Hom.homMap f a b).QuasiIso

abbrev fibrations (ι : Type) : MorphismProperty (FixedObjects ι) :=
  fun _ _ f => Hom.SurjectiveOnHoms f

abbrev trivialFibrations (ι : Type) : MorphismProperty (FixedObjects ι) :=
  fibrations ι ⊓ weakEquivalences ι

theorem trivialFibration_iff_boundaryLifting {f : A⟶B} :
    trivialFibrations ι f ↔ ∀ a b, BoundaryLifting (Hom.homMap f a b) :=
  ⟨fun t a
      b => by exact (boundaryLifting_iff (Hom.homMap f a b)).2 ⟨(And.left t) a b, (And.right t) a b⟩, fun t => ⟨fun a b => (surjective_quasi_of_boundaryLifting _ (t a b)).1, fun a b => (surjective_quasi_of_boundaryLifting _ (t a b)).2⟩⟩

lemma boundaryInclusion_apply (a b : ι) (i) :
    Hom.homMap (boundaryInclusion a b i) a b (sphereGen a b (i+step)) =
      ((disk a b i).homComplex a b).d (diskGen a b i) :=
  ofCycle_apply _

structure CellIndex (ι : Type) where
 source : ι
 target : ι
 degree : Degree

def diskInclusion (k : CellIndex ι) : discrete ι⟶ disk k.source k.target k.degree :=
  SphereDisk.fromDiscrete _

def boundaryMap (k : CellIndex ι) :
    sphere k.source k.target (k.degree+step)⟶ disk k.source k.target k.degree :=
  boundaryInclusion ..

abbrev generatingTrivialCofibrations (ι : Type) : MorphismProperty (FixedObjects ι) :=
  ofHoms (fun (k : CellIndex ι) => diskInclusion k)

abbrev generators (ι : Type) : MorphismProperty (FixedObjects ι) :=
  ofHoms (fun (k : CellIndex ι) => boundaryMap k)

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType
instance :
    IsCardinalForSmallObjectArgument (generatingTrivialCofibrations ι) Cardinal.aleph0.{0} where
 preservesColimit {A B X Y} i hi f hf:= by obtain ⟨k⟩:= hi; have : IsFinitelyPresentable.{0} (discrete ι) := inferInstance; infer_instance

instance : IsCardinalForSmallObjectArgument (generators ι) Cardinal.aleph0.{0} where
 preservesColimit {A B X Y} i hi f hf:= by obtain ⟨k⟩:= hi; infer_instance

instance : HasSmallObjectArgument.{0} (generatingTrivialCofibrations ι) :=
  ⟨_, Cardinal.fact_isRegular_aleph0, inferInstance, inferInstance⟩

instance : HasSmallObjectArgument.{0} (generators ι) :=
  ⟨_, Cardinal.fact_isRegular_aleph0, inferInstance, inferInstance⟩

variable {f : A⟶B}

theorem diskLifting_iff_fibration : (generatingTrivialCofibrations ι).rlp f ↔ fibrations ι f := by
 constructor
 · intro t a b x
   induction x using (B.homComplex a b).cx.toGrading.induction with
   | A x y p q => obtain ⟨u,rfl⟩:=p; obtain ⟨v,rfl⟩:=q
                  exact ⟨u+v, (Hom.homMap f a b).map_add u v⟩
   | H i x h =>
     let y := ofElement (⟨x, h⟩ : (B.homComplex a b).G i)
     have : HasLiftingProperty (diskInclusion ⟨a, b, i⟩) f := t _ ⟨_⟩
     let W : CommSq (SphereDisk.fromDiscrete A) (diskInclusion ⟨a, b, i⟩) f y :=
       ⟨Subsingleton.elim ..⟩
     exact ⟨Hom.homMap W.lift a b (diskGen a b i), (Hom.congr_apply W.fac_right a b
           (diskGen a b i)).trans (ofElement_apply ⟨x, h⟩)⟩
 rintro u _ _ _ ⟨⟨a, b, i⟩⟩
 constructor
 intro x y sq
 obtain ⟨S, p, g⟩ := exists_graded_section (Hom.homMap f a b) (u a b)
 let E := (diskGen a b i)
 let l :=
   ofElement (⟨S (Hom.homMap y a b E), g i _ ((Hom.homMap y a b).preservesDegree
           (diskGen_degree a b i))⟩ : (A.homComplex a b).G i)
 exact CommSq.HasLift.mk' ⟨l, Subsingleton.elim .., disk_ext (by rw [comp_apply]; exact (congrArg _ (ofElement_apply ..)).trans (p _))⟩

theorem rlp_iff_trivialFibration : (generators ι).rlp f ↔ trivialFibrations ι f := by
 rw [trivialFibration_iff_boundaryLifting]; constructor
 · intro t a b i dx y e v w
   let u := ofCycle (⟨dx, e⟩ : (A.homComplex a b).cx.cycles (i+step))
   let l := ofElement (⟨y, v⟩ : (B.homComplex a b).G i)
   have : HasLiftingProperty (boundaryMap ⟨a, b, i⟩) f := t _ ⟨_⟩
   let O : CommSq u (boundaryMap ⟨a,b,i⟩) f l := CommSq.mk <| sphere_ext (by
      change Hom.homMap f a b (Hom.homMap u a b (sphereGen a b _)) = Hom.homMap l a b
        (Hom.homMap (boundaryInclusion a b i) a b _)
      rw [boundaryInclusion_apply, CochainMap.commute_d]; exact (congrArg _ (ofCycle_apply ..)).trans (w.trans (congrArg (B.homComplex a b).d (ofElement_apply (A := B) (a := a) (b := b) (⟨y, v⟩ : (B.homComplex a b).G i))).symm) )
   refine ⟨Hom.homMap O.lift a b (diskGen a b i), (Hom.homMap O.lift a b).preservesDegree
       (diskGen_degree a b i), (Hom.congr_apply O.fac_right a b (diskGen a b i)).trans
       (ofElement_apply ⟨y, v⟩), ?_⟩
   let d := sphereGen a b (i+step)
   rw [← CochainMap.commute_d, ←boundaryInclusion_apply]
   exact (Hom.congr_apply O.fac_left a b d).trans (ofCycle_apply _)
 rintro t _ _ _ ⟨⟨a, b, i⟩⟩
 constructor
 intro u l sq
 let x := Hom.homMap u a b (sphereGen a b (i+step)); let y := Hom.homMap l a b (diskGen a b i)
 obtain ⟨z, k, p, w⟩ :=
   t a b i x y ((Hom.homMap u a b).maps_cycles (sphereGen_closed ..))
     ((Hom.homMap l a b).preservesDegree (diskGen_degree ..)) (by
   rw [show Hom.homMap f a b x = Hom.homMap l a b (Hom.homMap (boundaryInclusion a b i) a b (sphereGen a b (i+step))) from Hom.congr_apply sq.w a b (sphereGen a b (i+step)), boundaryInclusion_apply a b i]; exact CochainMap.commute_d _ _)
 let T := ofElement (⟨z, k⟩ : (A.homComplex a b).G i)
 refine CommSq.HasLift.mk' ⟨T, sphere_ext ?_, disk_ext
     ((congrArg (Hom.homMap f a b) (ofElement_apply ⟨z, k⟩)).trans p)⟩
 change Hom.homMap T a b (Hom.homMap (boundaryInclusion a b i) a b _) = x
 rw [boundaryInclusion_apply, CochainMap.commute_d]; exact (congrArg (A.homComplex a b).d (ofElement_apply ⟨z, k⟩)).trans w

lemma fibrations_eq_rlp : fibrations ι = (generatingTrivialCofibrations ι).rlp := by
  ext; exact diskLifting_iff_fibration.symm

lemma trivialFibrations_eq_rlp : trivialFibrations ι = (generators ι).rlp := by
  ext; exact rlp_iff_trivialFibration.symm

instance : HasFactorization (fibrations ι).llp (fibrations ι) := by
  rw [fibrations_eq_rlp]; infer_instance

instance : HasFactorization (trivialFibrations ι).llp (trivialFibrations ι) := by
  rw [trivialFibrations_eq_rlp]; infer_instance

end GeneratingCofibrations

end

end OAI.CategoryTheory.DGCat.FixedObjects

namespace OAI.CategoryTheory.DGCat.FixedObjects

noncomputable section
open OAI.Algebra.BigradedComplex Function _root_.CategoryTheory BigradedDG BigradedDG.Subquotient
  Limits MorphismProperty HomotopicalAlgebra

variable {ι : Type} {A B C D : FixedObjects ι}
open GeneratingCofibrations
namespace PathObject
open DGCat.PathObject

abbrev idFunctor (A : FixedObjects ι) := DGFunctor.id A.toDGCategory

variable (A)

abbrev constantObj := constant (idFunctor A)
attribute [local implicit_reducible] DGFunctor.id
@[implicit_reducible] def pathObject : FixedObjects ι where
 homComplex a b := (mappingPath (idFunctor A)).homComplex (constantObj A a) (constantObj A b)
 comp a b c := (mappingPath (idFunctor A)).comp (constantObj A a) (constantObj A b) (constantObj A c)
 unit _a := (mappingPath (idFunctor A)).unit _
 unit_closed a := (constantObj A a).unit_closed
 comp_unit _ _ _ := PathObject.PathObj.comp_unit ..
 unit_comp _ _ _ := PathObject.PathObj.unit_comp ..
 assoc := (mappingPath (idFunctor A)).assoc'

def constantPath : A⟶pathObject A where
 homMap := (inclusion (idFunctor A)).map
 map_comp := (inclusion (idFunctor A)).map_comp
 map_unit := (inclusion (idFunctor A)).map_unit

def fst : pathObject A ⟶ A where
 homMap a b := (source ..).map (constantObj A a) (constantObj A b)
 map_comp := (source ..).map_comp
 map_unit := fun _ => rfl

def snd : pathObject A ⟶ A where
 homMap a b := (target ..).map (constantObj A a) (constantObj A b)
 map_comp := (target ..).map_comp
 map_unit := fun _ => rfl

lemma constantPath_fst : constantPath A≫ fst A = 𝟙 A := Hom.ext (fun _ _ _ => rfl)

lemma constantPath_snd : constantPath A≫ snd A=𝟙 A := Hom.ext (fun _ _ _ => rfl)

lemma weakEquivalence_constantPath : weakEquivalences ι (constantPath A) :=
  fun a b => inclusion_quasi (idFunctor A) a b

@[implicit_reducible] def square : FixedObjects ι :=
  Pullback.obj (zeroCategory.toZero A) (zeroCategory.toZero A)

abbrev prodFst : square A⟶A := Pullback.fst ..

abbrev prodSnd : square A⟶A := Pullback.snd ..

@[implicit_reducible] def pair (f g : B ⟶ A) : B⟶ square A :=
  Pullback.lift (zeroCategory.toZero A) (zeroCategory.toZero A) f g (zeroCategory.hom_ext ..)

lemma pair_fst (f g : B⟶A) : pair A f g≫ prodFst A = f := Pullback.lift_fst ..

lemma pair_snd (f g : B⟶A) : pair A f g≫ prodSnd A = g := Pullback.lift_snd ..

lemma pair_ext {f g : B⟶square A} (h : f≫prodFst A = g≫prodFst A) (k : f≫prodSnd A = g≫prodSnd A) :
    f = g :=
  Hom.ext (fun a b x => Pullback.hom_ext (zeroCategory.toZero A) (zeroCategory.toZero A) a b
      (Hom.congr_apply h a b x) (Hom.congr_apply k a b x))

abbrev endpoints := pair A (fst A) (snd A)

lemma fibration_endpoints : fibrations ι (endpoints A) := by
 intro a b y
 let x := Hom.homMap (prodFst A) a b y; let z := Hom.homMap (prodSnd A) a b y
 let w := (x, z, (0 : A.homComplex a b))
 refine ⟨w, Pullback.hom_ext (zeroCategory.toZero A) (zeroCategory.toZero A) a b ?_ ?_⟩
 exact (Hom.congr_apply (pair_fst A (fst A) (snd A)) a b w)
 exact (Hom.congr_apply (pair_snd A (fst A) (snd A)) a b w)

end PathObject
namespace HomotopyInvariance
open GeneratingCofibrations _root_.OAI.CategoryTheory.DGCat.FixedObjects.PathObject
variable {ι : Type} {A B C D : FixedObjects ι} (f : A ⟶ B) (g : B⟶C)
open Function

lemma cohomology_comp (a b i) :
    ((Hom.homMap (f≫g) a b).cohomologyMap i : _→_) = (Hom.homMap g a b).cohomologyMap i ∘
      (Hom.homMap f a b).cohomologyMap i := by
 rw [show Hom.homMap (f≫g) a b = (Hom.homMap g a b).comp (Hom.homMap f a b) from rfl, CochainMap.cohomologyMap_comp]; rfl

lemma cohomology_id a b i : ((Hom.homMap (𝟙 A) a b).cohomologyMap i:_→_) = id:= funext <| DFunLike.congr_fun (CochainMap.cohomologyMap_id ..)

lemma cohomology_eq_of_weakEquivalence {X : FixedObjects ι} (g h : B ⟶ X) (e : weakEquivalences ι f)
    (r : f≫g = f≫h) :
    ∀ a b i, (Hom.homMap g a b).cohomologyMap i = (Hom.homMap h a b).cohomologyMap i := by
 intro a b i; apply LinearMap.ext; intro x
 obtain ⟨u, k⟩ := (e a b i).2 x; rw [←k]
 exact congrFun (Eq.trans (Eq.symm <| cohomology_comp f g ..) (r ▸ cohomology_comp f h a b i)) u

lemma cohomology_eq_of_homotopy {F G : A ⟶ B} (u : A ⟶ pathObject B) (v : u≫fst B = F)
    (w : u≫snd B = G) a b i :
    (Hom.homMap F a b).cohomologyMap i = (Hom.homMap G a b).cohomologyMap i := by
 apply LinearMap.ext; intro x
 rw [←v, ←w]
 exact Eq.trans (congrFun (cohomology_comp u (fst B) a b i) x)
   (Eq.trans (DFunLike.congr_fun (cohomology_eq_of_weakEquivalence (constantPath B) (fst B) (snd B)
         (weakEquivalence_constantPath B) ((constantPath_fst B).trans (constantPath_snd B).symm) a b
         i) _) (congrFun (cohomology_comp u (snd B) ..) x).symm)

lemma weakEquivalence_of_llp (p : (fibrations ι).llp f) : weakEquivalences ι f := by
 let e := zeroCategory.toZero A
 have : HasLiftingProperty f e := p _ (fun a b x => ⟨0, Subsingleton.elim ..⟩)
 let s : CommSq (𝟙 A) f e (zeroCategory.toZero B) := ⟨zeroCategory.hom_ext ..⟩
 let u := f ≫ constantPath B
 let v := pair B (𝟙 B) (s.lift≫f)
 let W : CommSq u f (endpoints B) v := CommSq.mk (pair_ext _
   (by simp only [u, endpoints, v, Category.assoc, pair_fst]; rw [constantPath_fst])
   (by simp only [u,endpoints,v,Category.assoc,pair_snd]; rw [constantPath_snd,←Category.assoc f s.lift,s.fac_left]; simp))
 have : HasLiftingProperty f (endpoints B) := p (endpoints B) (fibration_endpoints B)
 have α := cohomology_eq_of_homotopy W.lift (F := 𝟙 B) (G := s.lift≫f)
   (Eq.trans (by simp only [endpoints,pair_fst] : W.lift≫fst B=W.lift≫endpoints B≫PathObject.prodFst B) <|
     by rw [←Category.assoc,W.fac_right]; exact pair_fst ..)
   (Eq.trans (by simp only [endpoints,pair_snd] : W.lift≫snd B=W.lift≫endpoints B≫PathObject.prodSnd B) <|
     by rw [←Category.assoc,W.fac_right]; exact pair_snd ..)
 intro a b i
 have k :
     ((Hom.homMap f a b).cohomologyMap i : _→_) ∘ ((Hom.homMap s.lift a b).cohomologyMap i : _→_) =
       id :=
   (cohomology_comp _ _ _ _ i).symm.trans ((congrArg _ (α a b i).symm).trans (cohomology_id ..))
 have l : ((Hom.homMap s.lift a b).cohomologyMap i : _→_)∘((Hom.homMap f a b).cohomologyMap i : _→_) = id := Eq.trans (Eq.symm (cohomology_comp f s.lift ..)) (by rw [s.fac_left]; exact cohomology_id ..)
 exact ⟨(show LeftInverse ((Hom.homMap s.lift a b).cohomologyMap i)
       ((Hom.homMap f a b).cohomologyMap i) from fun x => congrFun l x).injective,
     (show RightInverse ((Hom.homMap s.lift a b).cohomologyMap i)
       ((Hom.homMap f a b).cohomologyMap i) from fun x => congrFun k x).surjective⟩

end HomotopyInvariance
open GeneratingCofibrations HomotopyInvariance

instance instTwoOutOfThree : (weakEquivalences ι).HasTwoOutOfThreeProperty where
 comp_mem _ _ h j a b := CochainMap.quasiIso_comp _ _ (h a b) (j a b)
 of_postcomp f g h k a b i := (Bijective.of_comp_iff' (h a b i) _).1 (cohomology_comp f g a b i ▸ k a b i)
 of_precomp f g h k a b i := (Bijective.of_comp_iff _ (h a b i)).1 (cohomology_comp f g a b i ▸ k a b i)

instance : (fibrations ι).IsStableUnderRetracts := by rw [fibrations_eq_rlp]; infer_instance

instance : (trivialFibrations ι).IsStableUnderRetracts := by
  rw [trivialFibrations_eq_rlp]; infer_instance

abbrev cofibrations (ι : Type) := (trivialFibrations ι).llp

theorem llp_fibrations : (fibrations ι).llp = cofibrations ι ⊓ weakEquivalences ι := by
 apply le_antisymm
 exact le_inf (antitone_llp (inf_le_left (a := fibrations ι)))
   (fun _ _ f => weakEquivalence_of_llp f)
 intro A B f h
 let k := factorizationData (fibrations ι).llp (fibrations ι) f
 have p : trivialFibrations ι k.p := ⟨k.hp, (weakEquivalences ι).of_precomp (W' := weakEquivalences ι) k.i k.p (weakEquivalence_of_llp k.i k.hi) (by rw [k.fac]; exact h.2) ⟩
 have := (show cofibrations ι f from (And.left h)) _ p
 exact of_retract (RetractArrow.ofLeftLiftingProperty k.fac) k.hi

instance : IsWeakFactorizationSystem (cofibrations ι) (trivialFibrations ι) :=
  IsWeakFactorizationSystem.mk' _ _ (fun _ _ h p => h _ p)

instance : IsWeakFactorizationSystem (cofibrations ι ⊓ weakEquivalences ι) (fibrations ι) := by
  rw [← llp_fibrations]; exact IsWeakFactorizationSystem.mk' _ _ (fun _ _ h p => h _ p)

instance instWeakEquivalences : CategoryWithWeakEquivalences (FixedObjects ι) :=
  ⟨weakEquivalences ι⟩

instance instFibrations : CategoryWithFibrations (FixedObjects ι) := ⟨fibrations ι⟩

instance instCofibrations : CategoryWithCofibrations (FixedObjects ι) := ⟨cofibrations ι⟩

instance :
    IsWeakFactorizationSystem (HomotopicalAlgebra.cofibrations (FixedObjects ι)) (HomotopicalAlgebra.trivialFibrations
        (FixedObjects ι)) := by
  change IsWeakFactorizationSystem (cofibrations ι) (trivialFibrations ι); infer_instance

instance :
    IsWeakFactorizationSystem (trivialCofibrations (FixedObjects ι))
      (fibrations (FixedObjects ι)) := by
  change IsWeakFactorizationSystem (cofibrations ι ⊓ weakEquivalences ι) (fibrations ι); infer_instance

instance : (weakEquivalences (FixedObjects ι)).HasTwoOutOfThreeProperty := instTwoOutOfThree

instance instModelCategory : ModelCategory (FixedObjects ι) := ModelCategory.mk' _

end

end OAI.CategoryTheory.DGCat.FixedObjects

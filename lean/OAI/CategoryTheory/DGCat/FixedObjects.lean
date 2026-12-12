import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import OAI.CategoryTheory.DGCat.PathObject

/-!
For a fixed set of objects, generators and relations construct colimits of differential graded
categories.
-/

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Limits HomotopicalAlgebra
noncomputable section

structure FixedObjects (ι : Type) where
 homComplex : ι → ι → Cochain
 comp (a b c) : Pairing (homComplex b c) (homComplex a b) (homComplex a c)
 unit (a) : homComplex a a
 unit_closed (a) : unit a ∈ (homComplex a a).cx.cycles 0
 assoc {a b c d} (z y x) :
   (comp a c d).e z ((comp a b c).e y x) = (comp a b d).e ((comp b c d).e z y) x
 comp_unit a b (x : homComplex a b) : (comp a a b).e x (unit a) = x
 unit_comp a b (x : homComplex a b) : (comp a b b).e (unit b) x = x

namespace FixedObjects
variable {ι : Type}

@[implicit_reducible] def toDGCategory (A : FixedObjects ι) : DGCategory where
 Obj := ι
 homComplex := A.homComplex
 comp := A.comp
 assoc' := @A.assoc
 units := {
      u := A.unit
      deg := fun a => (A.unit_closed a).1
      d := fun a => (A.unit_closed a).2
      after := A.unit_comp
      before := A.comp_unit }

@[implicit_reducible] def ofDGCategory (C : DGCategory) : FixedObjects C.Obj :=
 ⟨C.homComplex, C.comp, C.unit, fun a => ⟨C.unit_deg, C.unit_closed a⟩, @C.assoc',
     fun _ _ x => C.id_comp x, fun _ _ x => C.comp_id x⟩

variable {A B D E : FixedObjects ι}

structure Hom (A B : FixedObjects ι) where
 homMap (a b) : BigradedDG.Hom (A.homComplex a b) (B.homComplex a b)
 map_comp {a b c} (y x) : homMap a c ((A.comp a b c).e y x) = (B.comp a b c).e (homMap b c y) (homMap a b x)
 map_unit a : homMap a a (A.unit a) = B.unit a

namespace Hom

@[ext] theorem ext {P Q : FixedObjects.Hom A B} (h : ∀ a b x, P.homMap a b x = Q.homMap a b x) :
    P = Q := by
 obtain ⟨p, _, _⟩ := P; obtain ⟨q, _, _⟩ := Q; congr 1; exact funext fun i => funext fun j => CochainMap.eq_of_apply_eq (h i j)

def toDGFunctor (f : FixedObjects.Hom A B) : DGFunctor A.toDGCategory B.toDGCategory where
 obj x := x
 map := f.homMap
 map_comp := f.map_comp
 map_unit := f.map_unit

lemma congr_apply {F G : FixedObjects.Hom A B} (h : F = G) (a b x) :
    F.homMap a b x = G.homMap a b x := by
  cases h; rfl

end Hom

def Hom.id (A : FixedObjects ι) : FixedObjects.Hom A A where
 homMap a b := (A.homComplex a b).id
 map_comp _ _ := rfl
 map_unit _ := rfl

def Hom.comp (f : FixedObjects.Hom A B) (g : FixedObjects.Hom B D) : FixedObjects.Hom A D where
 homMap a b := (g.homMap a b).comp (f.homMap a b)
 map_comp:= by intro a b c y x; change g.homMap a c (f.homMap a c _) = _; rw [f.map_comp,g.map_comp]; rfl
 map_unit a:= by change g.homMap a a (f.homMap a a _) = _; rw [f.map_unit,g.map_unit]

instance : Category.{0} (FixedObjects ι) where
 Hom := FixedObjects.Hom
 id := Hom.id
 comp := Hom.comp
 assoc _ _ _ := Hom.ext (fun _ _ _ => rfl)
 id_comp _ := Hom.ext (fun _ _ _ => rfl)
 comp_id _ := Hom.ext (fun _ _ _ => rfl)

@[simp] lemma comp_apply (f : A ⟶ B) (g : B⟶D) a b x :
    Hom.homMap (f≫g) a b x = Hom.homMap g a b (Hom.homMap f a b x) := rfl

end FixedObjects

end

end OAI.CategoryTheory.DGCat

namespace OAI.CategoryTheory.DGCat.FixedObjects

open OAI.Algebra.BigradedComplex BigradedDG Function BigradedDG.Subquotient _root_.CategoryTheory
  Limits
noncomputable section

variable {ι : Type} {A B C D : FixedObjects ι}
open PathObject.AcyclicSurjection PathObject.AcyclicSurjection.Pullback
open BigradedDG.Subquotient.SquareZeroExtension
namespace Pullback
variable (f : A ⟶ B) (g : D ⟶ B)
local notation "L" => Hom.homMap f
local notation "R" => Hom.homMap g
abbrev homComplex (a b : ι) := PathObject.AcyclicSurjection.Pullback.obj (L a b) (R a b)

abbrev fstHom (a b) := PathObject.AcyclicSurjection.Pullback.fst (L a b) (R a b)

abbrev sndHom (a b) := PathObject.AcyclicSurjection.Pullback.snd (L a b) (R a b)

lemma hom_ext (a b) {x y : homComplex f g a b} (e : fstHom f g a b x = fstHom f g a b y)
    (h : sndHom f g a b x = sndHom f g a b y) :
    x = y := ext e h
attribute [local implicit_reducible] Subcomplex.S Subcomplex.inclusion SquareZeroExtension.sum

def comp (a b c) : Pairing (homComplex f g b c) (homComplex f g a b) (homComplex f g a c) :=
 (kernelDiff (L a c) (R a c)).restrictPair
 (SquareZeroExtension.pairInto (((A.comp a b c).arg₁ (fstHom f g b c)).arg₂ (fstHom f g a b))
     (((D.comp a b c).arg₁ (sndHom f g b c)).arg₂ (sndHom f g a b))) (fun x y => by
 apply LinearMap.mem_ker.mpr
 apply sub_eq_zero.mpr
 change L a c (left _ _ _) = R a c (right _ _ _)
 rw [left_pairInto, right_pairInto]; change L a c ((A.comp a b c).e (fstHom f g b c x) (fstHom f g a b y)) = R a c ((D.comp a b c).e (sndHom f g b c x) (sndHom f g a b y))
 rw [Hom.map_comp, Hom.map_comp, PathObject.AcyclicSurjection.Pullback.condition, PathObject.AcyclicSurjection.Pullback.condition])

lemma fst_comp a b c x y :
    fstHom f g a c ((comp f g a b c).e x y) = (A.comp a b c).e (fstHom f g b c x)
      (fstHom f g a b y) := by
 change left _ _ ((kernelDiff (L a c) (R a c)).inclusion ((comp f g a b c).e x y)) = _
 unfold comp; rw [Subcomplex.restrictPair_val, left_pairInto]; rfl

lemma snd_comp a b c x y :
    sndHom f g a c ((comp f g a b c).e x y) = (D.comp a b c).e (sndHom f g b c x)
      (sndHom f g a b y) := by
 change right _ _ ((kernelDiff (L a c) (R a c)).inclusion ((comp f g a b c).e x y)) = _
 unfold comp; rw [Subcomplex.restrictPair_val, right_pairInto]; rfl

@[implicit_reducible] def unit (a : ι) : homComplex f g a a :=
 Classical.choose (exists_mk (L a a) (R a a) (A.unit a) (D.unit a) ((Hom.map_unit f a).trans
       (Hom.map_unit g a).symm))

lemma fst_unit a : fstHom f g a a (unit f g a) = A.unit a :=
  Classical.choose_spec (exists_mk (L a a) (R a a) (A.unit a) (D.unit a)
      ((Hom.map_unit f a).trans (Hom.map_unit g a).symm))|>.1

lemma snd_unit a : sndHom f g a a (unit f g a) = D.unit a :=
  Classical.choose_spec (exists_mk (L a a) (R a a) (A.unit a) (D.unit a)
      ((Hom.map_unit f a).trans (Hom.map_unit g a).symm))|>.2

lemma unit_closed a : unit f g a ∈ (homComplex f g a a).cx.cycles 0 := by
 constructor
 · apply kernel_grade _
   apply (Grading.mem_prod ..).mpr
   change (fstHom f g a a (unit f g a) ∈ (A.homComplex a a).G 0 ∧ sndHom f g a a (unit f g a) ∈
       (D.homComplex a a).G 0)
   rw [fst_unit, snd_unit]; exact ⟨(A.unit_closed a).1, (D.unit_closed a).1⟩
 apply hom_ext f g a a
 · erw [(fstHom f g a a).commute_d, fst_unit, CochainMap.map_zero]; exact (A.unit_closed a).2
 erw [(sndHom f g a a).commute_d, snd_unit, CochainMap.map_zero]; exact (D.unit_closed a).2

@[implicit_reducible] def obj : FixedObjects ι where
 homComplex := homComplex f g
 comp := comp f g
 unit := unit f g
 unit_closed := unit_closed f g
 comp_unit a b x := hom_ext f g a b (by rw [fst_comp, fst_unit, A.comp_unit]) (by rw [snd_comp, snd_unit, D.comp_unit])
 unit_comp a b x := hom_ext f g a b (by rw [fst_comp, fst_unit, A.unit_comp]) (by rw [snd_comp, snd_unit, D.unit_comp])
 assoc:= by intro a b c d z y x; apply hom_ext f g a d <;> simp only [fst_comp,snd_comp,A.assoc,D.assoc]

def fst : FixedObjects.Pullback.obj f g ⟶ A where
 homMap := fstHom f g
 map_comp _ _ := fst_comp f g ..
 map_unit := fst_unit f g

def snd : FixedObjects.Pullback.obj f g ⟶ D where
 homMap := sndHom f g
 map_comp _ _ := snd_comp f g ..
 map_unit := snd_unit f g

lemma condition : FixedObjects.Pullback.fst f g≫ f = FixedObjects.Pullback.snd f g≫g :=
  Hom.ext (fun a b _ => PathObject.AcyclicSurjection.Pullback.condition (L a b) (R a b))

abbrev liftHom (s : C⟶A) (t : C⟶D) (e : s≫f = t≫g) a b :=
  PathObject.AcyclicSurjection.Pullback.lift (Hom.homMap s a b) (L a b) (R a b) (Hom.homMap t a b)
    (fun x => Hom.congr_apply e a b x)

@[implicit_reducible] def lift (s : C⟶A) (t : C⟶D) (e : s≫f = t≫g) :
    C⟶FixedObjects.Pullback.obj f g where
 homMap := liftHom f g s t e
 map_comp {a b c} x y := hom_ext f g a c ((Hom.map_comp s x y).trans (fst_comp f g a b c (liftHom f g s t e b c x) (liftHom f g s t e a b y)).symm) ((Hom.map_comp t x y).trans (snd_comp f g a b c (liftHom f g s t e b c x) (liftHom f g s t e a b y)).symm)
 map_unit a := hom_ext f g a a ((Hom.map_unit s a).trans (fst_unit f g a).symm) ((Hom.map_unit t a).trans (snd_unit f g a).symm)

lemma lift_fst (s : C⟶A) (t : C⟶D) (e : s≫f = t≫g) :
    FixedObjects.Pullback.lift f g s t e≫FixedObjects.Pullback.fst f g = s :=
  Hom.ext (fun _ _ _ => by rfl)

lemma lift_snd (s : C⟶A) (t : C⟶D) (e : s≫f = t≫g) :
    FixedObjects.Pullback.lift f g s t e≫FixedObjects.Pullback.snd f g = t :=
  Hom.ext (fun _ _ _ => by rfl)

def isLimit : IsLimit (PullbackCone.mk _ _ (FixedObjects.Pullback.condition f g)) :=
  PullbackCone.IsLimit.mk _ (fun s => FixedObjects.Pullback.lift f g s.fst s.snd s.condition)
    (fun _ => lift_fst ..) (fun _ => lift_snd ..) (fun s _ h k => Hom.ext
      (fun i j x => hom_ext f g i j (show fstHom f g i j _ =
          fstHom f g i j _ from (Hom.congr_apply h i j x).trans
          (Eq.symm (Hom.congr_apply (lift_fst f g s.fst s.snd s.condition) i j x)))
        (show sndHom f g i j _ = sndHom f g i j _ from (Hom.congr_apply k i j x).trans
          (Eq.symm (Hom.congr_apply (lift_snd f g s.fst s.snd s.condition) i j x)))))

end Pullback

variable (ι : Type)

def zeroCategory.zeroComplex : Cochain where
 V := Unit
 cx := {
 proj _ := 0
 proj_idempotent _ _ := Subsingleton.elim ..
 proj_orthogonal _ _ _ _ := Subsingleton.elim ..
 spans _ _ t x := t 0 x (Subsingleton.elim ..)
 d := 0
 d_sq _ := Subsingleton.elim ..
 d_mem := fun {_ _} _ => Submodule.zero_mem _ }

instance : Subsingleton zeroCategory.zeroComplex.V := inferInstanceAs (Subsingleton Unit)

@[implicit_reducible] def zeroCategory : FixedObjects ι where
 homComplex _ _ := zeroCategory.zeroComplex
 comp _ _ _ := ⟨0, fun {_ _ _ _} _ _ => Submodule.zero_mem _, fun {_ _} _ _ => Subsingleton.elim ..⟩
 unit _ := 0
 unit_closed _ := Submodule.zero_mem _
 comp_unit _ _ _ := Subsingleton.elim ..
 unit_comp _ _ _ := Subsingleton.elim ..
 assoc _ _ _ := Subsingleton.elim ..

variable {ι}

instance (a b : ι) : Subsingleton ((zeroCategory ι).homComplex a b).V :=
  inferInstanceAs (Subsingleton zeroCategory.zeroComplex.V)

def zeroCategory.toZero (A : FixedObjects ι) : A ⟶ zeroCategory ι where
 homMap _ _ := ⟨0, fun _ _ _ => Submodule.zero_mem _, fun _ => Subsingleton.elim ..⟩
 map_comp _ _ := Subsingleton.elim ..
 map_unit _ := Subsingleton.elim ..

lemma zeroCategory.hom_ext {A : FixedObjects ι} (f g : A ⟶ zeroCategory ι) : f = g :=
  Hom.ext (fun _ _ _ => Subsingleton.elim ..)

instance : HasPullbacks (FixedObjects ι) :=
  @hasPullbacks_of_hasLimit_cospan _ _ (fun {_ _ _ f g} => ⟨⟨⟨_, Pullback.isLimit f g⟩⟩⟩)

instance : HasFiniteLimits (FixedObjects ι) := by
 have (A : FixedObjects ι) : Nonempty (A ⟶ zeroCategory ι) := ⟨zeroCategory.toZero A⟩
 have (A : FixedObjects ι) : Subsingleton (A⟶zeroCategory ι) := ⟨zeroCategory.hom_ext⟩
 have : HasTerminal (FixedObjects ι) := hasTerminal_of_unique (zeroCategory ι)
 exact hasFiniteLimits_of_hasTerminal_and_pullbacks

end

end OAI.CategoryTheory.DGCat.FixedObjects

namespace OAI.CategoryTheory.DGCat.FixedObjects

open OAI.Algebra.BigradedComplex Function BigradedDG BigradedDG.Subquotient _root_.CategoryTheory
  Limits
open BigradedDG.FreeCategory BigradedDG.FreeCategory.GeneratorData
noncomputable section

variable {ι : Type}

structure Generators (ι : Type) where
 elements : ι→ι→Degree→Type -- Generators for elements.
 cycles : ι→ι→Degree→Type -- Generators for cycles.
namespace Generators
open Finsupp
variable (G : Generators ι) {a b : ι} {i : Degree}

inductive Arrow (G : Generators ι) (a b : ι) : Type
| cycle {i : Degree} : G.cycles a b i→Arrow G a b
| element {i : Degree} : G.elements a b i→Arrow G a b
| differential {i : Degree} : G.elements a b i→Arrow G a b

@[simp] def Arrow.degree : Arrow G a b → Degree
| @Arrow.cycle _ _ _ _ i _ => i
| @Arrow.element _ _ _ _ i _=>i
| @Arrow.differential _ _ _ _ i _=>i+step

private abbrev singletonWord (G : Generators ι) a b (z : Arrow G a b) : PathModule G.Arrow ℂ a b :=
  Finsupp.single (edge z) 1

def generatorDiff {a b} : Arrow G a b→PathModule G.Arrow ℂ a b
 | .cycle _=>0
 | .element x=> singletonWord G _ _ (.differential x)
 | .differential _=>0
attribute [local simp] generatorDiff
@[simp] lemma word_degree (x : Arrow G a b) :
    Path.degree (@fun (a b : ι) (x : Arrow G a b) => x.degree) (edge x) = x.degree := by
  change _+0 = _; simp

def presentation : GeneratorData PathObject.scalarAlgebra G.Arrow where
 scalars := ⟨(PathObject.scalarAction (zeroCategory ι).toDGCategory).scalar_d_zero, (PathObject.scalarAction (zeroCategory ι).toDGCategory).even_scalars⟩
 degree := @fun a b => fun (x : G.Arrow a b) => x.degree
 differential := @fun a b => generatorDiff G
 differential_mem x := by
  cases x with
  | cycle =>exact Submodule.zero_mem _
  | differential=> exact Submodule.zero_mem _
  | element=> exact (PathObject.scalarAlgebra.single_mem_weightedFinsupp ..).mpr (by rw [word_degree,Arrow.degree,Arrow.degree,sub_self]; exact (show (1:ℂ)∈ PathObject.scalarAlgebra.component ((0:Degree)) from PathObject.scalarAlgebra.one_mem))

@[simp] lemma differential_apply (x : G.Arrow a b) :
    G.presentation.differential x = generatorDiff G x := rfl

lemma wellDefined : G.presentation.SquareZero := ⟨@fun a b x=>by cases x with
 | element x=>exact G.presentation.d_edge (.differential x)
 | cycle=> exact map_zero _
 | differential=> exact map_zero _⟩
attribute [local implicit_reducible] GeneratorData.dgCategory
abbrev freeCategory : FixedObjects ι := ofDGCategory (G.presentation.dgCategory G.wellDefined)

variable {G}

abbrev generator : G.Arrow a b→ ((freeCategory G).homComplex a b) := singletonWord G a b

lemma generator_degree (x : G.Arrow a b) :
    generator x ∈ ((freeCategory G).homComplex a b).G x.degree :=
 (by have e := G.presentation.singleton_grade (GeneratorData.edge x); rw [G.presentation.pathDegree_edge x] at e; exact e)

lemma d_generator (x : G.Arrow a b) :
    ((freeCategory G).homComplex a b).d (generator x) = generatorDiff G x :=
  G.presentation.d_edge _

variable {A : FixedObjects ι}

structure Assignment (G : Generators ι) (A : FixedObjects ι) where
 element a b i (r : G.elements a b i) : (A.homComplex a b).G i
 cycle a b i (r : G.cycles a b i) : (A.homComplex a b).cx.cycles i

namespace Assignment
variable (B : Assignment G A)

def value : G.Arrow a b→ A.homComplex a b
 | .cycle x=> (B.cycle _ _ _ x).1
 | .element x=> (B.element _ _ _ x).1
 | .differential x=> (A.homComplex a b).d (B.element _ _ _ x).1

lemma value_degree (z : G.Arrow a b) : B.value z ∈ (A.homComplex a b).G z.degree := by
 cases z with
 | cycle=> exact (B.cycle ..).property.1
 | element=> exact (B.element ..).property
 | differential=> exact (A.homComplex ..).cx.d_mem (B.element ..).property

lemma respects_differential (z : G.Arrow a b) :
    evalHom (PathObject.scalarAction A.toDGCategory) (ϕ := id) (fun {_ _} x => B.value x) a b
      (G.presentation.differential z) = (A.homComplex a b).d (B.value z) := by
 cases z with
 | element x =>exact (GeneratorData.evalHom_basis (PathObject.scalarAction A.toDGCategory) (ϕ:=id) (fun {_ _} x => B.value x) (edge (Arrow.differential x))).trans (evalPath_edge ..)
 | cycle x=>rw [differential_apply,generatorDiff]; erw [map_zero]; exact ((B.cycle ..).property.2).symm
 | differential x=>rw [differential_apply,generatorDiff]; erw [map_zero]; exact ((A.homComplex a b).dd _).symm

def lift : freeCategory G ⟶ A :=
 let L :=
   liftFunctor (PathObject.scalarAction A.toDGCategory) (ϕ := id) (fun {_ _} x => B.value x)
     G.presentation G.wellDefined (fun _ _ => B.value_degree) (fun _ _ => B.respects_differential)
 { homMap := L.toFunctor.map
   map_comp := L.toFunctor.map_comp
   map_unit := L.toFunctor.map_unit }

lemma lift_apply (x : G.Arrow a b) : Hom.homMap B.lift a b (generator x) = B.value x :=
  (evalHom_basis (PathObject.scalarAction A.toDGCategory) (ϕ := id) (fun {_ _} x => B.value x)
      _).trans (evalPath_edge ..)

end Assignment

namespace Assignment
variable {f g : freeCategory G⟶ A}

lemma word_eq (h : ∀ a b (x : G.Arrow a b), Hom.homMap f a b (generator x) =
      Hom.homMap g a b (generator x)) {a b} (w : Path G.Arrow a b) :
    Hom.homMap f a b (single w 1) = Hom.homMap g a b (single w 1) := by
 induction w with
 | nil=> exact (Hom.map_unit f _).trans (Hom.map_unit g _).symm
 | @cons c b a x w ih=>
   rw [←edge_compose (R := ℂ) x w]
   change Hom.homMap f _ _ (((freeCategory G).comp _ _ _).e (generator x) (single w 1)) =
     Hom.homMap g _ _ (((freeCategory G).comp _ _ _).e (generator x) (single w 1))
   erw [Hom.map_comp, Hom.map_comp, ih, h]

theorem hom_ext (h : ∀ a b (x : G.Arrow a b), Hom.homMap f a b (generator x) =
      Hom.homMap g a b (generator x)) :
    f = g := by
 apply Hom.ext; intro a b x; change PathModule _ ℂ a b at x
 induction x using induction_linear with
 | zero=> exact ((Hom.homMap f a b).map_zero).trans ((Hom.homMap g a b).map_zero).symm
 | add x y p q=> exact ((Hom.homMap f a b).map_add x y).trans <| (congrArg₂ (· + ·) p q).trans ((Hom.homMap g a b).map_add x y).symm
 | single w r =>
   rw [show (single w r : PathModule G.Arrow ℂ a b) = r • single w 1 from by simp]
   exact (CochainMap.map_smul _ ..).trans ((congrArg (fun x : A.homComplex a b => r • x)
         (word_eq h w)).trans (CochainMap.map_smul _ ..).symm)
attribute [local simp] lift_apply
variable (f)

@[implicit_reducible] def ofHom : Assignment G A where
 element a b i r := ⟨Hom.homMap f a b (generator (.element r)), (Hom.homMap f a b).preservesDegree (show generator (.element r) ∈ ((freeCategory G).homComplex a b).G i from generator_degree (.element r))⟩
 cycle a b i r := ⟨Hom.homMap f a b (generator (.cycle r)), (Hom.homMap f a b).maps_cycles (show generator (.cycle r) ∈ ((freeCategory G).homComplex a b).cx.cycles i from ⟨generator_degree (.cycle r), d_generator (Arrow.cycle r)⟩)⟩

end Assignment
end Generators

end

end OAI.CategoryTheory.DGCat.FixedObjects

namespace OAI.CategoryTheory.DGCat.FixedObjects

open OAI.Algebra.BigradedComplex Function BigradedDG BigradedDG.Subquotient _root_.CategoryTheory
  Limits
open BigradedDG.FreeCategory BigradedDG.FreeCategory.GeneratorData
noncomputable section

variable {ι : Type} {A B C : FixedObjects ι}
namespace Ideal

structure DGIdeal (A : FixedObjects ι) where
 subcomplex a b : Subcomplex (A.homComplex a b)
 comp_mem_left {a b c} (x : A.homComplex a b) (y : A.homComplex b c) : y ∈ (subcomplex b c).σ → (A.comp a b c).e y x ∈ (subcomplex a c).σ
 comp_mem_right {a b c} (x : A.homComplex a b) (y : A.homComplex b c) : x ∈ (subcomplex a b).σ → (A.comp a b c).e y x ∈ (subcomplex a c).σ

namespace DGIdeal
variable (N : DGIdeal A)
local notation "⟪" a "," b "⟫" => N.subcomplex a b
attribute [local implicit_reducible] Subcomplex.Q
-- Explicit quotient multiplication.
@[implicit_reducible] def quotientComp (a b c) : Pairing (⟪b, c⟫).Q (⟪a, b⟫).Q (⟪a, c⟫).Q :=
 (⟪a, b⟫).descendR ((⟪b, c⟫).descend ((A.comp a b c).post (⟪a, c⟫).projection)
     (fun y x => (⟪a, c⟫).projection_eq_zero.mpr (N.comp_mem_left x _ ((⟪b, c⟫).inclusion_mem _))))
   (fun x y => by obtain ⟨y, rfl⟩ := (⟪b, c⟫).range y; erw [Subcomplex.descend_projection, Pairing.e_post]; exact (⟪a, c⟫).projection_eq_zero.mpr (N.comp_mem_right _ y (Subcomplex.inclusion_mem ..)))

lemma quotientComp_apply a b c y x :
    (quotientComp N a b c).e ((⟪b, c⟫).projection y) ((⟪a, b⟫).projection x) =
      (⟪a, c⟫).projection ((A.comp a b c).e y x) := by
  set_option backward.isDefEq.respectTransparency false in simp [quotientComp]

@[implicit_reducible] def quotient : FixedObjects ι where
 homComplex a b := (⟪a, b⟫).Q
 comp := quotientComp N
 unit a := (⟪a, a⟫).projection (A.unit a)
 unit_closed a := (⟪a, a⟫).projection.maps_cycles (A.unit_closed a)
 comp_unit a b x:= by obtain ⟨x,rfl⟩:= (⟪a,b⟫).range x; rw [quotientComp_apply, A.comp_unit]
 unit_comp a b x:= by obtain ⟨x,rfl⟩:= (⟪a,b⟫).range x; rw [quotientComp_apply, A.unit_comp]
 assoc {a b c d} z y x:= by obtain ⟨x,rfl⟩:= (⟪a,b⟫).range x; obtain ⟨y,rfl⟩:= (⟪b,c⟫).range y; obtain ⟨z,rfl⟩:= (⟪c,d⟫).range z; simp only [quotientComp_apply,A.assoc]

@[implicit_reducible] def projection : A⟶N.quotient where
 homMap a b := (⟪a, b⟫).projection
 map_comp {a b c} x y := (N.quotientComp_apply a b c x y).symm
 map_unit _ := rfl

instance : Epi N.projection :=
  ⟨fun {B} p q h => Hom.ext fun i j
      x => by obtain ⟨x, rfl⟩ := (⟪i, j⟫).range x; exact Hom.congr_apply h i j x⟩

variable (f : A⟶B)

def kernel : DGIdeal A where
 subcomplex a b := PathObject.AcyclicSurjection.kernel (Hom.homMap f a b)
 comp_mem_left _ _ u:= LinearMap.mem_ker.mpr <| (Hom.map_comp f ..).trans <| Eq.trans (congrArg ((B.comp ..).e.flip _) (show Hom.homMap f _ _ _=0 from u)) (by rw [map_zero])
 comp_mem_right _ _ u:= LinearMap.mem_ker.mpr <| (Hom.map_comp f ..).trans <| Eq.trans (congrArg _ (show Hom.homMap f _ _ _=0 from u)) (map_zero _)

abbrev VanishesOn : Prop := ∀a b, (N.subcomplex a b).σ ≤ ((kernel f).subcomplex a b).σ

section
variable (e : VanishesOn N f)

private def descHom (a b : ι) : BigradedDG.Hom ((⟪a, b⟫).Q) (B.homComplex a b) where
 map := (⟪a, b⟫).σ.liftQ (Hom.homMap f a b).map (fun x h => e a b h)
 preservesDegree i x h := by
   obtain ⟨x, hh, rfl⟩ := (A.homComplex a b).cx.exists_homogeneous_lift (⟪a, b⟫).graded h
   exact (Hom.homMap f a b).preservesDegree hh
 comm x:= by obtain ⟨x,rfl⟩:=(⟪a,b⟫).range x; exact (Hom.homMap f a b).comm x

lemma descHom_projection (a b) (x : A.homComplex a b) :
    descHom N f e a b ((⟪a, b⟫).projection x) = Hom.homMap f a b x := rfl

def desc : quotient N⟶ B where
 homMap := descHom N f e
 map_comp {a b c} y x := by
   obtain ⟨x, rfl⟩ := (⟪a, b⟫).range x; obtain ⟨y, rfl⟩ := (⟪b, c⟫).range y
   simpa only [quotient, quotientComp_apply, descHom_projection] using Hom.map_comp f y x
 map_unit a := Hom.map_unit f a

lemma projection_desc : N.projection ≫ N.desc f e = f := Hom.ext (fun _ _ _ => rfl)

end
variable (ctl : ∀ a b, (A.homComplex a b) → Prop)

abbrev ContainsGenerators (P : DGIdeal A) := ∀ a b x, ctl a b x → x ∈ (P.subcomplex a b).σ

def span : DGIdeal A where
 subcomplex a b := {
    σ := ⨅P : {p : DGIdeal A // ContainsGenerators ctl p}, (P.val.subcomplex a b).σ
    graded := fun i x h=> by simp only [Submodule.mem_iInf] at h ⊢; intro j; exact (j.val.subcomplex a b).graded i x (h _)
    d_mem := @fun x h=> by simp only [Submodule.mem_iInf] at h ⊢; intro j; exact (j.val.subcomplex a b).d_mem (h _) }
 comp_mem_left x y h:= by simp only [Submodule.mem_iInf] at h ⊢; exact fun j=> j.val.comp_mem_left x y (h _)
 comp_mem_right x y h:= by simp only [Submodule.mem_iInf] at h ⊢; exact fun j=> j.val.comp_mem_right x y (h _)

lemma projection_generator a b x (h : ctl a b x): Hom.homMap (span ctl).projection a b x=0 := ((span ctl).subcomplex a b).projection_eq_zero.mpr ((Submodule.mem_iInf (ι:= {p : DGIdeal A // ContainsGenerators ctl p}) _).mpr <| fun j=> j.property a b x h)

lemma vanishesOn_span (h : ∀ a b x, ctl a b x→ Hom.homMap f a b x = 0) : VanishesOn (span ctl) f :=
  fun _a _b _x v => (Submodule.mem_iInf _).mp v ⟨kernel f, h⟩

end DGIdeal

end Ideal

end

end OAI.CategoryTheory.DGCat.FixedObjects

namespace OAI.CategoryTheory.DGCat.FixedObjects

open OAI.Algebra.BigradedComplex Function BigradedDG BigradedDG.Subquotient _root_.CategoryTheory
  Limits
noncomputable section

variable {ι : Type} {A B C : FixedObjects ι}
namespace Hom

abbrev SurjectiveOnHoms (f : A⟶B) := ∀ a b, Surjective (Hom.homMap f a b)

lemma epi_of_surjective (f : A⟶B) (p : SurjectiveOnHoms f) : Epi f :=
  ⟨fun {Z} u v h => Hom.ext fun i j
      x => by obtain ⟨x, rfl⟩ := p i j x; exact Hom.congr_apply h i j x⟩

variable (f : A ⟶ B) (p : SurjectiveOnHoms f) (u : A⟶ C) (e : ∀ i j x y, Hom.homMap f i j x =
    Hom.homMap f i j y → Hom.homMap u i j x = Hom.homMap u i j y)
include p e
theorem exists_factor : ∃ v : B⟶ C, f≫v = u := by
 choose s h a using fun i j => PathObject.AcyclicSurjection.exists_graded_section (Hom.homMap f i j) (p i j)
 let m (i j : ι) := (Hom.homMap u i j).map.comp (s i j)
 have w (i j x) : m i j (Hom.homMap f i j x) = Hom.homMap u i j x := e i j _ _ (h _ _ _)
 let L : B⟶C := {
   homMap i j := {
     map := m i j
     preservesDegree k x g := (Hom.homMap u i j).preservesDegree (a _ _ k x g)
     comm x:= by obtain ⟨x,rfl⟩:= p i j x; erw [← (Hom.homMap f i j).commute_d, w,w]; exact (Hom.homMap u i j).comm x }
   map_comp {i j k} x y := by
     obtain ⟨x, rfl⟩ := p j k x
     obtain ⟨y, rfl⟩ := p i j y
     change m i k _ = (C.comp ..).e (m j k _) (m i j _)
     rw [←Hom.map_comp, w, w, w]; exact Hom.map_comp u x y
   map_unit i := Eq.trans (by
     rw [←f.map_unit]; exact w ..) (Hom.map_unit u i) }
 exact ⟨L, Hom.ext fun i j x => w ..⟩

end Hom
namespace Generators
open Assignment
variable {G H : Generators ι}
attribute [local implicit_reducible] FreeCategory.GeneratorData.dgCategory
variable (G)

lemma cycle_closed {a b i} (x : G.cycles a b i) :
    generator (.cycle x) ∈ (G.freeCategory.homComplex a b).cx.cycles i :=
  ⟨generator_degree (Arrow.cycle x), d_generator (Arrow.cycle x)⟩

variable {G}

@[implicit_reducible] def mapGenerators (x : ∀ a b i, G.elements a b i→ H.elements a b i)
    (y : ∀ a b i, G.cycles a b i→ H.cycles a b i) :
    Assignment G H.freeCategory where
 element a b i r := ⟨generator (.element (x a b i r)), generator_degree (Arrow.element (x a b i r))⟩
 cycle a b i r := ⟨generator (.cycle (y a b i r)), H.cycle_closed _⟩

lemma hom_ext (f g : freeCategory G⟶A)
 (h : ∀ a b i (x : G.elements a b i), Hom.homMap f a b (generator (.element x)) =
     Hom.homMap g a b (generator (.element x)))
 (k : ∀ a b i (x : G.cycles a b i), Hom.homMap f a b (generator (.cycle x)) =
     Hom.homMap g a b (generator (.cycle x))) : f = g := by
 apply Assignment.hom_ext; intro i j t; cases t with
 | cycle=>apply k
 | element=>apply h
 | differential x=> exact (Eq.trans (by rw [← show ((freeCategory G).homComplex i j).d (generator (Arrow.element x))=generator (.differential x) from d_generator (Arrow.element x)]; rw [CochainMap.commute_d,CochainMap.commute_d,h ..]) rfl)

@[implicit_reducible] def allElements (A : FixedObjects ι) : Generators ι where
 elements a b i := (A.homComplex a b).G i
 cycles _ _ _ := Empty

private def allElementValues (A : FixedObjects ι) : Assignment (allElements A) A where
 element _ _ _ r := r
 cycle _ _ _ r := nomatch r

def evaluation (A : FixedObjects ι) : (allElements A).freeCategory⟶A := (allElementValues A).lift

lemma evaluation_apply {a b i} (x : (A.homComplex a b).G i) :
    Hom.homMap (evaluation A) a b (generator (G := allElements A) (.element x)) = x.val :=
  Assignment.lift_apply (allElementValues A) (Arrow.element (G := allElements A) x)

lemma surjective_evaluation (A : FixedObjects ι) : Hom.SurjectiveOnHoms (evaluation A) := by
 intro a b x; induction x using (A.homComplex a b).cx.toGrading.induction with
 | H i x h=> exact ⟨_,evaluation_apply ⟨x,h⟩⟩
 | A x y h k=> obtain ⟨t,rfl⟩:=h; obtain ⟨s,rfl⟩:=k; exact ⟨t+s,(Hom.homMap (evaluation A) a b).map_add ..⟩

instance : Epi (evaluation A) := Hom.epi_of_surjective _ (surjective_evaluation _)

end Generators

end

end OAI.CategoryTheory.DGCat.FixedObjects

namespace OAI.CategoryTheory.DGCat.FixedObjects

open OAI.Algebra.BigradedComplex Function BigradedDG BigradedDG.Subquotient _root_.CategoryTheory
  Limits
noncomputable section

variable {ι : Type} {A B C : FixedObjects ι}
open Generators _root_.OAI.CategoryTheory.DGCat.FixedObjects.Ideal Ideal.DGIdeal
namespace Colimit
variable {J : Type} [SmallCategory J] (G : J ⥤ FixedObjects ι)
local notation "O" j => (G.obj j)
/-- All arrows of all grades are generators. -/
@[implicit_reducible] def generators : Generators ι where
 elements a b i := Σ j : J, (allElements (O j)).elements a b i
 cycles _ _ _ := Empty

abbrev freeCategory := (generators G).freeCategory

def generatorInclusion (j) : Assignment (allElements (O j)) (Colimit.freeCategory G) :=
  mapGenerators (fun _ _ _ r => ⟨j, r⟩) (fun _ _ _ r => Empty.elim r)

abbrev freeInclusion j := (generatorInclusion G j).lift

lemma freeInclusion_apply j a b i (x : ((O j).homComplex a b).G i) :
    Hom.homMap (freeInclusion G j) a b (generator (Arrow.element (G := allElements (O j)) x)) =
      generator (Arrow.element (G := generators G) (i := i) ⟨j, x⟩) :=
  Assignment.lift_apply _ _
/-- Generate relations. -/
inductive Relation (a b) : ((generators G).freeCategory.homComplex a b) → Prop
| incidence {j k} (f : j ⟶ k) (x y) (h : Hom.homMap (evaluation (O j)≫G.map f) a b x=Hom.homMap (evaluation (O k)) a b y) : Relation a b (Hom.homMap (freeInclusion G j) a b x - Hom.homMap (freeInclusion G k) a b y)

@[implicit_reducible] def relationIdeal : DGIdeal (Colimit.freeCategory G) := span (Relation G)

@[implicit_reducible] def obj : FixedObjects ι := (relationIdeal G).quotient

private lemma projection_relation {a b x} (h : Relation G a b x) :
    Hom.homMap (relationIdeal G).projection a b x = 0 :=
  projection_generator _ a b _ h

lemma quotient_identifies j k (f : j⟶k) a b x y (h : Hom.homMap (evaluation (O j)≫G.map f) a b x =
      Hom.homMap (evaluation (O k)) a b y) :
 Hom.homMap (freeInclusion G j≫(relationIdeal G).projection) a b x =
   Hom.homMap (freeInclusion G k≫ (relationIdeal G).projection) a b y := sub_eq_zero.mp
   ((CochainMap.map_sub (Hom.homMap (relationIdeal G).projection a b) ..).symm.trans
     (projection_relation G (.incidence f x y h)))

private lemma exists_inclusion j :
    ∃ v : G.obj j⟶ obj G, evaluation (O j)≫v = freeInclusion G j≫(relationIdeal G).projection :=
  Hom.exists_factor _ (surjective_evaluation (O j)) _ (fun i l x y p => quotient_identifies G j j
      (𝟙 _) i l x y (by simpa using p) )

@[implicit_reducible] def inclusion (j : J) : G.obj j⟶obj G := (exists_inclusion G j).choose

lemma evaluation_inclusion j :
    evaluation (O j)≫inclusion G j = freeInclusion G j≫(relationIdeal G).projection :=
  (exists_inclusion G j).choose_spec

lemma inclusion_natural (i j) (f : i⟶j) : G.map f≫inclusion G j = inclusion G i := by
 apply (cancel_epi (evaluation (O i))).1
 rw [evaluation_inclusion, ←Category.assoc]
 apply Hom.ext; intro a b x
 obtain ⟨y, ω⟩ := surjective_evaluation (O j) a b (Hom.homMap (evaluation (O i) ≫ G.map f) a b x)
 calc
 _= Hom.homMap (inclusion G j) a b ( Hom.homMap (evaluation (O j)) a b y ):= by rw [ω]; rfl
 _ = _ := Eq.trans (Hom.congr_apply (evaluation_inclusion G j) a b y) ((quotient_identifies G i j f a b x y ω.symm).symm)

def cocone : Cocone G where
 pt := obj G
 ι := { app := inclusion G, naturality := by intro i j f; change G.map f≫inclusion G j = inclusion G i≫𝟙 _; rw [Category.comp_id]; exact inclusion_natural G i j f }

variable (R : Cocone G)

@[implicit_reducible] def generatorValues : Assignment (generators G) R.pt where
 cycle _ _ _ r := nomatch r
 element a b i r := (Assignment.ofHom (evaluation _ ≫ R.ι.app r.1)).element a b i r.2

lemma freeInclusion_lift j :
    freeInclusion G j≫(generatorValues G R).lift = evaluation (O j)≫R.ι.app j := by
 apply hom_ext
 · intro a b i x; rw [comp_apply, freeInclusion_apply, Assignment.lift_apply]; rfl
 intro a b _ x; exact Empty.elim x

lemma kills_relations : VanishesOn (relationIdeal G) (generatorValues G R).lift := by
 apply vanishesOn_span; intro a b x h; cases h with
 | @incidence j k f x y h=>
   have t :=
     Eq.trans (Hom.congr_apply (freeInclusion_lift G R j) a b x)
       (Eq.trans ?_ (Hom.congr_apply (freeInclusion_lift G R k) a b y).symm)
   · exact (CochainMap.map_sub _ ..).trans (sub_eq_zero_of_eq t)
   calc
    _ = Hom.homMap ((evaluation (O j) ≫ G.map f)≫R.ι.app k) a b x := Hom.congr_apply (by simp) a b x
    _ = _ := congrArg (Hom.homMap (R.ι.app k) a b) h

@[implicit_reducible] def desc : obj G ⟶ R.pt :=
  (relationIdeal G).desc (generatorValues G R).lift (kills_relations G R)

lemma inclusion_desc j : inclusion G j≫Colimit.desc G R = R.ι.app j := by
 apply (cancel_epi (evaluation (O j))).1
 rw [←Category.assoc, evaluation_inclusion, Category.assoc]; exact Eq.trans (congrArg _ ((relationIdeal G).projection_desc (generatorValues G R).lift (kills_relations G R))) (freeInclusion_lift G R j)

lemma desc_unique (p : obj G⟶ R.pt) (k : ∀ j, inclusion G j≫p = R.ι.app j) :
    p = Colimit.desc G R := by
 apply (cancel_epi (relationIdeal G).projection).1
 have Lamb j : freeInclusion G j ≫ (relationIdeal G).projection ≫ p= freeInclusion G j ≫ (relationIdeal G).projection ≫ Colimit.desc G R := by rw [←Category.assoc,←Category.assoc,←evaluation_inclusion,Category.assoc,Category.assoc,k,inclusion_desc]
 apply hom_ext
 · intro a b i x; cases x with
   | mk j x=> rw [← freeInclusion_apply G j a b i x]; exact Hom.congr_apply (Lamb j) a b (generator (.element x))
 intro _ _ _ x; exact Empty.elim x

def isColimit : IsColimit (cocone G) where
 desc := Colimit.desc G
 fac := fun R j => inclusion_desc G R j
 uniq := fun R p h => desc_unique G R p h

end Colimit

instance : HasColimits (FixedObjects ι) :=
 { has_colimits_of_shape := fun _ _ => { has_colimit := fun G => ⟨⟨⟨_, Colimit.isColimit G⟩⟩⟩}}

end

end OAI.CategoryTheory.DGCat.FixedObjects

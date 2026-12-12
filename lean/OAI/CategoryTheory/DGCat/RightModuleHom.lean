import OAI.CategoryTheory.BigradedDG.Bimodule
import OAI.CategoryTheory.DGCat.HomComplex

/-!
The Hom complex of strict maps of right modules satisfies the differential graded Yoneda lemma.
-/

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex BigradedDG
open LinearMap

noncomputable section
section
namespace RightModuleHom

variable {A : Semicategory}
variable {R S D C : RightModule A} {i j : Degree}

def naturalSubmodule (R S : RightModule A) (p : Degree) :
    Submodule ℂ (∀ x : A.Obj, HomComplex.HomogeneousMap (R.C x) (S.C x) p) where
  carrier := {f | ∀ (a b) (z : R.C b) (v : A.homComplex a b),
    (f a).val ((R.act a b).e z v) = (S.act a b).e ((f b).val z) v }
  add_mem' := by
    intro f g h k a b z v
    change (f a).val _ + (g a).val _ = _
    rw [h a b z v, k a b z v]
    exact (DFunLike.congr_fun (map_add ((S.act a b).e) ((f b).val z) ((g b).val z)) v).symm
  zero_mem' a b z v := (DFunLike.congr_fun (map_zero ((S.act a b).e)) v).symm
  smul_mem' := by
    intro c f h a b z v
    exact (congrArg (fun x : S.C a => c • x) (h a b z v)).trans
      (DFunLike.congr_fun (map_smul ((S.act a b).e) c ((f b).val z)) v).symm

abbrev GradedMap (R S : RightModule A) (p : Degree) : Type := ↑(naturalSubmodule R S p)

lemma GradedMap.naturality (f : GradedMap R S i) (a b z v) :
  (f.val a).val ((R.act a b).e z v) = (S.act a b).e ((f.val b).val z) v := f.property ..

lemma GradedMap.ext {f g : GradedMap R S i} (h : ∀ a x, (f.val a).val x = (g.val a).val x) :
    f = g :=
  Subtype.ext (funext fun a => Subtype.ext (LinearMap.ext (h a)))

private lemma boundary_natural (f : GradedMap R S i) (a b z x) :
    (HomComplex.boundary _ _ i (f.val a)).val ((R.act a b).e z x) =
    (S.act a b).e ((HomComplex.boundary _ _ i (f.val b)).val z) x := by

  induction z using (R.C b).cx.toGrading.induction with
  | H j z hz =>

    rw [HomComplex.boundary_apply, HomComplex.boundary_apply,
      f.naturality, (S.act a b).diff (HomComplex.map_degree (f.val b) hz),
      (R.act a b).diff hz, map_add, map_smul, f.naturality, f.naturality]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      sign_add, smul_smul, smul_add]
    abel
  | A z y h k => simp only [map_add,LinearMap.add_apply,h,k]

def boundary (R S : RightModule A) (i : Degree) : GradedMap R S i →ₗ[ℂ] GradedMap R S (i+step) where
  toFun f := ⟨fun a => HomComplex.boundary (R.C a) (S.C a) i (f.val a), boundary_natural f⟩
  map_add' f g := by
    apply Subtype.ext
    funext a
    exact (HomComplex.boundary (R.C a) (S.C a) i).map_add _ _
  map_smul' r f := by
    apply Subtype.ext
    funext a
    exact (HomComplex.boundary (R.C a) (S.C a) i).map_smul r _

lemma boundary_sq (f : GradedMap R S i) : boundary R S _ (boundary R S i f) = 0 :=
  Subtype.ext (funext fun a => HomComplex.boundary_sq (f.val a))

def space (R S : RightModule A) : Cochain :=
  GradedSum.chain (GradedMap R S) (boundary R S) (@fun _ f => boundary_sq f)

def inclusion (i) : GradedMap R S i →ₗ[ℂ] space R S := GradedSum.inclusion i

lemma d_inclusion (f : GradedMap R S i) :
    (space R S).d (inclusion i f) = inclusion _ (boundary R S i f) :=
  GradedSum.delta_inclusion ..

lemma injective_inclusion : Function.Injective (inclusion i : GradedMap R S i →ₗ[ℂ] space R S) :=
  GradedSum.injective_inclusion i

lemma inclusion_degree (f : GradedMap R S i) : inclusion i f ∈ (space R S).G i :=
  GradedSum.inclusion_degree ..

lemma homogeneous_expansion {z} (h : z ∈ (space R S).G i) :
    ∃ f : GradedMap R S i, inclusion _ f = z := by
  change z ∈ (GradedSum.grading (GradedMap R S)).grading.component i at h
  rw [GradedSum.degree_eq_range] at h; exact h

/-- Evaluate a homogeneous module map at an object. -/
def component (a : A.Obj) (i : Degree) :
    GradedMap R S i →ₗ[ℂ] HomComplex.HomogeneousMap (R.C a) (S.C a) i where
  toFun f := f.val a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[elab_as_elim] lemma induction {R S : RightModule A} (z : space R S) {p : space R S → Prop}
    (zero : p 0) (letter : ∀ i f, p (inclusion i f)) (add : ∀ a b, p a → p b → p (a+b)) :
    p z :=
  GradedSum.induction (A := GradedMap R S) z zero letter add

private def componentLinear (a : A.Obj) : space R S →ₗ[ℂ] HomComplex.space (R.C a) (S.C a) :=
  GradedSum.desc fun i => (@HomComplex.inclusion (R.C a) (S.C a) i).comp (component a i)

@[simp] private lemma componentLinear_inclusion (a : A.Obj) (f : GradedMap R S i) :
    componentLinear a (inclusion i f) = HomComplex.inclusion i (f.val a) :=
      GradedSum.desc_inclusion ..

def componentMap (a : A.Obj) : Hom (space R S) (HomComplex.space (R.C a) (S.C a)) where
  map := componentLinear a
  preservesDegree i z h := by
    obtain ⟨f, rfl⟩ := homogeneous_expansion h
    rw [componentLinear_inclusion]
    exact HomComplex.inclusion_degree _
  comm z := by
    induction z using induction with
    | zero => simp
    | add => simp_all only [map_add]
    | letter i f =>
      change componentLinear a ((space R S).d (inclusion i f)) =
        (HomComplex.space (R.C a) (S.C a)).d _
      rw [d_inclusion f, componentLinear_inclusion, componentLinear_inclusion, HomComplex.d_inclusion]; rfl

@[simp] lemma componentMap_inclusion (f : GradedMap R S i) (a) :
    (componentMap a) (inclusion _ f) = HomComplex.inclusion _ (f.val a) :=
  GradedSum.desc_inclusion ..

lemma componentMap_proj {x : space R S} (a : A.Obj) :
    componentMap a ((space R S).cx.proj i x) = (HomComplex.space (R.C a) (S.C a)).cx.proj i
      (componentMap a x) := hom_proj (componentMap a) _ _

lemma componentMap_ext {x y : space R S} (h : ∀ a, componentMap a x = componentMap a y) :
    x = y := by
  suffices k : ∀ i, (space R S).cx.proj i x = (space R S).cx.proj i y from
    sub_eq_zero.mp ((space R S).cx.induction_proj (·=0) rfl
      (fun _ _ a b=> by rw [a,b,add_zero]) _ (fun i=> by rw [map_sub,k,sub_self]))
  intro p
  obtain ⟨f, hf⟩ := homogeneous_expansion (i := p)
    ((space R S).cx.mem_component.mpr ((space R S).cx.proj_idempotent p x))
  obtain ⟨g, hg⟩ := homogeneous_expansion (i := p)
    ((space R S).cx.mem_component.mpr ((space R S).cx.proj_idempotent p y))
  rw [← hf, ← hg]
  apply congrArg
  refine Subtype.ext (funext fun a => GradedSum.injective_inclusion
      (A := fun i => HomComplex.HomogeneousMap (R.C a) (S.C a) i) _ ?_)
  have k : componentMap a (inclusion _ f)=componentMap a (inclusion _ g) := by rw [hf,hg,componentMap_proj,componentMap_proj,h]
  rw [componentMap_inclusion, componentMap_inclusion] at k; exact k

/-- Internal composition. -/
def gradedComp (i j : Degree) : GradedMap S D i →ₗ[ℂ] GradedMap R S j →ₗ[ℂ] GradedMap R D (i+j) :=
 LinearMap.mk₂ ℂ (fun φ θ =>
   ⟨fun a => HomComplex.gradedComp _ _ _ _ _ (φ.val a) (θ.val a), fun a b z v => by
      change ((φ.val a).val ((θ.val a).val ((R.act a b).e z v))) = _
      rw [θ.naturality, φ.naturality]; rfl ⟩)
   (fun φ ψ θ => Subtype.ext (funext fun b =>
     DFunLike.congr_fun
       (map_add (HomComplex.gradedComp (R.C b) (S.C b) (D.C b) i j) (φ.val b) (ψ.val b)) (θ.val b)))
   (fun r φ θ => Subtype.ext (funext fun b =>
     DFunLike.congr_fun
       (map_smul (HomComplex.gradedComp (R.C b) (S.C b) (D.C b) i j) r (φ.val b)) (θ.val b)))
   (fun φ θ ψ => Subtype.ext (funext fun b =>
     map_add (HomComplex.gradedComp (R.C b) (S.C b) (D.C b) i j (φ.val b)) (θ.val b) (ψ.val b)))
   (fun r φ θ => Subtype.ext (funext fun b =>
     map_smul (HomComplex.gradedComp (R.C b) (S.C b) (D.C b) i j (φ.val b)) r (θ.val b)))

end RightModuleHom
end

namespace RightModuleHom
open OAI.Algebra.BigradedComplex BigradedDG LinearMap
noncomputable section
variable {A : Semicategory} {R S D C : RightModule A} {i j : Degree}

def compGradedRight (j : Degree) : space S D →ₗ[ℂ] GradedMap R S j →ₗ[ℂ] space R D :=
  GradedSum.desc fun i => (((gradedComp i j).flip).compr₂ (inclusion _)).flip

/-- Linear descent from component maps. -/
def descendNat {Z : Type} [AddCommGroup Z] [Module ℂ Z] (f : ∀ i, GradedMap R S i →ₗ[ℂ] Z) :
    space R S →ₗ[ℂ] Z := GradedSum.desc f

lemma descendNat_apply {Z : Type} [AddCommGroup Z] [Module ℂ Z] (f : ∀ i, GradedMap R S i →ₗ[ℂ] Z)
    (h : GradedMap R S i) : descendNat f (inclusion i h) = f i h := GradedSum.desc_inclusion ..

lemma compGradedRight_inclusion (φ : GradedMap S D i) (j) :
    compGradedRight j (R := R) (inclusion _ φ) =
    (inclusion _).comp ((gradedComp _ _) φ) := by
  change descendNat (R := S) (S := D)
    (fun i => (((gradedComp i j).flip).compr₂ (inclusion _)).flip) (inclusion _ φ) = _
  rw [descendNat_apply]; rfl

def compose : space S D →ₗ[ℂ] space R S →ₗ[ℂ] space R D :=
  (descendNat fun j => (compGradedRight j).flip).flip

@[simp] lemma compose_inclusion (φ : GradedMap S D i) (θ : GradedMap R S j) :
    compose (inclusion _ φ) (inclusion _ θ) = inclusion _ (gradedComp i j φ θ) := by
  unfold compose
  rw [LinearMap.flip_apply, descendNat_apply]
  erw [LinearMap.flip_apply, compGradedRight_inclusion]; rfl

lemma componentMap_compose {a} (φ : space S D) (θ : space R S) :
    componentMap a (compose φ θ) = (HomComplex.comp _ _ _).e (componentMap a φ)
      (componentMap a θ) := by
  induction φ using induction with
  | zero => simp
  | add => simp [*]
  | letter i φ =>
    induction θ using induction with
    | zero => simp
    | add => simp [*]
    | letter j θ => rw [compose_inclusion,componentMap_inclusion,componentMap_inclusion,componentMap_inclusion]; exact (HomComplex.compLinear_inclusion ..).symm

/-- Composition of differential graded module maps. -/
def comp (R S D : RightModule A) : Pairing (space S D) (space R S) (space R D) where
  e := compose
  deg _ _ x y hx hy := by
    obtain ⟨f, rfl⟩ := homogeneous_expansion hx
    obtain ⟨g, rfl⟩ := homogeneous_expansion hy
    rw [compose_inclusion]; exact inclusion_degree _
  diff i x h y := by
    apply componentMap_ext; intro a

    have comm (t) : componentMap (R := R) (S := D) a ((space R D).d t) = _ :=
      (componentMap a).comm _
    rw [comm (compose _ _)]
    change (HomComplex.space (R.C a) (D.C a)).d (componentMap a (compose x y)) = _
    rw [componentMap_compose]
    have h' :=
      (HomComplex.comp (R.C a) (S.C a) (D.C a)).diff (componentMap (R := S)
          (S := D) a|>.preservesDegree h) (componentMap a y)
    erw [h']
    rw [CochainMap.map_add, CochainMap.map_smul, componentMap_compose, componentMap_compose]
    rw [← CochainMap.commute_d,
      ← show componentMap a ((space S D).d x) =
        (HomComplex.space (S.C a) (D.C a)).d ((componentMap a).map x) from (componentMap a).comm x]; rfl

@[simp] lemma componentMap_comp (a) (φ : space S D) (θ : space R S) :
    componentMap a ((comp _ _ _).e φ θ) = (HomComplex.comp _ _ _).e (componentMap a φ)
      (componentMap a θ) := componentMap_compose φ θ

lemma assoc {a : space D C} {b : space S D} {c : space R S} :
    (comp R D C).e a ((comp R S D).e b c) = (comp R S C).e ((comp S D C).e a b) c := by
  apply componentMap_ext
  intro u
  simp
  exact (HomComplex.comp_assoc ..).symm

/-- Identity of a differential graded module. -/
def ofNatTrans (h : R.Morphism S) : GradedMap R S 0 :=
  ⟨ fun a => ⟨(h.hom a).map, fun d x hx => by rw [zero_add]; exact (h.hom a).preservesDegree hx⟩,
    fun a b z v => h.naturality a b z v⟩

@[simp] lemma eval_ofNatTrans (h : R.Morphism S) (a y) :
    (HomComplex.ev _ _).e (componentMap a (inclusion _ (ofNatTrans h))) y = h.hom a y :=
  by rw [componentMap_inclusion, HomComplex.ev_inclusion]; rfl

lemma ofNatTrans_closed (h : R.Morphism S) : (space R S).d (inclusion _ (ofNatTrans h)) = 0 := by
  rw [d_inclusion]
  have z : boundary _ _ _ (ofNatTrans h) = 0 := by
    apply GradedMap.ext
    intro a x
    change (S.C a).d (h.hom a x) - sign ℂ 0 • h.hom a ((R.C a).d x) = 0
    rw [sign_zero, one_smul]; exact sub_eq_zero.mpr ((h.hom a).comm _).symm
  rw [z, map_zero]

def unit (R : RightModule A) : space R R :=
  inclusion _ (ofNatTrans ⟨fun _a => CochainMap.id _, fun _ _ _ _ => rfl⟩)

@[simp] lemma eval_unit (a y) :
    (HomComplex.ev _ _).e (componentMap a (unit R)) y = y := by unfold unit;rw [eval_ofNatTrans];rfl

@[simp] lemma unit_comp {θ : space R S} : (comp R S S).e (unit S) θ = θ := by
  apply componentMap_ext
  intro a
  apply HomComplex.ev_ext'
  simp

@[simp] lemma comp_unit {θ : space R S} : (comp R R S).e θ (unit R) = θ := by
  apply componentMap_ext
  intro a
  apply HomComplex.ev_ext'
  simp

/-- The differential graded category on a small family of right modules. -/
def moduleCategory (ι : Type) (R : ι → RightModule A) : DGCategory where
  toSemicategory := {
    Obj := ι
    homComplex := fun i j => space (R i) (R j)
    comp := fun i j k => comp (R i) (R j) (R k)
    assoc' := @fun _a _b _c _d _x _y _z => assoc }
  units := {
    u := fun i => unit (R i)
    deg := fun _i => inclusion_degree _
    d := fun _i => ofNatTrans_closed _
    after := fun _i _j _x => unit_comp
    before := fun _i _j _x => comp_unit
  }

end
end RightModuleHom

end

end OAI.CategoryTheory.DGCat

namespace OAI.CategoryTheory.DGCat.RightModuleHom

open OAI.Algebra.BigradedComplex BigradedDG LinearMap
noncomputable section
section

variable {A : DGCategory} (R : BigradedDG.RightModule (A : Semicategory)) (a : A.Obj) {i j : Degree}

/-- The right module represented by an object. -/
def representable : BigradedDG.RightModule (A : Semicategory) where
  C t := A.homComplex t a
  act t u := A.comp t u a
  assoc' := @fun _b _c _d z y x => A.assoc' z y x

lemma unital_representable : (representable a).Unital A.units := fun _u y => A.id_comp y

variable {a}

/-- The Yoneda map evaluates a natural transformation on the identity. -/
def evalUnit : space (representable a) R →ₗ[ℂ] R.C a :=
  (((HomComplex.ev ((representable a).C a) (R.C a)).e).flip (A.unit a)).comp (componentMap a).map

@[simp] lemma evalUnit_inclusion (θ : GradedMap (representable a) R i) :
    evalUnit R (inclusion i θ) = (θ.val a).val (A.unit a) := by
  unfold evalUnit
  erw [LinearMap.comp_apply, LinearMap.flip_apply]
  erw [show (componentMap a).map (inclusion i θ) = _ from componentMap_inclusion θ a]
  erw [HomComplex.ev_inclusion]

lemma evalUnit_degree {z} (h : z ∈ (space (representable a) R).G i) :
    evalUnit R z ∈ (R.C a).G i := by
  obtain ⟨f, rfl⟩ := homogeneous_expansion h
  rw [evalUnit_inclusion]
  simpa using HomComplex.map_degree (f.val a) (DGCategory.unit_deg A (a := a))

lemma evalUnit_diff (x : space (representable a) R) :
    evalUnit R ((space (representable a) R).d x) = (R.C a).d (evalUnit R x) := by
  induction x using induction with
  | zero => simp
  | letter i f =>
    rw [d_inclusion, evalUnit_inclusion, evalUnit_inclusion]
    change (R.C a).d ((f.val a).val (A.unit a)) - sign ℂ i •
      ((f.val a).val ((A.homComplex a a).d (A.unit a))) = _
    rw [A.unit_closed]
    erw [map_zero (f.val a).val, smul_zero, sub_zero]
  | add => simp only [map_add, *]

def yonedaMap : Hom (space (representable a) R) (R.C a) where
  map := evalUnit R
  preservesDegree _ _ := evalUnit_degree R
  comm x := evalUnit_diff R x

variable {R}

/-- The module action gives the inverse Yoneda map. -/
def gradedAction (h : (R.C a).G i) : GradedMap (representable a) R i :=
  ⟨ fun b => ⟨(R.act b a).e h.val, fun _j _x k => (R.act b a).deg h.property k⟩,
    fun _c _b z x => R.assoc' h.val z x⟩

variable (R a)

def actionComponent (i : Degree) : R.C a →ₗ[ℂ] space (representable a) R where
  toFun v := inclusion i (gradedAction (R := R) ⟨(R.C a).cx.proj i v, ⟨v, rfl⟩⟩)
  map_add' v w := by
    rw [← map_add]; congr 1
    apply GradedMap.ext; intro b x
    simp only [GradedMap, gradedAction, map_add]; rfl
  map_smul' r v := by
    rw [← map_smul]; congr 1
    apply GradedMap.ext; intro b x
    simp only [GradedMap, gradedAction, map_smul]; rfl

def yonedaInverse : R.C a →ₗ[ℂ] space (representable a) R :=
  (R.C a).cx.sumMaps (actionComponent R a)

lemma yonedaInverse_homogeneous {v} (hv : v ∈ (R.C a).G i) :
    yonedaInverse R a v = inclusion i (gradedAction ⟨v, hv⟩) := by
  rw [yonedaInverse, (R.C a).cx.sumMaps_apply hv]
  exact congrArg (fun x : (R.C a).G i => inclusion i (gradedAction (R := R) x))
    (Subtype.ext ((R.C a).cx.mem_component.mp hv))

lemma yonedaInverse_evalUnit (x : space (representable a) R) :
    yonedaInverse R a (evalUnit R x) = x := by
  induction x using induction with
  | zero => simp
  | letter i f =>
    rw [yonedaInverse_homogeneous R a (evalUnit_degree R (inclusion_degree _))]
    congr 1
    apply GradedMap.ext; intro b v
    simp only [GradedMap, gradedAction]
    change (R.act b a).e _ _ = _
    erw [evalUnit_inclusion, ← f.naturality]
    exact congrArg (fun t => (f.val b).val t) (DGCategory.comp_id A (a := b) (b := a) v)
  | add => simp only [map_add, *]

lemma evalUnit_yonedaInverse (h : R.Unital A.units) (x) : evalUnit R (yonedaInverse R a x) = x := by
  induction x using (R.C a).cx.toGrading.induction with
  | H i x hx => rw [yonedaInverse_homogeneous R a hx,evalUnit_inclusion]; exact h a x
  | A => simp only [map_add, *]

def yonedaIso (h : R.Unital A.units) : Iso (space (representable a) R).cx (R.C a).cx :=
  CochainMap.isoOfInverse (yonedaMap R) (yonedaInverse R a) (yonedaInverse_evalUnit R a)
    (evalUnit_yonedaInverse R a h)

end

open OAI.Algebra.BigradedComplex BigradedDG LinearMap
variable {A : DGCategory} {R S : BigradedDG.RightModule (A : Semicategory)} (a : A.Obj)

def HProjective (R : BigradedDG.RightModule (A : Semicategory)) : Prop := R.Unital A.units ∧
  ∀ S : BigradedDG.RightModule (A : Semicategory), S.Unital A.units → (∀ a, (S.C a).cx.Acyclic) →
    (space R S).cx.Acyclic

lemma hProjective_representable : HProjective (representable a) := by
  refine ⟨unital_representable a, fun S h v => (yonedaIso S a h).symm.acyclic (v a)⟩

end

end OAI.CategoryTheory.DGCat.RightModuleHom

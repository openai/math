import OAI.CategoryTheory.BigradedDG.Enveloping
import OAI.CategoryTheory.BigradedDG.FlatResolution
import OAI.CategoryTheory.DGCat.BarGenerators
import OAI.CategoryTheory.DGCat.RightModuleHom

/-!
Bar constructions give homotopically projective resolutions for modules and bimodules.
-/

namespace OAI.CategoryTheory.DGCat.BimoduleHom.OneSidedResolution

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

open TensorUnit _root_.OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex HomotopyProjective
variable {A : DGCategory} (L : LeftModule A.toSemicategory)

abbrev scalarAction (P : Cochain) : Pairing P scalarComplex P := (TensorUnit.scalarAction P).braided

lemma scalarAction_apply {P : Cochain} (x : P) (q : scalarComplex) :
    (OneSidedResolution.scalarAction P).e x q = (q : ℂ) • x := by
 induction x using P.cx.toGrading.induction with
 | A => simp [*,smul_add]
 | H i x h => rw [OneSidedResolution.scalarAction,Pairing.braided_apply _ (mem_degree_zero q) h,zero_koszulSign,one_smul];rfl

abbrev ofLeftModule : Bimodule oneObj.toSemicategory A.toSemicategory where
 C _ a := L.C a
 leftAct _ := L.act
 rightAct _ _ b := OneSidedResolution.scalarAction _
 assocLeft := @fun _ _ _ _ => @L.assoc' _ _ _
 assocRight := by
   intro d e f a x y z
   erw [scalarAction_apply, scalarAction_apply, scalarAction_apply, smul_smul]
   change (((y : ℂ)*(z : ℂ)) : ℂ) • x = ( (z : ℂ)*(y : ℂ)) • x; rw [mul_comm]
 assoc' := by
   intro a b i j x y z
   erw [scalarAction_apply, scalarAction_apply, map_smul]

lemma unital_ofLeftModule (h : L.Unital A.units) :
    (ofLeftModule L).Unital oneObj.units A.units := by
 constructor
 · intro i j x
   change (OneSidedResolution.scalarAction _).e x (1 : ℂ) = x
   rw [scalarAction_apply];exact one_smul ℂ _
 exact fun _ => h

abbrev barLevel (n : ℕ) : LeftModule A.toSemicategory :=
  ⟨L.T (n+1), L.TailAction (n+1), fun y x k => L.TailAction_assoc _ y x k⟩

abbrev barSystem : BarSystem oneObj.toSemicategory A.toSemicategory where
 level n := ofLeftModule (barLevel L n)
 boundary n := ⟨ fun _ j => L.τ (n+1) j,
     fun i j k x y => by erw [scalarAction_apply,scalarAction_apply,CochainMap.map_smul],
     fun a _ _ x y => L.τ_act (n+1) x y ⟩
 boundary_sq n _ := L.ττ (n+1)

lemma total_rightAction {q i j k} x : ((barSystem L).total.rightAct i j k).e x q = (q : ℂ) • x := by
 induction x using BarSystem.induction (barSystem L) with
 | zero => simp
 | add=> simp only [map_add,LinearMap.add_apply, *,smul_add]
 | inc n x=> rw [BarSystem.rightAction_inclusion]; erw [scalarAction_apply,map_smul]

private lemma bimodule_ext {S S' : Bimodule oneObj.toSemicategory A.toSemicategory} (h : S.C = S'.C)
    (k : HEq S.rightAct S'.rightAct) (j : HEq S.leftAct S'.leftAct) :
    S = S' := by
 cases S; cases S'; dsimp only at h k j; subst_eqs; rfl

private lemma pair_ext {B X Y : Cochain} {p q : Pairing B X Y} (e : ∀ x y, p.e x y = q.e x y) :
    p = q := by
 have h : p.e = q.e := LinearMap.ext fun x => LinearMap.ext (e x); cases p; cases q; congr

lemma total_eq_resolution : (barSystem L).total = ofLeftModule L.resolve := by
 refine bimodule_ext rfl ?_ HEq.rfl

 apply heq_of_eq
 funext i j k; apply pair_ext ?_
 intro x y
 rw [total_rightAction]
 exact (scalarAction_apply x y).symm

variable (n : ℕ)

def generators : Generators ((barSystem L).level n) where
 Index := A.Obj
 src _ := ()
 tgt a := a
 complex a := L.T n a
 inclusion a := L.insertUnit A.units n a

variable (Q : Bimodule oneObj.toSemicategory A.toSemicategory) (h : Q.Unital oneObj.units A.units)

lemma injective_restriction (i) :
    Function.Injective (LinearMap.pi (fun a : (generators L n).Index => Generators.restrictGraded
          (generators L n) a i (Q := Q))) := by
 intro x y e
 apply GradedMap.ext
 rintro ⟨⟩ b z
 have q (a w) :
     (x.val () a).val (L.insertUnit A.units n a w) = (y.val () a).val
       (L.insertUnit A.units n a w) := by
   exact congrArg (fun z : HomComplex.HomogeneousMap (L.T n a) (Q.C () a) i => z.val w)
     (congrFun e a)
 induction z using L.cons_induction with
 | _zero => simp
 | _add => simp only [map_add, *]
 | _cons a p z =>
   induction p using (A.homComplex a b).cx.toGrading.induction with
   | A => simp only [map_add,LinearMap.add_apply, *]
   | H j p hp =>
     rw [show (L.cons n a b).e p z = (((barSystem L).level n).leftAct () a b).e p
         (L.insertUnit A.units n a z) from ?_]
     rw [x.left_natural _ _ _ _ _ hp, y.left_natural _ _ _ _ _ hp, q]
     change _ = (L.TailAction ..).e _ ((L.cons ..).e _ _)
     rw [LeftModule.act_cons, A.id_comp]

include h in
lemma rightAction_eq_smul a (x : Q.C () a) (y : scalarComplex) :
    (Q.rightAct () () a).e x y = (y : ℂ) • x := by
 trans (Q.rightAct () () a).e x ((y : ℂ) • (1 : ℂ))
 · rw [smul_eq_mul, mul_one]
 rw [map_smul]; exact congrArg (_ • ·) (h.a _ _ _)

namespace FreeLevel
variable {Q n} {i : Degree}
open BarWords.KoszulSign LinearMap

def assemble (x : ∀ a, (HomComplex.HomogeneousMap (L.T n a) (Q.C () a) i)) (a) :
    L.T (n+1) a→ₗ[ℂ] Q.C () a :=
 Coprod.casesL fun b=> Tensor.linear <| (( ((Q.leftAct () b a).e).comp (signMap _ i)).compr₂ LinearMap.id).compl₁₂ LinearMap.id (x b).val

lemma assemble_cons (x : ∀ a, (HomComplex.HomogeneousMap (L.T n a) (Q.C () a) i)) (a b p k) :
 assemble L x b ((L.cons n a b).e p k) = (Q.leftAct () a b).e (signMap _ i p) ((x a).val k) := by
 unfold assemble
 change Coprod.casesL _ (Coprod.put (fun t => tensor (A.homComplex t b) (L.T n t)) a
     ((product _ _).e p k)) = _
 erw [Coprod.casesL_put, Tensor.linear_prod]

lemma assemble_degree (x : ∀ a, (HomComplex.HomogeneousMap (L.T n a) (Q.C () a) i)) a :
    assemble L x a ∈ HomComplex.homogeneousSubmodule _ _ i := by
 intro j y k
 refine TensorSum.part (A := fun t : A.Obj => A.homComplex t a) (B := L.T n)
    (fun z => assemble L x a z ∈ (Q.C () a).G (i+j)) (by erw [map_zero]; simp) ?_
    (fun z w h v => by erw [map_add]; exact Submodule.add_mem _ h v) k
 intro t r s e p q u v
 change assemble L x a ((L.cons ..).e p u) ∈ _
 rw [assemble_cons]
 exact (show r+(i+s) = i+j from by rw [e]; abel) ▸
       ((Q.leftAct ..).deg (signMap_degree i _ q) (HomComplex.map_degree _ v))

variable (h : Q.Unital oneObj.units A.units)
include h

def gradedMap (x : ∀ a, (HomComplex.HomogeneousMap (L.T n a) (Q.C () a) i)) :
    GradedMap ((barSystem L).level n) Q i := by
 refine ⟨ fun a b => by cases a; exact ⟨assemble L x b, assemble_degree L x b⟩, ?_⟩
 constructor
 · rintro ⟨⟩ ⟨⟩ c z y
   change assemble L x c ((OneSidedResolution.scalarAction _).e z y) = _
   erw [scalarAction_apply, map_smul, rightAction_eq_smul Q h]
 intro a b c p k j hp
 cases a
 change assemble L x c ((L.TailAction ..).e p k) = _
 induction k using L.cons_induction with
 | _zero => simp
 | _add => simp only [map_add,smul_add, *]
 | _cons a y z =>
   change assemble L x c ((L.TailAction ..).e p _) = koszulSign i j • (Q.leftAct ..).e p
     (assemble L x b _)
   rw [LeftModule.act_cons, assemble_cons, assemble_cons, signMap_comp _ _ hp, map_smul,
       LinearMap.smul_apply, Q.assocLeft]

theorem free : Generators.Free (generators L n) Q where
 unique _ := injective_restriction L n Q _
 extendsEvery i x := ⟨gradedMap L h x, funext fun a => Subtype.ext (LinearMap.ext fun z => by
    change assemble L _ a ((L.cons n a a).e _ z) = _
    erw [assemble_cons, signMap_apply (A.unit_deg), koszulSign_zero, one_smul]; apply h.b)⟩

end FreeLevel

lemma hProjective_leftResolution : HomotopyProjective.HProjective (ofLeftModule L.resolve) := by
 rw [←total_eq_resolution]; apply HomotopyProjective.hProjective_total
 intro n; exact ⟨fun Q U => HomotopyProjective.acyclic_of_free _ (generators L n) _ (FreeLevel.free L U)⟩

end

end OAI.CategoryTheory.DGCat.BimoduleHom.OneSidedResolution

namespace OAI.CategoryTheory.DGCat.BimoduleHom.OneSidedResolution

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

open BigradedDG.StrictCoend BigradedDG.StrictCoend.FlatResolution
open _root_.OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex TensorUnit HomotopyProjective
variable {A : DGCategory}

abbrev opposite (A : DGCategory) : DGCategory where
 Obj := A.Obj
 homComplex a b := A.homComplex b a
 comp _a _b _c := (A.comp ..).braided
 assoc' := @A.op.assoc'
 units := StrictCoend.FlatResolution.opUnits A.units

abbrev toRightModule (L : BigradedDG.LeftModule (opposite A).toSemicategory) :
    BigradedDG.RightModule (A : Semicategory) where
 C := L.C
 act a b := (L.act b a).braided
 assoc' := @(@LeftModule.asRight A.toSemicategory L).assoc'

variable (L U : BigradedDG.LeftModule (opposite A).toSemicategory)

lemma right_natural {i} (x : GradedMap (ofLeftModule L) (ofLeftModule U) i) (a b) (y : L.C b)
    (p : A.homComplex a b) :
   (x.val () a).val (((toRightModule L).act a b).e y p) = ((toRightModule U).act a b).e
     ((x.val () b).val y) p := by
 change (x.val () a).val ((L.act ..).braided.e y p) = (U.act ..).braided.e _ _
 induction p using (A.homComplex a b).cx.toGrading.induction with
 | A => simp only [map_add, *]
 | H j p hp =>
   induction y using (L.C b).cx.toGrading.induction with
   | A => simp only [map_add,LinearMap.add_apply, *]
   | H k y hy =>
     rw [Pairing.braided_apply _ hp hy, map_smul, Pairing.braided_apply _ hp
         (HomComplex.map_degree _ hy), koszulSign_add]
     erw [x.left_natural () b a p y hp, smul_smul, koszulSign_comm i j, mul_comm (koszulSign j k)]

lemma left_natural {i} (x : RightModuleHom.GradedMap (toRightModule L) (toRightModule U) i) {a b j}
    {p : A.homComplex b a} (hp : p ∈ (A.homComplex b a).G j) (y : L.C a) :
   (x.val b).val ((L.act ..).e p y) = koszulSign i j • (U.act ..).e p ((x.val a).val y) := by
 induction y using (L.C a).cx.toGrading.induction with
 | A => simp only [map_add,smul_add, *]
 | H k y hy =>
   rw [←Pairing.braided_braided (L.act a b), ←Pairing.braided_braided (U.act a b)]
   rw [Pairing.braided_apply _ hy hp, Pairing.braided_apply _ (HomComplex.map_degree _ hy) hp,
       map_smul]
   erw [RightModuleHom.GradedMap.naturality x b a y p]
   rw [smul_smul, add_koszulSign, ←mul_assoc, koszulSign_sq, one_mul]

abbrev RightGradedMap := RightModuleHom.GradedMap (toRightModule L) (toRightModule U)

def gradedEquiv (i) : GradedMap (ofLeftModule L) (ofLeftModule U) i ≃ₗ[ℂ] RightGradedMap L U i where
 toFun x := ⟨fun a => x.val () a, right_natural L U x⟩
 invFun y := by
   refine ⟨fun _ a => y.val a, ?_⟩
   constructor
   · rintro ⟨⟩ ⟨⟩ c z p; change (y.val c).val ((OneSidedResolution.scalarAction _).e z p) = _
     erw [scalarAction_apply, map_smul, scalarAction_apply]
   rintro ⟨⟩ b c z p j h
   exact left_natural L U y h p
 map_add' f g := by apply RightModuleHom.GradedMap.ext; intros; rfl
 map_smul' c f := by apply RightModuleHom.GradedMap.ext; intros; rfl
 left_inv f := GradedMap.ext (by rintro ⟨⟩; intros; rfl)
 right_inv f := by rfl

lemma gradedEquiv_boundary (i) (f : GradedMap (ofLeftModule L) (ofLeftModule U) i) :
    gradedEquiv L U _ (boundary _ _ _ f) = RightModuleHom.boundary _ _ _ (gradedEquiv L U i f) :=
      rfl

def toRightLinear :
    space (ofLeftModule L) (ofLeftModule U) →ₗ[ℂ] RightModuleHom.space (toRightModule L)
      (toRightModule U) :=
  GradedSum.desc fun i => (RightModuleHom.inclusion i).comp (gradedEquiv L U i).toLinearMap

def ofRightLinear :
    RightModuleHom.space (toRightModule L) (toRightModule U) →ₗ[ℂ] space (ofLeftModule L)
      (ofLeftModule U) :=
  GradedSum.desc fun i => (inclusion i).comp (gradedEquiv L U i).symm.toLinearMap

lemma toRightLinear_inclusion {i} (f : GradedMap (ofLeftModule L) (ofLeftModule U) i) :
    toRightLinear L U (inclusion i f) = RightModuleHom.inclusion i (gradedEquiv L U i f) :=
  GradedSum.desc_inclusion ..

lemma ofRightLinear_inclusion {i} (f : RightGradedMap L U i) :
    ofRightLinear L U (RightModuleHom.inclusion i f) = inclusion i ((gradedEquiv L U i).symm f) :=
  GradedSum.desc_inclusion ..

def toRight :
    Hom (space (ofLeftModule L) (ofLeftModule U)) (RightModuleHom.space (toRightModule L)
        (toRightModule U)) where
 map := toRightLinear L U
 preservesDegree := by
   intro i x h; obtain ⟨f, rfl⟩ := exists_graded_map h
   rw [toRightLinear_inclusion]; apply RightModuleHom.inclusion_degree
 comm x := by
   induction x using induction with
   | zero => simp
   | add => simp only [map_add, *]
   | letter i f => rw [d_inclusion _];rw [toRightLinear_inclusion,toRightLinear_inclusion,RightModuleHom.d_inclusion,gradedEquiv_boundary]

def rightHomIso :
    Iso (space (ofLeftModule L) (ofLeftModule U)).cx (RightModuleHom.space (toRightModule L)
        (toRightModule U)).cx :=
  CochainMap.isoOfInverse (toRight L U) (ofRightLinear L U) (by
 intro x; induction x using induction with
 | zero => simp
 | add => simp only [CochainMap.map_add,map_add, *]
 | letter i f => change ofRightLinear L U (toRightLinear L U (inclusion i f)) = _; rw [toRightLinear_inclusion,ofRightLinear_inclusion]; simp )
 (by
 intro x; induction x using RightModuleHom.induction with
 | zero => simp
 | add => simp only [CochainMap.map_add,map_add, *]
 | letter i f => change toRightLinear L U (ofRightLinear L U _) = _; rw [ofRightLinear_inclusion,toRightLinear_inclusion]; simp)

lemma acyclic_rightHom (h : HomotopyProjective.HProjective (ofLeftModule L))
    (u : U.Unital (opposite A).units) :
    (∀ i, (U.C i).cx.Acyclic)→ (RightModuleHom.space (toRightModule L)
        (toRightModule U)).cx.Acyclic := by
 intro t; apply (rightHomIso L U).acyclic; exact h.acyclic_hom _ (unital_ofLeftModule U u) (fun _ b => t b)

private lemma right_ext {S S' : BigradedDG.RightModule A.toSemicategory} (h : S.C = S'.C)
    (k : HEq S.act S'.act) :
    S = S' := by
 cases S; cases S'; dsimp only at h k; subst_eqs; rfl

lemma toRight_ofRight (R : BigradedDG.RightModule A.toSemicategory) :
    toRightModule (opLeft R) = R := by
 refine right_ext rfl (heq_of_eq ?_)
 funext a b
 exact Pairing.braided_braided (R.act ..)

lemma hProjective_oppositeResolution : RightModuleHom.HProjective (toRightModule L.resolve) := by
 refine ⟨left_at _ (L.unital (opposite A).units), ?_⟩
 intro S h t
 rw [←toRight_ofRight S]; exact acyclic_rightHom _ _ (hProjective_leftResolution L) (opLeft_unital S h) (fun i => t i)

lemma hProjective_rightResolution (R : BigradedDG.RightModule A.toSemicategory)
    (q : R.Unital A.units) :
 RightModuleHom.HProjective (StrictCoend.FlatResolution.resolve R A.units q).resolved :=
   hProjective_oppositeResolution (A := A) (opLeft R)

end

end OAI.CategoryTheory.DGCat.BimoduleHom.OneSidedResolution

namespace OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex.EnvelopingIso

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory
noncomputable section

open _root_.OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex RightModuleHom
open BigradedDG.Bimodule BigradedDG.Bimodule.Enveloping BigradedDG.Bimodule.Enveloping.Restriction
open LinearMap
variable {A B : Semicategory} {P Q R : Bimodule A B} {s : Cochain} {i : Degree}
universe u

lemma natural_opposite (w : HomComplex.GradedMap P Q i) (a j k x y) :
    (w.val a j).val ((oppositeAction P a j k).e x y) =
    (oppositeAction Q a j k).e ((w.val a k).val x) y := by
  induction x using (P.C a k).cx.toGrading.induction with
  | A => simp only [map_add,LinearMap.add_apply, *]
  | H m x h =>
    induction y using (B.homComplex k j).cx.toGrading.induction with
    | A => simp only [map_add, *]
    | H l y hy =>
      erw [Pairing.braided_apply _ hy h, Pairing.braided_apply _ hy
          (HomComplex.map_degree (w.val a k) h), map_smul,
        w.left_natural a k j y x hy, koszulSign_add, smul_smul]
      rw [koszulSign_comm i l, mul_comm]

private def toRightGraded (i) :
    HomComplex.GradedMap P Q i →ₗ[ℂ] RightModuleHom.GradedMap (asModule P) (asModule Q) i where
 toFun w := ⟨fun x => w.val x.1 x.2, fun a b z v => by
    induction v using Tensor.induction with
    | _zero => simp
    | _add => simp only [map_add, *]
    | _prod x y => rw [module_action,module_action,natural_opposite,w.right_natural]⟩
 map_add' x y := rfl
 map_smul' c x := rfl

lemma left_natural {u v} (p : P.Unital u v) (q : Q.Unital u v) (x y z t w)
    (f : RightModuleHom.GradedMap (asModule P) (asModule Q) i) :
    (f.val ⟨x, y⟩).val ((oppositeAction P x y z).e w t) = (oppositeAction Q x y z).e
      ((f.val (x, z)).val w) t := by

  have k := f.naturality (x, y) (x, z) w ((product _ _).e (u.u x) t)
  rw [restrict_left u v p, restrict_left u v q] at k; exact k

lemma right_natural {u v} (p : P.Unital u v) (q : Q.Unital u v) (x y z t w)
    (f : RightModuleHom.GradedMap (asModule P) (asModule Q) i) :
    (f.val ⟨x, z⟩).val ((P.rightAct x y z).e w t) = (Q.rightAct x y z).e
      ((f.val (y, z)).val w) t := by
  have k := f.naturality (x, z) (y, z) w ((product _ _).e t (v.u z))
  rw [restrict_right u v p, restrict_right u v q] at k; exact k

private def ofRightGraded {u v} (p : P.Unital u v) (q : Q.Unital u v) (i) :
    RightModuleHom.GradedMap (asModule P) (asModule Q) i →ₗ[ℂ] HomComplex.GradedMap P Q i where
 toFun f := ⟨fun x y => f.val (x, y), funPairs f⟩
 map_add' x y := rfl
 map_smul' c x := rfl
where
 funPairs f := by
   constructor
   · intro a b c x y; exact right_natural p q _ _ _ y x f
   intro a b c x y j h
   induction y using (P.C a b).cx.toGrading.induction with
   | A => simp only [map_add,smul_add, *]
   | H k y hy =>
      have u := left_natural p q a c b x y f
      erw [Pairing.braided_apply _ h hy, map_smul, Pairing.braided_apply _ h
          (HomComplex.map_degree _ hy)] at u

      rw [koszulSign_add, mul_comm (koszulSign j i), mul_smul] at u
      have k' := congrArg (fun z : (Q.C a c).V => koszulSign j k • z) u
      simpa [smul_smul, ←mul_assoc, koszulSign_sq, koszulSign_comm j i] using k'

lemma boundary_toRightGraded (w : HomComplex.GradedMap P Q i) :
    RightModuleHom.boundary (asModule P) (asModule Q) i (toRightGraded i w) =
      toRightGraded _ (BimoduleHom.HomComplex.boundary P Q i w) :=
  Subtype.ext (funext fun _z => rfl)

lemma boundary_ofRightGraded {u v} (p : P.Unital u v) (q : Q.Unital u v)
    (w : RightModuleHom.GradedMap (asModule P) (asModule Q) i) :
    ofRightGraded p q _ (RightModuleHom.boundary _ _ i w) = BimoduleHom.HomComplex.boundary P Q i
      (ofRightGraded p q i w) :=
  Subtype.ext (funext fun _x => funext fun _y => rfl)

private def toRightLinear :
    BimoduleHom.HomComplex.space P Q →ₗ[ℂ] RightModuleHom.space (asModule P) (asModule Q) :=
 GradedSum.desc fun i => (RightModuleHom.inclusion i).comp (toRightGraded i)

@[simp] private lemma toRightLinear_inclusion (w : HomComplex.GradedMap P Q i) :
    toRightLinear (BimoduleHom.HomComplex.inclusion _ w) = RightModuleHom.inclusion i
      (toRightGraded i w) := GradedSum.desc_inclusion ..

def toRight :
    Hom (BimoduleHom.HomComplex.space P Q) (RightModuleHom.space (asModule P) (asModule Q)) where
 map := toRightLinear
 preservesDegree i z h := by
   obtain ⟨x, rfl⟩ := exists_graded_map h; rw [toRightLinear_inclusion]; exact RightModuleHom.inclusion_degree _
 comm x := by
   induction x using BimoduleHom.HomComplex.induction with
   | zero => simp
   | add => simp only [map_add, *]
   | letter i x =>
     change toRightLinear ((BimoduleHom.HomComplex.space P Q).d
         (BimoduleHom.HomComplex.inclusion i x)) = (RightModuleHom.space (asModule P)
         (asModule Q)).d (toRightLinear (BimoduleHom.HomComplex.inclusion i x))
     rw [BimoduleHom.HomComplex.d_inclusion x, toRightLinear_inclusion x,
         toRightLinear_inclusion (BimoduleHom.HomComplex.boundary P Q i x),
         RightModuleHom.d_inclusion (toRightGraded i x), boundary_toRightGraded]

@[simp] lemma toRight_inclusion (w : HomComplex.GradedMap P Q i) :
    toRight (BimoduleHom.HomComplex.inclusion _ w) = RightModuleHom.inclusion i
      (toRightGraded i w) :=
  toRightLinear_inclusion ..

variable {u v} (p : P.Unital u v) (q : Q.Unital u v) (r : R.Unital u v)

private def ofRightLinear :
    RightModuleHom.space (asModule P) (asModule Q) →ₗ[ℂ] BimoduleHom.HomComplex.space P Q :=
  GradedSum.desc fun i => (BimoduleHom.HomComplex.inclusion i).comp (ofRightGraded p q i)

@[simp] private lemma ofRightLinear_inclusion (w : RightModuleHom.GradedMap (asModule P)
      (asModule Q) i) :
    ofRightLinear p q (RightModuleHom.inclusion _ w) = BimoduleHom.HomComplex.inclusion _
      (ofRightGraded p q i w) :=
  GradedSum.desc_inclusion ..

def ofRight :
    Hom (RightModuleHom.space (asModule P) (asModule Q)) (BimoduleHom.HomComplex.space P Q) where
 map := ofRightLinear p q
 preservesDegree _ _ h := by obtain ⟨x,rfl⟩:=RightModuleHom.homogeneous_expansion h;rw [ofRightLinear_inclusion];exact BimoduleHom.HomComplex.inclusion_degree _
 comm x := by
   induction x using RightModuleHom.induction with
   | zero => simp
   | add => simp only [map_add, *]
   | letter i x =>
     change ofRightLinear p q ((RightModuleHom.space (asModule P) (asModule Q)).d
         (RightModuleHom.inclusion i x)) = (BimoduleHom.HomComplex.space P Q).d
       (ofRightLinear p q (RightModuleHom.inclusion i x))
     rw [RightModuleHom.d_inclusion x, ofRightLinear_inclusion p q x, ofRightLinear_inclusion p q
         (RightModuleHom.boundary _ _ i x), BimoduleHom.HomComplex.d_inclusion
         (ofRightGraded p q i x), boundary_ofRightGraded (P := P) p q x]

@[simp] lemma ofRight_inclusion (w : RightModuleHom.GradedMap (asModule P) (asModule Q) i) :
    ofRight p q (RightModuleHom.inclusion _ w) = BimoduleHom.HomComplex.inclusion _
      (ofRightGraded p q i w) :=
  ofRightLinear_inclusion ..

@[simp] lemma graded_left_inv (w : HomComplex.GradedMap P Q i) :
    ofRightGraded p q i (toRightGraded i w) = w := by
  apply HomComplex.GradedMap.ext;intros;rfl

@[simp] lemma graded_right_inv (w : RightModuleHom.GradedMap (asModule P) (asModule Q) i) :
    toRightGraded i (ofRightGraded p q i w) = w := by
  apply RightModuleHom.GradedMap.ext
  rintro ⟨x, y⟩ _;rfl

@[simp] lemma right_inv (x) : toRight (ofRight p q x) = x := by
 induction x using RightModuleHom.induction with
 | zero => simp
 | add => simp only [CochainMap.map_add, *]
 | letter => rw [ofRight_inclusion,toRight_inclusion,graded_right_inv]

@[simp] lemma left_inv (x) : ofRight p q (toRight x) = x := by
 induction x using BimoduleHom.HomComplex.induction with
 | zero => simp
 | add => simp only [CochainMap.map_add, *]
 | letter => rw [toRight_inclusion,ofRight_inclusion,graded_left_inv]

def iso :
    Iso (BimoduleHom.HomComplex.space P Q).cx (RightModuleHom.space (asModule P) (asModule Q)).cx :=
 ⟨toRight, ofRight p q, left_inv p q, right_inv p q⟩

end

end OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex.EnvelopingIso

namespace OAI.CategoryTheory.DGCat.BimoduleHom.Enveloping

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

open _root_.OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex OneSidedResolution
open BigradedDG.Bimodule BigradedDG.Bimodule.Enveloping BigradedDG.Bimodule.Enveloping.Restriction
open LinearMap
variable {A B : DGCategory}

abbrev envelopingCategory (A B : DGCategory) := DGCategory.tensor A (OneSidedResolution.opposite B)

private abbrev includeRight (a : A.Obj) {i j : B.Obj} :
    Hom ((OneSidedResolution.opposite B).homComplex i j) ((envelopingCategory A B).homComplex (a, i)
        (a, j)) :=
 HomComplex.fixLeftCycle (product _ _) (A.unit_deg (a := a)) (A.unit_closed a)

private abbrev includeLeft (b : B.Obj) {i j : A.Obj} :
    Hom (A.homComplex i j) ((envelopingCategory A B).homComplex (i, b) (j, b)) :=
 HomComplex.fixRightCycle (product _ _) ((OneSidedResolution.opposite B).unit_deg (a := b))
   ((OneSidedResolution.opposite B).unit_closed b)

lemma includeLeft_apply (b : B.Obj) {i j} (x : A.homComplex i j) :
    includeLeft b x = (product _ _).e x ((OneSidedResolution.opposite B).unit b) := rfl

lemma includeRight_apply (a : A.Obj) {i j} (x : (OneSidedResolution.opposite B).homComplex i j) :
    includeRight a x = (product _ _).e (A.unit a) x := rfl

lemma includeLeft_comp (b : B.Obj) {i j k} (x : A.homComplex j k) (y : A.homComplex i j) :
 ((envelopingCategory A B).comp ..).e (includeLeft b x) (includeLeft b y) =
   includeLeft b ((A.comp ..).e x y) := by
 induction y using (A.homComplex i j).cx.toGrading.induction with
 | A => simp only [CochainMap.map_add,map_add, *]
 | H d y h => rw [includeLeft_apply,includeLeft_apply,includeLeft_apply]; erw [DGCategory.comp_prod (A:=A) (B:=OneSidedResolution.opposite B) (i,b) (j,b) (k,b) ((OneSidedResolution.opposite B).unit_deg (a:=b)) h,zero_koszulSign,one_smul,DGCategory.comp_id]

lemma includeRight_comp (a : A.Obj) {i j k} (x : (OneSidedResolution.opposite B).homComplex j k)
    (y : (OneSidedResolution.opposite B).homComplex i j) :
 ((envelopingCategory A B).comp ..).e (includeRight a x) (includeRight a y) =
   includeRight a (((OneSidedResolution.opposite B).comp ..).e x y) := by
 induction x using ((OneSidedResolution.opposite B).homComplex j k).cx.toGrading.induction with
 | A => simp only [CochainMap.map_add,map_add,LinearMap.add_apply, *]
 | H d x h => rw [includeRight_apply,includeRight_apply,includeRight_apply]; erw [DGCategory.comp_prod (A:=A) (B:=OneSidedResolution.opposite B) (a,i) (a,j) (a,k) h (A.unit_deg (a:=a)),koszulSign_zero,one_smul,A.id_comp]

lemma includeLeft_includeRight {i j x y} (q : A.homComplex i j)
    (p : (OneSidedResolution.opposite B).homComplex x y) :
 ((envelopingCategory A B).comp (i, x) (i, y) (j, y)).e (includeLeft y q) (includeRight i p) =
   (product _ _).e q p := by
 rw [includeLeft_apply, includeRight_apply]; erw [DGCategory.comp_prod (A := A) (B := OneSidedResolution.opposite B) (i, x) (i, y) (j, y) ((OneSidedResolution.opposite B).unit_deg (a := y)) (A.unit_deg (a := i)) , koszulSign_zero, one_smul, DGCategory.comp_id, A.id_comp]

lemma includeRight_includeLeft {i j x y u v} {q : A.homComplex i j}
    {p : (OneSidedResolution.opposite B).homComplex x y} (hq : q ∈ (A.homComplex i j).G u)
    (hp : p ∈ ((OneSidedResolution.opposite B).homComplex x y).G v) :
 ((envelopingCategory A B).comp (i, x) (j, x) (j, y)).e (includeRight j p) (includeLeft x q) =
   koszulSign v u • (product _ _).e q p := by
 rw [includeLeft_apply, includeRight_apply]; erw [DGCategory.comp_prod (A := A) (B := OneSidedResolution.opposite B) (i, x) (j, x) (j, y) hp hq, DGCategory.comp_id, DGCategory.id_comp]

variable (R S : BigradedDG.RightModule (envelopingCategory A B).toSemicategory)

private abbrev restrictLeft (b : B.Obj) : BigradedDG.RightModule A.toSemicategory where
 C a := R.C (a, b)
 act i j := (R.act (i, b) (j, b)).arg₂ (includeLeft b)
 assoc' z y x := by
    change (R.act ..).e z _ = (R.act ..).e ((R.act ..).e z _) _
    erw [← R.assoc', includeLeft_comp]; rfl

private abbrev restrictRight (a : A.Obj) :
    BigradedDG.RightModule (OneSidedResolution.opposite B).toSemicategory where
 C b := R.C (a, b)
 act i j := (R.act (a, i) (a, j)).arg₂ (includeRight a)
 assoc' z y x := by
    change (R.act ..).e z _ = (R.act ..).e ((R.act ..).e z _) _
    erw [← R.assoc', includeRight_comp]; rfl

lemma commute_actions {i j : A.Obj} {a b : B.Obj} (r : R.C (j, a)) {p : B.homComplex a b} {u}
    (hp : p ∈ (B.homComplex a b).G u) {q : A.homComplex i j} {v} (hq : q ∈ (A.homComplex i j).G v) :
  ((restrictLeft R b).act i j).e (((restrictRight R j).act b a).braided.e p r) q =
  ((restrictRight R i).act b a).braided.e p (((restrictLeft R a).act i j).e r q) := by
 induction r using (R.C (j, a)).cx.toGrading.induction with
 | A => simp only [map_add,LinearMap.add_apply, *]
 | H k t h =>
   rw [Pairing.braided_apply _ h hp, Pairing.braided_apply _ (((restrictLeft R a).act i j).deg h hq)
       hp, add_koszulSign, map_smul, LinearMap.smul_apply]
   change koszulSign k u • (R.act ..).e ((R.act ..).e t _) _ = ( _* _) • (R.act ..).e
     ((R.act ..).e t _) _
   erw [← R.assoc', ← R.assoc', includeRight_includeLeft hq hp, includeLeft_includeRight q p,
       map_smul, smul_smul, koszulSign_comm u v]

abbrev toBimodule : Bimodule A.toSemicategory B.toSemicategory where
 C a b := R.C (a, b)
 rightAct a b j := (restrictLeft R j).act a b
 leftAct i j k := ((restrictRight R i).act k j).braided
 assocRight := fun i z x y => (restrictLeft R i).assoc' z x y
 assocLeft := by
   intro a i j k q p x
   have h := (StrictCoend.FlatResolution.opLeft (restrictRight R a)).assoc' q p x
   change ((R.act ..).arg₂ _).braided.e _ _ = _

   change ((restrictRight R a).act k j).braided.e q _ = ((restrictRight R a).act k i).braided.e
     ((B.comp ..).e q p) x
   rw [←Pairing.braided_braided (B.comp i j k)]; exact h
 assoc' := by
   intro i j a b q x p
   induction q using (B.homComplex i j).cx.toGrading.induction with
   | A => simp only [map_add,LinearMap.add_apply, *]
   | H t q h =>
     induction p using (A.homComplex a b).cx.toGrading.induction with
     | A => simp only [map_add, *]
     | H r p k=> exact commute_actions R x h k

section unify
variable {R S} {P P' : Bimodule A.toSemicategory B.toSemicategory}

lemma toBimodule_unital (h : R.Unital (envelopingCategory A B).units) :
    (toBimodule R).Unital A.units B.units := by
 constructor
 · exact fun b a x => h (a, b) x
 intro a b p
 change ((restrictRight R a).act b b).braided.e (B.unit b) p = p
 induction p using (R.C (a, b)).cx.toGrading.induction with
 | A => simp only [map_add, *]
 | H i p t => rw [Pairing.braided_apply _ t B.unit_deg, koszulSign_zero,one_smul]; exact h (a,b) p

lemma envelopingModule_unital (p : P.Unital A.units B.units) :
    (asModule P).Unital (envelopingCategory A B).units := by
 rintro ⟨a, b⟩ y
 erw [restrict_right A.units B.units p]; exact p.a b a y

lemma asModule_toBimodule_act (v w : (envelopingCategory A B).Obj) (x z) :
 ((asModule (toBimodule R)).act v w).e z x = (R.act v w).e z x := by
 rcases v with ⟨a, b⟩; rcases w with ⟨i, j⟩
 induction x using Tensor.induction with
 | _zero => simp
 | _add => simp only [map_add, *]
 | _prod x y =>
    rw [module_action]
    change ((restrictRight R a).act b j).braided.braided.e (((restrictLeft R j).act a i).e z x) y =
      _
    rw [Pairing.braided_braided]
    erw [← R.assoc', includeLeft_includeRight x y]

lemma asModule_toBimodule (R : BigradedDG.RightModule (envelopingCategory A B).toSemicategory) :
    asModule (toBimodule R) = R := by
 have eq {S S' : BigradedDG.RightModule (envelopingCategory A B).toSemicategory} (h : S.C = S'.C)
     (w : HEq S.act S'.act) :
     S = S' := by
   cases S; cases S'; dsimp only at h w; subst_eqs; rfl
 refine eq rfl (heq_of_eq ?_)
 funext v w; apply (by
   intro Y Z K s g h; have e : s.e = g.e := LinearMap.ext fun y => LinearMap.ext fun z => h y z
   cases s; cases g; congr : ∀ {Y Z K : Cochain} {u t : Pairing Y Z K}, (∀ y z, u.e y z = t.e y z)→ u = t)
 exact fun z y => asModule_toBimodule_act v w y z

def liftMap (p : P.Unital A.units B.units) {S} (s : S.Unital (envelopingCategory A B).units)
    (f : S.Morphism (asModule P)) :
    Map (toBimodule S) P :=
  toBimoduleMap A.units B.units (toBimodule_unital s) p
 { hom := f.hom
   naturality := fun a b z v => by rw [asModule_toBimodule_act]; exact f.naturality .. }

lemma hProjective_of_envelopingModule (p : P.Unital A.units B.units)
    (h : @RightModuleHom.HProjective (envelopingCategory A B) (asModule P)) :
    HomotopyProjective.HProjective P := by
 constructor
 intro Q q t
 have v := h.2 (asModule Q) (envelopingModule_unital q) (fun z => t z.1 z.2)
 exact (EnvelopingIso.iso p q).symm.acyclic v

lemma hProjective_toBimodule (R : BigradedDG.RightModule (envelopingCategory A B).toSemicategory)
    (h : RightModuleHom.HProjective R) :
    HomotopyProjective.HProjective (toBimodule R) := by
 refine hProjective_of_envelopingModule (toBimodule_unital h.1) ?_
 rw [asModule_toBimodule]; exact h

end unify

open BigradedDG.StrictCoend BigradedDG.StrictCoend.FlatResolution in

abbrev resolution (P : Bimodule A.toSemicategory B.toSemicategory) (p : P.Unital A.units B.units) :=
  toBimodule (resolve (asModule P) (envelopingCategory A B).units
      (envelopingModule_unital p)).resolved

open BigradedDG.StrictCoend BigradedDG.StrictCoend.FlatResolution in
def augmentation (P : Bimodule A.toSemicategory B.toSemicategory) (p : P.Unital A.units B.units) :
    Map (resolution P p) P :=
  liftMap p (resolve _ _ (envelopingModule_unital p)).unital
    (resolve _ _ (envelopingModule_unital p)).ε

open BigradedDG.StrictCoend BigradedDG.StrictCoend.FlatResolution in
lemma quasi_augmentation (P : Bimodule A.toSemicategory B.toSemicategory)
    (p : P.Unital A.units B.units) :
    ∀ i j, ((augmentation P p).f i j).QuasiIso :=
  fun i j => (resolve _ _ (envelopingModule_unital p)).quasi (i, j)

open BigradedDG.StrictCoend BigradedDG.StrictCoend.FlatResolution in
lemma hProjective_resolution (P : Bimodule A.toSemicategory B.toSemicategory)
    (p : P.Unital A.units B.units) :
    HomotopyProjective.HProjective (resolution P p) ∧ (resolution P p).Unital A.units B.units :=
  ⟨hProjective_toBimodule _ (hProjective_rightResolution _ _), toBimodule_unital
      (hProjective_rightResolution _ _).1⟩

end

end OAI.CategoryTheory.DGCat.BimoduleHom.Enveloping

import OAI.CategoryTheory.BigradedDG.Morita.BarUnits
import OAI.CategoryTheory.BigradedDG.Morita.CofiberBounds
import OAI.CategoryTheory.DGCat.HProjectiveResolution
import OAI.CategoryTheory.DGCat.ModuleEvaluation

/-!
Derived evaluation of a right Hom bimodule and its comparison with the dual of a Yoneda row. Roofs
and bar generators control equality of induced maps.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open DGCat DGCat.BimoduleHom

/-! ## Projective roofs -/

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
  {P Q R S : Morita.Bimodule A B} {i : I} {j : J}

def BimoduleMap.comp (g : BimoduleMap Q R) (f : BimoduleMap P Q) : BimoduleMap P R :=
  ⟨f.underlying.compose g.underlying⟩

lemma BimoduleMap.comp_h (g : BimoduleMap Q R) (f : BimoduleMap P Q) (x : P.cohomology i j) :
    (g.comp f).mapCohomology x = g.mapCohomology (f.mapCohomology x) := by
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj x
  rfl

namespace Bimodule

abbrev space (P Q : Morita.Bimodule A B) : Cochain :=
  BimoduleHom.HomComplex.space P.underlying Q.underlying

def HProjective (P : Morita.Bimodule A B) : Prop :=
  @HomotopyProjective.HProjective B.toCategory A.toCategory P.underlying

def resolution (P : Morita.Bimodule A B) : Morita.Bimodule A B :=
  ⟨@Enveloping.resolution B.toCategory A.toCategory P.underlying P.unital,
      (@Enveloping.hProjective_resolution B.toCategory A.toCategory P.underlying P.unital).2⟩

lemma resolution_HProjective (P : Morita.Bimodule A B) : P.resolution.HProjective :=
  (@Enveloping.hProjective_resolution B.toCategory A.toCategory P.underlying P.unital).1

def resolutionMaps (P : Morita.Bimodule A B) : BimoduleMap P.resolution P :=
  ⟨@Enveloping.augmentation B.toCategory A.toCategory P.underlying P.unital⟩

lemma resolution_quasi (P : Morita.Bimodule A B) : P.resolutionMaps.QuasiIso :=
  fun i j => @Enveloping.quasi_augmentation B.toCategory A.toCategory P.underlying P.unital j i

def compHomH (x : Cohomology (Q.space R)) (y : Cohomology (P.space Q)) : Cohomology (P.space R) :=
  (BimoduleHom.HomComplex.comp P.underlying Q.underlying R.underlying).H.e x y

def evalHomH (x : Cohomology (P.space Q)) (y : P.cohomology i j) : Q.cohomology i j :=
  (HomComplex.ev ..).H.e (mapH (HomComplex.componentMap P.underlying Q.underlying j i) x) y

lemma evalHomH_comp (x : Cohomology (Q.space R)) (y : Cohomology (P.space Q))
    (z : P.cohomology i j) :
    evalHomH (compHomH x y) z = evalHomH x (evalHomH y z) := by
  obtain ⟨_, _, rfl⟩ := (Q.space R).surj x
  obtain ⟨_, _, rfl⟩ := (P.space Q).surj y
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj z
  simp only [evalHomH, compHomH, space, mapH_cl, Pairing.H_cl]
  apply Cochain.cl_congr
  simp only [BimoduleHom.HomComplex.comp, HomComplex.eval_compose]
  exact HomComplex.comp_ev ..

end Bimodule

open Bimodule
namespace BimoduleMap

def clSpace (f : BimoduleMap P Q) : Cohomology (P.space Q) :=
  (P.space Q).cl _ (HomComplex.ofMap_closed f.underlying)

lemma gr_clSpace (f : BimoduleMap P Q) : Homogeneous 0 f.clSpace :=
  (P.space Q).cl_G _ (HomComplex.ofMap_degree _)

lemma evalHomH_class (f : BimoduleMap P Q) (x : P.cohomology i j) :
    evalHomH f.clSpace x = f.mapCohomology x := by
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj x
  erw [evalHomH, clSpace, mapH_cl, Pairing.H_cl, f.cl]
  apply Cochain.cl_congr
  erw [HomComplex.eval_ofMap, HomComplex.eval_ofChainMap]
  rfl

def postSpace (f : BimoduleMap Q R) (P : Morita.Bimodule A B) :
    CohomologyMap (P.space Q) (P.space R) :=
  .ofMap (HomComplex.postcomp P.underlying f.underlying)

lemma postSpace_eq (f : BimoduleMap Q R) (x : Cohomology (P.space Q)) :
    f.postSpace P x = compHomH f.clSpace x := by
  obtain ⟨_, _, rfl⟩ := (P.space Q).surj x
  rw [compHomH, clSpace, Pairing.H_cl]
  rfl

lemma postSpace_bij (f : BimoduleMap Q R) (q : f.QuasiIso) (p : P.HProjective) :
    Function.Bijective (f.postSpace P) :=
  mapH_bijective _ (@BimoduleHom.HomotopyProjective.HProjective.quasi_postcomp B.toCategory
      A.toCategory _ _ _
    p Q.unital R.unital f.underlying (fun _ _ => q _ _))

open DGCat.BimoduleHom.HomComplex

def ofClosedMap (f : GradedMap P.underlying Q.underlying 0)
    (v : (P.space Q).d (inclusion _ f) = 0) : BimoduleMap P Q where
  underlying := {
    f := fun a b => {
      map := (f.val a b).val
      preservesDegree i x h := by simpa only [zero_add] using HomComplex.map_degree (f.val a b) h
      comm x := by
        symm
        apply sub_eq_zero.mp
        have h : (boundary P.underlying Q.underlying 0) f = 0 := (injective_inclusion _) <| by
          simpa only [map_zero] using (d_inclusion f).symm.trans v
        have n := congrArg (fun l => (l.val a b).val x) h
        change ((Q.underlying.C a b).d ((f.val a b).val x)) - sign ℂ 0 •
          ((f.val a b).val ((P.underlying.C a b).d x)) = 0 at n
        rwa [sign_zero, one_smul] at n }
    right_natural := f.right_natural
    left_natural a i j x y := by
      change (f.val _ _).val _ = _
      induction x using (A.semicategory.homComplex i j).cx.toGrading.induction with
      | A x x' h l => simp only [map_add,LinearMap.add_apply,h,l]
      | H k x e => rw [f.left_natural _ _ _ _ _ e]; simp [koszulSign]; rfl }

theorem exists_ofSpace {x : Cohomology (P.space Q)} (h : Homogeneous 0 x) :
    ∃ f : BimoduleMap P Q, f.clSpace = x := by
  obtain ⟨_, d, v, rfl⟩ := (P.space Q).surj_G h
  obtain ⟨f, rfl⟩ := exists_graded_map d
  exact ⟨ofClosedMap f v, rfl⟩

def ofSpace {x : Cohomology (P.space Q)} (h : Homogeneous 0 x) : BimoduleMap P Q :=
  (exists_ofSpace h).choose

lemma cl_ofSpace {x : Cohomology (P.space Q)} (h : Homogeneous 0 x) :
    (ofSpace h).clSpace = x :=
  (exists_ofSpace h).choose_spec

lemma quasiIso_of_bij (f : BimoduleMap P Q)
    (b : ∀ i j, Function.Bijective (f.mapCohomology (i := i) (j := j))) : f.QuasiIso :=
  fun i j => (quasi_iff_total _).mpr (b i j)

end BimoduleMap

namespace Zigzag
variable {e : Bool}

def postcompose (p : P.HProjective) {Q R : Morita.Bimodule A B} :
    Zigzag e Q R → CohomologyMap (P.space Q) (P.space R)
  | .forward f _ => f.postSpace P
  | .backward f q => (f.postSpace P).inv (f.postSpace_bij q p)
  | .trans f g => (postcompose p g).comp (postcompose p f)

lemma map_postcompose (z : Zigzag e Q R) (p : P.HProjective)
    (x : Cohomology (P.space Q)) (y : P.cohomology i j) :
    evalHomH (z.postcompose p x) y = z.cohomMap (evalHomH x y) := by
  induction z with
  | forward f _ =>
      rw [postcompose, forward_cohomMap, BimoduleMap.postSpace_eq, evalHomH_comp, f.evalHomH_class]
  | backward f q =>
      apply (f.bij q _ _).injective
      rw [backward_cohomMap, CohomologyMap.apply_inv, ←f.evalHomH_class, ←evalHomH_comp,
        ←BimoduleMap.postSpace_eq, postcompose, CohomologyMap.apply_inv]
  | trans _ _ a b =>
      rw [postcompose, CohomologyMap.comp_apply, b, a, trans_cohomMap]

def liftMap (z : Zigzag e Q R) (p : P.HProjective) (f : BimoduleMap P Q) : BimoduleMap P R :=
  BimoduleMap.ofSpace ((z.postcompose p).map_degree f.gr_clSpace)

lemma liftMap_cl (z : Zigzag e Q R) (p : P.HProjective) (f : BimoduleMap P Q) :
    (z.liftMap p f).clSpace = z.postcompose p f.clSpace :=
  BimoduleMap.cl_ofSpace _

lemma liftMap_cohomMap (z : Zigzag e Q R) (p : P.HProjective) (f : BimoduleMap P Q)
    (x : P.cohomology i j) :
    (z.liftMap p f).mapCohomology x = z.cohomMap (f.mapCohomology x) := by
  rw [←BimoduleMap.evalHomH_class, liftMap_cl, map_postcompose, BimoduleMap.evalHomH_class]

def projectiveLift (z : Zigzag e P Q) : BimoduleMap P.resolution Q :=
  z.liftMap P.resolution_HProjective P.resolutionMaps

lemma projectiveLift_cohomMap (z : Zigzag e P Q) (x : P.resolution.cohomology i j) :
    z.projectiveLift.mapCohomology x = z.cohomMap (P.resolutionMaps.mapCohomology x) :=
      z.liftMap_cohomMap ..

variable (z : Zigzag e P Q) (b : ∀ i j, Function.Bijective (z.cohomMap (i := i) (j := j)))

include b in
lemma projectiveLift_quasi : z.projectiveLift.QuasiIso := by
  apply BimoduleMap.quasiIso_of_bij
  intro i j
  rw [funext (z.projectiveLift_cohomMap (i := i) (j := j))]
  exact (b i j).comp (P.resolutionMaps.bij P.resolution_quasi i j)

def upgrade : DerivedEquivalence P Q :=
  (.trans (.backward P.resolutionMaps P.resolution_quasi)
      (.forward z.projectiveLift fun _ => z.projectiveLift_quasi b))

lemma upgrade_cohomMap (x : P.cohomology i j) : (z.upgrade b).cohomMap x = z.cohomMap x := by
  rw [upgrade, trans_cohomMap, forward_cohomMap, backward_cohomMap, projectiveLift_cohomMap,
      CohomologyMap.apply_inv]

end Zigzag

def PointedZigzag.upgrade {e : Bool} {M N : PointedBimodule A B i j} (z : PointedZigzag e M N)
    (b : ∀ i' j', Function.Bijective (z.map.cohomMap (i := i') (j := j'))) :
      PointedEquivalence M N :=
  ⟨z.map.upgrade b, by rw [Zigzag.upgrade_cohomMap, z.map_point]⟩

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! ## Strict Hom over the right action -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}

open DGCat DGCat.RightModuleHom

namespace Bimodule

variable (P : Morita.Bimodule A B) (Q : Morita.Bimodule C B)

/-- Action of A on the rows of P, in mapping complex form. -/
def rowAct (i i') :
    Hom (A.homComplex i i') (RightModuleHom.space (P.underlying.right i) (P.underlying.right i')) :=
  Evaluation.curry (fun j => P.pairLeft i i' j) (@fun _ _ _ _ _ => (P.underlying.assoc' ..).symm)

lemma rowAct_apply (i i' j) (a : A.homComplex i i') (x : P.c i j) :
    (Evaluation.ev (P.underlying.right i) (P.underlying.right i') j).e (P.rowAct i i' a) x =
      (P.pairLeft i i' j).e a x := by
  erw [rowAct, Evaluation.ev_curry _ (@fun _ _ _ _ _ => (P.underlying.assoc' ..).symm)]
  rfl

lemma eval_comp {D : Semicategory} (X Y Z : BigradedDG.RightModule D) (i)
    (f : RightModuleHom.space Y Z) (g : RightModuleHom.space X Y) (x : X.C i) :
    (Evaluation.ev X Z i).e ((RightModuleHom.comp X Y Z).e f g) x =
    (Evaluation.ev Y Z i).e f ((Evaluation.ev X Y i).e g x) := by
  unfold Evaluation.ev
  rw [Pairing.e_arg₁, componentMap_comp, HomComplex.comp_ev]; rfl

lemma rowAct_comp (i i' i'') (a : A.homComplex i' i'') (b : A.homComplex i i') :
    P.rowAct i i'' ((A.semicategory.comp i i' i'').e a b) =
      (RightModuleHom.comp ..).e (P.rowAct i' i'' a) (P.rowAct i i' b) := by
  apply Evaluation.ev_ext
  intro j x
  erw [eval_comp, rowAct_apply, rowAct_apply, rowAct_apply]
  exact (P.underlying.assocLeft ..).symm

def rightHomBim : BigradedDG.Bimodule A.semicategory C.semicategory where
  C i k := RightModuleHom.space (P.underlying.right i) (Q.underlying.right k)
  leftAct i k l := (RightModuleHom.comp ..).arg₁ (Q.rowAct k l)
  rightAct i i' k := (RightModuleHom.comp ..).arg₂ (P.rowAct i i')
  assocLeft := by
    intros
    simp only [Pairing.e_arg₁]
    rw [rowAct_comp]
    exact RightModuleHom.assoc
  assocRight := by
    intros
    simp only [Pairing.e_arg₂]
    rw [rowAct_comp]
    exact RightModuleHom.assoc
  assoc' _ _ _ := by
    simp only [Pairing.e_arg₁, Pairing.e_arg₂]
    exact RightModuleHom.assoc.symm

def rightHom : Morita.Bimodule C A where
  underlying := P.rightHomBim Q
  unital := {
    a := by
      intro k i f
      apply Evaluation.ev_ext
      intro j x
      exact (eval_comp (P.underlying.right i) (P.underlying.right i) (Q.underlying.right k) j
        f (P.rowAct i i (A.id i)) x).trans
        (congrArg ((Evaluation.ev (P.underlying.right i) (Q.underlying.right k) j).e f)
          ((P.rowAct_apply i i j (A.id i) x).trans (P.unital.b ..)))
    b := by
      intro i k f
      apply Evaluation.ev_ext
      intro j x
      exact (eval_comp (P.underlying.right i) (Q.underlying.right k) (Q.underlying.right k) j
        (Q.rowAct k k (C.id k)) f x).trans
        ((Q.rowAct_apply k k j (C.id k) _).trans (Q.unital.b ..))
  }

def evalRightBalancedPairing : BalancedPairing (P.rightHom Q) P Q where
  pairing k i j := Evaluation.ev (P.underlying.right i) (Q.underlying.right k) j
  balance k i i' j f a x :=
    (eval_comp (P.underlying.right i) (P.underlying.right i') (Q.underlying.right k) j f (P.rowAct i i' a) x).trans
      (congrArg ((Evaluation.ev (P.underlying.right i') (Q.underlying.right k) j).e f) (P.rowAct_apply i i' j a x))
  left k l i j a f x :=
    (eval_comp (P.underlying.right i) (Q.underlying.right k) (Q.underlying.right l) j (Q.rowAct k l a) f x).trans
      (Q.rowAct_apply k l j a _)
  right k i _ _ _ _ _ := Evaluation.natural_eval (P.underlying.right i) (Q.underlying.right k) ..

def evalRight : BimoduleMap (P.rightHom Q ⊚ P) Q :=
  (P.evalRightBalancedPairing Q).barMap

lemma evalRight_app {i j k} (f : (P.rightHom Q).c k i) (x : P.c i j) :
    (P.evalRight Q).app k j (((P.rightHom Q).insertPair P k i j).e f x) =
      (Evaluation.ev (P.underlying.right i) (Q.underlying.right k) j).e f x :=
  (P.evalRightBalancedPairing Q).barMap_app f x

end Bimodule

end

end OAI.CategoryTheory.BigradedDG.Morita

/-!
## Kernel duality comparison

For a bimodule Y (A on left, B on right) and any P (also B on right), composition with maps
into regular rows gives a natural map.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open DGCat DGCat.RightModuleHom

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

namespace Bimodule

def rightHomCompBalancedPairing (P : Morita.Bimodule A B) (Q : Morita.Bimodule C B)
    (R : Morita.Bimodule D B) :
    BalancedPairing (Q.rightHom R) (P.rightHom Q) (P.rightHom R) where
  pairing _ _ _ := RightModuleHom.comp ..
  balance _ _ _ _ _ _ _ := RightModuleHom.assoc.symm
  left _ _ _ _ _ _ _ := RightModuleHom.assoc.symm
  right _ _ _ _ _ _ _ := RightModuleHom.assoc

variable (Y : Morita.Bimodule A B) (P : Morita.Bimodule C B)

/-- Unit represented by left action. -/
def rightHomUnit : BimoduleMap A.diagonal (Y.rightHom Y) where
  underlying := {
    f := Y.rowAct
    right_natural := fun _ _ _ _ _ => Y.rowAct_comp ..
    left_natural := fun _ _ _ _ _ => Y.rowAct_comp .. }

lemma rightHomUnit_eval {i i' j} (a : A.diagonal.cohomology i' i) (x : Y.cohomology i j) :
    (Y.evalRight Y).mapCohomology (Y.rightHomUnit.mapCohomology a ⋈ x) =
      (show A.cohomHom i i' from a) ▷ x := by
  obtain ⟨a, _, rfl⟩ := (A.diagonal.c ..).surj a
  obtain ⟨x, _, rfl⟩ := (Y.c ..).surj x
  exact Cochain.cl_congr _ ((Y.evalRight_app Y _ x).trans (Y.rowAct_apply ..))

def yonRow (k j) :
    Hom (P.c k j) (RightModuleHom.space (B.diagonal.underlying.right j) (P.underlying.right k)) :=
  Evaluation.curry (P.pairRight k j) (@fun _ _ _ _ _ => P.underlying.assocRight ..)

lemma yonRow_apply (k j b) (x : P.c k j) (v : B.homComplex b j) :
    (Evaluation.ev ..).e (P.yonRow k j x) v = (P.pairRight k j b).e x v := by
  exact DFunLike.congr_fun (Evaluation.ev_curry (R := B.diagonal.underlying.right j)
      (S := P.underlying.right k)
    (P.pairRight k j) (@fun _ _ _ _ _ => P.underlying.assocRight ..) x b) v

private lemma yonMap_right (i j k) (x : P.c k j) (a : B.homComplex i j) :
    P.yonRow k i ((P.pairRight k j i).e x a) =
      (RightModuleHom.comp ..).e (P.yonRow k j x) (B.diagonal.rowAct i j a) := by
  apply Evaluation.ev_ext
  intro b v
  refine (P.yonRow_apply k i b _ v).trans (Eq.trans ?_ (eval_comp _ _ _ b _ _ v).symm)
  erw [B.diagonal.rowAct_apply i j b a v, P.yonRow_apply k j b]
  exact (P.underlying.assocRight ..).symm

private lemma yonMap_left (j k l) (a : C.homComplex k l) (x : P.c k j) :
    P.yonRow l j ((P.pairLeft k l j).e a x) =
      (RightModuleHom.comp ..).e (P.rowAct k l a) (P.yonRow k j x) := by
  apply Evaluation.ev_ext
  intro b v
  refine (P.yonRow_apply l j b _ v).trans (Eq.trans ?_ (eval_comp _ _ _ b _ _ v).symm)
  erw [P.yonRow_apply k j b x v, P.rowAct_apply k l b]
  exact P.underlying.assoc' ..

def yonMap : BimoduleMap P (B.diagonal.rightHom P) where
  underlying := {
    f := fun j k => P.yonRow k j
    right_natural := yonMap_right P
    left_natural := yonMap_left P }

def dualComparison :
    BimoduleMap (P ⊚ Y.rightHom B.diagonal) (Y.rightHom P) :=
  (Y.rightHomCompBalancedPairing B.diagonal P).barMap.comp (P.yonMap.barMap (.id _))

lemma dualComparison_eval {i j j' k} (x : P.cohomology k j)
    (u : (Y.rightHom B.diagonal).cohomology j i) (y : Y.cohomology i j') :
    (Y.evalRight P).mapCohomology ((Y.dualComparison P).mapCohomology (x ⋈ u) ⋈ y) =
      x ◁ (show B.cohomHom j' j from (Y.evalRight B.diagonal).mapCohomology (u ⋈ y)) := by
  rw [dualComparison, BimoduleMap.comp_h, BimoduleMap.barMap_barPairing, BimoduleMap.id_h,
      BalancedPairing.barPairing]
  obtain ⟨x, _, rfl⟩ := (P.c ..).surj x
  obtain ⟨u, _, rfl⟩ := ((Y.rightHom B.diagonal).c ..).surj u
  obtain ⟨y, _, rfl⟩ := (Y.c ..).surj y
  have h :
      (Evaluation.ev ..).e ((RightModuleHom.comp ..).e (P.yonRow k j x) u) y =
      (P.pairRight k j j').e x ((Evaluation.ev ..).e u y) := by
    erw [eval_comp, yonRow_apply]
  exact Cochain.cl_congr _ (((Y.evalRight_app P _ y).trans h).trans
    (congrArg ((P.pairRight k j j').e x) (Y.evalRight_app B.diagonal u y).symm))

end Bimodule

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! ## Local ghost argument -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace HasBoundedRepresentative

lemma exists_topClass {D : DoubleComplex} {n : ℕ} {x} (h : HasBoundedRepresentative D (n+1) x) :
    ∃ t : Cohomology (D.lv n), ∀ {E} (p : DoubleComplex.Arrow D E), mapH (p.f n) t = 0 →
      HasBoundedRepresentative E n (mapH p.onTot x) := by
  obtain ⟨y, ⟨a, b, rfl, h⟩, hy, rfl⟩ := h
  have hb := D.filtration.top_closed n a b h hy
  refine ⟨(D.lv n).cl b hb, ?_⟩
  intro E p z
  obtain ⟨t, ht⟩ := ((E.lv n).cl_eq0 (map_closed (p.f n) hb)).mp z
  obtain ⟨q, hq, e⟩ := E.filtration.delta n ((-1 : ℂ)^n • t)
  rw [map_smul (E.lv n).d, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_smul, ht] at e
  let v := E.filtration.put n ((-1 : ℂ)^n • t)
  have short : E.filtration.Below n (p.onTot (a + D.inc n b) - E.tot.d v) := by
    dsimp only [v]
    rw [CochainMap.map_add, p.onTot_inc, e]
    rw [show E.filtration.put = E.inc from rfl, add_sub_add_right_eq_sub]
    exact E.filtration.sub (chain p h) hq
  refine ⟨_, short, by rw [map_sub, E.tot.dd, sub_zero]; exact map_closed p.onTot hy, ?_⟩
  symm
  rw [mapH_cl]
  exact (E.tot.cl_eq ..).mpr ⟨v, (sub_sub_cancel ..).symm⟩

end HasBoundedRepresentative

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {P Q S : Morita.Bimodule A B}
variable {R : Morita.Bimodule B C} {i : I} {k : K} {n : ℕ}

structure HomogeneousEntry (P : Morita.Bimodule A B) (i : I) where
  column : J
  degree : Degree
  val : P.cohomology i column
  homogeneous : Homogeneous degree val

def KillsEntries (l : List (HomogeneousEntry P i)) (f : BimoduleMap P Q) : Prop :=
  ∀ t ∈ l, f.mapCohomology t.val = 0

lemma KillsEntries.of_append_left {a b : List (HomogeneousEntry P i)} {f : BimoduleMap P Q}
    (h : KillsEntries (a ++ b) f) : KillsEntries a f :=
  fun t ht => h t (List.mem_append.mpr (.inl ht))

lemma KillsEntries.of_append_right {a b : List (HomogeneousEntry P i)} {f : BimoduleMap P Q}
    (h : KillsEntries (a ++ b) f) : KillsEntries b f :=
  fun t ht => h t (List.mem_append.mpr (.inr ht))

lemma exists_killingEntries {j} (x : P.cohomology i j) :
    ∃ l : List (HomogeneousEntry P i), ∀ {Q} (f : BimoduleMap P Q), KillsEntries l f →
      f.mapCohomology x = 0 := by
  induction x using (P.c ..).coh.cx.toGrading.induction with
  | H d x hx =>
    exact ⟨[⟨j, d, x, hx⟩], fun f c => c ⟨j, d, x, hx⟩ List.mem_cons_self⟩
  | A _ _ hx hy =>
    obtain ⟨a, ea⟩ := hx
    obtain ⟨b, eb⟩ := hy
    exact ⟨a ++ b,
        fun f c => by rw [map_add, ea f c.of_append_left, eb f c.of_append_right, zero_add]⟩

lemma HasBarLength.exists_killingEntries {x : (P ⊚ R).cohomology i k} (h : HasBarLength (n+1) x) :
    ∃ l : List (HomogeneousEntry P i), ∀ {Q} (f : BimoduleMap P Q), KillsEntries l f →
      HasBarLength n ((f.append R).mapCohomology x) := by
  obtain ⟨t, ht⟩ := HasBoundedRepresentative.exists_topClass h
  let M := R.underlying.barData P.underlying k i
  let w {Q} (f : BimoduleMap P Q) := (BimoduleMap.id R).underlying.barMap f.underlying k i
  suffices ∀ t, ∃ l : List (HomogeneousEntry P i), ∀ {Q} (f : BimoduleMap P Q), KillsEntries l f →
      mapH ((w f).layer n) t = 0 by
    obtain ⟨l, hl⟩ := this t
    exact ⟨l, fun f c => ht (w f).arrow (hl f c)⟩
  refine TensorSum.H_induction (A := M.R.C) (B := M.L.T n)
    (fun t => ∃ l : List (HomogeneousEntry P i), ∀ {Q} (f : BimoduleMap P Q), KillsEntries l f →
      mapH ((w f).layer n) t = 0)
    ⟨[], fun _ _ => CochainMap.map_zero _⟩ ?_ ?_
  · rintro x y ⟨a, ea⟩ ⟨b, eb⟩
    exact ⟨a ++ b,
        fun f
        c => by erw [CochainMap.map_add, ea f c.of_append_left, eb f c.of_append_right, zero_add]⟩
  · intro j x y
    obtain ⟨l, el⟩ := Morita.exists_killingEntries (P := P) (i := i) (j := j) x
    refine ⟨l, ?_⟩
    intro Q f c
    let N := R.underlying.barData Q.underlying k i
    have e : mapH ((w f).layer n) ((M.pairLayer n j).H.e x y) =
        (N.pairLayer n j).H.e (f.mapCohomology (i := i) (j := j) x) (mapH ((w f).T n j) y) := by
      obtain ⟨_, _, rfl⟩ := (M.R.C j).surj x
      obtain ⟨_, _, rfl⟩ := (M.L.T n j).surj y
      exact Cochain.cl_congr _ ((w f).layer_box ..)
    exact e.trans (by erw [el f c, map_zero, LinearMap.zero_apply])

lemma BimoduleMap.append_comp (g : BimoduleMap Q S) (f : BimoduleMap P Q)
    (R : Morita.Bimodule B C) :
    (g.comp f).append R = (g.append R).comp (f.append R) :=
  congrArg BimoduleMap.mk ((BimoduleMap.id R).underlying.horizontalComp_compose
      (BimoduleMap.id R).underlying f.underlying g.underlying)

lemma BimoduleMap.append_id (P : Morita.Bimodule A B) (R : Morita.Bimodule B C) :
    (BimoduleMap.id P).append R = BimoduleMap.id _ :=
  congrArg BimoduleMap.mk (Bimodule.Map.horizontalComp_id R.underlying P.underlying)

theorem bar_vanishes_of_finite_annihilation
    (bad : ∀ Q : Morita.Bimodule A B, (Q ⊚ R).cohomology i k → Prop)
    (zero : ∀ Q, ¬ bad Q 0)
    (kill : ∀ Q x, bad Q x → ∀ t : HomogeneousEntry Q i, t.val ≠ 0 →
      ∃ Q', ∃ (f : BimoduleMap Q Q'), f.mapCohomology t.val = 0 ∧ bad Q' ((f.append R).mapCohomology x))
    (x : (P ⊚ R).cohomology i k) : ¬ bad P x := by
  obtain ⟨n, h⟩ := HasBarLength.exists_length x
  induction n generalizing P with
  | zero => rw [h.zero]; exact zero _
  | succ n ih =>
    intro b
    have claim (l : List (HomogeneousEntry P i)) :
        ∃ Q, ∃ (f : BimoduleMap P Q), KillsEntries l f ∧ bad Q ((f.append R).mapCohomology x) := by
      induction l with
      | nil => exact ⟨_,BimoduleMap.id P, by simp [KillsEntries], by rwa [BimoduleMap.append_id, BimoduleMap.id_h]⟩
      | cons t l ih' =>
        obtain ⟨Q, f, c, b'⟩ := ih'
        by_cases z : f.mapCohomology t.val = 0
        · refine ⟨Q, f, ?_, b'⟩
          intro s hs
          rcases List.mem_cons.mp hs with rfl|hs
          · exact z
          · exact c s hs
        obtain ⟨Q', g, e, b''⟩ := kill Q _ b' ⟨_, _, _, f.mapCohomology.map_degree t.homogeneous⟩ z
        refine ⟨_, g.comp f, ?_, by rwa [BimoduleMap.append_comp, BimoduleMap.comp_h]⟩
        intro s hs
        rw [BimoduleMap.comp_h]
        rcases List.mem_cons.mp hs with rfl|hs
        · exact e
        · rw [c s hs, map_zero]
    obtain ⟨l, hl⟩ := h.exists_killingEntries
    obtain ⟨Q, f, c, b'⟩ := claim l
    exact ih _ (hl f c) b'

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation.Binary

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}

section
variable {P Q S : Morita.Bimodule A B} {R T U : Morita.Bimodule B C}

lemma horiz_comp (f : BimoduleMap P Q) (g : BimoduleMap Q S)
    (h : BimoduleMap R T) (k : BimoduleMap T U) :
    (g.comp f).barMap (k.comp h) = (g.barMap k).comp (f.barMap h) :=
  congrArg BimoduleMap.mk (h.underlying.horizontalComp_compose k.underlying f.underlying
      g.underlying)

lemma injHorizRight (P : Morita.Bimodule A B) (h : BimoduleMap R T) (k : BimoduleMap T R)
    (retract : (k.comp h).QuasiIso) (i a) :
    Injective (((BimoduleMap.id P).barMap h).mapCohomology (i := i) (j := a)) := by
  intro x y e
  apply (((BimoduleMap.id P).barMap (k.comp h)).bij ((BimoduleMap.quasiIso_id P).barMap retract) i
      a).injective
  have w : BimoduleMap.id P = (BimoduleMap.id P).comp (BimoduleMap.id P) := rfl
  rw [w, horiz_comp, BimoduleMap.comp_h, BimoduleMap.comp_h, e]

end

variable {P Q R : Morita.Bimodule A B}

def null (P Q : Morita.Bimodule A B) : BimoduleMap P Q where
  underlying := {
    f := fun _ _ => {
      map := 0
      preservesDegree := @fun _ _ _ => Submodule.zero_mem _

      comm := fun _ => (map_zero _).symm }
    right_natural := fun _ _ _ _ _ => (map_zero (LinearMap.flip _ _)).symm
    left_natural := fun _ _ _ _ _ => (map_zero _).symm }

lemma null_h {i j} (x : P.cohomology i j) : (null P Q).mapCohomology x = 0 := by
  obtain ⟨a, d, rfl⟩ := (P.c ..).surj x
  exact (Q.c i j).cl_zero (map_zero _)

def pairFamily (P Q : Morita.Bimodule A B) : Bool → Morita.Bimodule A B
| false => P
| true => Q

def product (P Q : Morita.Bimodule A B) := Bimodule.pi (pairFamily P Q)

def fst (P Q : Morita.Bimodule A B) : BimoduleMap (Binary.product P Q) P :=
  Bimodule.proj (pairFamily P Q) false

def snd (P Q : Morita.Bimodule A B) : BimoduleMap (Binary.product P Q) Q :=
  Bimodule.proj (pairFamily P Q) true

def bind (f : BimoduleMap R P) (g : BimoduleMap R Q) : BimoduleMap R (Binary.product P Q) :=
  Bimodule.piLift (M := pairFamily P Q) (fun | false => f | true => g)

variable {i : I} {j : J}

lemma fst_bind (f : BimoduleMap R P) (g : BimoduleMap R Q) (x : R.cohomology i j) :
    (fst P Q).mapCohomology ((bind f g).mapCohomology x) = f.mapCohomology x := by
  obtain ⟨a, d, rfl⟩ := (R.c ..).surj x
  rfl

lemma snd_bind (f : BimoduleMap R P) (g : BimoduleMap R Q) (x : R.cohomology i j) :
    (snd P Q).mapCohomology ((bind f g).mapCohomology x) = g.mapCohomology x := by
  obtain ⟨a, d, rfl⟩ := (R.c ..).surj x
  rfl

def left (P Q : Morita.Bimodule A B) := bind (.id P) (null P Q)

def right (P Q : Morita.Bimodule A B) := bind (null Q P) (.id Q)

lemma sum_coords (x : (Binary.product P Q).cohomology i j) :
    (left P Q).mapCohomology ((fst P Q).mapCohomology x) + (right P Q).mapCohomology
      ((snd P Q).mapCohomology x) = x := by
  obtain ⟨a, d, rfl⟩ := ((Binary.product P Q).c ..).surj x
  rw [BimoduleMap.cl, BimoduleMap.cl, BimoduleMap.cl, BimoduleMap.cl, ← Cochain.cl_add]
  apply Cochain.cl_congr
  apply Cochain.GradedProduct.ext
  intro b
  refine ((Bimodule.proj (pairFamily P Q) b).app i j).map_add _ _ |>.trans ?_
  cases b with
  | false => exact add_zero ((fst P Q).app i j a)
  | true => exact zero_add ((snd P Q).app i j a)

lemma separate {x y : (Binary.product P Q).cohomology i j}
    (h : (fst P Q).mapCohomology x = (fst P Q).mapCohomology y)
    (g : (snd P Q).mapCohomology x = (snd P Q).mapCohomology y) :
    x = y :=
  (sum_coords x).symm.trans (by rw [h, g, sum_coords])

variable (f : DerivedMap R P) (g : DerivedMap R Q)

def pairOfRoofs : BimoduleMap R.resolution (Binary.product P Q) :=
  bind f.projectiveLift g.projectiveLift

def Projection : Prop :=
  ∀ i j, Bijective (fun x : R.cohomology i j => (f.cohomMap x, g.cohomMap x))

lemma projectionQuasiIso (c : Projection f g) : (pairOfRoofs f g).QuasiIso := by
  apply BimoduleMap.quasiIso_of_bij
  intro i j

  let both (x : (Binary.product P Q).cohomology i j) :=
    ((fst P Q).mapCohomology x, (snd P Q).mapCohomology x)
  have inj : Injective both := fun _ _ e => separate (congrArg Prod.fst e) (congrArg Prod.snd e)
  have iso : Bijective (fun x => both ((pairOfRoofs f g).mapCohomology x)) := by
    simp only [both, pairOfRoofs, fst_bind, snd_bind, Zigzag.projectiveLift_cohomMap]
    exact (c i j).comp (R.resolutionMaps.bij R.resolution_quasi i j)
  exact ⟨fun _ _ e => iso.injective (congrArg both e), fun y => by
    obtain ⟨x, t⟩ := iso.surjective (both y)
    exact ⟨x, inj t⟩⟩

def leftProjection (c : Projection f g) : DerivedMap P R :=
  (left P Q).toZigzag.trans
    (.trans (.backward _ (projectionQuasiIso f g c)) R.resolutionMaps.toZigzag)

lemma leftProjection_h (c : Projection f g) (x : R.cohomology i j) (z : g.cohomMap x = 0) :
    (leftProjection f g c).cohomMap (f.cohomMap x) = x := by
  obtain ⟨x, rfl⟩ := (R.resolutionMaps.bij R.resolution_quasi i j).surjective x
  have :
      (left P Q).mapCohomology (f.cohomMap (R.resolutionMaps.mapCohomology x)) =
        (pairOfRoofs f g).mapCohomology x := by
    apply separate
    · rw [left, fst_bind, BimoduleMap.id_h, pairOfRoofs, fst_bind, Zigzag.projectiveLift_cohomMap]
    · rw [left, snd_bind, null_h, pairOfRoofs, snd_bind, Zigzag.projectiveLift_cohomMap, z]
  rw [leftProjection, Zigzag.trans_cohomMap, BimoduleMap.toZigzag_h, this, Zigzag.trans_cohomMap,
      Zigzag.backward_cohomMap,
      CohomologyMap.inv_apply, BimoduleMap.toZigzag_h]

lemma leftProjection_inj (c : Projection f g) (N : Morita.Bimodule C A) (k j) :
    Injective ((leftProjection f g c).prepend N |>.cohomMap (i := k) (j := j)) := by
  have inc := injHorizRight N (left P Q) (fst P Q) (by
    apply BimoduleMap.quasiIso_of_bij
    intro a b
    have e (x : P.cohomology a b) : ((fst P Q).comp (left P Q)).mapCohomology x = x := by
      rw [BimoduleMap.comp_h, left, fst_bind, BimoduleMap.id_h]
    rw [funext e]
    exact bijective_id) k j
  intro x y e
  simp only [leftProjection, BimoduleMap.toZigzag, Zigzag.prepend, Zigzag.trans_cohomMap,
      Zigzag.forward_cohomMap, Zigzag.backward_cohomMap] at e
  exact inc ((CohomologyMap.inv_bijective _ _).injective
    ((((BimoduleMap.id N).barMap R.resolutionMaps).bij ((BimoduleMap.quasiIso_id N).barMap R.resolution_quasi) k j).injective e))

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation.Binary

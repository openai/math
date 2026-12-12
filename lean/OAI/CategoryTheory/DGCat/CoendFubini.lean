import OAI.CategoryTheory.BigradedDG.StrictCoend
import OAI.CategoryTheory.DGCat.Monoidal
import OAI.Geometry.Skein.LasagnaModule

/-!
Successive coends over the two tensor factors compute the coend over their product.
-/

namespace OAI.CategoryTheory.DGCat.ExternalTensor

open scoped Classical BigOperators DirectSum TensorProduct
noncomputable section
section
open Function Set Finset OAI.Algebra.BigradedComplex LinearMap BigradedDG BigradedDG.StrictCoend
open BigradedDG.StrictCoend.Construction
namespace Fubini

variable {D : Semicategory} {L M : LeftModule D}
variable (R : RightModule D) {A : Cochain} (F : L.TerminalAction M A)
namespace Parameterized
open Module

private def pairing (b : D.Obj) : R.C b→ₗ[ℂ] L.C b →ₗ[ℂ] A→ₗ[ℂ] Construction.coend (R.barData M) :=

 LinearMap.mk₂ ℂ (fun (x : R.C b) (y : L.C b) => (((Construction.onto (R.barData M)).p b).e x).comp ((F.pairAt b).e y)) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)

private lemma pairing_apply (b) (x y a) :
    pairing R F b x y a = ((Construction.onto (R.barData M)).p b).e x ((F.pairAt b).e y a) := rfl

private lemma balanced_pairing : Balanced (R.barData L) (pairing R F) := by
 intro i j z x y
 apply LinearMap.ext; intro a
 change pairing R F i _ y a = pairing R F j _ ((L.act i j).e x y) a
 rw [pairing_apply, pairing_apply, F.natural, (onto (R.barData M)).is_balanced]

private def descLinear :
    Construction.coend (R.barData L) →ₗ[ℂ] A →ₗ[ℂ] Construction.coend (R.barData M) :=
  Construction.lift _ _ (balanced_pairing R F)

private lemma descLinear_apply (b) (x y t) :
    descLinear R F (((Construction.onto (R.barData L)).p b).e x y) t =
    ((Construction.onto (R.barData M)).p b).e x ((F.pairAt b).e y t) := by rw [descLinear,equation,pairing_apply]

private lemma descLinear_degree (i j x y) (g : y ∈ A.G j) :
    descLinear R F ((Construction.coend (R.barData L)).cx.proj i x) y ∈
      (Construction.coend (R.barData M)).G (i+j) := by
    induction x using Construction.induction' with
    | _zero => simp
    | _add b c h l => simp only [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ h l
    | _pill b x z =>
       induction x using (R.C b).cx.toGrading.induction with
       | A c d x y => simp only [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ x y
       | H k x h =>
         induction z using (L.C b).cx.toGrading.induction with
         | A a c h k => simp only [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ h k
         | H r z p =>
           by_cases c : i = k+r
           · subst i; rw [(coend (R.barData L)).cx.mem_component.mp (((onto (R.barData L)).p b).deg h p), descLinear_apply]; rw [add_assoc]; exact ((onto (R.barData M)).p b).deg h ((F.pairAt b).deg p g)
           rw [(coend (R.barData L)).cx.proj_eq_zero_of_ne c (((onto (R.barData L)).p b).deg h p)]; simp

def desc : Pairing (Construction.coend (R.barData L)) A (Construction.coend (R.barData M)) where
 e := descLinear R F
 deg i j x y h g := by simpa [(coend (R.barData L)).cx.mem_component.mp h] using descLinear_degree R F i j x y g
 diff := by
   intro i x p y
   suffices r :
       (coend (R.barData M)).d (descLinear R F x y) = descLinear R F ((coend (R.barData L)).d x) y +
         descLinear R F ((coend (R.barData L)).parity x) (A.d y) by
      rw [(coend (R.barData L)).parity_G p, map_smul, LinearMap.smul_apply] at r; exact r
   clear i p
   induction x using Construction.induction' with
   | _zero => simp
   | _add _ _ h t => simp only [map_add,LinearMap.add_apply,h,t]; abel
   | _pill b x k =>
     rw [descLinear_apply, Pairing.deriv, Pairing.deriv, Pairing.deriv, map_add, map_add, LinearMap.add_apply, descLinear_apply, descLinear_apply, Pairing.parity_e, descLinear_apply]; abel

@[simp] lemma desc_apply (b z x y) :
    (desc R F).e (((onto (R.barData L)).p b).e z x) y = ((onto (R.barData M)).p b).e z
      ((F.pairAt b).e x y) :=
  descLinear_apply ..

end Parameterized
end Fubini
end

namespace Fubini
open Function Set Finset OAI.Algebra.BigradedComplex LinearMap BigradedDG BigradedDG.StrictCoend
  BigradedDG.StrictCoend.Construction BigradedDG.Tensor
variable {A B : DGCategory}

variable (N : LeftModule (A.tensor B).toSemicategory) (R : RightModule A.toSemicategory)
  (S : RightModule B.toSemicategory)

open TensorUnit

def rightHom (a : A.Obj) (b c : B.Obj) :
    Hom (B.homComplex b c) ((A.tensor B).homComplex (a, b) (a, c)) where
 map := (product _ _).e (A.unit a)
 preservesDegree i x h := by simpa using (product (A.homComplex a a) (B.homComplex b c)).deg (A.unit_deg (a:=a)) h
 comm x := by erw [(product (A.homComplex a a) (B.homComplex b c)).diff (A.unit_deg (a:=a)),A.unit_closed]; simp

def leftHom (b : B.Obj) (a c : A.Obj) :
    Hom (A.homComplex a c) ((A.tensor B).homComplex (a, b) (c, b)) where
 map := ((product _ _).e).flip (B.unit b)
 preservesDegree i x h := by change (product _ _).e _ _∈ _; simpa using (product (A.homComplex a c) (B.homComplex b b)).deg h B.unit_deg
 comm x := by
   change _ = (tensor (A.homComplex a c) (B.homComplex b b)).d
     ((product (A.homComplex a c) (B.homComplex b b)).e x _)
   rw [Pairing.deriv, B.unit_closed]; simp

@[simp] lemma rightHom_comp {a : A.Obj} {i j k : B.Obj} (y : B.homComplex j k)
    (x : B.homComplex i j) :
    rightHom a i k ((B.comp ..).e y x) = ((A.tensor B).comp (a, i) (a, j) (a, k)).e
      (rightHom a j k y) (rightHom a i j x) := by
 induction x using (B.homComplex i j).cx.toGrading.induction with
 | A x z h l => simp only [map_add,CochainMap.map_add,h,l]
 | H q x h =>
    induction y using (B.homComplex j k).cx.toGrading.induction with
    | A z y u l => simp only [map_add,LinearMap.add_apply,CochainMap.map_add,u,l]
    | H v y u =>
       change (product _ _).e _ _ = _
       rw [show (rightHom a j k) y = (product _ _).e (A.unit a) y from rfl,
           show (rightHom a i j) x = (product _ _).e (A.unit a) x from rfl]
       rw [DGCategory.comp_prod (A := A) (B := B) (a, i) (a, j) (a, k) u A.unit_deg]; simp

@[simp] lemma leftHom_comp {b : B.Obj} {i j k : A.Obj} (y : A.homComplex j k)
    (x : A.homComplex i j) :
    leftHom b i k ((A.comp ..).e y x) = ((A.tensor B).comp (i, b) (j, b) (k, b)).e (leftHom b j k y)
      (leftHom b i j x) := by
 induction x using (A.homComplex i j).cx.toGrading.induction with
 | A x z h l => simp only [map_add,CochainMap.map_add,h,l]
 | H t x h =>
   change (product _ _).e _ _ = _
   rw [show leftHom b j k y = (product _ _).e y (B.unit b) from rfl, show leftHom b i j x =
       (product _ _).e x (B.unit b) from rfl]
   rw [DGCategory.comp_prod (A := A) (B := B) (i, b) (j, b) (k, b) B.unit_deg h]; simp

/- Reordering the actions of the two tensor factors introduces the Koszul sign. -/
lemma rightHom_leftHom {i j : A.Obj} {x y : B.Obj} {f : A.homComplex i j} {g : B.homComplex x y}
    {r t}
    (e : f ∈ (A.homComplex i j).G r) (h : g ∈ (B.homComplex x y).G t) :
    ((A.tensor B).comp (i, x) (j, x) (j, y)).e (rightHom j x y g) (leftHom x i j f) =
      koszulSign t r • (product _ _).e f g := by
 change ((A.tensor B).comp _ _ _).e ((product _ _).e _ _) ((product _ _).e _ _) = _; rw [DGCategory.comp_prod _ _ _ h e]; simp

lemma leftHom_rightHom {i j : A.Obj} {x y : B.Obj} (f : A.homComplex i j) (g : B.homComplex x y) :
    ((A.tensor B).comp (i, x) (i, y) (j, y)).e (leftHom y i j f) (rightHom i x y g) =
      (product _ _).e f g := by
 change ((A.tensor B).comp _ _ _).e ((product _ _).e _ _) ((product _ _).e _ _) = _; rw [DGCategory.comp_prod (A := A) (B := B) (i, x) (i, y) (j, y) B.unit_deg A.unit_deg]; simp

lemma leftHom_unit {a : A.Obj} {b : B.Obj} :
    leftHom b a a (A.unit a) = (A.tensor B).unit (a, b) := rfl

def firstAction (b : B.Obj) (a c : A.Obj) : Pairing (A.homComplex a c) (N.C (a, b)) (N.C (c, b)) :=
    (N.act (a, b) (c, b)).arg₁ (leftHom b a c)

def secondModule (a : A.Obj) : LeftModule B.toSemicategory where
 C b := N.C (a, b)
 act b c := (N.act (a, b) (a, c)).arg₁ (rightHom a b c)
 assoc' := @fun b c d y x t => by rw [Pairing.e_arg₁,Pairing.e_arg₁,Pairing.e_arg₁,rightHom_comp,N.assoc']

lemma firstAction_assoc {b : B.Obj} {a c d : A.Obj} (x y t) :
    (firstAction N b c d).e x ((firstAction N b a c).e y t) = (firstAction N b a d).e
      ((A.comp a c d).e x y) t := by
 dsimp only [firstAction, Pairing.e_arg₁]; rw [N.assoc', leftHom_comp]

lemma firstAction_unit (w : N.Unital (A.tensor B).units) (b : B.Obj) (a : A.Obj) (t) :
    (firstAction N b a a).e (A.unit a) t = t := by
 rw [firstAction, Pairing.e_arg₁, leftHom_unit]; exact w _ _

lemma secondModule_unital (w : N.Unital (A.tensor B).units) (a : A.Obj) :
    (secondModule N a).Unital B.units := by
  intro b k; change (N.act (a, b) (a, b)).e _ k = k; rw [show ((rightHom a b b).map (B.units.u b)) = _ from (show _ = (A.tensor B).unit (a, b) from rfl)]; exact w _ _

lemma secondModule_action (a : A.Obj) (b c : B.Obj) (z r) :
    ((secondModule N a).act b c).e z r = (N.act (a, b) (a, c)).e (rightHom a b c z) r := rfl

lemma commute {a c : A.Obj} {b d : B.Obj} {f : B.homComplex b d} {p : A.homComplex a c}
    {w v : Degree} (h : f ∈ (B.homComplex b d).G w) (e : p ∈ (A.homComplex a c).G v)
 (x : N.C (a, b)) :
 ((secondModule N c).act b d).e f ((firstAction N b a c).e p x) = koszulSign w v •
   (firstAction N d a c).e p (((secondModule N a).act b d).e f x) := by
 erw [secondModule_action, secondModule_action, firstAction, firstAction, Pairing.e_arg₁,
     Pairing.e_arg₁, N.assoc', N.assoc']
 erw [leftHom_rightHom p f, rightHom_leftHom e h, map_smul, LinearMap.smul_apply]

set_option backward.isDefEq.respectTransparency false in
private lemma flippedAction_commutes (a c : A.Obj) (b d : B.Obj) (f : B.homComplex b d)
    (x : N.C (a, b)) (p : A.homComplex a c) :
    (firstAction N d a c).braided.e (((secondModule N a).act b d).e f x) p =
      ((secondModule N c).act b d).e f ((firstAction N b a c).braided.e x p) := by
 induction f using (B.homComplex b d).cx.toGrading.induction with
 | A f g i j => simp only [map_add,LinearMap.add_apply,i,j]
 | H i f h =>
  induction x using (N.C (a, b)).cx.toGrading.induction with
  | A f g i j =>
     erw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, i, j]
  | H j x k =>
   induction p using (A.homComplex a c).cx.toGrading.induction with
   | A f g i j => simp only [map_add,i,j]
   | H l p hp =>
     rw [Pairing.braided_apply (firstAction N d a c) hp (((secondModule N a).act b d).deg h k),
         Pairing.braided_apply (firstAction N b a c) hp k, map_smul, commute N h hp, koszulSign_add,
         smul_smul]
     rw [koszulSign_comm i, mul_comm]

def parameterizedAction (a c : A.Obj) :
    LeftModule.TerminalAction (secondModule N a) (secondModule N c) (A.homComplex a c) where
 pairAt b := (firstAction N b a c).braided
 natural := @fun b d f r p => flippedAction_commutes N a c b d f r p

abbrev innerCoend (a : A.Obj) := Construction.coend (S.barData (secondModule N a))

abbrev innerAction (a c : A.Obj) :
    Pairing (A.homComplex a c) (innerCoend N S a) (innerCoend N S c) :=
  (Parameterized.desc S (parameterizedAction N a c)).braided

abbrev innerClass (a : A.Obj) (b : B.Obj) := (Construction.onto (S.barData (secondModule N a))).p b

set_option backward.isDefEq.respectTransparency false in
lemma innerAction_apply {a c : A.Obj} (b : B.Obj) {x : A.homComplex a c} {s : S.C b} {i j}
   (h : x ∈ (A.homComplex a c).G i) (v : s ∈ (S.C b).G j) (t : N.C (a, b)) :
  (innerAction N S a c).e x ((innerClass N S a b).e s t) = koszulSign i j • (innerClass N S c b).e s
    ((firstAction N b a c).e x t) := by
   induction t using (N.C (a, b)).cx.toGrading.induction with
   | H r t e =>
     rw [innerAction, Pairing.braided_apply (Parameterized.desc ..) ((innerClass N S a b).deg v e) h]; rw [show (Parameterized.desc _ _).e ((innerClass N S a b).e s t) x = _ from Parameterized.desc_apply S (parameterizedAction N a c) b s t x]

     change koszulSign (j+r) i • (innerClass N S c b).e s ((firstAction N b a c).braided.e t x) = _
     rw [Pairing.braided_apply (firstAction N b a c) h e, map_smul, smul_smul, add_koszulSign, koszulSign_comm j, koszulSign_comm r]; congr 1; linear_combination (koszulSign i j) * koszulSign_sq i r
   | A t y u v => simp only [map_add,u,v,smul_add]

private lemma innerAction_assoc_pure {a d c : A.Obj} (b : B.Obj) {x : A.homComplex a d}
    {y : A.homComplex d c}
    {t : S.C b} {i j u} (h : x ∈ (A.homComplex a d).G i) (k : y ∈ (A.homComplex d c).G j)
    (v : t ∈ (S.C b).G u) (z : N.C (a, b)) :
    (innerAction N S d c).e y ((innerAction N S a d).e x ((innerClass N S a b).e t z)) =
      (innerAction N S a c).e ((A.comp a d c).e y x) ((innerClass N S a b).e t z) := by
 rw [innerAction_apply N S b h v z, map_smul, innerAction_apply N S b k v _,
     innerAction_apply N S b ((A.comp a d c).deg k h) v _, firstAction_assoc]
 rw [smul_smul, add_koszulSign, mul_comm]

private theorem innerAction_assoc {a d c : A.Obj} (x : A.homComplex a d) (y : A.homComplex d c)
    (z : innerCoend N S a) :
     (innerAction N S d c).e y ((innerAction N S a d).e x z) = (innerAction N S a c).e
       ((A.comp a d c).e y x) z := by
  induction z using Construction.induction' with
  | _zero => simp
  | _add _ _ i j => simp [*]
  | _pill b t z =>
     induction x using (A.homComplex a d).cx.toGrading.induction with
     | A => simp [*]
     | H i x h =>
        induction y using (A.homComplex d c).cx.toGrading.induction with
        | A => simp [*]
        | H j y k =>
          induction t using (S.C b).cx.toGrading.induction with
          | A => simp [*]
          | H u t v =>
            exact innerAction_assoc_pure N S b h k v z

def innerModule : LeftModule A.toSemicategory where
 C a := innerCoend N S a
 act := innerAction N S
 assoc' := fun x y z => innerAction_assoc N S y x z

lemma innerModule_unital (w : N.Unital (A.tensor B).units) : (innerModule N S).Unital A.units := by
 intro x k; change (innerAction ..).e _ _ = _
 induction k using Construction.induction' with
 | _zero => simp
 | _add => simp [*]
 | _pill b y z =>
   induction y using (S.C b).cx.toGrading.induction with
   | A => simp [*]
   | H j y h =>
      erw [innerAction_apply N S b A.unit_deg h z]; erw [firstAction_unit N w, zero_koszulSign, one_smul]

end Fubini

end

end OAI.CategoryTheory.DGCat.ExternalTensor

namespace OAI.CategoryTheory.DGCat.ExternalTensor.Fubini

open scoped Classical BigOperators DirectSum TensorProduct
noncomputable section

open Function Set Finset OAI.Algebra.BigradedComplex LinearMap BigradedDG BigradedDG.Tensor
  BigradedDG.StrictCoend BigradedDG.StrictCoend.Construction
variable {A B : DGCategory}
variable (N : LeftModule (A.tensor B).toSemicategory) (R : RightModule A.toSemicategory)
  (S : RightModule B.toSemicategory)

def rightTensor : RightModule (A.tensor B).toSemicategory where
 C x := tensor (R.C x.1) (S.C x.2)
 act _x _y := Tensor.pair (R.act _ _) (S.act _ _)
 assoc' := @fun _a _b _c z y x => (Tensor.pair_square (fun z y x => (R.assoc' z y x).symm) (fun z y x => (S.assoc' z y x).symm) z y x).symm

lemma rightTensor_unital (a : R.Unital A.units) (b : S.Unital B.units) :
    (rightTensor R S).Unital (A.tensor B).units := by
 intro x z
 induction z using Tensor.ind with
 | hp r s i j h k => change (Tensor.pair ..).e _ ((product ..).e _ _) = _; rw [Tensor.pair_eq _ _ k A.unit_deg, koszulSign_zero,one_smul,a,b]
 | ha a b u v => erw [map_add,LinearMap.add_apply,u,v]; rfl

abbrev productDiagram : BarData := (rightTensor R S).barData N

abbrev iteratedDiagram : BarData := R.barData (innerModule N S)

def iteratedPair (z : (A.tensor B).Obj) :
    Pairing ((productDiagram N R S).R.C z) (N.C z) (coend (iteratedDiagram N R S)) := by
   let Gx := coend (iteratedDiagram N R S)
   let q := (onto (iteratedDiagram N R S)).p z.1
   let r := innerClass N S z.1 z.2
   refine (product (tensor (R.C z.1) (S.C z.2)) (N.C z)).post
     (((Tensor.lift q).comp (Tensor.map (R.C z.1).id (Tensor.lift r))).comp
       (assocH (R.C z.1) (S.C z.2) (N.C z)))

lemma iteratedPair_apply (a : A.Obj) (b : B.Obj) (r : R.C a) (s : S.C b) (n : N.C (a, b)) :
    (iteratedPair N R S (a, b)).e ((product _ _).e r s) n = ((onto _).p a).e r
      ((innerClass N S a b).e s n) := rfl

private lemma innerAction_class {a c : A.Obj} (b : B.Obj) {x : A.homComplex a c} {s : S.C b} {i j}
   (h : x ∈ (A.homComplex a c).G i) (v : s ∈ (S.C b).G j) (t : N.C (a, b)) :
  ((innerModule N S).act a c).e x ((innerClass N S a b).e s t) = koszulSign i j •
    (innerClass N S c b).e s ((firstAction N b a c).e x t) := innerAction_apply N S b h v t

private lemma action_tensor {x a : A.Obj} {y b : B.Obj} (f : A.homComplex x a)
    (g : B.homComplex y b) (t : N.C (x, y)) :
    (firstAction N b x a).e f (((secondModule N x).act y b).e g t) = (N.act (x, y) (a, b)).e
      ((product _ _).e f g) t := by
 erw [secondModule_action, firstAction, Pairing.e_arg₁, N.assoc', leftHom_rightHom]

set_option backward.isDefEq.respectTransparency false in
private lemma iteratedPair_action {x a : A.Obj} {y b : B.Obj} (w : N.C (x, y)) {u : R.C a}
    {z : S.C b} {f : A.homComplex x a} (g : B.homComplex y b) {j i : Degree}
  (pz : z ∈ (S.C b).G i) (pf : f ∈ (A.homComplex x a).G j) :
 ((onto (iteratedDiagram N R S)).p x).e ((R.act x a).e u f) ((innerClass N S x y).e
     ((S.act y b).e z g) w) =
    koszulSign j i • ((onto (iteratedDiagram N R S)).p a).e u ((innerClass N S a b).e z
        ((N.act (x, y) (a, b)).e ((product _ _).e f g) w)) := by
 calc _ = ((onto (iteratedDiagram N R S)).p x).e ((R.act x a).e u f) ((innerClass N S x b).e z (((secondModule N x).act y b).e g w)) := congrArg (fun X : Construction.coend (S.barData (secondModule N x)) => ((onto (iteratedDiagram N R S)).p x).e ((R.act x a).e u f) X) ((onto (S.barData (secondModule N x))).is_balanced z g w)
      _ = ((onto (iteratedDiagram N R S)).p a).e u (((innerModule N S).act x a).e f ((innerClass N S x b).e z (((secondModule N x).act y b).e g w))) := (onto (iteratedDiagram N R S)).is_balanced ..
      _ = _ := by rw [innerAction_class N S b pf pz,map_smul,action_tensor]

set_option backward.isDefEq.respectTransparency false in
private lemma iteratedPair_balanced_pure {x a : A.Obj} {y b : B.Obj}
    {z : S.C b} {f : A.homComplex x a} {g : B.homComplex y b}
    (w : N.C (x, y)) {j i l : Degree} (pz : z ∈ (S.C b).G i) (pf : f ∈ (A.homComplex x a).G j)
    (_pg : g ∈ (B.homComplex y b).G l) (u : R.C a) :
 (iteratedPair N R S (x, y)).e (
   ((rightTensor R S).act (x, y) (a, b)).e ((product _ _).e u z) ((product _ _).e f g)) w =
   (iteratedPair N R S (a, b)).e ((product _ _).e u z) ((N.act (x, y) (a, b)).e
       ((product _ _).e f g) w) := by
 change (iteratedPair N R S (x, y)).e ((Tensor.pair ..).e ((product ..).e u z) ((product ..).e f g))
   w = _
 rw [Tensor.pair_eq _ _ pz pf, map_smul, LinearMap.smul_apply, iteratedPair_apply, iteratedPair_apply]; erw [iteratedPair_action N R S w g pz pf, smul_smul, koszulSign_comm j, koszulSign_sq, one_smul]

set_option backward.isDefEq.respectTransparency false in
def fubiniPair : CoendPair (productDiagram N R S) (coend (iteratedDiagram N R S)) where
 p := iteratedPair N R S
 is_balanced := fun {a b} x f z => by
   induction x using Tensor.ind with
   | ha => simp [*]
   | hp r s i j v w =>
     induction f using Tensor.ind with
     | ha => simp [*]
     | hp f g k l p y => exact iteratedPair_balanced_pure _ _ _ _ w p y _

section universal
variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable (T : ∀ a : A.Obj × B.Obj, (rightTensor R S).C a →ₗ[ℂ] N.C a →ₗ[ℂ] E)
variable (h : Balanced (productDiagram N R S) T) (k : R.Unital A.units) (l : S.Unital B.units)

include k in
private lemma rightTensor_second {a : A.Obj} (b c : B.Obj) (r : R.C a) (s : S.C c)
    (t : B.homComplex b c) :
    ((rightTensor R S).act (a, b) (a, c)).e ((product _ _).e r s) ((product _ _).e (A.unit a) t) =
      (product _ _).e r ((S.act b c).e s t) := by
 induction s using (S.C c).cx.toGrading.induction with
 | H j s h => erw [Tensor.pair_eq (R.act a a) (S.act b c) h A.unit_deg,koszulSign_zero,k a,one_smul]
 | A x y u v => erw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,map_add,u,v]; rfl

include l in
private lemma rightTensor_first {a x : A.Obj} (b : B.Obj) (r : R.C a) {s : S.C b}
    {t : A.homComplex x a} {i j} (v : s ∈ (S.C b).G i) (p : t ∈ (A.homComplex x a).G j) :
    ((rightTensor R S).act (x, b) (a, b)).e ((product _ _).e r s) ((product _ _).e t (B.unit b)) =
      koszulSign i j •
      (product _ _).e ((R.act x a).e r t) s := by
 erw [Tensor.pair_eq (R.act x a) (S.act b b) v p, l b s]

private def fixFirst (a : A.Obj) (b : B.Obj) (r : R.C a) := (T (a, b)).comp ((product _ _).e r)

include h k in
private lemma balanced_second (a : A.Obj) (r : R.C a) :
    Balanced (S.barData (secondModule N a)) (fun b => fixFirst N R S T a b r) := by
 intro i j z y w
 change T (a, i) ((product _ _).e r ((S.act i j).e z y)) w = T (a, j) ((product _ _).e r z)
   (((secondModule N a).act i j).e y w)
 rw [←rightTensor_second R S k i j r z y]; exact h _ _ _

private def innerLift (a : A.Obj) (r : R.C a) : innerCoend N S a→ₗ[ℂ] E :=
  Construction.lift _ _ (balanced_second N R S T h k a r)

private lemma innerLift_apply (a b r s t) :
    innerLift N R S T h k a r ((innerClass N S a b).e s t) = T (a, b) ((product _ _).e r s) t :=
  Construction.equation (S.barData (secondModule N a)) _ (balanced_second N R S T h k a r) b s t

set_option backward.isDefEq.respectTransparency false in
private def iteratedLift (a : A.Obj) : R.C a →ₗ[ℂ] innerCoend N S a→ₗ[ℂ] E where
 toFun r := innerLift N R S T h k a r
 map_add' r s := (Construction.universal _).ext (fun b y w => by
    erw [innerLift_apply, LinearMap.add_apply, innerLift_apply, innerLift_apply]; simp)
 map_smul' c r := (Construction.universal _).ext (fun b y w => by erw [innerLift_apply, LinearMap.smul_apply, innerLift_apply]; simp)

private lemma iteratedLift_apply (a b r s t) :
    iteratedLift N R S T h k a r ((innerClass N S a b).e s t) = T (a, b) ((product _ _).e r s) t :=
  innerLift_apply N R S T h k a b r s t

set_option backward.isDefEq.respectTransparency false in
include h k l in
omit k in
private lemma first_balance_sign (_k : R.Unital A.units) {x a : A.Obj} {b : B.Obj} (w : N.C (x, b))
    {u : R.C a} {s : S.C b} {f : A.homComplex x a}
    {v p} (hs : s ∈ (S.C b).G p) (hf : f ∈ (A.homComplex x a).G v) :
 T (x, b) ((product _ _).e ((R.act x a).e u f) s) w = koszulSign v p • T (a, b)
   ((product _ _).e u s) ((firstAction N b x a).e f w) := by
   have m :
       T (x, b) (((rightTensor R S).act (x, b) (a, b)).e ((product _ _).e u s) (leftHom b x a f))
         w = T (a, b) ((product _ _).e u s) ((firstAction N b x a).e f w) := h _ _ _
   rw [show leftHom b x a f = (product (A.homComplex x a) (B.homComplex b b)).e f
       (B.unit b) from rfl, rightTensor_first R S l b u hs hf, koszulSign_comm p, map_smul] at m
   rw [←m]; erw [LinearMap.smul_apply]; rw [smul_smul, koszulSign_sq, one_smul]

include l in
set_option backward.isDefEq.respectTransparency false in
private lemma balanced_first_pure {i j : A.Obj} {b : B.Obj} (z : R.C j) {x : A.homComplex i j}
    {s : S.C b}
    {a c} (u : x ∈ (A.homComplex i j).G a) (p : s ∈ (S.C b).G c) (w : N.C (i, b)) :
 iteratedLift N R S T h k i ((R.act i j).e z x) ((innerClass N S i b).e s w) =
   iteratedLift N R S T h k j z (((innerModule N S).act i j).e x ((innerClass N S i b).e s w)) := by
   rw [innerAction_class N S b u p, map_smul]
   exact (iteratedLift_apply N R S T h k i b ((R.act i j).e z x) s w).trans
     ((first_balance_sign N R S T h l k w p u).trans
     (congrArg (koszulSign a c • ·) (iteratedLift_apply N R S T h k j b z s ((firstAction N b i j).e x w)).symm))

include l in
set_option backward.isDefEq.respectTransparency false in
private lemma balanced_iteratedLift :
    Balanced (iteratedDiagram N R S) (iteratedLift N R S T h k) := by
 intro i j z x w
 induction w using Construction.induction' with
 | _zero => simp
 | _add a b y t => simp [*]
 | _pill b u v =>
   induction u using (S.C b).cx.toGrading.induction with
   | A => simp [*]
   | H q u c =>
      induction x using (A.homComplex i j).cx.toGrading.induction with
      | A => simp [*]
      | H p x y=>
        exact balanced_first_pure N R S T h k l z y c v

set_option backward.isDefEq.respectTransparency false in
private lemma lift_apply (f : coend (iteratedDiagram N R S)→ₗ[ℂ] E)
    (u : ∀ a x y, f (((fubiniPair N R S).p a).e x y) = T a x y) (a : A.Obj) (r s) :
    f (((onto (iteratedDiagram N R S)).p a).e r s) = iteratedLift N R S T h k a r s := by
 induction s using Construction.induction' with
 | _zero => simp
 | _add => simp [*]
 | _pill b x y=> rw [iteratedLift_apply]; specialize u (a,b) ((product _ _).e r x) y; erw [iteratedPair_apply] at u; exact u

end universal

set_option backward.isDefEq.respectTransparency false in
lemma universal_fubiniPair (k : R.Unital A.units) (l : S.Unital B.units) :
    (fubiniPair N R S).Universal := by
 intro E _ _ T h; refine ⟨Construction.lift _ _ (balanced_iteratedLift N R S T h k l), ?_, ?_⟩
 next =>
   intro a x y
   induction x using Tensor.induction with
   | _zero => simp
   | _add => simp [*]
   | _prod x z => erw [iteratedPair_apply]; rw [Construction.equation]; exact iteratedLift_apply N R S T h k a.1 a.2 x z y
 intro q m
 apply (Construction.universal _).ext; intro a x y; rw [Construction.equation]; exact lift_apply N R S T h k _ m a x y

def fubiniIso (k : R.Unital A.units) (l : S.Unital B.units) :
    Iso (coend (productDiagram N R S)).cx (coend (iteratedDiagram N R S)).cx where
 hom := (universal (productDiagram N R S)).desc _
 inv := (universal_fubiniPair N R S k l).desc _
 inv_hom_apply := (universal _).desc_desc (universal_fubiniPair N R S k l)
 hom_inv_apply := (universal_fubiniPair N R S k l).desc_desc (universal _)

end

end OAI.CategoryTheory.DGCat.ExternalTensor.Fubini

namespace OAI.CategoryTheory.DGCat.ExternalTensor.Fubini

open scoped Classical BigOperators DirectSum TensorProduct
noncomputable section

open Function Set Finset OAI.Algebra.BigradedComplex LinearMap BigradedDG BigradedDG.Tensor
  BigradedDG.StrictCoend BigradedDG.StrictCoend.Construction BigradedDG.StrictCoend.Functoriality
variable {A B : DGCategory}
variable {N M : LeftModule (A.tensor B).toSemicategory} {R S}
variable (R : RightModule A.toSemicategory) (S : RightModule B.toSemicategory)
-- Naturality of iterated lift.

variable (f : N.Morphism M)

def secondModuleMap (a : A.Obj) : (secondModule N a).Morphism (secondModule M a) where
 hom i := f.hom (a, i)
 naturality i j _k _x := f.naturality (a, i) (a, j) _ _

lemma quasi_secondModuleMap (a : A.Obj) (u : f.ObjectwiseQuasi) :
    (secondModuleMap f a).ObjectwiseQuasi :=
  fun b => u (a, b)

private lemma firstAction_natural (a b i x y) :
 f.hom (i, b) ((firstAction N b a i).e x y) = (firstAction M b a i).e x (f.hom (a, b) y) :=
   f.naturality ..

private lemma innerClass_natural (a : A.Obj) (c : B.Obj) s t :
 mapSnd S (secondModuleMap f a) ((innerClass N S a c).e s t) =
   ((innerClass M S a c).e s (f.hom (a, c) t)) := mapSnd_pair S (secondModuleMap f a) c s t

set_option backward.isDefEq.respectTransparency false in
private lemma innerAction_natural_pure (a b : A.Obj) (c : B.Obj) (x : A.homComplex a b) (s : S.C c)
    {i j} (h : x ∈ (A.homComplex a b).G i) (v : s ∈ (S.C c).G j) t :
  mapSnd S (secondModuleMap f b) (((innerModule N S).act a b).e x ((innerClass N S a c).e s t)) =
    ((innerModule M S).act a b).e x (mapSnd S (secondModuleMap f a)
      (((innerClass N S a c).e s t))) := by
    change mapSnd S (secondModuleMap f b) ((innerAction N S a b).e x _) =
      (innerAction M S a b).e x _
    rw [innerAction_apply N S c h v, CochainMap.map_smul, innerClass_natural S f b c]
    rw [innerClass_natural S f a c, innerAction_apply M S c h v, firstAction_natural f]

set_option backward.isDefEq.respectTransparency false in
private lemma innerAction_natural (a b : A.Obj) (x : A.homComplex a b) (y : innerCoend N S a) :
 mapSnd S (secondModuleMap f b) (((innerModule N S).act a b).e x y) =
   ((innerModule M S).act a b).e x (mapSnd S (secondModuleMap f a) y) := by
  induction x using (A.homComplex a b).cx.toGrading.induction with
  | A => simp [*]
  | H i x h =>
    induction y using Construction.induction' with
    | _zero => simp
    | _add => simp [*]
    | _pill c s t =>
       induction s using (S.C c).cx.toGrading.induction with
       | A => simp [*]
       | H j s v => exact innerAction_natural_pure S f a b c x s h v t

def innerModuleMap : (innerModule N S).Morphism (innerModule M S) where
 hom i := mapSnd S (secondModuleMap f i)
 naturality i j x y := innerAction_natural S f i j x y

private lemma fubiniIso_apply {u : R.Unital A.units} {v : S.Unital B.units} (a : A.Obj) (b : B.Obj)
    (x : R.C a) (y : S.C b) (z : N.C (a, b)) :
    (fubiniIso N R S u v).hom (((onto (productDiagram N R S)).p (a, b)).e
        ((product (R.C a) (S.C b)).e x y) z) = ((onto (iteratedDiagram N R S)).p a).e x
      ((innerClass N S a b).e y z) :=
   ((universal _).desc_pair (fubiniPair N R S) _ _ _).trans (iteratedPair_apply N R S ..)

private lemma fubiniIso_natural_pure {u : R.Unital A.units} {v : S.Unital B.units} (a : A.Obj)
    (b : B.Obj) x y z :
   (mapSnd R (innerModuleMap S f)) ((fubiniIso N R S u v).hom (((onto _).p (a, b)).e
         ((product _ _).e x y) z)) =
   (fubiniIso M R S u v).hom ((mapSnd (rightTensor R S) f) (((onto _).p (a, b)).e
         ((product (R.C a) (S.C b)).e x y) z)) := by
   have h :
       (mapSnd (rightTensor R S) f) (((onto _).p (a, b)).e ((product (R.C a) (S.C b)).e x y) z) =
         ((onto (productDiagram M R S)).p (a, b)).e ((product _ _).e x y) (f.hom (a, b) z) :=
     mapSnd_pair (rightTensor R S) f (a, b) _ z
   let w := (mapSnd R (innerModuleMap S f))
   rw [fubiniIso_apply R S a b]
   have e := innerClass_natural S f a b y z
   calc _ = ((onto (iteratedDiagram M R S)).p a).e x ((mapSnd S (secondModuleMap f a)) ((innerClass N S a b).e y z)) := mapSnd_pair R (innerModuleMap S f) a x _
        _ = _ := (DFunLike.congr_arg ((onto (iteratedDiagram M R S)).p a |>.e x) e).trans ((fubiniIso_apply R S (N := M) a b x y _).symm.trans (congrArg (fubiniIso M R S u v).hom h.symm))

set_option backward.isDefEq.respectTransparency false in
lemma fubiniIso_natural {u : R.Unital A.units} {v : S.Unital B.units} :
 (mapSnd R (innerModuleMap S f)).comp (fubiniIso N R S u v).hom =
   ((fubiniIso M R S u v).hom.comp (mapSnd (rightTensor R S) f)) := by
    refine (Construction.universal (productDiagram N R S)).ext_hom ?_
    intro a x z
    induction x using Tensor.induction with
    | _zero => simp
    | _add x y i j => simp only [map_add,LinearMap.add_apply, CochainMap.map_add,i,j]
    | _prod x y => exact fubiniIso_natural_pure R S f a.1 a.2 x y z

lemma flat_rightTensor (u : R.Unital A.units) (v : S.Unital B.units) (d : RightFlat R A.units)
    (e : RightFlat S B.units) :
    RightFlat (rightTensor R S) (A.tensor B).units := by
    intro L L' l l' f h

    apply cancel_r ?_ ((fubiniIso L' R S u v).quasiIso)
    rw [← fubiniIso_natural R S f]
    exact (fubiniIso L R S u v).hom.quasiIso_comp _ ((fubiniIso L R S u v).quasiIso)
      (d _ _ (innerModule_unital L S l) (innerModule_unital L' S l') (innerModuleMap S f)
        (fun i => e _ _ (secondModule_unital L l _) (secondModule_unital L' l' _)
          (secondModuleMap f i) (quasi_secondModuleMap f i h)))

end

end OAI.CategoryTheory.DGCat.ExternalTensor.Fubini

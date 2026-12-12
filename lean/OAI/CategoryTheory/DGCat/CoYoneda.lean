import OAI.CategoryTheory.BigradedDG.BarAugmentation
import OAI.CategoryTheory.BigradedDG.BimoduleAssociator
import OAI.CategoryTheory.DGCat.Basic

/-!
Evaluation against a representable module gives the co-Yoneda quasi-isomorphisms for bar
constructions.
-/

/-! ## Bar evaluation against representables -/

namespace OAI.CategoryTheory.DGCat.BarUnit

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

namespace CoYoneda
variable {D : Semicategory} (t : D.Obj)

abbrev rightRepresentable : RightModule D where
 C a := D.homComplex a t
 act a b := D.comp a b t
 assoc' := @fun _ _ _ z y x => D.assoc' z y x

abbrev leftRepresentable : LeftModule D where
 C a := D.homComplex t a
 act a b := D.comp t a b
 assoc' := @fun _ _ _ z y x => D.assoc' z y x

section
variable (L : LeftModule D)

abbrev atTarget : BarData := ⟨D, rightRepresentable t, L⟩

def targetEv : CoendPair (atTarget t L) (L.C t) where
 p a := L.act a t
 is_balanced := by
   intro a b z f k
   exact (L.assoc' ..).symm

set_option backward.isDefEq.respectTransparency false in
private def targetComparison :
    DoubleComplex.Arrow (atTarget t L).lengthComplex (L.leftLevels t) where
 f n := (L.T (n+1) t).id
 down n x := by
   change L.τ (n+1) t x = (atTarget t L).faceSum n x
   induction x using (atTarget t L).layer_induction with
   | _zero => simp
   | _add => simp [*]
   | _box b z k =>
     rw [(atTarget t L).face_pairLayer]
     erw [L.τ_cons n z k]
     induction k using L.cons_induction with
     | _zero => simp
     | _add => simp [*]; abel
     | _cons a f k =>
       erw [L.act_cons]
       rfl

set_option backward.isDefEq.respectTransparency false in
lemma targetEv_quasi {U : D.Units} (u : L.Unital U) : (targetEv t L).augment.QuasiIso := by
 have h : (targetEv t L).augment = (L.augmentation t).comp ((targetComparison t L).onTot) := by
   apply (atTarget t L).lengthComplex.hom_ext
   rintro (_ | n) x
   · induction x using (atTarget t L).layer_induction with
     | _zero => simp
     | _add x y hx hy => simp [*]
     | _box a z y =>
       apply ((targetEv t L).augment_zero _).trans
       apply ((targetEv t L).lengthZero_box ..).trans
       apply Eq.symm
       apply (congrArg (L.augmentation t) (DoubleComplex.Arrow.onTot_inc
             (targetComparison t L) 0 _)).trans
       apply (L.augmentation_zero ..).trans
       exact L.τ_zero z y
   · apply ((targetEv t L).augment_plus ..).trans
     apply Eq.symm
     apply (congrArg (L.augmentation t) (DoubleComplex.Arrow.onTot_inc (targetComparison t L)
           (n+1) _)).trans
     exact L.augmentation_plus ..
 rw [h]
 exact CochainMap.quasiIso_comp _ _ (DoubleComplex.Arrow.quasi _
     (fun _ => CochainMap.quasiIso_id _)) (L.quasi_augmentation u t)

end

variable (R : RightModule D)

abbrev atSource : BarData := ⟨D, R, leftRepresentable t⟩
local notation "M" => atSource t R

def sourceEv : CoendPair M (R.C t) where
 p a := R.act t a
 is_balanced := by
   intro a b z f y
   exact (R.assoc' ..).symm

variable (U : D.Units)

private def appendUnitZero x : Hom (D.homComplex t x) ((leftRepresentable t).T 1 x) where
 map := (((leftRepresentable t).cons 0 t x).e).flip (U.u t)
 preservesDegree i z hz := by
   have h := ((leftRepresentable t).cons 0 t x).deg hz (U.deg t)
   rwa [add_zero] at h
 comm f := by
   change _ = ((leftRepresentable t).T 1 x).d (((leftRepresentable t).cons 0 t x).e f (U.u t))
   erw [((leftRepresentable t).cons 0 t x).deriv];
   erw [U.d, map_zero, add_zero]; rfl

private def appendUnit : ∀ n x, Hom ((leftRepresentable t).T n x) ((leftRepresentable t).T (n+1) x)
 | 0 => appendUnitZero t U
 | n+1 => fun x => CochainMap.sub 0 ((leftRepresentable t).cases fun y => (((leftRepresentable t).cons (n+1) y x).arg₂ (appendUnit n y)))

@[simp] private lemma appendUnit_zero x k :
    appendUnit t U 0 x k = ((leftRepresentable t).cons 0 t x).e k (U.u t) := rfl

@[simp] private lemma appendUnit_cons n x y f k :
    appendUnit t U (n+1) y (((leftRepresentable t).cons n x y).e f k) =
    -((leftRepresentable t).cons (n+1) x y).e f (appendUnit t U n x k) := by
 rw [appendUnit, CochainMap.sub_apply, CochainMap.zero_apply, (leftRepresentable t).cases_cons]; simp

private lemma appendUnit_action n a b f k :
    appendUnit t U n b (((leftRepresentable t).TailAction n a b).e f k) =
    ((leftRepresentable t).TailAction (n+1) a b).e f (appendUnit t U n a k) := by
 cases n with
 | zero => erw [appendUnit_zero,appendUnit_zero,(leftRepresentable t).act_cons]; rfl
 | succ =>
   induction k using (leftRepresentable t).cons_induction with
   | _zero => simp
   | _add => simp [*]
   | _cons => rw [(leftRepresentable t).act_cons,appendUnit_cons,appendUnit_cons,map_neg,(leftRepresentable t).act_cons]

set_option maxHeartbeats 1000000 in
private lemma boundary_appendUnit (n x k) :
    (leftRepresentable t).τ (n+1) x (appendUnit t U (n+1) x k) =
    k - appendUnit t U n x ((leftRepresentable t).τ n x k) := by
 induction n generalizing x with
 | zero =>
   induction k using (leftRepresentable t).cons_induction with
   | _zero => simp
   | _add => simp [*]; abel
   | _cons a f k =>
     erw [appendUnit_cons t U 0 a x f k, CochainMap.map_neg, (leftRepresentable t).τ_cons,
         (leftRepresentable t).τ_zero, ← appendUnit_action,
       (leftRepresentable t).τ_zero];
     change -(_ - ((leftRepresentable t).cons 0 a x).e f ((D.comp t t a).e k (U.u _))) = _
     erw [U.before]; abel
 | succ n ih =>
   induction k using (leftRepresentable t).cons_induction with
   | _zero => simp
   | _add => simp [*]; abel
   | _cons =>
     rw [appendUnit_cons, CochainMap.map_neg, (leftRepresentable t).τ_cons,
         (leftRepresentable t).τ_cons, ih,
       map_sub, CochainMap.map_sub, appendUnit_cons, appendUnit_action]; abel

private def contraction n : Hom ((atSource t R).layer n) ((atSource t R).layer (n+1)) :=
 CochainMap.sub 0 ((atSource t R).cases fun a => ((atSource t R).pairLayer (n+1) a).arg₂
     (appendUnit t U n a))

@[simp] private lemma contraction_apply n a z y :
    contraction t R U n (((atSource t R).pairLayer n a).e z y) =
    -((atSource t R).pairLayer (n+1) a).e z (appendUnit t U n a y) := by
 rw [contraction, CochainMap.sub_apply, CochainMap.zero_apply, (atSource t R).cases_pairLayer]; simp

private lemma first_appendUnit n a z y :
   ((atSource t R).first (n+1) a).e z (appendUnit t U (n+1) a y) = contraction t R U n (((atSource t R).first n a).e z y) := by
 induction y using (leftRepresentable t).cons_induction with
 | _zero => simp
 | _add => simp [*]
 | _cons b f k => rw [appendUnit_cons,map_neg,(atSource t R).first_cons,(atSource t R).first_cons,contraction_apply]

private lemma boundary_appendUnit_zero a y :
    (leftRepresentable t).τ 0 a (appendUnit t U 0 a y) = y := by
 erw [appendUnit_zero, (leftRepresentable t).τ_zero]
 exact U.before ..

private lemma contracting n x :
    (atSource t R).faceSum (n+1) (contraction t R U (n+1) x) + contraction t R U n
      ((atSource t R).faceSum n x) = x := by
 induction x using (atSource t R).layer_induction with
 | _zero => simp
 | _add => simp only [CochainMap.map_add]; rw [add_add_add_comm]; simp only [*]
 | _box a z y =>
   rw [contraction_apply, CochainMap.map_neg, (atSource t R).face_pairLayer,
       (atSource t R).face_pairLayer]
   change -(((atSource t R).first _ _).e z (appendUnit _ _ _ _ _) - ((atSource t R).pairLayer _ _).e z ((leftRepresentable t).τ (n+1) a _)) + _ = _
   rw [first_appendUnit, boundary_appendUnit, CochainMap.map_sub, contraction_apply, map_sub]; abel

/-- Deformation to the augmentation splitting. -/
def sourceSection : Hom (R.C t) (atSource t R).bar where
 map := (((atSource t R).at0 t).e.flip (U.u t))
 preservesDegree i z hz := by have h := ((atSource t R).at0 t).deg hz (U.deg _); rwa [add_zero] at h
 comm f := by
   change _ = (atSource t R).bar.d (((atSource t R).at0 t).e f _)
   rw [((atSource t R).at0 t).deriv]; erw [U.d, map_zero]; simp

@[simp] lemma sourceEval_section (z) (u : R.Unital U) :
    (sourceEv t R).augment (sourceSection t R U z) = z := by
 change (sourceEv t R).augment (((atSource t R).at0 t).e z _) = z
 rw [CoendPair.augment_at0]; exact u t z

private lemma contraction_zero x : (atSource t R).faceSum 0 (contraction t R U 0 x) =
    x - ((atSource t R).pairLayer 0 t).e ((sourceEv t R).lengthZero x) (U.u _) := by
 induction x using (atSource t R).layer_induction with
 | _zero => simp; rfl
 | _add => simp [*]; erw [Pi.add_apply]; abel
 | _box a z y =>
   rw [contraction_apply, CochainMap.map_neg, (atSource t R).face_pairLayer,
       (sourceEv t R).lengthZero_box]
   change -(((atSource t R).first _ _).e z (appendUnit _ _ _ _ _) - ((atSource t R).pairLayer _ _).e z ((leftRepresentable t).τ 0 a _)) = _
   erw [boundary_appendUnit_zero, appendUnit_zero, (atSource t R).first_cons];
   erw [neg_sub]; rfl

private def sourceHomotopy : (atSource t R).bar →ₗ[ℂ] (atSource t R).bar :=
  (atSource t R).lengthComplex.caseL fun n => ((atSource t R).inc (n+1)).comp
    (contraction t R U n).map

private lemma sourceHomotopy_inclusion n x :
    sourceHomotopy t R U ((atSource t R).inc n x) = (atSource t R).inc (n+1)
      (contraction t R U n x) :=
  (atSource t R).lengthComplex.caseL_inc ..

set_option backward.isDefEq.respectTransparency false in
lemma section_eval_homotopic :
    Homotopy ((sourceSection t R U).comp (sourceEv t R).augment) (atSource t R).bar.id := by
 refine ⟨sourceHomotopy t R U, ?_, fun x => ?_⟩
 · intro i x hx
   refine (atSource t R).lengthComplex.part (d := i) (fun y => sourceHomotopy t R U y ∈
       (atSource t R).bar.G (i-step)) ?_ ?_ ?_ hx
   · simp
   · intro n z hz
     change sourceHomotopy t R U ((atSource t R).inc n z) ∈ _
     rw [sourceHomotopy_inclusion]
     have h :=
       (atSource t R).lengthComplex.inc_G (n := n+1) ((contraction t R U n).preservesDegree hz)
     rw [DoubleComplex.degreeShift_succ, show i-DoubleComplex.degreeShift n+(DoubleComplex.degreeShift n-step) = i-step by abel] at h; exact h
   · intro y z hy hz; rw [map_add]; exact Submodule.add_mem _ hy hz
 induction x using (atSource t R).lengthComplex.induction with
 | _zero => simp
 | _add => simp only [map_add, CochainMap.map_add]; rw [add_add_add_comm]; simp only [*]; abel
 | _inc n x =>
   change (atSource t R).bar.d (sourceHomotopy t R U ((atSource t R).inc n x)) +
     sourceHomotopy t R U ((atSource t R).bar.d ((atSource t R).inc n x))
      = ((atSource t R).inc n x) - sourceSection t R U ((sourceEv t R).augment ((atSource t R).inc n x))
   rw [sourceHomotopy_inclusion, (atSource t R).d_inc_succ]
   cases n with
   | zero =>
     rw [(atSource t R).d_inc_zero, sourceHomotopy_inclusion, contraction_zero,
         (sourceEv t R).augment_zero, map_sub]
     erw [(contraction t R U 0).commute_d]; simp
     have h :
         (atSource t R).inc 0 (((atSource t R).pairLayer 0 t).e ((sourceEv t R).lengthZero x)
             (U.u _)) =
        sourceSection t R U ((sourceEv t R).lengthZero x) := rfl
     rw [h]
   | succ n =>
     rw [(atSource t R).d_inc_succ, map_add, map_smul, sourceHomotopy_inclusion,
         sourceHomotopy_inclusion, (contraction t R U (n+1)).commute_d,
       eq_sub_of_add_eq (contracting t R U n x), map_sub, (sourceEv t R).augment_plus, pow_succ]
     simp; abel

lemma sourceEv_quasi (u : R.Unital U) : (sourceEv t R).augment.QuasiIso := by
 apply quasi_of_homotopy_inverse _ (sourceSection t R U) (section_eval_homotopic t R U)
 refine ⟨0, ?_, ?_⟩
 · intros; simp
 intro x; simp [u, Cochain.id]

end CoYoneda

end

end OAI.CategoryTheory.DGCat.BarUnit

namespace OAI.CategoryTheory.DGCat.BarUnit

open OAI.Algebra.BigradedComplex
open BigradedDG
noncomputable section
set_option backward.isDefEq.respectTransparency false

open CoYoneda

set_option maxHeartbeats 480000
variable (A : Semicategory)

abbrev diagonal : Bimodule A A where
 C x y := A.homComplex x y
 leftAct a i j := A.comp a i j
 rightAct i j a := A.comp i j a
 assocLeft := @fun _a _i _j _k x y z => A.assoc' x y z
 assocRight := @fun _i _j _k _a x y z => A.assoc' x y z
 assoc' := @fun _a _b _i _j x y z => (A.assoc' x y z).symm

variable {A} {B : Semicategory} (P : Bimodule A B)

local notation "T[" x "," y "]" => targetEv (D:=B) y (P.left x)
local notation "S[" x "," y "]" => sourceEv (D:=A) x (P.right y)

section
open BigradedDG.Bimodule
variable {C : Semicategory} (X : Bimodule A B) (Y : Bimodule B C) (Q : Bimodule A C)

def augmentBimodule (E : ∀ i k, CoendPair (X.barData Y i k) (Q.C i k))
    (l : ∀ a i j b z y k, ((E a j).p b).e ((Y.leftAct b i j).e z y) k =
                          (Q.leftAct a i j).e z (((E a i).p b).e y k))
    (r : ∀ i j c b z k t, ((E i c).p b).e z ((X.rightAct i j b).e k t) =
                    (Q.rightAct i j c).e (((E j c).p b).e z k) t) : (X.barCompose Y).Map Q where
 f i j := (E i j).augment
 right_natural i j c z f := by
   induction z using (X.barData Y j c).bar_induction with
   | _zero => simp
   | _add => simp [*]
   | _word n a b s x k =>
     change (E i c).augment
       (((X.terminalAct i j).total _).e
         ((X.barData Y j c).inc n ((X.barData Y j c).word s x k)) f) = _
     rw [LeftModule.TerminalAction.total_word]; cases n with
     | zero =>
       cases s with
       | nil =>
          erw [CoendPair.augment_at0, CoendPair.augment_at0]
          exact r ..
     | succ n => rw [(E i c).augment_plus]; erw [(E j c).augment_plus]; simp
 left_natural a i j z t := by
   induction z using (C.homComplex i j).cx.toGrading.induction with
   | A => simp only [CochainMap.map_add,map_add,LinearMap.add_apply, *]
   | H d z h =>
     induction t using (X.barData Y a i).bar_induction with
     | _zero => simp
     | _add => simp only [CochainMap.map_add,map_add, *]
     | _word n k b s y t =>
       change (E a j).augment (((Y.initialAct i j).total _).e z
         ((X.barData Y a i).inc n ((X.barData Y a i).word s y t))) = _
       rw [RightModule.InitialAction.total_word _ _ s h]; cases n with
       | zero =>
         cases s with
         | nil =>
           rw [DoubleComplex.braid_zero, one_smul]
           erw [CoendPair.augment_at0, CoendPair.augment_at0]
           exact l ..
       | succ =>
           rw [CochainMap.map_smul, (E a j).augment_plus]; erw [(E a i).augment_plus]; simp

end

def leftAugmentation : ((diagonal A).barCompose P).Map P :=
  augmentBimodule _ _ _ (fun i j => S[i, j])
 (fun _a _i _j _b z y k => P.assoc' z y k) (fun _i _j c _b z k t => (P.right c).assoc' z k t)

def rightAugmentation : (P.barCompose (diagonal B)).Map P :=
  augmentBimodule _ _ _ (fun i j => T[i, j])
 (fun a _i _j _b z y k => ((P.left a).assoc' z y k).symm)
   (fun _i _j _c _b z k t => (P.assoc' z k t).symm)

theorem quasi_leftAugmentation {u : A.Units} {v : B.Units} (r : P.Unital u v) i j :
    ((leftAugmentation P).f i j).QuasiIso :=
 sourceEv_quasi i (P.right j) u (r.a j)

theorem quasi_rightAugmentation {u : A.Units} {v : B.Units} (r : P.Unital u v) i j :
    ((rightAugmentation P).f i j).QuasiIso :=
 targetEv_quasi j (P.left i) (r.b i)

end

end OAI.CategoryTheory.DGCat.BarUnit

namespace OAI.CategoryTheory.DGCat.BarUnit

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

variable {A B : Semicategory} {P Q : Bimodule A B} (p : P.Map Q)
set_option backward.isDefEq.respectTransparency false
open CoYoneda BigradedDG.Bimodule

private theorem augment_natural {M N : BarData} {X Y : Cochain} (W : BarMap M N)
    (f : Hom X Y) (s : CoendPair M X) (r : CoendPair N Y)
    (h : ∀ i x y, (r.p _).e (W.rhs i x) (W.lhs i y) = f ((s.p i).e x y)) (x) :
    r.augment (W.onBar x) = f (s.augment x) := by
 induction x using M.lengthComplex.induction with
 | _zero=> simp
 | _add=> simp [*]
 | _inc n x =>
   induction x using M.layer_induction with
   | _zero=> simp
   | _add=> simp [*]
   | _box b z y =>
     change r.augment (W.onBar (M.inc _ _)) = f (s.augment (M.inc _ _))
     rw [W.onBar_inc, W.layer_box]; cases n <;> simp [CoendPair.lengthZero_box]
     exact h ..

lemma leftAugmentation_natural i j x :
 ((Bimodule.Map.compose ((Bimodule.Map.id (diagonal A)).horizontalComp p) (leftAugmentation Q)).f i
     j) x =
 ((Bimodule.Map.compose (leftAugmentation P) p).f i j) x := by
 let W := (Map.id (diagonal A)).barMap p i j
 let s : CoendPair ((diagonal A).barData P i j) (P.C i j) := sourceEv i (P.right j)
 let r : CoendPair ((diagonal A).barData Q i j) (Q.C i j) := sourceEv i (Q.right j)
 exact augment_natural W (p.f i j) s r (fun k x y => (p.right_natural ..).symm) x

lemma rightAugmentation_natural i j x :
 ((Map.compose (p.horizontalComp (Map.id (diagonal B))) (rightAugmentation Q)).f i j) x =
 ((Map.compose (rightAugmentation P) p).f i j) x := by
 let W := p.barMap (Map.id (diagonal B)) i j
 let s : CoendPair (P.barData (diagonal B) i j) (P.C i j) := targetEv j (P.left i)
 let r : CoendPair (Q.barData (diagonal B) i j) (Q.C i j) := targetEv j (Q.left i)
 exact augment_natural W (p.f i j) s r (fun k x y => (p.left_natural ..).symm) x

end

end OAI.CategoryTheory.DGCat.BarUnit

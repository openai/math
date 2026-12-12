import OAI.CategoryTheory.BigradedDG.BarAugmentation
import OAI.CategoryTheory.BigradedDG.Bimodule

/-!
For a representable left module, evaluation at the representing object is a quasi-isomorphism from
the two-sided bar. An extra degeneracy gives a contracting homotopy.
-/

/-! ## Right induction -/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

variable (D : Semicategory)

abbrev Semicategory.repr (x : D.Obj) : LeftModule D where
  C := D.homComplex x
  act a b := D.comp x a b
  assoc' y f z := D.assoc' y f z

lemma Semicategory.repr_unital (u : D.Units) (x) : (D.repr x).Unital u := u.after x

namespace Induced
variable {ι : Type} (v : ι → D.Obj) (R : RightModule (D.sub v))

abbrev restrictRepresentable (x : D.Obj) : LeftModule (D.sub v) := (D.repr x).sub v

abbrev barData (x) := R.barData (restrictRepresentable D v x)

variable (S : RightModule D)

/-- Collapse when coefficients extend over D. -/
def collapse (x : D.Obj) : CoendPair (barData D v (S.sub v) x) (S.C x) where
  p a := S.act x (v a)
  is_balanced := @fun _a _c z f t => (S.assoc' z f t).symm

end Induced

end

end OAI.CategoryTheory.BigradedDG

/-!
## Fubini with an induced right module

Induced right = our explicit bar model. The strict presentation computes the full tensor,
not just an ordinary edge image. No finiteness / width hypotheses. Both the induced-case
comparison and its application with right collapse use **maps of bars**, so cohomology
normalizations computed for wires still apply.
-/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace Induced
variable (D : Semicategory) {ι : Type} (v : ι → D.Obj) (R : RightModule (D.sub v))
  (L : LeftModule D)

lemma restrictedBarWord {I : Semicategory} {L K : LeftModule I}
    (F : L.Morphism K) (S : RightModule I) {n a b} (s : BarWord I n a b) :
    s.map (F.barMap S) = s := by
  induction s with
  | nil => rfl
  | cons f s h =>

    rw [BarWord.map]; exact congrArg _ h

lemma runWord {I : Semicategory} {L K : LeftModule I}
    (F : L.Morphism K) (S : RightModule I) {n a b} (s : BarWord I n a b) (z t) :
    (F.barMap S).onBar ((S.barData L).inc n ((S.barData L).word s z t)) =
      (S.barData K).inc n ((S.barData K).word s z (F.hom a t)) := by
  rw [BarMap.onBar_inc, BarMap.onBar_word, restrictedBarWord]; rfl

end Induced

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

namespace CoYoneda
variable (D : Semicategory) (u : D.Units) (R : RightModule D) (x : D.Obj)
local notation "L" => D.repr x

/-- Extra degeneracy from the unit. At the last (representable) leg. -/
def start (a) : Hom ((D.repr x).T 0 a) ((D.repr x).T 1 a) where
  map := ((D.repr x).cons 0 x a).e.flip (u.u x)
  preservesDegree i z h := by
    have v := ((D.repr x).cons 0 x a).deg
      (show z ∈ (D.homComplex x a).G i from h)
      (show (u.u x) ∈ ((D.repr x).T 0 x).G 0 from u.deg x)
    rw [add_zero] at v; exact v
  comm z := Eq.symm <| (((D.repr x).cons 0 x a).deriv z (u.u x)).trans (by
    rw [show ((D.repr x).T 0 x).d (u.u x) = 0 from u.d x, map_zero, add_zero]; rfl)

lemma start_apply (a z) : start D u x a z = ((D.repr x).cons 0 x a).e z (u.u x) := rfl

def addT : (n : ℕ) → ∀ b, Hom ((D.repr x).T n b) ((D.repr x).T (n+1) b)
  | 0 => start D u x
  | n+1 => fun b => (D.repr x).cases (fun a => ((D.repr x).cons (n+1) a b).arg₂ (addT n a))

lemma addT_zero (b z) : addT D u x 0 b z = start D u x b z := rfl

lemma add_cons (n a b f z) : addT D u x (n+1) b (((D.repr x).cons n a b).e f z) =
    ((D.repr x).cons (n+1) a b).e f (addT D u x n a z) := by rw [addT,LeftModule.cases_cons,Pairing.e_arg₂]

lemma add_act (n a b f z) : addT D u x n b (((D.repr x).TailAction n a b).e f z) =
    ((D.repr x).TailAction (n+1) a b).e f (addT D u x n a z) := by
  cases n with
  | zero => erw [addT_zero,addT_zero,start_apply,start_apply,LeftModule.act_cons]; rfl
  | succ =>
    induction z using (D.repr x).cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [LeftModule.act_cons,add_cons,add_cons,LeftModule.act_cons]

lemma add_τ_zero (b z) : (D.repr x).τ 0 b (addT D u x 0 b z) = z :=

  (((D.repr x).τ_zero (a := x) (b := b) z (u.u x))).trans (u.before x b z)

lemma add_τ (n b z) : (D.repr x).τ (n+1) b (addT D u x (n+1) b z) =
    addT D u x n b ((D.repr x).τ n b z) + (-1 : ℂ)^(n+1) • z := by
  induction n generalizing b with
  | zero =>
    induction z using (D.repr x).cons_induction with
    | _zero => simp
    | _add => simp only [CochainMap.map_add,smul_add, *]; abel
    | _cons => rw [add_cons,LeftModule.τ_cons,LeftModule.τ_zero, add_act,add_τ_zero]; simp [sub_eq_add_neg]
  | succ n ih =>
    induction z using (D.repr x).cons_induction with
    | _zero => simp
    | _add => simp only [CochainMap.map_add,smul_add, *]; abel
    | _cons => rw [add_cons,LeftModule.τ_cons,LeftModule.τ_cons,ih,CochainMap.map_sub,add_act,add_cons,map_add,
        map_smul, pow_succ (-1 : ℂ) (n+1), mul_neg_one, neg_smul]; abel

def addLayer (n : ℕ) : Hom ((R.barData (D.repr x)).layer n) ((R.barData (D.repr x)).layer (n+1)) :=
  (R.barData L).cases fun a => ((R.barData L).pairLayer (n+1) a).arg₂ (addT D u x n a)

lemma add_box (n a z k) : addLayer D u R x n (((R.barData L).pairLayer n a).e z k) =
    ((R.barData L).pairLayer (n+1) a).e z (addT D u x n a k) := by rw [addLayer,BarData.cases_pairLayer,Pairing.e_arg₂]

lemma add_first (n b z k) : addLayer D u R x n (((R.barData L).first n b).e z k) =
    ((R.barData L).first (n+1) b).e z (addT D u x (n+1) b k) := by
  induction k using (D.repr x).cons_induction with
  | _zero => simp
  | _add => simp [*]
  | _cons => rw [BarData.first_cons, add_cons, BarData.first_cons, add_box]

lemma add_face (n t) : (R.barData L).faceSum (n+1) (addLayer D u R x (n+1) t) =
    addLayer D u R x n ((R.barData L).faceSum n t) + (-1 : ℂ)^(n+2) • t := by
  induction t using (R.barData L).layer_induction with
  | _zero => simp
  | _add => simp only [CochainMap.map_add,smul_add, *]; abel
  | _box => rw [add_box,BarData.face_pairLayer,BarData.face_pairLayer,CochainMap.map_sub,add_first, add_box, add_τ,
      map_add, map_smul, pow_succ (-1 : ℂ) (n+1), mul_neg_one, neg_smul]; abel

abbrev evaluation : CoendPair (R.barData L) (R.C x) := Induced.collapse D id R x

def point : Hom (R.C x) ((R.barData L).layer 0) where
  map := ((R.barData L).pair0 x).e.flip (u.u x)
  preservesDegree i z h := by
    have e := ((R.barData L).pair0 x).deg (show z ∈ (R.C x).G i from h) (u.deg x)
    rw [add_zero] at e
    exact e
  comm z := Eq.symm <| (((R.barData L).pair0 x).deriv z (u.u x)).trans (by
    rw [show ((D.repr x).C x).d (u.u x) = 0 from u.d x, map_zero, add_zero]; rfl)

lemma point_apply (z) : point D u R x z = ((R.barData L).pair0 x).e z (u.u x) := rfl

lemma add_base (t) : (R.barData L).faceSum 0 (addLayer D u R x 0 t) =
    point D u R x ((evaluation D R x).lengthZero t) - t := by
  induction t using (R.barData L).layer_induction with
  | _zero => simp
  | _add => simp only [CochainMap.map_add, *]; abel
  | _box b z k =>
    have w : addLayer D u R x 0 (((R.barData L).pairLayer 0 b).e z k) =
        (R.barData L).triple (a := x) (b := b) z k (u.u x) := add_box D u R x 0 b z k
    erw [w, BarData.balance_face]
    erw [show (((R.barData L).L.act x b).e k (u.u x)) = k from u.before x b k,
      CoendPair.lengthZero_box, point_apply]; rfl

private lemma sign_sq (n : ℕ) : (-1:ℂ)^n * (-1:ℂ)^n = 1 := by simp [← mul_pow]

/-- Section by evaluation on unit. -/
def sectionE : Hom (R.C x) (R.barData L).bar :=
  (R.barData L).lengthComplex.base.comp (point D u R x)

lemma sectionE_apply (z) : sectionE D u R x z = (R.barData L).inc 0 (point D u R x z) := rfl

lemma retract (h : R.Unital u) (z) : (evaluation D R x).augment (sectionE D u R x z) = z :=
  ((evaluation D R x).augment_at0 x z (u.u x)).trans (h x z)

def contraction : ((R.barData L).bar) →ₗ[ℂ] (R.barData L).bar :=
  (R.barData L).lengthComplex.caseL (fun n => (-1 : ℂ)^(n+1) • ((R.barData L).inc (n+1)).comp
      (addLayer D u R x n).map)

lemma contraction_inc (n z) : contraction D u R x ((R.barData L).inc n z) =
    (-1 : ℂ)^(n+1) • (R.barData L).inc (n+1) (addLayer D u R x n z) :=
  (R.barData L).lengthComplex.caseL_inc ..

lemma contraction_deg {i z} (hz : z ∈ (R.barData L).bar.G i) :
    contraction D u R x z ∈ (R.barData L).bar.G (i-step) := by
  refine (R.barData L).lengthComplex.part (fun v => contraction D u R x v ∈
      (R.barData L).bar.G (i-step))
    ?_ ?_ (fun _ _ hx hy => by erw [map_add]; exact ((R.barData L).bar.G _).add_mem hx hy) hz
  · change contraction D u R x 0 ∈ _
    simp
  intro n y hy
  change contraction D u R x ((R.barData L).inc n y) ∈ _
  erw [contraction_inc]; apply Submodule.smul_mem
  have e :
      (R.barData L).inc (n+1) _ ∈ (R.barData L).bar.G
        (i-DoubleComplex.degreeShift n+DoubleComplex.degreeShift (n+1)) :=
    (R.barData L).lengthComplex.inc_G ((addLayer D u R x n).preservesDegree hy)
  rw [DoubleComplex.degreeShift_succ, ← add_sub_assoc, sub_add_cancel] at e
  exact e

lemma homotopy_eq (t) :
    (R.barData L).bar.d (contraction D u R x t) + contraction D u R x ((R.barData L).bar.d t) =
      t - sectionE D u R x ((evaluation D R x).augment t) := by
  induction t using (R.barData L).bar_induction with
  | _zero => simp
  | _add _ _ hx hy =>
    simp only [map_add, CochainMap.map_add]
    rw [add_add_add_comm, hx, hy]; abel
  | _word n a b s z t =>
    rw [contraction_inc, map_smul, BarData.d_inc_succ]
    cases n with
    | zero =>
      rw [BarData.d_inc_zero, contraction_inc, add_base, CoendPair.augment_zero, sectionE_apply,
          map_sub]
      have e : ∀ t, (addLayer D u R x 0) (((R.barData L).layer 0).d t) =
         ((R.barData L).layer 1).d (addLayer D u R x 0 t) := CochainMap.comm _
      rw [e]; simp [neg_sub]
    | succ n =>
      rw [BarData.d_inc_succ, map_add (contraction _ _ _ _), map_smul (contraction _ _ _ _),
        contraction_inc, contraction_inc, add_face, map_add, map_smul, CoendPair.augment_plus, CochainMap.map_zero,
        sub_zero, smul_add, smul_smul, CoYoneda.sign_sq, one_smul, smul_add, smul_smul, CoYoneda.sign_sq, one_smul]
      have e : ∀ t, (addLayer D u R x (n+1)) (((R.barData L).layer (n+1)).d t) =
         ((R.barData L).layer (n+2)).d (addLayer D u R x (n+1) t) := CochainMap.comm _
      rw [e, pow_succ (-1 : ℂ) (n+1), mul_neg_one, neg_smul, neg_smul, smul_neg, smul_smul, CoYoneda.sign_sq, one_smul]; abel

theorem quasi (h : R.Unital u) : (evaluation D R x).augment.QuasiIso :=
  quasi_of_homotopy_inverse _ (sectionE D u R x)
    ⟨contraction D u R x, @fun _ _ v => contraction_deg D u R x v, homotopy_eq D u R x⟩
    ⟨0, fun _ _ _ => Submodule.zero_mem _, fun z => by
      rw [CochainMap.comp_apply, retract D u R x h]; simp⟩

end CoYoneda

end

end OAI.CategoryTheory.BigradedDG

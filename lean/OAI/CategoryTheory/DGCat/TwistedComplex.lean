import OAI.CategoryTheory.DGCat.Basic

/-!
Twists by Maurer–Cartan elements and formal finite sums of shifts give a differential graded hull.
-/

namespace OAI.CategoryTheory.DGCat

open Function OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

namespace TwistedComplex
variable (C : Cochain) (s t : Degree)

def shiftedComplexData : Complex ℂ C where
  __ := C.cx.toGrading.translate s
  d := sign ℂ t • C.d
  d_sq := fun x => by
    change sign ℂ t • (C.d (sign ℂ t • C.d x)) = 0
    rw [map_smul, C.dd, smul_zero, smul_zero]
  d_mem := by
    intro i x hx
    change _ ∈ C.G ((i+step)-s)
    rw [show i + step - s = i-s + step by abel]
    exact (C.G _).smul_mem _ (C.cx.d_mem hx)

def shiftedComplex : Cochain := Cochain.bundle (shiftedComplexData C s t)

variable {C s t}

lemma target_sign (i : Degree) : sign ℂ t * sign ℂ (i - (t-s)) = sign ℂ i * sign ℂ s := by
 rw [sign_sub, sign_sub, mul_left_comm, ← mul_assoc (sign ℂ t), sign_sq, one_mul]

variable (A : DGCategory)

structure ShiftedObj where
  obj : A.Obj
  degree : Degree

def ShiftedObj.homComplex (x y : ShiftedObj A) : Cochain :=
  shiftedComplex (A.homComplex x.obj y.obj) (y.degree-x.degree) y.degree

private def shiftedComposition (x y z : ShiftedObj A) :
    Pairing (ShiftedObj.homComplex A y z) (ShiftedObj.homComplex A x y)
      (ShiftedObj.homComplex A x z) where
  e := (A.comp x.obj y.obj z.obj).e
  deg i j f g hf hg := by
    change _ ∈ (A.homComplex x.obj z.obj).G (i+j-(z.degree-x.degree))
    rw [show i+j-(z.degree-x.degree) = i-(z.degree-y.degree)+(j-(y.degree-x.degree)) by abel]
    exact (A.comp ..).deg hf hg
  diff i f hf g := by
    let C := A.comp x.obj y.obj z.obj
    change sign ℂ z.degree • (A.homComplex x.obj z.obj).d (C.e f g) =
      C.e (sign ℂ z.degree • (A.homComplex y.obj z.obj).d f) g + sign ℂ i • C.e f
      (sign ℂ y.degree • (A.homComplex x.obj y.obj).d g)
    erw [C.diff (i := i-(z.degree-y.degree)) hf g, map_smul C.e, map_smul, LinearMap.smul_apply,
        smul_add, smul_smul, target_sign, smul_smul]

def shiftClosure (A : DGCategory) : DGCategory where
  Obj := ShiftedObj A
  homComplex := ShiftedObj.homComplex A
  comp := shiftedComposition A
  assoc' := A.assoc'
  units := {
    u x := A.unit x.obj
    d x := by change sign ℂ x.degree • (A.homComplex x.obj x.obj).d (A.unit x.obj) = _; rw [A.units.d]; simp; rfl
    deg x := by
      change _ ∈ (A.homComplex x.obj x.obj).G (0-(x.degree-x.degree))
      rw [sub_self, sub_zero]; exact A.units.deg _
    before x y := A.units.before x.obj y.obj
    after x y := A.units.after x.obj y.obj }

def shiftInclusion : DGFunctor A (shiftClosure A) where
  obj x := ⟨x, 0⟩
  map x y := {
     map := LinearMap.id
     preservesDegree i f hf := by
       change f ∈ (A.homComplex x y).G (i - ((0 : Degree)-0))
       rwa [sub_self, sub_zero]
     comm f := by change _ = sign ℂ 0 • (A.homComplex x y).d f; rw [sign_zero,one_smul]; rfl }
  map_unit _ := rfl
  map_comp _ _ := rfl

end TwistedComplex

end

end OAI.CategoryTheory.DGCat

namespace OAI.CategoryTheory.DGCat

open Function OAI.Algebra.BigradedComplex BigradedDG
open scoped BigOperators
noncomputable section

namespace TwistedComplex
namespace ProductComplex
variable {ι : Type} [Fintype ι] (C : ι→Cochain)

private def proj (q : Degree) : ((i : ι) → (C i).V) →ₗ[ℂ] ((i : ι) → (C i).V) :=
  LinearMap.piMap (fun i => (C i).cx.proj q)

def grading : Grading ℂ ((i : ι)→ (C i).V) where
  proj := proj C
  proj_idempotent q x := funext fun i => (C i).cx.proj_idempotent ..
  proj_orthogonal _ _ x h := funext fun i => (C i).cx.proj_orthogonal _ _ _ h
  spans p a h x := by
    classical
    have z := h 0 0 (map_zero _)
    have y (i) (w : (C i).V) : p (Pi.single i w) := by
      induction w using (C i).cx.toGrading.induction with
      | A x y hx hy =>
        change p ((LinearMap.single ℂ (fun i => (C i).V) i) (x+y)); rw [map_add]; exact a hx hy
      | H j y hy =>
        apply h j
        ext k
        change (C k).cx.proj j ((Pi.single i y : ∀ i, (C i).V) k) = (Pi.single i y : ∀ i, (C i).V) k
        by_cases e : i = k
        · subst k; rw [Pi.single_eq_same, (C i).cx.mem_component.mp hy]
        · simp [Pi.single_eq_of_ne (Ne.symm e)]
    have g (s : Finset ι) : p (∑ i ∈ s, Pi.single i (x i)) := by
      induction s using Finset.induction with
      | empty => simpa using z
      | @insert c s u ih => rw [Finset.sum_insert u]; exact a (y ..) ih
    have l := g Finset.univ
    rwa [LinearMap.sum_single_apply (fun i => (C i).V) x] at l

lemma mem_grade {x : (i : ι) → (C i).V} {q} :
    x ∈ (grading C).component q ↔ ∀ i, x i ∈ (C i).G q := by
  simp_rw [(grading C).mem_component, funext_iff]
  exact forall_congr' fun i => ((C i).cx.mem_component).symm

private def complex : Complex ℂ ((i : ι)→(C i).V) where
  __ := grading C
  d := LinearMap.piMap (fun i => (C i).d)
  d_sq _x := funext fun i => (C i).dd _
  d_mem _ _ h := (mem_grade C).mpr (fun i => (C i).cx.d_mem ((mem_grade C).mp h i))

def bundle : Cochain := Cochain.bundle (complex C)

lemma bundle_grade {x : bundle C} {q} :
    x ∈ (bundle C).G q ↔ ∀ i : ι, (show ((j : ι)→(C j).V) from x) i ∈ (C i).G q := mem_grade C

end ProductComplex

variable (A : DGCategory)

structure FiniteFamily where
  count : ℕ
  obj : Fin count → A.Obj

namespace FiniteFamily
variable (x y z : FiniteFamily A)

abbrev Index := Fin x.count

abbrev homFamily : Index A y × Index A x → Cochain := fun c => A.homComplex (x.obj c.2) (y.obj c.1)

abbrev homMatrix := ProductComplex.bundle (homFamily A x y)

private def entry (j i) : (homMatrix A x y) →ₗ[ℂ] A.homComplex (x.obj i) (y.obj j) :=
  LinearMap.proj (j, i)

private def compTerm (i : Index A z × Index A x) (j : Index A y) :
    homMatrix A y z →ₗ[ℂ] homMatrix A x y →ₗ[ℂ] (homFamily A x z i) :=
 let a := (A.comp (x.obj i.2) (y.obj j) (z.obj i.1)).e
 (((a.comp (entry A y z i.1 j)).flip).comp (entry A x y j i.2)).flip

def compEntry (i : Index A z × Index A x) :
    homMatrix A y z →ₗ[ℂ] homMatrix A x y →ₗ[ℂ] homFamily A x z i :=
 ∑ j : Index A y, compTerm A x y z i j

def compLinear : homMatrix A y z →ₗ[ℂ] homMatrix A x y →ₗ[ℂ] homMatrix A x z := LinearMap.mk₂ ℂ
 (fun f g i => compEntry A x y z i f g)
 (fun _ _ _ => funext fun i => by rw [map_add]; rfl)
 (fun _ _ _ => funext fun i => by rw [map_smul]; rfl)
 (fun _ _ _ => funext fun i => by rw [map_add]; rfl)
 (fun _ _ _ => funext fun i => by rw [map_smul]; rfl)

lemma compLinear_apply (f : homMatrix A y z) (g : homMatrix A x y) (i j) :
    compLinear A x y z f g (i, j) = ∑ k : Index A y, (A.comp (x.obj j) (y.obj k) (z.obj i)).e
      (f (i, k)) (g (k, j)) := by
  change (∑ k : Index A y, compTerm A x y z (i, j) k) f g = _
  simp only [LinearMap.sum_apply]; rfl

lemma d_apply (f : homMatrix A x y) (i : Index A y) (j : Index A x) :
    (homMatrix A x y).d f (i, j) = (A.homComplex _ _).d (f (i, j)) := rfl

protected def comp : Pairing (homMatrix A y z) (homMatrix A x y) (homMatrix A x z) where
  e := compLinear A x y z
  deg i j f g hf hg := by
    apply (ProductComplex.mem_grade _).mpr
    rintro ⟨a, b⟩
    rw [compLinear_apply]
    apply Submodule.sum_mem
    exact fun k _ => (A.comp (x.obj b) (y.obj k) (z.obj a)).deg ((ProductComplex.mem_grade _).mp hf
        (a, k)) ((ProductComplex.mem_grade _).mp hg (k, b))
  diff i f hf g := by
    apply funext; rintro ⟨a, b⟩
    change (homMatrix A x z).d _ (a, b) = compLinear A x y z ((homMatrix A y z).d f) g (a, b) +
      sign ℂ i • compLinear A x y z f ((homMatrix A x y).d g) (a, b)
    rw [d_apply]
    rw [compLinear_apply, compLinear_apply, compLinear_apply, map_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => (A.comp ..).diff ((ProductComplex.mem_grade _).mp hf
          (a, k)) (g (k, b)))

def diagonal : homMatrix A x x := fun i : Index A x × Index A x =>
    if h : i.2 = i.1 then Eq.rec (motive := fun j _ => A.homComplex (x.obj j) (x.obj i.1))
      (A.unit (x.obj i.1)) h.symm
    else 0

lemma diag_same (i) : diagonal A x (i, i) = A.unit (x.obj i) := by
 unfold diagonal
 rw [dite_eq_left (show (i, i).2 = (i, i).1 from rfl)]

lemma diag_ne {i j} (h : i ≠ j) : diagonal A x (i, j) = 0 := dite_eq_right (Ne.symm h)

lemma left_comp (f : homMatrix A x y) : compLinear A x y y (diagonal A y) f = f := by
  apply funext
  rintro ⟨a, b⟩
  rw [compLinear_apply, Finset.sum_eq_single a]
  · rw [diag_same, A.comp_id]
  · intro c _ e; rw (transparency := .default) [diag_ne _ _ (Ne.symm e), map_zero]; rfl
  simp

lemma right_comp (f : homMatrix A x y) : compLinear A x x y f (diagonal A x) = f := by
  apply funext
  rintro ⟨a, b⟩
  rw [compLinear_apply, Finset.sum_eq_single b]
  · rw [diag_same, A.id_comp]
  · intro c _ e; rw (transparency := .default) [diag_ne _ _ e, map_zero]
  simp

lemma assoc (u : FiniteFamily A) (f : homMatrix A z u) (g : homMatrix A y z) (h : homMatrix A x y) :
    compLinear A x z u f (compLinear A x y z g h) = compLinear A x y u
      (compLinear A y z u f g) h := by
  apply funext; rintro ⟨a, b⟩
  simp only [compLinear_apply, map_sum, LinearMap.sum_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl (fun j _ => @A.assoc' _ _ _ _ _ _ _)

lemma d_diagonal : (homMatrix A x x).d (diagonal A x) = 0 := by
 apply funext; rintro ⟨a, b⟩; rw [d_apply]
 by_cases e : a = b
 · subst b; rw (transparency := .default) [diag_same, A.unit_closed]; rfl
 rw (transparency := .default) [diag_ne _ _ e, map_zero]; rfl

lemma deg_diag : diagonal A x ∈ (homMatrix A x x).G 0 := by
 apply (ProductComplex.mem_grade _).mpr
 rintro ⟨a, b⟩
 by_cases e : a = b
 · subst b; rw [diag_same]; exact A.unit_deg
 rw (transparency := .default) [diag_ne _ _ e]; exact Submodule.zero_mem _

end FiniteFamily

def additiveHull (A : DGCategory) : DGCategory where
  Obj := FiniteFamily A
  homComplex := FiniteFamily.homMatrix A
  comp := FiniteFamily.comp A
  assoc' := FiniteFamily.assoc A _ _ _ _
  units := {
    u := FiniteFamily.diagonal A
    d := FiniteFamily.d_diagonal A
    deg := FiniteFamily.deg_diag A
    before := FiniteFamily.right_comp A
    after := FiniteFamily.left_comp A }

end TwistedComplex

end

end OAI.CategoryTheory.DGCat

namespace OAI.CategoryTheory.DGCat.TwistedComplex

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

variable (A : DGCategory)

structure Twist where
  obj : A.Obj
  twist : A.homComplex obj obj
  degree : twist ∈ (A.homComplex obj obj).G step
  maurer_cartan : (A.homComplex obj obj).d twist + (A.comp obj obj obj).e twist twist = 0

namespace Twist
variable (x y z : Twist A)
local notation "C" => A.homComplex

abbrev compLinear (f g h : Twist A) : (C g.obj h.obj) →ₗ[ℂ] (C f.obj g.obj) →ₗ[ℂ] (C f.obj h.obj) :=
  (A.comp f.obj g.obj h.obj).e

def differential : C x.obj y.obj →ₗ[ℂ] C x.obj y.obj :=
 (A.homComplex x.obj y.obj).d + (compLinear A x y y y.twist) -
   ((compLinear A x x y).flip x.twist).comp (C x.obj y.obj).parity

lemma differential_apply (f : C x.obj y.obj) :
 differential A x y f = (A.homComplex x.obj y.obj).d f + compLinear A x y y y.twist f -
   compLinear A x x y ((C x.obj y.obj).parity f) x.twist := rfl

lemma differential_homogeneous {i : Degree} {f : C x.obj y.obj} (h : f ∈ (C x.obj y.obj).G i) :
 differential A x y f = (A.homComplex x.obj y.obj).d f + compLinear A x y y y.twist f -
   (sign ℂ i) • compLinear A x x y f x.twist := by
 rw [differential_apply, (C x.obj y.obj).parity_G h, map_smul (compLinear A x x y),
     LinearMap.smul_apply]

lemma differential_homogeneous' {i : Degree} {f : C x.obj y.obj} (h : f ∈ (C x.obj y.obj).G i) :
 differential A x y f = (A.homComplex x.obj y.obj).d f + (A.comp x.obj y.obj y.obj).e y.twist f -
   (sign ℂ i) • (A.comp x.obj x.obj y.obj).e f x.twist :=
 differential_homogeneous A x y h

lemma differential_degree {i : Degree} {f : C x.obj y.obj} (h : f ∈ (C x.obj y.obj).G i) :
 differential A x y f ∈ (C x.obj y.obj).G (i+step) := by
 rw [differential_homogeneous' A x y h]
 have i' := (A.comp x.obj y.obj y.obj).deg y.degree h
 rw [add_comm step i] at i'
 exact Submodule.sub_mem _ (Submodule.add_mem _ ((C x.obj y.obj).cx.d_mem h) i')
                (Submodule.smul_mem _ _ ((A.comp x.obj x.obj y.obj).deg h x.degree))

set_option maxHeartbeats 500000 in
private lemma differential_sq (f : C x.obj y.obj) :
    differential A x y (differential A x y f) = 0 := by
 induction f using (C x.obj y.obj).cx.toGrading.induction with
 | A f g ih ih' => rw [map_add,map_add,ih,ih',zero_add]
 | H i f h =>
    rw [differential_homogeneous' A x y (differential_degree A x y h),
        differential_homogeneous' A x y h, map_sub, map_add, map_smul,
        (C x.obj y.obj).dd, (A.comp x.obj y.obj y.obj).diff y.degree, (A.comp x.obj x.obj y.obj).diff h]
    simp only [show (C x.obj x.obj).d x.twist = _ from (eq_neg_of_add_eq_zero_left x.maurer_cartan),
        show (C y.obj y.obj).d y.twist = _ from (eq_neg_of_add_eq_zero_left y.maurer_cartan),
      map_neg, LinearMap.neg_apply, map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_add, smul_neg, smul_sub, sign_add, sign_step, mul_neg, mul_one, neg_mul, neg_smul, smul_smul, sign_sq, one_smul, A.assoc']
    abel

def homComplex : Cochain where
 V := C x.obj y.obj
 cx := {
   toGrading := (C x.obj y.obj).cx.toGrading
   d := differential A x y
   d_sq := differential_sq A x y
   d_mem := fun _ _ h => differential_degree A x y h }

protected def comp : Pairing (homComplex A y z) (homComplex A x y) (homComplex A x z) where
  e := (A.comp x.obj y.obj z.obj).e
  deg := (A.comp x.obj y.obj z.obj).deg
  diff i f hf g := by
    change differential A x z ((A.comp x.obj y.obj z.obj).e f g) = (A.comp x.obj y.obj z.obj).e
      (differential A y z f) g + sign ℂ i • (A.comp x.obj y.obj z.obj).e f (differential A x y g)
    change f ∈ (C y.obj z.obj).G i at hf
    induction g using (C x.obj y.obj).cx.toGrading.induction with
    | A g h IH J => simp [map_add,smul_add,IH,J]; abel
    | H j g hj =>
      rw [differential_homogeneous' A x z ((A.comp ..).deg hf hj),
          differential_homogeneous' A y z hf, differential_homogeneous' A x y hj,
          (A.comp ..).diff hf]
      simp only [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply,
                 smul_add, smul_sub, sign_add, smul_smul]
      erw [A.assoc', A.assoc', A.assoc']
      abel

protected lemma d_unit : (homComplex A x x).d (A.unit x.obj) = 0 := by
 change differential A x x _ = 0
 rw [differential_homogeneous' A x x A.unit_deg, A.unit_closed]; simp

end Twist

def twistCategory (A : DGCategory) : DGCategory where
  Obj := Twist A
  homComplex := Twist.homComplex A
  comp := Twist.comp A
  assoc' := A.assoc'
  units := {
    u i := A.unit i.obj
    deg _ := A.unit_deg
    d := Twist.d_unit A
    before i j := A.units.before i.obj j.obj
    after i j := A.units.after i.obj j.obj }

structure TriangularTwist extends Twist (additiveHull A) where

   triangular : ∀ i j : Fin obj.count, i ≤ j → twist (i, j) = 0

/-- Strict twisted-complex envelope of a small k-linear dg category. -/
def hull (A : DGCategory) : DGCategory :=
 let B := additiveHull (shiftClosure A)
 let K := twistCategory B
 { Obj := TriangularTwist (shiftClosure A)
   homComplex x y := K.homComplex x.toTwist y.toTwist
   comp x y z := K.comp x.toTwist y.toTwist z.toTwist
   assoc' := K.assoc'
   units := {
     u x := K.unit x.toTwist
     deg _ := K.unit_deg
     d _x := K.unit_closed _
     before _i _j := K.units.before _ _
     after _i _j := K.units.after _ _ } }

end

end OAI.CategoryTheory.DGCat.TwistedComplex

/-! ## Inclusion and change of base -/

namespace OAI.CategoryTheory.DGCat.TwistedComplex

open OAI.Algebra.BigradedComplex BigradedDG
open scoped BigOperators
noncomputable section

variable (A : DGCategory)

-- Fin 1 inclusions.
namespace additiveHull

abbrev singleton (i : A.Obj) : FiniteFamily A := (show FiniteFamily A from ⟨1, fun _ => i⟩)

def singletonHom (i j : A.Obj) (x : A.homComplex i j) :
    (additiveHull A).homComplex (singleton A i) (singleton A j) := fun _ : Fin 1 × Fin 1 => x

lemma singletonHom_comp (i j k : A.Obj)
    (f : A.homComplex j k) (g : A.homComplex i j) :
  ((additiveHull A).comp ..).e (singletonHom A _ _ f) (singletonHom A _ _ g) =
    singletonHom A _ _ ((A.comp i j k).e f g) := by
  change FiniteFamily.compLinear A _ _ _ _ _ = _
  apply funext; rintro ⟨_, _⟩
  rw (transparency := .default) [FiniteFamily.compLinear_apply]
  change (∑ _ : Fin 1, _) = _
  rw [Fin.sum_univ_one]; rfl

private lemma singletonHom_unit (i) :
 singletonHom A i i (A.unit i) = (additiveHull A).unit (singleton A i) := by
 change _ = FiniteFamily.diagonal A _
 apply funext; rintro ⟨a,b⟩; obtain rfl : b=a:= by exact Subsingleton.elim (α:=Fin 1) _ _
 exact (FiniteFamily.diag_same A (singleton A i) b).symm

def single : DGFunctor A (additiveHull A) where
 obj := singleton A
 map i j := {
   map := {
     toFun x := singletonHom A _ _ x
     map_add' x y := rfl
     map_smul' r x := rfl }
   preservesDegree _ f hf := by
     apply (ProductComplex.bundle_grade _).mpr; intro i; exact hf
   comm _ := rfl }
 map_comp := by
   intro i j k x y
   exact (singletonHom_comp A i j k x y).symm
 map_unit := singletonHom_unit A

end additiveHull

namespace hull

def zeroTwist (x : (additiveHull A).Obj) : Twist (additiveHull A) where
 obj := x; twist := 0; degree := Submodule.zero_mem _
 maurer_cartan := by simp

def ofFamily (x : (additiveHull A).Obj) : TriangularTwist A where
  __ := zeroTwist A x
  triangular _i _j _ := rfl

def ofFamilies : DGFunctor (additiveHull (shiftClosure A)) (hull A) where
 obj x := ofFamily (shiftClosure A) x
 map x y := {
   map := LinearMap.id
   preservesDegree i f h := h
   comm f := by
     change ((additiveHull (shiftClosure A)).homComplex x y).d f =
       Twist.differential (additiveHull (shiftClosure A)) (zeroTwist (shiftClosure A) x) (zeroTwist (shiftClosure A) y) f
     rw (transparency := .default) [Twist.differential_apply];
     change _ = ((additiveHull (shiftClosure A)).homComplex x y).d f +
       ((additiveHull (shiftClosure A)).comp x y y).e (0 : _) f -
       ((additiveHull (shiftClosure A)).comp x x y).e _ (0 : _)
     rw [map_zero, map_zero, LinearMap.zero_apply, add_zero, sub_zero] }
 map_comp _ _ := rfl
 map_unit _ := rfl

def ι : DGFunctor A (hull A) :=
  DGFunctor.comp (ofFamilies A) (DGFunctor.comp (additiveHull.single _) (shiftInclusion _))

end hull

variable {A} {B : DGCategory} (F : DGFunctor A B)

def shiftMap : DGFunctor (shiftClosure A) (shiftClosure B) where
 obj x := ({ obj := F.obj x.obj, degree := x.degree } : ShiftedObj B)
 map x y := {
   map := (F.map x.obj y.obj).map
   preservesDegree i f h := (F.map x.obj y.obj).preservesDegree (i := i-(y.degree-x.degree)) h
   comm f := by
     change (F.map x.obj y.obj).map (sign ℂ y.degree • (A.homComplex x.obj y.obj).d f) = _
     change _ = sign ℂ y.degree • ((B.homComplex (F.obj x.obj) (F.obj y.obj)).d ((F.map _ _).map f))
     rw (transparency := .default) [map_smul, (F.map _ _).comm] }
 map_comp x y := F.map_comp x y
 map_unit i := F.map_unit i.obj

namespace additiveHull

def mapFamily (w : FiniteFamily A) : FiniteFamily B where
 count := w.count
 obj i := F.obj (w.obj i)

def onMatrix (w u : FiniteFamily A) :
    Hom (w.homMatrix A u) ((mapFamily F w).homMatrix B (mapFamily F u)) := {
 map := LinearMap.piMap fun ⟨i, j⟩ => (F.map _ _).map
 preservesDegree {_ f} h := by
   apply (ProductComplex.mem_grade _).mpr; rintro ⟨i, j⟩
   exact (F.map (w.obj j) (u.obj i)).preservesDegree ((ProductComplex.mem_grade _).mp h (i, j))
 comm x := funext fun ⟨i, j⟩ => (F.map (w.obj j) (u.obj i)).comm _ }

lemma onMatrix_apply (w u : FiniteFamily A) (x : w.homMatrix A u) (i j) :
 onMatrix F w u x (i, j) = F.map _ _ (x (i, j)) := rfl

lemma onMatrix_diagonal (w : FiniteFamily A) :
    onMatrix F w w (FiniteFamily.diagonal A w) = FiniteFamily.diagonal B (mapFamily F w) := by
 apply funext; rintro ⟨a, b⟩; rw [onMatrix_apply]
 by_cases h : a = b
 · subst b; rw (transparency := .default) [FiniteFamily.diag_same, FiniteFamily.diag_same, F.map_unit]; rfl
 rw (transparency := .default) [FiniteFamily.diag_ne A w h, FiniteFamily.diag_ne B
     (mapFamily F w) h]
 exact map_zero (F.map _ _).map

end additiveHull

def additiveMap : DGFunctor (additiveHull A) (additiveHull B) where
 obj := additiveHull.mapFamily F
 map := additiveHull.onMatrix F
 map_comp {_ _ _} := by
   intro x y
   apply funext; rintro ⟨a, b⟩
   change additiveHull.onMatrix F _ _ (FiniteFamily.compLinear A _ _ _ x y) (a, b) =
     FiniteFamily.compLinear B _ _ _ _ _ (a, b)
   rw (transparency := .default) [additiveHull.onMatrix_apply, FiniteFamily.compLinear_apply,
       FiniteFamily.compLinear_apply]
   erw [map_sum (F.map _ _).map]; refine Finset.sum_congr rfl ?_
   intro j _; exact F.map_comp _ _
 map_unit := additiveHull.onMatrix_diagonal F

namespace Twist
variable (u v : Twist A)

def map : Twist B where
 obj := F.obj u.obj
 twist := F.map u.obj u.obj u.twist
 degree := (F.map ..).preservesDegree u.degree
 maurer_cartan := by
   rw [← F.map_comp]
   change (B.homComplex (F.obj u.obj) _).cx.d ((F.map _ _).map u.twist) +
     (F.map u.obj u.obj).map _ = _
   rw [← (F.map _ _).comm, ← map_add, u.maurer_cartan, map_zero]

def mapHom :
    Hom ((twistCategory A).homComplex u v) ((twistCategory B).homComplex (map F u) (map F v)) := {
 map := (F.map u.obj v.obj).map
 preservesDegree i f h := (F.map ..).preservesDegree h
 comm f := by
    change (F.map u.obj v.obj).map (differential A u v _) = differential B (map F u) (map F v)
      ((F.map _ _).map f)
    rw (transparency := .default) [Twist.differential_apply, Twist.differential_apply, map_sub,
        map_add, (F.map _ _).comm f]
    refine congrArg₂ (·-·) (congrArg (_+·) (F.map_comp v.twist f)) ?_
    apply Eq.trans (F.map_comp ..)
    apply congrArg (fun p : (B.homComplex (F.obj u.obj) (F.obj v.obj)) => (B.comp _ _ _).e p
        ((F.map _ _).map u.twist))
    exact Cochain.hom_parity (A.homComplex u.obj v.obj) (F.map u.obj v.obj) f
   }

end Twist

def twistMap : DGFunctor (twistCategory A) (twistCategory B) where
 obj := Twist.map F
 map := Twist.mapHom F
 map_unit i := F.map_unit i.obj
 map_comp _x _y := F.map_comp _ _

namespace TriangularTwist

def map (x : TriangularTwist A) : TriangularTwist B where
  toTwist := Twist.map (additiveMap F) x.toTwist
  triangular i j e := by
    change additiveHull.onMatrix F _ _ x.twist (i, j) = _
    rw (transparency := .default) [additiveHull.onMatrix_apply]
    have l : x.twist (i, j) = 0 := x.triangular i j e
    change (F.map _ _).map _ = _
    rw (transparency := .default) [l, map_zero]; rfl

end TriangularTwist

def hullMap : DGFunctor (hull A) (hull B) where
 obj x := TriangularTwist.map (shiftMap F) x
 map x y := Twist.mapHom (additiveMap (shiftMap F)) x.toTwist y.toTwist
 map_comp x y := (twistMap (additiveMap (shiftMap F))).map_comp x y
 map_unit _x := (twistMap (additiveMap (shiftMap F))).map_unit _

def FullyFaithful {A B : DGCategory} (F : DGFunctor A B) : Prop :=
  ∀ a b, Function.Bijective (F.map a b)

theorem fullyFaithful_shiftInclusion : FullyFaithful (shiftInclusion A) :=
  fun a
    b => by change Function.Bijective (_root_.id (α := A.homComplex a b)); exact Function.bijective_id

theorem fullyFaithful_single : FullyFaithful (additiveHull.single A) := by
   intro a b
   refine ⟨fun x y h => congrFun h ((0 : Fin 1), (0 : Fin 1)), ?_⟩
   intro f
   refine ⟨f ((0 : Fin 1), (0 : Fin 1)), funext ?_⟩; rintro ⟨i, j⟩
   fin_cases i; fin_cases j; rfl

theorem fullyFaithful_zeroTwist : FullyFaithful (hull.ofFamilies A) := fun a b => by
   change Function.Bijective (_root_.id (α := _)); apply Function.bijective_id

theorem FullyFaithful.comp {C} {F : DGFunctor A B} {G : DGFunctor B C} (h : FullyFaithful G)
    (i : FullyFaithful F) :
     FullyFaithful (DGFunctor.comp G F) := fun a b => (h _ _).comp (i a b)

theorem fullyFaithful_inclusion : FullyFaithful (hull.ι A) :=
  FullyFaithful.comp (fullyFaithful_zeroTwist) (FullyFaithful.comp (fullyFaithful_single)
      (fullyFaithful_shiftInclusion))

end

end OAI.CategoryTheory.DGCat.TwistedComplex

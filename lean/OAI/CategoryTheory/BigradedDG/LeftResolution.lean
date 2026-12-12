import OAI.CategoryTheory.BigradedDG.Tensor

/-!
Strings of composable arrows define the one-sided bar resolution of a left module. Insertion of a
unit contracts the resolution onto its augmentation.
-/

/-! ## Left module strings -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable {D : Semicategory}
namespace LeftModule
variable (L : LeftModule D)

/-- \[cₙ … c₁ k\], hom-order, last cylinder towards b comes first in tensor order. -/
def T : ℕ → D.Obj → Cochain
  | 0 => L.C
  | n+1 => fun b => tensorSum (fun a => D.homComplex a b) (T n)

def cons (n : ℕ) (a b) : Pairing (D.homComplex a b) (L.T n a) (L.T (n+1) b) :=
  TensorSum.wrap (fun a => D.homComplex a b) _ a

lemma cons_induction {n b} (p : L.T (n+1) b → Prop) (_zero : p 0)
    (_cons : ∀ a x y, p ((L.cons n a b).e x y)) (_add : ∀ x y, p x → p y → p (x+y)) (t) : p t :=
  TensorSum.induction p t _zero _cons _add

variable {W X : Cochain}

def cases {n b} (f : ∀ a, Pairing (D.homComplex a b) (L.T n a) W) : Hom (L.T (n+1) b) W :=
  TensorSum.cases f

@[simp] lemma cases_cons {n b} (f : ∀ a, Pairing (D.homComplex a b) (L.T n a) W) (a y t) :
    L.cases f ((L.cons n a b).e y t) = (f a).e y t := TensorSum.cases_wrap f a y t

def head {n b} {Y : D.Obj → Cochain} (f : ∀ a, Pairing X (D.homComplex a b) (Y a))
    (g : ∀ a, Pairing (Y a) (L.T n a) W) : Pairing X (L.T (n+1) b) W :=
  TensorSum.bind f g

@[simp] lemma head_cons {n b} {Y : D.Obj → Cochain} (f : ∀ a, Pairing X (D.homComplex a b) (Y a))
    (g : ∀ a, Pairing (Y a) (L.T n a) W) (x a y t) :
    (L.head f g).e x ((L.cons n a b).e y t) = (g a).e ((f a).e x y) t :=
  TensorSum.bind_wrap f g x a y t

def TailAction : ∀ n a b, Pairing (D.homComplex a b) (L.T n a) (L.T n b)
  | 0 => L.act
  | n+1 => fun a b => L.head (fun i => D.comp i a b) (fun i => L.cons n i b)

@[simp] lemma act_cons (n) {a b c} (y x k) :
    (L.TailAction (n+1) b c).e y ((L.cons n a b).e x k) =
      (L.cons n a c).e ((D.comp a b c).e y x) k := by rw [TailAction,head_cons]

lemma TailAction_assoc (n) {a b c} (y x k) :
    (L.TailAction n b c).e y ((L.TailAction n a b).e x k) =
    (L.TailAction n a c).e ((D.comp a b c).e y x) k := by
  cases n with
  | zero => exact L.assoc' y x k
  | succ =>
    induction k using L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [act_cons,act_cons,act_cons, D.assoc']

/-- τ([c₁,k])=c₁ k. On longer strings, multiply two cylinders then subtract first cylinder
tensored with τ of the rest. -/
def τ : ∀ n b, Hom (L.T (n+1) b) (L.T n b)
  | 0, b => L.cases (fun a => L.TailAction 0 a b)
  | n+1, b => L.cases (fun a => (L.TailAction (n+1) a b).sub ((L.cons n a b).arg₂ (τ n a)))

lemma τ_zero {a b} (x k) : L.τ 0 b ((L.cons 0 a b).e x k) = (L.TailAction 0 a b).e x k := by
  rw [τ, cases_cons]

lemma τ_cons (n) {a b} (x k) :
    L.τ (n+1) b ((L.cons (n+1) a b).e x k) =
      (L.TailAction (n+1) a b).e x k - (L.cons n a b).e x (L.τ n a k) := by
  rw [τ, cases_cons, Pairing.e_sub, Pairing.e_arg₂]

lemma τ_act (n) {a b} (x k) :
    L.τ n b ((L.TailAction (n+1) a b).e x k) = (L.TailAction n a b).e x (L.τ n a k) := by
  induction k using L.cons_induction with
  | _zero => simp
  | _add => simp [*]
  | _cons =>
    rw [act_cons]
    cases n with
    | zero => rw [τ_zero,τ_zero,TailAction_assoc]
    | succ => rw [τ_cons,τ_cons,map_sub,TailAction_assoc,act_cons]

lemma ττ (n b k) : L.τ n b (L.τ (n+1) b k) = 0 := by
  induction n generalizing b with
  | zero =>
    induction k using L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [τ_cons,CochainMap.map_sub,τ_act,τ_zero, sub_self]
  | succ n ih =>
    induction k using L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [τ_cons,CochainMap.map_sub,τ_act,τ_cons,ih,map_zero,sub_zero,sub_self]

end LeftModule

end

end OAI.CategoryTheory.BigradedDG

/-! ## Resolving the left module by taking the bar with a free head -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

/-- Units where present. -/
structure Semicategory.Units (D : Semicategory) where
  u : ∀ a, D.homComplex a a
  deg : ∀ a, u a ∈ (D.homComplex a a).G 0
  d : ∀ a, (D.homComplex a a).d (u a) = 0
  after : ∀ a b x, (D.comp a b b).e (u b) x = x
  before : ∀ a b x, (D.comp a a b).e x (u a) = x

variable {D : Semicategory}

def LeftModule.Unital (L : LeftModule D) (U : D.Units) := ∀ a k, (L.act a a).e (U.u a) k = k

def RightModule.Unital (R : RightModule D) (U : D.Units) := ∀ a z, (R.act a a).e z (U.u a) = z

namespace LeftModule
variable (L : LeftModule D)
open DoubleComplex

/-- Levels of the left resolution at b. Total shift on n *tail* cylinders. -/
def leftLevels (b : D.Obj) : DoubleComplex where
  lv n := L.T (n+1) b
  bd n := L.τ (n+1) b
  bd_bd n := L.ττ (n+1) b

def action (a b) : Act (D.homComplex a b) (L.leftLevels a) (L.leftLevels b) where
  p n := L.TailAction (n+1) a b
  horz n x y := L.τ_act (n+1) x y

/-- One-sided bar. -/
def resolve : LeftModule D where
  C a := (L.leftLevels a).tot
  act a b := (L.action a b).total
  assoc' := @fun _ _ _ => Act.compose _ _ _ _ (fun n x y z => L.TailAction_assoc (n+1) x y z)

def insert (n a) : L.T (n+1) a →ₗ[ℂ] L.resolve.C a :=
  (L.leftLevels a).inc n

lemma resolve_induction {a} (p : L.resolve.C a → Prop)
    (_zero : p 0) (_inc : ∀ n y, p (L.insert n a y)) (_add : ∀ x y, p x → p y → p (x+y)) (x) :
    p x := (L.leftLevels a).induction p _zero _inc _add x

lemma act_insert {i a b f} (hf : f ∈ (D.homComplex a b).G i) (n y) :
    (L.resolve.act a b).e f (L.insert n a y) =
    braid i n • L.insert n b ((L.TailAction (n+1) a b).e f y) := (L.action a b).use_total hf n y

def augmentation (a) : Hom (L.resolve.C a) (L.C a) :=
  (L.leftLevels a).augment (L.τ 0 a) (L.ττ 0 a)

lemma augmentation_zero (a y) : L.augmentation a (L.insert 0 a y) = L.τ 0 a y :=
  (L.leftLevels a).augment_inc ..

lemma augmentation_plus (n a y) : L.augmentation a (L.insert (n+1) a y) = 0 :=
  (L.leftLevels a).augment_inc ..

lemma augmentation_mod (a b x k) :
    L.augmentation b ((L.resolve.act a b).e x k) =
      (L.act a b).e x (L.augmentation a k) := by
  induction x using (D.homComplex a b).cx.toGrading.induction with
  | A => simp [*]
  | H i x hx =>
    induction k using L.resolve_induction with
    | _zero => simp
    | _add => simp [*]
    | _inc n y =>
      rw [L.act_insert hx, (L.augmentation b).map_smul]
      cases n with
      | zero => erw [L.augmentation_zero, L.τ_act, braid_zero,one_smul,L.augmentation_zero]; rfl
      | succ => rw [augmentation_plus,smul_zero,augmentation_plus,map_zero]

/-! Extra degeneracy at unital categories. -/
variable (u : D.Units)

lemma first_unit (n a y) : (L.TailAction (n+1) a a).e (u.u a) y = y := by
  induction y using L.cons_induction with
  | _zero => simp
  | _add => simp [*]
  | _cons => rw [act_cons,u.after]

lemma unital : L.resolve.Unital u := by
  intro a k
  induction k using L.resolve_induction with
  | _zero => simp
  | _add => simp [*]
  | _inc n y =>
    exact (L.act_insert (u.deg _) n y).trans (by rw [zero_braid, one_smul, L.first_unit])

def insertUnit (n a) : Hom (L.T n a) (L.T (n+1) a) where
  map := (L.cons n a a).e (u.u a)
  preservesDegree i x h := by have e := (L.cons n a a).deg (u.deg a) h; rwa [zero_add] at e
  comm x := by
    rw [(L.cons n a a).diff (u.deg _), sign_zero, u.d]; simp

/-- Extra degeneracy identity. -/
lemma insertUnit_homotopy (n a y) :
    L.τ (n+1) a (L.insertUnit u (n+1) a y) + L.insertUnit u n a (L.τ n a y) = y :=
  (congrArg (· + L.insertUnit u n a (L.τ n a y)) (L.τ_cons n (u.u a) y)).trans
    ((sub_add_cancel ..).trans (L.first_unit u n a y))

def unitSection (a) : Hom (L.C a) (L.resolve.C a) :=
  (L.leftLevels a).base.comp (L.insertUnit u 0 a)

lemma retract (un : L.Unital u) (a x) : L.augmentation a (L.unitSection u a x) = x :=
  (L.augmentation_zero a _).trans ((L.τ_zero (u.u a) x).trans (un a x))

-- Explicit contraction on complementary summand.
def contract (a) : L.resolve.C a →ₗ[ℂ] L.resolve.C a :=
  (L.leftLevels a).caseL (fun n => (L.insert (n+1) a).comp (L.insertUnit u (n+1) a).map)

lemma contract_insert (n a y) :
    L.contract u a (L.insert n a y) = L.insert (n+1) a (L.insertUnit u (n+1) a y) :=
  (L.leftLevels a).caseL_inc _ n y

lemma base_d (a y) :
    (L.resolve.C a).d (L.insert 0 a y) = L.insert 0 a ((L.T 1 a).d y) :=
  (L.leftLevels a).d_base y

lemma succ_d (n a y) :
    (L.resolve.C a).d (L.insert (n+1) a y) =
      L.insert n a (L.τ (n+1) a y) + (-1 : ℂ)^(n+1) • L.insert (n+1) a ((L.T (n+2) a).d y) :=
  (L.leftLevels a).d_succ ..

lemma resolution_homotopy (a t) :
    (L.resolve.C a).d (L.contract u a t) + L.contract u a ((L.resolve.C a).d t) +
      L.unitSection u a (L.augmentation a t) = t := by
  induction t using L.resolve_induction with
  | _zero => simp
  | _add x y hx hy =>
    simp only [map_add, CochainMap.map_add]
    refine Eq.trans ?_ (congrArg₂ HAdd.hAdd hx hy)
    abel
  | _inc n y =>
    have add := congrArg (L.insert n a) (L.insertUnit_homotopy u n a y)
    rw [map_add] at add
    rw [contract_insert, succ_d]
    cases n with
    | zero =>
      rw [base_d, contract_insert, augmentation_zero]
      have q : L.insertUnit u 1 a ((L.T 1 a).d y) = (L.T 2 a).d (L.insertUnit u 1 a y) :=
        (L.insertUnit u 1 a).comm _
      rw [q]
      rw [pow_succ, pow_zero, one_mul, neg_smul, one_smul, add_assoc _ (-_), neg_add_cancel,
          add_zero]
      exact add
    | succ n =>
      rw [succ_d, map_add, map_smul, contract_insert, contract_insert, augmentation_plus,
          CochainMap.map_zero, add_zero,
        (L.insertUnit u (n+2) a).commute_d, pow_succ]
      rw [add_add_add_comm, add, mul_neg, mul_one, neg_smul, neg_add_cancel, add_zero]

theorem quasi_augmentation {u : D.Units} (un : L.Unital u) (a) : (L.augmentation a).QuasiIso := by
  have left : Function.LeftInverse (mapH (L.unitSection u a)) (mapH (L.augmentation a)) := by
    intro x
    obtain ⟨x, h, rfl⟩ := (L.resolve.C _).surj x
    rw [mapH_cl, mapH_cl, Cochain.cl_eq]
    have e := L.resolution_homotopy u a x
    rw [h, map_zero, add_zero, ← eq_sub_iff_add_eq] at e
    use -(L.contract u a x)
    rw [map_neg, neg_eq_iff_eq_neg, neg_sub, e]
  have right : Function.RightInverse (mapH (L.unitSection u a)) (mapH (L.augmentation a)) := by
    intro x
    obtain ⟨x, h, rfl⟩ := (L.C _).surj x
    rw [mapH_cl, mapH_cl]
    exact (L.C _).cl_congr (L.retract u un a x)
  exact (quasi_iff_total _).mpr ⟨left.injective, right.surjective⟩

end LeftModule

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex

noncomputable section

namespace Semicategory

abbrev prod (A B : Semicategory) : Semicategory where
  Obj := A.Obj × B.Obj
  homComplex u v := tensor (A.homComplex u.1 v.1) (B.homComplex u.2 v.2)
  comp a b c := Tensor.pair (A.comp a.1 b.1 c.1) (B.comp a.2 b.2 c.2)
  assoc' z y x := (Tensor.pair_square (fun z y x => (A.assoc' z y x).symm) (fun z y x => (B.assoc' z y x).symm) z y x).symm

lemma comp_product {A B : Semicategory} (a b c : (A.prod B).Obj) {i j d e}
    (hd : d ∈ (B.homComplex b.2 c.2).G i) (he : e ∈ (A.homComplex a.1 b.1).G j) x y :
    ((A.prod B).comp a b c).e ((product _ _).e x d) ((product _ _).e e y) =
      koszulSign i j • (product _ _).e ((A.comp _ _ _).e x e) ((B.comp _ _ _).e d y) :=
  Tensor.pair_eq _ _ hd he x y

def Units.prod {A B : Semicategory} (U : Units A) (V : Units B) : Units (A.prod B) where
  u a := (product (A.homComplex a.1 a.1) (B.homComplex a.2 a.2)).e (U.u _) (V.u _)
  deg a := by
    have h := (product _ _).deg (U.deg a.fst) (V.deg a.snd)
    rw [add_zero] at h; exact h
  d a := (Pairing.deriv_closed _ (U.d _) (V.d _))
  after a b x := by
    induction x using Tensor.ind with
    | hp u v i j hu hv => rw [comp_product _ _ _ (V.deg _) hu, zero_koszulSign, one_smul, U.after, V.after]
    | ha u v h k =>
      erw [map_add]
      exact congrArg₂ (· + ·) h k
  before a b x := by
    induction x using Tensor.ind with
    | hp u v i j hu hv => rw [comp_product _ _ _ hv (U.deg _), koszulSign_zero, one_smul, U.before, V.before]
    | ha u v h k =>
      erw [map_add]
      exact congrArg₂ (· + ·) h k

end Semicategory

end

end OAI.CategoryTheory.BigradedDG

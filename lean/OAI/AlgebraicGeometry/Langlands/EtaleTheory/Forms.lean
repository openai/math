module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.Algebra.Algebra.Defs
import Mathlib.Tactic.Abel

/-!
# Algebraic differential forms by generators and relations

For a ring map `f : R →+* A`, `Forms f` is the total graded ring of Kähler
forms. Use symbols: `sym f a [b₁,...,bₙ] = a d b₁ ⋯ d bₙ`.
Relations are additivity in a and multi derivation in b's (relative to f),
alternating. Thus these are ordinary Kähler exterior powers; using their
standard presentation as definition makes it particularly easy to define the
exterior derivative and check identities.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

variable {R A : Type} [CommRing R] [CommRing A]

namespace Forms

variable (f : R →+* A)

structure Good {M : Type} [AddCommGroup M] (s : A → List A → M) : Prop where
  add : ∀ a b l, s (a+b) l = s a l + s b l
  sum : ∀ a l x y r, s a (l ++ (x+y) :: r) = s a (l ++ x :: r) + s a (l ++ y :: r)
  prod : ∀ a l x y r, s a (l ++ (x*y) :: r) =
    s (a*x) (l ++ y :: r) + s (a*y) (l ++ x :: r)
  const : ∀ a l b r, s a (l ++ f b :: r) = 0
  alt : ∀ a l x r, s a (l ++ x :: x :: r) = 0

abbrev Raw (A : Type) := FreeAbelianGroup (A × List A)

def raw (a : A) (l : List A) : Raw A := FreeAbelianGroup.of (a,l)

def rel : AddSubgroup (Raw A) where
  carrier := {x | ∀ (M : Type) [AddCommGroup M] (g : Raw A →+ M),
    Good f (fun a l => g (raw a l)) → g x = 0}
  add_mem' hx hy := fun M _ g hg => by rw [map_add, hx M g hg, hy M g hg, add_zero]
  zero_mem' := fun _ _ _ _ => map_zero _
  neg_mem' hx := fun M _ g hg => by rw [map_neg, hx M g hg, neg_zero]

end Forms

def Forms (f : R →+* A) := Forms.Raw A ⧸ Forms.rel f

namespace Forms

variable (f : R →+* A)

instance : AddCommGroup (Forms f) := inferInstanceAs (AddCommGroup (_ ⧸ rel f))

def mk : Raw A →+ Forms f := QuotientAddGroup.mk' _

def sym (a : A) (l : List A) : Forms f := mk f (raw a l)

lemma check {x y : Raw A}
    (h : ∀ (M : Type) [AddCommGroup M] (g : Raw A →+ M),
      Good f (fun a l => g (raw a l)) → g x = g y) :
    mk f x = mk f y := by
  rw [← sub_eq_zero, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (show x - y ∈ rel f from fun M _ g hg => by rw [map_sub, h M g hg, sub_self])

lemma good : Good f (sym f) := by
  unfold sym
  constructor
  all_goals
    intros
    first | rw [← map_add] | rw [← map_zero (mk f)]
    apply check
    intro M _ g hg
    first | rw [map_add] | rw [map_zero]
  · apply hg.add
  · apply hg.sum
  · apply hg.prod
  · apply hg.const
  · apply hg.alt

@[simp] lemma sym_zero (l : List A) : sym f 0 l = 0 := by
  simpa using (good f).add 0 0 l

lemma sym_neg (a : A) (l : List A) : sym f (-a) l = -sym f a l := by
  rw [eq_neg_iff_add_eq_zero, ← (good f).add]
  simp

@[elab_as_elim]
lemma induction {P : Forms f → Prop} (x : Forms f)
    (sym : ∀ a l, P (sym f a l)) (add : ∀ x y, P x → P y → P (x+y)) :
    P x := by
  refine QuotientAddGroup.induction_on x (fun z => ?_)
  change P (mk f z)
  induction z using FreeAbelianGroup.induction_on with
  | zero =>
    rw [map_zero, ← sym_zero f []]; apply sym
  | of p => apply sym
  | neg p =>
    rw [map_neg]
    change P (-Forms.sym f p.1 p.2)
    rw [← sym_neg]
    apply sym
  | add z w ih jh =>
    rw [map_add]; exact add _ _ ih jh

variable {M : Type} [AddCommGroup M]

def lift (s : A → List A → M) (h : Good f s) : Forms f →+ M :=
  let g : Raw A →+ M := FreeAbelianGroup.lift (fun p => s p.1 p.2)
  have e : (fun a l => g (raw a l)) = s := by ext a l; simp [g, raw]
  QuotientAddGroup.lift _ g (fun _ hx => hx M g (e.symm ▸ h))

@[simp] lemma lift_sym (s : A → List A → M) (h : Good f s) (a : A) (l : List A) :
    lift f s h (sym f a l) = s a l := FreeAbelianGroup.lift_apply_of _ _

lemma good_of_ext {N : Type} [AddCommGroup N] {ι : Type}
    (s : A → List A → M) (g : ι → M →+ N)
    (hext : ∀ x y : M, (∀ i, g i x = g i y) → x = y)
    (h : ∀ i, Good f (fun a l => g i (s a l))) : Good f s := by
  constructor
  all_goals
    intros
    apply hext
    intro i
    first | rw [map_add] | rw [map_zero]
  · apply (h i).add
  · apply (h i).sum
  · apply (h i).prod
  · apply (h i).const
  · apply (h i).alt

def mulL (a : A) (l : List A) : Forms f →+ Forms f :=
  lift f (fun b r => sym f (a*b) (l ++ r)) (by
    constructor
    · intros; rw [mul_add]; apply (good f).add
    · intros; simp only [← List.append_assoc]; apply (good f).sum
    · intros; simp only [← List.append_assoc, ← mul_assoc]; apply (good f).prod
    · intros; simp only [← List.append_assoc]; apply (good f).const
    · intros; simp only [← List.append_assoc]; apply (good f).alt)

def mulMap : Forms f →+ Forms f →+ Forms f :=
  lift f (mulL f) (by
    apply good_of_ext f _
      (fun p : A × List A => AddMonoidHom.eval (sym f p.1 p.2))
    · intro x y h
      ext z; induction z using induction with
      | sym a l => exact h (a,l)
      | add x y ih jh => rw [map_add, map_add, ih, jh]
    · rintro ⟨a,r⟩
      change Good f (fun b l => mulL f b l (sym f a r))
      simp only [mulL, lift_sym, mul_comm _ a]
      constructor
      · intros; rw [mul_add]; apply (good f).add
      · intros; simp only [List.append_assoc, List.cons_append]; apply (good f).sum
      · intros
        simp only [List.append_assoc, List.cons_append, ← mul_assoc]
        apply (good f).prod
      · intros; simp only [List.append_assoc, List.cons_append]; apply (good f).const
      · intros; simp only [List.append_assoc, List.cons_append]; apply (good f).alt)

instance : Mul (Forms f) := ⟨fun x y => mulMap f x y⟩

lemma sym_mul_sym (a : A) (l : List A) (b : A) (r : List A) :
    sym f a l * sym f b r = sym f (a*b) (l ++ r) := by
  change mulMap f (sym f a l) (sym f b r) = _
  rw [mulMap, lift_sym, mulL, lift_sym]

instance : One (Forms f) := ⟨sym f 1 []⟩

lemma sym_one_nil : sym f 1 [] = 1 := rfl

instance : NonUnitalNonAssocRing (Forms f) where
  left_distrib x y z := map_add (mulMap f x) y z
  right_distrib x y z := map_add ((mulMap f).flip z) x y
  mul_zero x := map_zero (mulMap f x)
  zero_mul x := map_zero ((mulMap f).flip x)

instance : Ring (Forms f) where
  mul_assoc x y z := by
    induction x using induction with
    | add _ _ ih jh => simp only [add_mul, ih, jh]
    | sym =>
      induction y using induction with
      | add _ _ ih jh => simp only [add_mul, mul_add, ih, jh]
      | sym =>
        induction z using induction with
        | add _ _ ih jh => simp only [mul_add, ih, jh]
        | sym => simp only [sym_mul_sym, mul_assoc, List.append_assoc]
  one_mul x := by
    induction x using induction with
    | sym => rw [← sym_one_nil, sym_mul_sym, one_mul]; rfl
    | add _ _ ih jh => rw [mul_add, ih, jh]
  mul_one x := by
    induction x using induction with
    | sym => rw [← sym_one_nil, sym_mul_sym, mul_one, List.append_nil]
    | add _ _ ih jh => rw [add_mul, ih, jh]

/-- Include functions. -/
def C : A →+* Forms f where
  toFun a := sym f a []
  map_zero' := sym_zero f []
  map_add' _ _ := (good f).add ..
  map_one' := rfl
  map_mul' _ _ := (sym_mul_sym f _ [] _ []).symm

lemma C_comm (a : A) (x : Forms f) : C f a * x = x * C f a := by
  change sym f a [] * x = _
  change _ = x * sym f a []
  induction x using induction with
  | add _ _ ih jh => rw [mul_add, add_mul, ih, jh]
  | sym => simp [sym_mul_sym, mul_comm]

instance : Algebra A (Forms f) := (C f).toAlgebra' (C_comm f)

lemma C_mul (a : A) (x : Forms f) : C f a * x = a • x := rfl

lemma smul_sym (a b : A) (l : List A) : a • sym f b l = sym f (a*b) l :=
  sym_mul_sym f a [] b l

lemma sym_nil (a : A) : sym f a [] = C f a := rfl

def D : A →+ Forms f :=
  .mk' (fun a => sym f 1 [a]) fun _ _ => (good f).sum _ [] _ _ []

lemma D_sym (x a : A) (l : List A) : D f x * sym f a l = sym f a (x::l) := by
  change sym f 1 [x] * _ = _
  rw [sym_mul_sym, one_mul]; rfl

lemma D_const (b : R) : D f (f b) = 0 := (good f).const _ [] _ []

lemma D_mul (x y : A) : D f (x*y) = x • D f y + y • D f x := by
  simp [D, smul_sym]
  simpa using (good f).prod 1 [] x y []

lemma D_one : D f 1 = 0 := by simpa using D_const f 1

lemma D_sq (x : A) : D f x * D f x = 0 :=
  (D_sym f x 1 [x]).trans ((good f).alt _ [] x [])

lemma D_skew (x y : A) : D f x * D f y = -(D f y * D f x) := by
  convert D_sq f (x+y) using 0
  rw [eq_neg_iff_add_eq_zero, map_add, add_mul, mul_add, mul_add, D_sq, D_sq,
    zero_add, add_zero]

lemma D_sym_comm (x a : A) (l : List A) :
    D f x * sym f a l = ((-1 : ℤ)^l.length) • (sym f a l * D f x) := by
  induction l with
  | nil => simp [sym_nil, C_comm]
  | cons y l ih =>
    rw [← D_sym, ← mul_assoc, D_skew f x y, neg_mul, mul_assoc, ih,
      mul_smul_comm, mul_assoc]
    simp [pow_succ]

private lemma skew_list (a x y : A) (l r : List A) :
    sym f a (x :: (l ++ y :: r)) = -(sym f a (y :: (l ++ x :: r))) := by
  have h (x y : A) :
      sym f a (x :: (l ++ y :: r)) =
        ((-1 : ℤ)^l.length) •
          (sym f 1 l * (D f x * D f y) * sym f a r) := by
    calc
      _ = (D f x * sym f 1 l) * (D f y * sym f a r) := by
        rw [D_sym, D_sym, sym_mul_sym, one_mul]; rfl
      _ = _ := by rw [D_sym_comm, smul_mul_assoc]; simp only [mul_assoc]
  rw [h, h, D_skew f x y]; simp

def d : Forms f →+ Forms f :=
  lift f (fun a l => sym f 1 (a::l)) (by
    constructor
    · exact fun _ _ _ => (good f).sum _ [] _ _ _
    · exact fun a l _ _ _ => (good f).sum _ (a::l) _ _ _
    · intro a l x y r
      have h (x y : A) := (good f).prod 1 [] a x (l ++ y :: r)
      have h' := (good f).prod 1 (a::l) x y r
      simp only [List.nil_append, List.cons_append, one_mul] at h h'
      rw [h', h, h, skew_list f a x y]
      abel
    · exact fun a l _ _ => (good f).const _ (a::l) _ _
    · exact fun a l _ _ => (good f).alt _ (a::l) _ _)

lemma d_sym (a : A) (l : List A) : d f (sym f a l) = sym f 1 (a::l) :=
  lift_sym ..

lemma d_C (a : A) : d f (C f a) = D f a := d_sym ..

lemma d_d (x : Forms f) : d f (d f x) = 0 := by
  induction x using induction with
  | sym => rw [d_sym, d_sym, ← D_sym, D_one, zero_mul]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, add_zero]

lemma d_D (a : A) : d f (D f a) = 0 := by rw [← d_C, d_d]

lemma d_one : d f 1 = 0 := by simpa [D_one] using d_C f 1

lemma d_sym_mul (a : A) (l : List A) (x : Forms f) :
    d f (sym f a l * x) = d f (sym f a l) * x +
      ((-1 : ℤ)^l.length) • (sym f a l * d f x) := by
  induction x using induction with
  | sym b r =>
    rw [sym_mul_sym, d_sym, d_sym, d_sym, ← D_sym f b 1,
      ← mul_assoc, ← smul_mul_assoc, ← D_sym_comm]
    simpa [D_sym, sym_mul_sym, add_comm] using (good f).prod 1 [] a b (l ++ r)
  | add _ _ ih jh =>
    rw [mul_add, map_add, ih, jh, mul_add, map_add, mul_add, smul_add]
    abel

lemma d_C_mul (a : A) (x : Forms f) :
    d f (C f a * x) = D f a * x + C f a * d f x := by
  simpa [sym_nil, d_C] using d_sym_mul f a [] x

lemma d_smul (a : A) (x : Forms f) :
    d f (a • x) = D f a * x + a • d f x := d_C_mul ..

end Forms
end OAI.AlgebraicGeometry.Langlands.EtaleTheory

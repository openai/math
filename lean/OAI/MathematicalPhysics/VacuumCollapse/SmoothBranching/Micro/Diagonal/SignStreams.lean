module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignEgPath

/-!
# Operator time jets for sign diagonalization

We implement a stream-based differential algebra (multiplication
via the Leibniz rule). It enables constructing the frame
algebraically in time jets of operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Diagonal

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

@[ext] structure Stream (A : Type) where
  term : ℕ → A

namespace Stream
variable {A : Type}
def val (a : Stream A) : A := a.term 0
def d (a : Stream A) : Stream A := ⟨fun i => a.term (i+1)⟩

variable [Ring A]

def const (x : A) : Stream A := ⟨fun i => match i with | 0 => x | _+1 => 0⟩
instance : Zero (Stream A) := ⟨⟨0⟩⟩
instance : One (Stream A) := ⟨const 1⟩
instance : Add (Stream A) := ⟨fun a b => ⟨a.term + b.term⟩⟩
instance : Neg (Stream A) := ⟨fun a => ⟨-a.term⟩⟩
instance : Sub (Stream A) := ⟨fun a b => ⟨a.term - b.term⟩⟩
instance : SMul ℕ (Stream A) := ⟨fun n a => ⟨n • a.term⟩⟩
instance : SMul ℤ (Stream A) := ⟨fun n a => ⟨n • a.term⟩⟩

instance : AddCommGroup (Stream A) := Function.Injective.addCommGroup
  term (fun _ _ => Stream.ext) rfl (fun _ _ => rfl) (fun _ => rfl)
  (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def mul : ℕ → Stream A → Stream A → A
| 0, a, b => a.val * b.val
| n+1, a, b => mul n a.d b + mul n a b.d

instance : Mul (Stream A) := ⟨fun a b => ⟨fun i => mul i a b⟩⟩

variable (a b : Stream A) (x : A)

@[simp] lemma d_zero : d (0 : Stream A) = 0 := rfl
@[simp] lemma d_one : d (1 : Stream A) = 0 := rfl
@[simp] lemma d_const : (const x).d = 0 := rfl
@[simp] lemma d_add : (a+b).d = a.d + b.d := rfl
@[simp] lemma d_neg : (-a).d = -a.d := rfl
@[simp] lemma d_sub : (a-b).d = a.d - b.d := rfl
lemma d_mul : (a*b).d = a.d * b + a * b.d := Stream.ext <| funext fun _ => rfl
@[simp] lemma val_zero : val (0 : Stream A) = 0 := rfl
@[simp] lemma val_one : val (1 : Stream A) = 1 := rfl
@[simp] lemma val_const : (const x).val = x := rfl
@[simp] lemma val_add : (a+b).val = a.val + b.val := rfl
@[simp] lemma val_neg : (-a).val = -a.val := rfl
@[simp] lemma val_sub : (a-b).val = a.val - b.val := rfl
@[simp] lemma val_mul : (a*b).val = a.val * b.val := rfl

omit [Ring A] in
lemma term_zero : a.term 0 = a.val := rfl
omit [Ring A] in
lemma term_succ (i) : a.term (i+1) = a.d.term i := rfl
@[simp] lemma zero_term (i) : (0 : Stream A).term i = 0 := rfl
@[simp] lemma add_term (i) : (a+b).term i = a.term i + b.term i := rfl
@[simp] lemma neg_term (i) : (-a).term i = -a.term i := rfl
@[simp] lemma sub_term (i) : (a-b).term i = a.term i - b.term i := rfl

lemma lm : 0 * a = 0 := by
  ext i
  induction i generalizing a with
  | zero => simp [term_zero]
  | succ i ih => rw [term_succ, term_succ, d_mul, d_zero, add_term, ih, ih]; simp

lemma rm : a * 0 = 0 := by
  ext i
  induction i generalizing a with
  | zero => simp [term_zero]
  | succ i ih => rw [term_succ, term_succ, d_mul, d_zero, add_term, ih, ih]; simp

lemma lad (c : Stream A) : a * (b+c) = a*b+a*c := by
  ext i
  induction i generalizing a b c with
  | zero => simp [term_zero,mul_add]
  | succ i ih =>
    rw [term_succ, term_succ, d_add, d_mul, d_mul, d_mul, d_add, add_term, ih, ih]
    simp only [add_term]; exact add_add_add_comm ..

lemma rad (c : Stream A) : (a+b)*c = a*c+b*c := by
  ext i
  induction i generalizing a b c with
  | zero => simp [term_zero,add_mul]
  | succ i ih =>
    rw [term_succ, term_succ, d_add, d_mul, d_mul, d_mul, d_add, add_term, ih, ih]
    simp only [add_term]; exact add_add_add_comm ..

instance : Ring (Stream A) where
  left_distrib := lad
  right_distrib := rad
  zero_mul := lm
  mul_zero := rm
  one_mul c := by
    ext i
    induction i generalizing c with
    | zero => simp [term_zero]
    | succ i ih => rw [term_succ, term_succ, d_mul, d_one, lm, zero_add, ih]
  mul_one c := by
    ext i
    induction i generalizing c with
    | zero => simp [term_zero]
    | succ i ih => rw [term_succ, term_succ, d_mul, d_one, rm, add_zero, ih]
  mul_assoc v w y := by
    ext i
    induction i generalizing v w y with
    | zero => simp [term_zero, mul_assoc]
    | succ i ih =>
      simp only [term_succ, d_mul, rad, lad, add_term, ih, add_assoc]

def ε : Stream A →+* A where
  toFun := val
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

lemma const_mul_term (i : ℕ) : (const x * a).term i = x * a.term i := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih => simp [term_succ, d_mul, ih]

lemma mul_const_term (i : ℕ) : (a * const x).term i = a.term i * x := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih => simp [term_succ, d_mul, ih]

def ι : A →+* Stream A where
  toFun := const
  map_zero' := by ext (_|_) <;> rfl
  map_add' x y := by ext (_|_) <;> simp [term_zero, term_succ]
  map_one' := rfl
  map_mul' x y := by ext (_|_) <;> simp [term_zero, term_succ, d_mul]

variable [Algebra ℂ A] (z : ℂ)
instance : SMul ℂ (Stream A) := ⟨fun z a => ⟨z • a.term⟩⟩
instance : Algebra ℂ (Stream A) where
  algebraMap := ι.comp (algebraMap ℂ A)
  commutes' z a := by
    change const _ * a = a * const _
    ext i; rw [const_mul_term,mul_const_term,Algebra.commutes]
  smul_def' z a := by
    ext i
    change z • a.term i = (const _ * a).term i
    rw [const_mul_term, Algebra.smul_def]

@[simp] lemma d_smul : (z • a).d = z • a.d := rfl
@[simp] lemma val_smul : (z • a).val = z • a.val := rfl

end Stream

/-! ## Streams of operators

For the diagonalization iteration we use a PDO filtration,
with order charge 1/2 per derivative.
-/

abbrev Op (n : ℕ) (I : Type) := Module.End ℂ (FSeq n I)
scoped instance {n : ℕ} {I : Type} : Ring (Op n I) := inferInstance
scoped instance {n : ℕ} {I : Type} : Algebra ℂ (Op n I) := inferInstance

abbrev S (n : ℕ) (I : Type) := Stream (Op n I)

section
variable {n : ℕ} {I : Type} [Fintype I]

/-- Filtered order, charging 1/2 per derivative. -/
def Loose (b : Budget) (k : ℕ) (m : ℝ) (x : Hy (S n I)) :=
  ∀ j : ℕ, j ≤ k → Ps b (m + j/2) (x.term j)

/-- With first derivative free. -/
structure Firm (b : Budget) (k : ℕ) (m : ℝ) (x : Hy (S n I)) : Prop where
  val : Ps b m x.val
  slope (j : ℕ) (hj : j < k) : Loose b j m x.d

section
open scoped RealArith
variable [QuantAPI] {b : Budget} {k : ℕ} {m r : ℝ} {x y : Hy (S n I)}

namespace Loose

lemma val (h : Loose b k m x) : Ps b m x.val := (h 0 (Nat.zero_le _)).order (by simp)

omit [QuantAPI] in
lemma cut (h : Loose b k m x) {j} (hj : j ≤ k := by omega) : Loose b j m x :=
  fun _ hi => h _ (hi.trans hj)

lemma slope (h : Loose b k m x) (j) (hj : j < k) : Loose b j (m+1/2) x.d :=
  fun i hi => (h (i+1) (by omega)).order (by push_cast; rarith)

lemma glue (h : Ps b m x.val) (h' : ∀ j, j < k → Loose b j (m+1/2) x.d) :
    Loose b k m x := by
  rintro (_|j) hj
  · exact h.order (by simp)
  · exact (h' j hj j (by rfl)).order (by push_cast; rarith)

lemma order (h : Loose b k m x) (hm : m ≤ r := by rarith) : Loose b k r x :=
  fun _ hi => (h _ hi).order (by rarith [hm])

lemma zero : Loose b k m 0 (n := n) (I := I) :=
  fun _ _ => Ps.zero

lemma smul (h : Loose b k m x) (c : ℂ) : Loose b k m (c • x) :=
  fun _ hi => (h _ hi).smul_const c

lemma neg (h : Loose b k m x) : Loose b k m (-x) :=
  fun _ hi => (h _ hi).neg

lemma add (h : Loose b k m x) (g : Loose b k m y) : Loose b k m (x+y) :=
  fun _ hi => (h _ hi).add (g _ hi)

lemma sub (h : Loose b k m x) (g : Loose b k m y) : Loose b k m (x-y) :=
  fun _ hi => (h _ hi).sub (g _ hi)

lemma mul (h : Loose b k m x) (g : Loose b k r y) : Loose b k (m+r) (x*y) := by
  induction k using Nat.strong_induction_on generalizing x y m r with
  | h k ih =>
    apply glue (h.val.comp g.val)
    intro j hj
    simp only [Stream.d_mul]
    exact (ih j hj (h.slope j hj) g.cut).order.add (ih j hj h.cut (g.slope j hj)).order

end Loose
namespace Firm

omit [QuantAPI] in
lemma cut (h : Firm b k m x) {j} (hj : j ≤ k := by omega) : Firm b j m x :=
  ⟨h.val, fun _ hi => h.slope _ (hi.trans_le hj)⟩

lemma order (h : Firm b k m x) (hm : m ≤ r := by rarith) : Firm b k r x :=
  ⟨h.val.order hm, fun _ hi => (h.slope _ hi).order hm⟩

lemma of_flat (h : ∀ j, j ≤ k → Ps b m (x.term j)) : Firm b k m x :=
  ⟨h 0 (by omega), fun _ hj i hi =>
    (h (i+1) (by omega)).order (le_add_of_nonneg_right (by positivity))⟩

lemma drop (h : Firm b k m x) (h' : Ps b r x.val) (hm : m ≤ r + 1/2 := by rarith) :
    Loose b k r x := .glue h' fun _ hi => (h.slope _ hi).order hm

lemma loose (h : Firm b k m x) : Loose b k m x := h.drop h.val

lemma of_loose (h : Loose b k m x) (hm : m+1/2 ≤ r := by rarith) : Firm b k r x :=
  ⟨h.val.order (by rarith [hm]), fun _ hi => (h.slope _ hi).order hm⟩

lemma zero : Firm b k m 0 (n := n) (I := I) := ⟨Ps.zero, fun _ _ => .zero⟩

lemma one : Firm b k 0 1 (n := n) (I := I) := ⟨Ps.id, fun _ _ => .zero⟩

lemma smul (h : Firm b k m x) (c : ℂ) : Firm b k m (c • x) :=
  ⟨h.val.smul_const c, fun _ hi => (h.slope _ hi).smul _⟩

lemma neg (h : Firm b k m x) : Firm b k m (-x) :=
  ⟨h.val.neg, fun _ hi => (h.slope _ hi).neg⟩

lemma add (h : Firm b k m x) (g : Firm b k m y) : Firm b k m (x+y) :=
  ⟨h.val.add g.val, fun _ hi => (h.slope _ hi).add (g.slope _ hi)⟩

lemma sub (h : Firm b k m x) (g : Firm b k m y) : Firm b k m (x-y) :=
  ⟨h.val.sub g.val, fun _ hi => (h.slope _ hi).sub (g.slope _ hi)⟩

lemma mul (h : Firm b k m x) (g : Firm b k r y) : Firm b k (m+r) (x*y) := by
  refine ⟨h.val.comp g.val, fun j hj => ?_⟩
  simp only [Stream.d_mul]
  exact ((h.slope j hj).mul g.loose.cut).add (h.loose.cut.mul (g.slope j hj))

/-- Gain from scalar principal symbol survives streaming:
terms involving a derivative on x already gain, via firmness. -/
lemma comm [DecidableEq I] (h : Firm b k m x) (g : Loose b k r y)
    {a : Hy (PS n → ℂ)}
    (q : Quant b m (1/2) (fun z => a z • 1) x.val true) :
    Loose b k (m+r-1/2) (x*y-y*x) := by
  induction k using Nat.strong_induction_on generalizing y r with
  | h k ih =>
    apply Loose.glue (g.val.comm (a := a) q q)
    intro j hj
    have d : ∀ u v : S n I,
        (u*v - v*u).d = (u.d*v - v*u.d)+(u*v.d - v.d*u) := by
      intro u v; rw [Stream.d_sub, Stream.d_mul, Stream.d_mul]; abel
    simp only [d]
    have hx := h.slope j hj
    exact ((hx.mul g.cut).order.sub (g.cut.mul hx).order).add
      (ih j hj h.cut (g.slope j hj)).order

end Firm
end

/-! ## Honest streams

To see the formal derivative gives actual differentiability along
a path, it suffices to reason algebraically. Bounds ensure one may
differentiate products (infinite matrix sums).
-/

/-- Through depth k; along intervals, entries really differentiate. -/
structure Honest (b : Budget) (T : Hy (Set ℝ)) (k : ℕ) (x : Hy (ℝ → S n I)) : Prop where
  bound : ∃ m, ∀ t : Hy ℝ, Ev (t ∈ T) → Loose b k m (x t)
  cont (i : ℕ) (hi : i ≤ k) : Ev (EntryContinuousOn T (fun t => (x t).term i))
  deriv (i : ℕ) (hi : i < k) (ht : Ev (Convex ℝ T)) :
    Ev (EntryDerivOn T (fun t => (x t).term i) (fun t => (x t).term (i+1)))

namespace Honest
open scoped FilterAll

variable {b : Budget} {T : Hy (Set ℝ)} {k : ℕ} {x y : Hy (ℝ → S n I)}

lemma cut (h : Honest b T k x) {j} (hj : j ≤ k := by omega) :
    Honest b T j x :=
  let ⟨m,hb⟩ := h.bound
  ⟨⟨m,fun _ ht => (hb _ ht).cut hj⟩, fun _ hi => h.cont _ (hi.trans hj),
    fun _ hi => h.deriv _ (hi.trans_le hj)⟩

variable [QuantAPI]

lemma d (h : Honest b T k x) {j} (hj : j < k := by omega) :
    Honest b T j (fun t => (x t).d) :=
  let ⟨_,hb⟩ := h.bound
  ⟨⟨_,fun _ ht => (hb _ ht).slope j hj⟩, fun i _ => h.cont (i+1) (by omega),
    fun i _ => h.deriv (i+1) (by omega)⟩

lemma const {m : ℝ} {A : Hy (Op n I)} (h : Ps b m A) :
    Honest b T k (fun _ => Stream.const A) where
  bound := ⟨m, fun _ _ => Firm.loose ⟨h, fun _ _ => .zero⟩⟩
  cont _ _ := .of_forall (.const _)
  deriv _ _ _ := .of_forall (.const _)

lemma one : Honest b T k (fun _ => 1) (n := n) (I := I) :=
  .const Ps.id

lemma zero : Honest b T k (fun _ => 0) (n := n) (I := I) where
  bound := ⟨0, fun _ _ => .zero⟩
  cont _ _ := .of_forall (.const _)
  deriv _ _ _ := .of_forall (.const _)

lemma add (h : Honest b T k x) (g : Honest b T k y) :
    Honest b T k (fun t => x t + y t) where
  bound :=
    let ⟨m,hb⟩ := h.bound
    let ⟨r,gb⟩ := g.bound
    ⟨max m r, fun _ ht => ((hb _ ht).order (le_max_left ..)).add
      ((gb _ ht).order (le_max_right ..))⟩
  cont i hi := filter_all _ => (¡(h.cont i hi)).add ¡(g.cont i hi)
  deriv i hi ht := filter_all _ => (¡(h.deriv i hi ht)).add ¡(g.deriv i hi ht)

lemma ord (h : Honest b T k x) (i) (hi : i ≤ k) :
    ∃ m, OrdOn b m T (fun t => (x t).term i) :=
  let ⟨_,hb⟩ := h.bound
  ⟨_, fun _ ht => (hb _ ht i hi).ord⟩

lemma mul (h : Honest b T k x) (g : Honest b T k y) :
    Honest b T k (fun t => x t * y t) := by
  induction k using Nat.strong_induction_on generalizing x y with
  | h k ih =>
    obtain ⟨_,oh⟩ := h.ord 0 k.zero_le
    obtain ⟨_,og⟩ := g.ord 0 k.zero_le
    have d (j) (hj : j < k) : Honest b T j (fun t => (x t * y t).d) := by
      simp only [Stream.d_mul]
      exact (ih j hj h.d g.cut).add (ih j hj h.cut g.d)
    constructor
    · obtain ⟨_,hb⟩ := h.bound
      obtain ⟨_,gb⟩ := g.bound
      exact ⟨_, fun _ ht => (hb _ ht).mul (gb _ ht)⟩
    · rintro (_|i) hi
      · exact oh.comp_cont og (h.cont 0 hi) (g.cont 0 hi)
      · exact (d i hi).cont i (by rfl)
    · rintro (_|i) hi ht
      · obtain ⟨_,oh'⟩ := h.ord 1 hi
        obtain ⟨_,og'⟩ := g.ord 1 hi
        exact oh.comp_deriv oh' og og' ht (h.deriv 0 hi ht) (g.deriv 0 hi ht)
      · exact (d (i+1) hi).deriv i (by omega) ht

lemma smul (h : Honest b T k x) (c : ℂ) :
    Honest b T k (fun t => c • x t) := by
  simp only [Algebra.smul_def]
  exact (Honest.const (A := algebraMap ℂ (Op n I) c)
    (m := 0) (by rw [Algebra.algebraMap_eq_smul_one]; exact Ps.id.smul_const _)).mul h

lemma neg (h : Honest b T k x) :
    Honest b T k (fun t => -x t) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma sub (h : Honest b T k x) (g : Honest b T k y) :
    Honest b T k (fun t => x t - y t) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

end Honest

end

/-! ## Two-by-two algebra and changes -/

abbrev Mat (A : Type) := Matrix Bool Bool A

def two {A : Type} (w x y z : A) : Mat A :=
  .of fun i j => if i then (if j then z else y) else (if j then x else w)

section
variable {A : Type} {w x y z : A}

@[simp] lemma ff : two w x y z false false = w := rfl
@[simp] lemma ft : two w x y z false true = x := rfl
@[simp] lemma tf : two w x y z true false = y := rfl
@[simp] lemma tt : two w x y z true true = z := rfl

variable [Ring A]

lemma mul_two (X Y : Mat A) (i j : Bool) :
    (X * Y) i j = X i false * Y false j + X i true * Y true j := by
  rw [Matrix.mul_apply, Fintype.sum_bool, add_comm]

def shear (i : Bool) (x : A) : (Mat A)ˣ where
  val := if i then two 1 0 x 1 else two 1 x 0 1
  inv := if i then two 1 0 (-x) 1 else two 1 (-x) 0 1
  val_inv := by ext j k; cases i <;> cases j <;> cases k <;> simp [mul_two]
  inv_val := by ext j k; cases i <;> cases j <;> cases k <;> simp [mul_two]

def D (X : Mat (Stream A)) : Mat (Stream A) := X.map Stream.d

variable (X Y : Mat (Stream A))

omit [Ring A] in
lemma D_apply (i j) : D X i j = (X i j).d := rfl

lemma D_one : D (A := A) 1 = 0 := by
  ext i j : 1
  rw [D_apply, Matrix.one_apply, Matrix.zero_apply]
  split <;> rfl

lemma D_mul : D (X*Y) = D X * Y + X * D Y := by
  ext i j : 1
  simp only [Matrix.add_apply, mul_two, D_apply, Stream.d_add, Stream.d_mul]
  exact add_add_add_comm ..

variable (s t : (Mat (Stream A))ˣ)

lemma D_inv : D (s⁻¹).val = -((s⁻¹).val * D s.val * (s⁻¹).val) := by
  apply eq_neg_of_add_eq_zero_left
  have h := D_mul (s⁻¹).val s.val
  rw [Units.inv_mul, D_one] at h
  have h' := congrArg (· * (s⁻¹).val) h.symm
  rwa [add_mul, mul_assoc, Units.mul_inv, mul_one, zero_mul] at h'

/-- Signed generator action. -/
def change (s : (Mat (Stream A))ˣ) (X : Mat (Stream A)) : Mat (Stream A) :=
  (D s.val + s.val * X) * (s⁻¹).val

lemma change_one : change 1 X = X := by rw [change, inv_one, Units.val_one, D_one, one_mul, zero_add, mul_one]
lemma change_mul : change (s*t) X = change s (change t X) := by
  unfold change
  rw [Units.val_mul, D_mul, mul_inv_rev, Units.val_mul]
  simp only [add_mul,mul_add,mul_assoc,add_assoc]
  rw [← mul_assoc t.val, Units.mul_inv, one_mul]

end

abbrev G (n : ℕ) (I : Type) := Mat (S n I)
abbrev Change (n : ℕ) (I : Type) := (G n I)ˣ

variable {n : ℕ} {I : Type}

set_option backward.isDefEq.respectTransparency.types false in
noncomputable def flatten : Mat (Op n I) →+* Op n (Bool × I) where
  toFun x := bblock x
  map_zero' := map_zero bblock
  map_one' := by
    apply bentry_ext
    intro i j
    change bentry (bblock (fun i j => (1 : Mat (Op n I)) i j)) i j =
      bentry LinearMap.id i j
    rw [bentry_bblock,bentry_id, Matrix.one_apply]
    cases i <;> cases j <;> simp <;> rfl
  map_add' x y := map_add bblock x y
  map_mul' x y := by
    apply bentry_ext
    intro i j
    change bentry (bblock (fun i j => (x*y) i j)) i j =
      bentry (bblock x ∘ₗ bblock y) i j
    simp only [bentry_comp,bentry_bblock,Matrix.mul_apply]
    rfl

noncomputable def base : G n I →+* Op n (Bool × I) :=
  flatten.comp Stream.ε.mapMatrix

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma bentry_base (X : G n I) (i j) :
    bentry (base X) i j = (X i j).val := congrFun (congrFun (bentry_bblock _) i) j

noncomputable def frame (s : Change n I) : SignFrame n I where
  D := base s.val
  E := base (s⁻¹).val
  Ddot := base (D s.val)
  DE := by
    change base _ * base _ = 1
    rw [← map_mul,Units.mul_inv,map_one]
  ED := by
    change base _ * base _ = 1
    rw [← map_mul,Units.inv_mul,map_one]

lemma frame_Edot (s : Change n I) :
    (frame s).Edot = base (D (s⁻¹).val) := by
  rw [D_inv, mul_assoc, map_neg, map_mul, map_mul]
  rfl

lemma frame_signed (s : Change n I) (X : G n I) :
    (frame s).signed (base X) = base (change s X) := by
  rw [change, map_mul, map_add, map_mul]
  rfl

variable [Fintype I]

def Running (b : Budget) (T : Hy (Set ℝ)) (k : ℕ) (X : Hy (ℝ → G n I)) :=
  ∀ i j, Honest b T k (fun t => X t i j)

structure Acts (b : Budget) (T : Hy (Set ℝ)) (k : ℕ)
    (s : Hy (ℝ → Change n I)) : Prop where
  val : Running b T k (fun t => (s t).val)
  inv : Running b T k (fun t => ((s t)⁻¹).val)

variable {b : Budget} {T : Hy (Set ℝ)} {k : ℕ} {X Y : Hy (ℝ → G n I)}
  {s u : Hy (ℝ → Change n I)}

lemma Running.regular (h : Running b T k X) (hk : 0 < k)
    (hT : Ev (Convex ℝ T)) :
    Ev (EntryDerivOn T (fun t => base (X t)) (fun t => base (D (X t))) ∧
      EntryContinuousOn T (fun t => base (D (X t)))) := by
  have hx : Ev (∀ i j,
      EntryDerivOn T (fun t => bentry (base (X t)) i j)
        (fun t => bentry (base (D (X t))) i j) ∧
      EntryContinuousOn T (fun t => bentry (base (D (X t))) i j)) := by
    simp only [bentry_base, D_apply]
    exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((h i j).deriv 0 hk hT).and ((h i j).cont 1 hk)
  apply hx.mono
  intro _ H
  constructor <;> rintro ⟨l,i,j⟩ ⟨m,s,h⟩
  · simpa only [mat_bentry] using (H i s).1 (l,j) (m,h)
  · simpa only [mat_bentry] using (H i s).2 (l,j) (m,h)

lemma Acts.regular (h : Acts b T k s) (hk : 0 < k)
    (hT : Ev (Convex ℝ T)) : Ev (FrameRegular T (fun t => frame (s t))) := by
  apply ((h.val.regular hk hT).and (h.inv.regular hk hT)).mono
  intro _ H
  refine ⟨H.1.1, H.1.2, ?_, ?_⟩ <;> simp only [frame_Edot]
  exact H.2.1
  exact H.2.2

lemma Running.cut (h : Running b T k X) {j} (hj : j ≤ k := by omega) :
    Running b T j X := fun _ _ => (h _ _).cut hj

lemma Acts.cut (h : Acts b T k s) {j} (hj : j ≤ k := by omega) :
    Acts b T j s := ⟨h.val.cut hj, h.inv.cut hj⟩

lemma Running.two {w x y z : Hy (ℝ → S n I)}
    (hw : Honest b T k w) (hx : Honest b T k x) (hy : Honest b T k y)
    (hz : Honest b T k z) :
    Running b T k (fun t => two (w t) (x t) (y t) (z t)) := by
  rintro (_|_) (_|_)
  exact hw
  exact hx
  exact hy
  exact hz

variable [QuantAPI]

lemma Running.add (h : Running b T k X) (g : Running b T k Y) :
    Running b T k (fun t => X t + Y t) := fun _ _ => (h _ _).add (g _ _)

lemma Running.mul (h : Running b T k X) (g : Running b T k Y) :
    Running b T k (fun t => X t * Y t) := by
  intro i j
  simp only [mul_two]
  exact ((h _ _).mul (g _ _)).add ((h _ _).mul (g _ _))

lemma Running.slope (h : Running b T k X) {j} (hj : j < k := by omega) :
    Running b T j (fun t => D (X t)) := fun _ _ => (h _ _).d hj

lemma Acts.mul (h : Acts b T k s) (g : Acts b T k u) :
    Acts b T k (fun t => s t * u t) :=
  ⟨h.val.mul g.val, g.inv.mul h.inv⟩

lemma Acts.change (h : Acts b T k s) {j} (g : Running b T j X) (hj : j < k := by omega) :
    Running b T j (fun t => change (s t) (X t)) :=
  (h.val.slope.add (h.val.cut.mul g)).mul h.inv.cut

lemma Acts.shear {x : Hy (ℝ → S n I)} (i : Bool) (h : Honest b T k x) :
    Acts b T k (fun t => shear i (x t)) := by
  cases i
  · exact ⟨.two .one h .zero .one, .two .one h.neg .zero .one⟩
  · exact ⟨.two .one .zero h .one, .two .one .zero h.neg .one⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Diagonal

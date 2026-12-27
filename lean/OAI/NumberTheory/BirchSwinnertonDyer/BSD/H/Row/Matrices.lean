module

public import Mathlib.Data.Matrix.Block

/-!
# Families of matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open scoped Classical

variable {I J : Type}

/-- Family of finite alphabets. -/
structure Shape (I : Type) where
  atIdx : I → Type
  [finite (i : I) : Fintype (atIdx i)]

attribute [instance] Shape.finite

instance : CoeFun (Shape I) (fun _ => I → Type) := ⟨Shape.atIdx⟩

namespace Shape

abbrev of (A : I → Type) [∀ i, Fintype (A i)] : Shape I := ⟨A⟩

abbrev const (A : Type) [Fintype A] : Shape I := of fun _ => A

abbrev pull (A : Shape I) (j : J → I) : Shape J := of fun t => A (j t)

instance : Add (Shape I) := ⟨fun A B => of fun i => A i ⊕ B i⟩

instance : Mul (Shape I) := ⟨fun A B => of fun i => A i × B i⟩

instance : Zero (Shape I) := ⟨const Empty⟩
instance : One (Shape I) := ⟨const Unit⟩

def card (A : Shape I) (i : I) := Fintype.card (A i)

@[simp]
theorem card_add (A B : Shape I) (i : I) : (A+B).card i = A.card i + B.card i :=
  Fintype.card_sum

@[simp]
theorem card_mul (A B : Shape I) (i : I) : (A*B).card i = A.card i * B.card i :=
  Fintype.card_prod _ _

instance (i : I) : IsEmpty ((0 : Shape I) i) := inferInstanceAs (IsEmpty Empty)
instance (i : I) : Unique ((1 : Shape I) i) := inferInstanceAs (Unique Unit)

end Shape

variable {A B C D : Shape I} {R : Type}

/-- Family of matrices. Column convention. -/
def Mat (A B : Shape I) (R : Type) := ∀ i, Matrix (A i) (B i) R


namespace Mat

/-- Constructor. -/
abbrev of (f : ∀ i, Matrix (A i) (B i) R) : Mat A B R := f

@[ext] theorem ext {x y : Mat A B R}
    (e : ∀ i a b, x i a b = y i a b) : x = y :=
  funext fun i => Matrix.ext (e i)

def tr (x : Mat A B R) : Mat B A R := fun i => (x i).transpose

@[simp] theorem tr_apply (x : Mat A B R) (i) (a b) :
    x.tr i b a = x i a b := rfl

@[simp] theorem tr_tr (x : Mat A B R) : x.tr.tr = x := rfl

section

variable [CommRing R]

instance : AddCommGroup (Mat A B R) := by unfold Mat; infer_instance

@[simp] theorem zero_apply (i) : (0 : Mat A B R) i = 0 := rfl

@[simp] theorem add_apply (x y : Mat A B R) (i) :
    (x + y) i = x i + y i := rfl

@[simp] theorem neg_apply (x : Mat A B R) (i) :
    (-x) i = -(x i) := rfl

@[simp] theorem sub_apply (x y : Mat A B R) (i) :
    (x - y) i = x i - y i := rfl

instance : SMul (I → R) (Mat A B R) :=
  ⟨fun r x i => r i • x i⟩

@[simp] theorem smul_apply (r : I → R) (x : Mat A B R) (i) :
    (r • x) i = r i • x i := rfl

instance : Module (I → R) (Mat A B R) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

instance : One (Mat A A R) := ⟨fun _ => 1⟩

@[simp] theorem one_apply (i) : (1 : Mat A A R) i = 1 := rfl

def mm (x : Mat A B R) (y : Mat B C R) : Mat A C R := fun i => x i * y i

scoped[OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row] infixr:73 " ◆ " => Mat.mm


@[simp] theorem mm_apply (x : Mat A B R) (y : Mat B C R) (i) :
    (x ◆ y) i = x i * y i := rfl

@[simp] theorem zero_mm (C : Shape I) (x : Mat A B R) :
    (0 : Mat C A R) ◆ x = 0 := by funext i; simp

@[simp] theorem mm_zero (x : Mat A B R) (C : Shape I) :
    x ◆ (0 : Mat B C R) = 0 := by funext i; simp

@[simp] theorem one_mm (x : Mat A B R) :
    (1 : Mat A A R) ◆ x = x := by funext i; simp

@[simp] theorem mm_one (x : Mat A B R) :
    x ◆ (1 : Mat B B R) = x := by funext i; simp

@[simp] theorem mm_assoc (x : Mat A B R) (y : Mat B C R) (z : Mat C D R) :
    (x ◆ y) ◆ z = x ◆ y ◆ z := by funext i; simp [Matrix.mul_assoc]

@[simp] theorem add_mm (x y : Mat A B R) (z : Mat B C R) :
    (x + y) ◆ z = x ◆ z + y ◆ z := by funext i; simp [Matrix.add_mul]

@[simp] theorem mm_add (x : Mat A B R) (y z : Mat B C R) :
    x ◆ (y + z) = x ◆ y + x ◆ z := by funext i; simp [Matrix.mul_add]

@[simp] theorem sub_mm (x y : Mat A B R) (z : Mat B C R) :
    (x - y) ◆ z = x ◆ z - y ◆ z := by funext i; simp [Matrix.sub_mul]

@[simp] theorem mm_sub (x : Mat A B R) (y z : Mat B C R) :
    x ◆ (y - z) = x ◆ y - x ◆ z := by funext i; simp [Matrix.mul_sub]

@[simp] theorem smul_mm (r : I → R) (x : Mat A B R) (y : Mat B C R) :
    (r • x) ◆ y = r • (x ◆ y) := by funext i; simp

@[simp] theorem mm_smul (r : I → R) (x : Mat A B R) (y : Mat B C R) :
    x ◆ (r • y) = r • (x ◆ y) := by funext i; simp

@[simp] theorem neg_mm (x : Mat A B R) (y : Mat B C R) :
    (-x) ◆ y = -(x ◆ y) := by funext i; simp

@[simp] theorem mm_neg (x : Mat A B R) (y : Mat B C R) :
    x ◆ (-y) = -(x ◆ y) := by funext i; simp


@[simp] theorem tr_zero : (0 : Mat A B R).tr = 0 := rfl
@[simp] theorem tr_one : (1 : Mat A A R).tr = 1 := by funext i; simp [tr]
@[simp] theorem tr_neg (x : Mat A B R) : (-x).tr = -x.tr := rfl
@[simp] theorem tr_add (x y : Mat A B R) : (x+y).tr = x.tr + y.tr := rfl
@[simp] theorem tr_sub (x y : Mat A B R) : (x-y).tr = x.tr - y.tr := rfl
@[simp] theorem tr_smul (r : I → R) (x : Mat A B R) : (r • x).tr = r • x.tr := rfl

@[simp] theorem tr_mm (x : Mat A B R) (y : Mat B C R) :
    (x ◆ y).tr = y.tr ◆ x.tr := by funext i; simp [tr]

/-- Linearization of a function of labels. -/
def graph (R) [CommRing R] (f : ∀ i, B i → A i) : Mat A B R :=
  fun i => Matrix.of fun a b => if f i b = a then 1 else 0

@[simp] theorem mm_graph_apply (f : ∀ i, C i → B i) (i) {U : Type} (x : Matrix U (B i) R) (a c) :
    (x * graph R f i) a c = x a (f i c) := by simp [Matrix.mul_apply, graph]

@[simp] theorem tr_graph_mm_apply (f : ∀ i, A i → B i) (i) {U : Type} (x : Matrix (B i) U R) (a c) :
    ((graph R f).tr i * x) a c = x (f i a) c := by simp [Matrix.mul_apply, tr, graph]

@[simp] theorem graph_id : (graph R (fun _ a => a) : Mat A A R) = 1 := by
  ext; simp [graph, Matrix.one_apply, eq_comm]


theorem graph_comp (f : ∀ i, B i → A i) (g : ∀ i, C i → B i) :
    graph R f ◆ graph R g = graph R (fun i b => f i (g i b)) := by ext; simp; rfl


end
end Mat

/-- Equivalence of labels -/
def Reindex (A B : Shape I) := ∀ i, A i ≃ B i

namespace Reindex

def refl (A : Shape I) : Reindex A A := fun _ => Equiv.refl _

def symm (e : Reindex A B) : Reindex B A := fun i => (e i).symm

def trans (e : Reindex A B) (f : Reindex B C) : Reindex A C :=
  fun i => (e i).trans (f i)

@[simp] theorem refl_apply (i a) : refl A i a = a := rfl

@[simp] theorem symm_symm (e : Reindex A B) : e.symm.symm = e := rfl

@[simp] theorem symm_apply (e : Reindex A B) (i) : e.symm i = (e i).symm := rfl

@[simp] theorem trans_apply (e : Reindex A B) (f : Reindex B C) (i) :
    e.trans f i = (e i).trans (f i) := rfl

theorem of_card_eq (h : ∀ i, A.card i = B.card i) : Nonempty (Reindex A B) :=
  ⟨fun i => Fintype.equivOfCardEq (h i)⟩

theorem card_eq (e : Reindex A B) (i) : A.card i = B.card i := Fintype.card_congr (e i)

def pull (e : Reindex A B) (σ : J → I) : Reindex (A.pull σ) (B.pull σ) := fun j => e (σ j)

def mat (e : Reindex A B) (R) [CommRing R] : Mat B A R := .graph R (fun i => e i)


variable [CommRing R]

@[simp] theorem mat_refl : (refl A).mat R = 1 := Mat.graph_id

@[simp] theorem mat_trans (e : Reindex A B) (f : Reindex B C) :
    (e.trans f).mat R = f.mat R ◆ e.mat R := by unfold mat; rw [Mat.graph_comp]; rfl

theorem mat_apply (e : Reindex A B) (i b a) :
    e.mat R i b a = if e i a = b then 1 else 0 := rfl

@[simp] theorem mm_mat_apply (e : Reindex A B) (i)
    {U : Type} (x : Matrix U (B i) R) (c a) :
    (x * e.mat R i) c a = x c (e i a) := Mat.mm_graph_apply ..

@[simp] theorem tr_mat (e : Reindex A B) :
    (e.mat R).tr = e.symm.mat R := by
  ext i a b; simp only [Mat.tr_apply, mat_apply, symm_apply, Equiv.symm_apply_eq]; simp [eq_comm]

@[simp] theorem mat_mm_apply (e : Reindex A B) (i)
    {U : Type} (x : Matrix (A i) U R) (b c) :
    (e.mat R i * x) b c = x ((e i).symm b) c := by
  rw [← Mat.tr_tr (e.mat R), tr_mat]
  exact Mat.tr_graph_mm_apply ..

@[simp] theorem sx (e : Reindex A B) :
    e.symm.mat R ◆ e.mat R = 1 := by
  rw [← mat_trans]
  have he : e.trans e.symm = refl A := by funext i; ext; simp
  simp [he]

@[simp] theorem xs (e : Reindex A B) :
    e.mat R ◆ e.symm.mat R = 1 := sx e.symm

@[simp] theorem sx_assoc (e : Reindex A B) (x : Mat A C R) :
    e.symm.mat R ◆ e.mat R ◆ x = x := by rw [← Mat.mm_assoc]; simp


@[simp] theorem xs_assoc (e : Reindex A B) (x : Mat B C R) :
    e.mat R ◆ e.symm.mat R ◆ x = x := sx_assoc e.symm x

end Reindex

namespace Mat

variable [CommRing R]

/-- Kronecker product -/
def kron (x : Mat A B R) (y : Mat C D R) : Mat (A*C) (B*D) R :=
  fun i => Matrix.of fun a b => x i a.1 b.1 * y i a.2 b.2

scoped[OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row] infixr:75 " ⍟ " => Mat.kron

@[simp] theorem kron_apply (x : Mat A B R) (y : Mat C D R) (i a b) :
    (x ⍟ y) i a b = x i a.1 b.1 * y i a.2 b.2 := rfl

theorem kron_mm {E F : Shape I} (x : Mat A B R) (y : Mat C D R)
    (z : Mat B E R) (w : Mat D F R) :
    x ⍟ y ◆ z ⍟ w = (x ◆ z) ⍟ (y ◆ w) := by
  ext i ac ef
  simp only [mm_apply, kron_apply, Matrix.mul_apply]
  change ∑ bd : B i × D i, _ = _
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => mul_mul_mul_comm ..

theorem kron_graph (f : ∀ i, B i → A i) (g : ∀ i, D i → C i) :
    graph R f ⍟ graph R g = graph R (A:=A*C) (B:=B*D) (fun i b => (f i b.1, g i b.2)) := by
  ext i a b
  rcases a with ⟨a,c⟩
  simp [graph, ← ite_and]
  congr 1
  change _ = ((f i b.1, g i b.2) = (a,c))
  simp [and_comm]

@[simp] theorem tr_kron (x : Mat A B R) (y : Mat C D R) :
    (x ⍟ y).tr = x.tr ⍟ y.tr := rfl

@[simp] theorem kron_one : (1 : Mat A A R) ⍟ (1 : Mat B B R) = 1 := by
  rw [← graph_id, ← graph_id (A := B), kron_graph]
  exact graph_id

@[simp] theorem zero_kron (y : Mat C D R) :
    (0 : Mat A B R) ⍟ y = 0 := by ext; simp

@[simp] theorem kron_zero (y : Mat C D R) :
    y ⍟ (0 : Mat A B R) = 0 := by ext; simp

@[simp] theorem neg_kron (x : Mat A B R) (y : Mat C D R) :
    (-x) ⍟ y = -(x ⍟ y) := by ext; simp

@[simp] theorem kron_neg (x : Mat A B R) (y : Mat C D R) :
    y ⍟ (-x) = -(y ⍟ x) := by ext; simp

@[simp] theorem smul_kron (r : I → R) (x : Mat A B R) (y : Mat C D R) :
    (r • x) ⍟ y = r • (x ⍟ y) := by ext; simp [mul_assoc]

@[simp] theorem kron_smul (r : I → R) (x : Mat A B R) (y : Mat C D R) :
    y ⍟ (r • x) = r • (y ⍟ x) := by ext; simp [mul_left_comm]

@[simp] theorem add_kron (x x' : Mat A B R) (y : Mat C D R) :
    (x+x') ⍟ y = x ⍟ y + x' ⍟ y := by ext; simp [add_mul]

@[simp] theorem kron_add (x x' : Mat A B R) (y : Mat C D R) :
    y ⍟ (x+x') = y ⍟ x + y ⍟ x' := by ext; simp [mul_add]

@[simp] theorem sub_kron (x x' : Mat A B R) (y : Mat C D R) :
    (x-x') ⍟ y = x ⍟ y - x' ⍟ y := by ext; simp [sub_mul]

@[simp] theorem kron_sub (x x' : Mat A B R) (y : Mat C D R) :
    y ⍟ (x-x') = y ⍟ x - y ⍟ x' := by ext; simp [mul_sub]


end Mat

namespace Reindex

def mul (e : Reindex A B) (f : Reindex C D) : Reindex (A*C) (B*D) :=
  fun i => Equiv.prodCongr (e i) (f i)

def assoc (A B C : Shape I) : Reindex (A*B*C) (A*(B*C)) :=
  fun _ => Equiv.prodAssoc _ _ _

def swap (A B : Shape I) : Reindex (A*B) (B*A) :=
  fun _ => Equiv.prodComm _ _

def unitL (A : Shape I) : Reindex (1*A) A := fun _ => Equiv.punitProd _
def unitR (A : Shape I) : Reindex (A*1) A := fun _ => Equiv.prodPUnit _

variable [CommRing R]

@[simp] theorem mat_mul (e : Reindex A B) (f : Reindex C D) :
    (e.mul f).mat R = e.mat R ⍟ f.mat R := (Mat.kron_graph ..).symm

theorem assoc_nat {E F : Shape I} (x : Mat A B R) (y : Mat C D R) (z : Mat E F R) :
    (assoc _ _ _).mat R ◆ (x ⍟ y) ⍟ z = x ⍟ y ⍟ z ◆ (assoc _ _ _).mat R := by
  ext i a b; simp
  exact mul_assoc ..

theorem swap_nat (x : Mat A B R) (y : Mat C D R) :
    (swap _ _).mat R ◆ x ⍟ y = y ⍟ x ◆ (swap _ _).mat R := by
  ext; simp
  exact mul_comm ..

theorem unitL_nat (x : Mat A B R) :
    (unitL A).mat R ◆ (1 : Mat 1 1 R) ⍟ x = x ◆ (unitL B).mat R := by
  ext; simp [Matrix.one_apply]
  rw [_root_.ite_eq_left (Subsingleton.elim ..)]; rfl

theorem unitR_nat (x : Mat A B R) :
    (unitR A).mat R ◆ x ⍟ (1 : Mat 1 1 R) = x ◆ (unitR B).mat R := by
  ext; simp [Matrix.one_apply]
  rw [_root_.ite_eq_left (Subsingleton.elim ..)]; rfl

end Reindex


namespace Mat

variable (σ : J → I)

def pull (x : Mat A B R) : Mat (A.pull σ) (B.pull σ) R := fun j => x (σ j)

@[simp] theorem pull_apply (x : Mat A B R) (j) :
    x.pull σ j = x (σ j) := rfl

variable [CommRing R]

@[simp] theorem pull_one : (1 : Mat A A R).pull σ = 1 := rfl
@[simp] theorem pull_zero : (0 : Mat A B R).pull σ = 0 := rfl
@[simp] theorem pull_mm (x : Mat A B R) (y : Mat B C R) :
    (x ◆ y).pull σ = x.pull σ ◆ y.pull σ := rfl
omit [CommRing R] in
@[simp] theorem pull_tr (x : Mat A B R) :
    x.tr.pull σ = (x.pull σ).tr := rfl
@[simp] theorem pull_kron (x : Mat A B R) (y : Mat C D R) :
    (x ⍟ y).pull σ = x.pull σ ⍟ y.pull σ := rfl

variable {S : Type} [CommRing S] (f : R →+* S)

def map : Mat A B R →+ Mat A B S where
  toFun x i := (x i).map f
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem map_apply (x : Mat A B R) (i a b) :
    map f x i a b = f (x i a b) := rfl

@[simp] theorem map_mm (x : Mat A B R) (y : Mat B C R) :
    map f (x ◆ y) = map f x ◆ map f y := by ext; simp [Matrix.mul_apply]

@[simp] theorem map_one : map f (1 : Mat A A R) = 1 := by
  ext; simp [Matrix.one_apply, apply_ite f]


@[simp] theorem map_tr (x : Mat A B R) :
    map f x.tr = (map f x).tr := rfl

@[simp] theorem map_kron (x : Mat A B R) (y : Mat C D R) :
    map f (x ⍟ y) = map f x ⍟ map f y := by ext; simp

@[simp] theorem map_graph (g : ∀ i, B i → A i) :
    map f (graph R g) = graph S g := by
  ext; simp [graph, apply_ite f]

@[simp] theorem map_mat (e : Reindex A B) :
    map f (e.mat R) = e.mat S := map_graph ..

end Mat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

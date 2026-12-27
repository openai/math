module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import Mathlib.LinearAlgebra.Matrix.Kronecker


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped Kronecker

namespace BSD.P4
open P2 SharedCat

variable {I J K : Type} {x y z u v : Wrd I}

inductive WKey (I : Type) where
  | glob
  | edge (i j : I) (e : Cut Seam)
  | pin (i : I) (v : Place ℚ) (s : Cut ℝ)

@[ext] structure WAtom (x y : Wrd I) where
  key : WKey I
  fee : List (I × Pole × Leg)
  mat (p : Nat.Primes) : GQ → Matrix y.ι x.ι ℤ_[p]

inductive WOp : Wrd I → Wrd I → Type where
  | atom {x y : Wrd I} (a : WAtom x y) : WOp x y
  | id (x : Wrd I) : WOp x x
  | comp {x y z : Wrd I} (f : WOp x y) (g : WOp y z) : WOp x z

structure WArrow (I : Type) where
  src : Wrd I
  tgt : Wrd I
  op : WOp src tgt

@[instance_reducible] def WOp.box (f : WOp x y) : WArrow I := ⟨x, y, f⟩

namespace WKey

def label : WKey I → (I → GQ) → GQ
  | glob, _ => 1
  | edge i j _, g => g i / g j
  | pin i _ _, g => g i

def reaxis (σ : I → J) : WKey I → WKey J
  | glob => glob
  | edge i j e => edge (σ i) (σ j) e
  | pin i v s => pin (σ i) v s

@[simp] lemma label_reaxis (σ : I → J) (k : WKey I) (g : J → GQ) :
    (k.reaxis σ).label g = k.label (g ∘ σ) := by
  cases k <;> rfl

variable (i j : I) (e : Cut Seam) (v : Place ℚ) (s : Cut ℝ)
variable (g : I → GQ) (σ : I → J)

@[simp] lemma label_glob : glob.label g = 1 := rfl
@[simp] lemma label_edge : (edge i j e).label g = g i / g j := rfl
@[simp] lemma label_pin : (pin i v s).label g = g i := rfl

@[simp] lemma reaxis_glob : glob.reaxis σ = glob := rfl
@[simp] lemma reaxis_edge : (edge i j e).reaxis σ = edge (σ i) (σ j) e := rfl
@[simp] lemma reaxis_pin : (pin i v s).reaxis σ = pin (σ i) v s := rfl

end WKey

namespace WAtom

@[simps]
def reaxis (a : WAtom x y) (σ : I → J) : WAtom (x.reaxis σ) (y.reaxis σ) where
  key := a.key.reaxis σ
  fee := a.fee.map (Prod.map σ id)
  mat := a.mat

@[simps]
def left (a : WAtom x y) (z : Wrd I) : WAtom (z * x) (z * y) where
  key := a.key
  fee := a.fee
  mat p g := (1 : Matrix z.ι z.ι ℤ_[p]) ⊗ₖ a.mat p g

@[simps]
def right (a : WAtom x y) (z : Wrd I) : WAtom (x * z) (y * z) where
  key := a.key
  fee := a.fee
  mat p g := a.mat p g ⊗ₖ (1 : Matrix z.ι z.ι ℤ_[p])

end WAtom

namespace WOp

def keys (f : WOp x y) : List (WKey I) :=
  WOp.rec (motive := fun _ _ _ => _) (fun a => [a.key]) (fun _ => []) (fun _ _ => (· ++ ·)) f

def fee (f : WOp x y) : List (I × Pole × Leg) :=
  WOp.rec (motive := fun _ _ _ => _) (fun a => a.fee) (fun _ => []) (fun _ _ => (· ++ ·)) f

def mat (f : WOp x y) (p : Nat.Primes) (g : I → GQ) : Matrix y.ι x.ι ℤ_[p] :=
  WOp.rec (motive := fun x y _ => Matrix y.ι x.ι ℤ_[p])
    (fun a => a.mat p (a.key.label g)) (fun _ => 1) (fun _ _ m n => n * m) f

def All (P : ∀ {x y : Wrd I}, WAtom x y → Prop) (f : WOp x y) : Prop :=
  WOp.rec (motive := fun _ _ _ => Prop) (fun a => P a) (fun _ => True) (fun _ _ => And) f

def reaxis (f : WOp x y) (σ : I → J) : WOp (x.reaxis σ) (y.reaxis σ) :=
  WOp.rec (motive := fun x y _ => WOp (x.reaxis σ) (y.reaxis σ))
    (fun a => .atom (a.reaxis σ)) (fun _ => .id _) (fun _ _ => comp) f

def left (f : WOp x y) (z : Wrd I) : WOp (z * x) (z * y) :=
  WOp.rec (motive := fun x y _ => WOp (z * x) (z * y))
    (fun a => .atom (a.left z)) (fun _ => .id _) (fun _ _ => comp) f

def right (f : WOp x y) (z : Wrd I) : WOp (x * z) (y * z) :=
  WOp.rec (motive := fun x y _ => WOp (x * z) (y * z))
    (fun a => .atom (a.right z)) (fun _ => .id _) (fun _ _ => comp) f

def tensor (f : WOp x y) (g : WOp u v) : WOp (x * u) (y * v) :=
  (f.right _).comp (g.left _)

variable (P Q : ∀ {x y : Wrd I}, WAtom x y → Prop)
variable (a : WAtom x y) (f : WOp x y) (g : WOp y z)
variable (p : Nat.Primes) (h : I → GQ) (σ : I → J) (w : Wrd I)

@[simp] lemma keys_atom : (atom a).keys = [a.key] := rfl
@[simp] lemma keys_id (x : Wrd I) : (id x).keys = [] := rfl
@[simp] lemma keys_comp : (f.comp g).keys = f.keys ++ g.keys := rfl

@[simp] lemma fee_atom : (atom a).fee = a.fee := rfl
@[simp] lemma fee_id (x : Wrd I) : (id x).fee = [] := rfl
@[simp] lemma fee_comp : (f.comp g).fee = f.fee ++ g.fee := rfl

@[simp] lemma mat_atom : (atom a).mat p h = a.mat p (a.key.label h) := rfl
@[simp] lemma mat_id (x : Wrd I) : (id x).mat p h = 1 := rfl
@[simp] lemma mat_comp : (f.comp g).mat p h = g.mat p h * f.mat p h := rfl

@[simp] lemma all_atom : (atom a).All P ↔ P a := Iff.rfl
@[simp] lemma all_id (x : Wrd I) : (id x).All P := trivial
@[simp] lemma all_comp : (f.comp g).All P ↔ f.All P ∧ g.All P := Iff.rfl

@[simp] lemma reaxis_atom : (atom a).reaxis σ = atom (a.reaxis σ) := rfl
@[simp] lemma reaxis_id (x : Wrd I) : (id x).reaxis σ = id _ := rfl
@[simp] lemma reaxis_comp : (f.comp g).reaxis σ = (f.reaxis σ).comp (g.reaxis σ) := rfl

@[simp] lemma left_atom : (atom a).left w = atom (a.left w) := rfl
@[simp] lemma left_id (x : Wrd I) : (id x).left w = id _ := rfl
@[simp] lemma left_comp : (f.comp g).left w = (f.left w).comp (g.left w) := rfl

@[simp] lemma right_atom : (atom a).right w = atom (a.right w) := rfl
@[simp] lemma right_id (x : Wrd I) : (id x).right w = id _ := rfl
@[simp] lemma right_comp : (f.comp g).right w = (f.right w).comp (g.right w) := rfl

lemma All.imp {P Q : ∀ {x y : Wrd I}, WAtom x y → Prop} {f : WOp x y}
    (hf : f.All P) (hp : ∀ {x y : Wrd I} (a : WAtom x y), P a → Q a) : f.All Q := by
  induction f with
  | atom a => exact hp a hf
  | id => trivial
  | comp f g if_ ig =>
    rw [all_comp] at hf ⊢
    exact ⟨if_ hf.1, ig hf.2⟩

lemma all_and :
    f.All (fun a => P a ∧ Q a) ↔ f.All P ∧ f.All Q := by
  induction f <;> simp_all
  tauto

lemma all_keys (R : WKey I → Prop) :
    f.All (fun a => R a.key) ↔ ∀ k ∈ f.keys, R k := by
  induction f <;> simp_all [or_imp, forall_and]

lemma all_fee (R : I × Pole × Leg → Prop) :
    f.All (fun a => ∀ c ∈ a.fee, R c) ↔ ∀ c ∈ f.fee, R c := by
  induction f <;> simp_all [or_imp, forall_and]

@[simp] lemma keys_reaxis :
    (f.reaxis σ).keys = f.keys.map (WKey.reaxis σ) := by
  induction f <;> simp_all

@[simp] lemma fee_reaxis :
    (f.reaxis σ).fee = f.fee.map (Prod.map σ _root_.id) := by
  induction f <;> simp_all

@[simp] lemma mat_reaxis (g : J → GQ) :
    (f.reaxis σ).mat p g = f.mat p (g ∘ σ) := by
  induction f <;> simp_all

@[simp] lemma all_reaxis (P : ∀ {x y : Wrd J}, WAtom x y → Prop) :
    (f.reaxis σ).All P ↔ f.All (fun a => P (a.reaxis σ)) := by
  induction f <;> simp_all

@[simp] lemma keys_left : (f.left w).keys = f.keys := by induction f <;> simp_all
@[simp] lemma fee_left : (f.left w).fee = f.fee := by induction f <;> simp_all

@[simp] lemma all_left :
    (f.left w).All P ↔ f.All (fun a => P (a.left w)) := by induction f <;> simp_all

@[simp] lemma mat_left :
    (f.left w).mat p h = (1 : Matrix w.ι w.ι ℤ_[p]) ⊗ₖ f.mat p h := by
  induction f with
  | atom => rfl
  | id =>
    rw [left_id, mat_id, mat_id]
    exact Matrix.one_kronecker_one.symm
  | comp f g hf hg =>
    rw [left_comp, mat_comp, mat_comp, hf, hg, ← Matrix.mul_kronecker_mul, mul_one]

lemma reaxis_left :
    (f.left w).reaxis σ = (f.reaxis σ).left (w.reaxis σ) := by
  induction f with
  | atom | id => rfl
  | comp f g hf hg =>
    rw [left_comp, reaxis_comp, hf, hg]
    rfl

@[simp] lemma keys_right : (f.right w).keys = f.keys := by induction f <;> simp_all
@[simp] lemma fee_right : (f.right w).fee = f.fee := by induction f <;> simp_all

@[simp] lemma all_right :
    (f.right w).All P ↔ f.All (fun a => P (a.right w)) := by induction f <;> simp_all

@[simp] lemma mat_right :
    (f.right w).mat p h = f.mat p h ⊗ₖ (1 : Matrix w.ι w.ι ℤ_[p]) := by
  induction f with
  | atom => rfl
  | id =>
    rw [right_id, mat_id, mat_id]
    exact Matrix.one_kronecker_one.symm
  | comp f g hf hg =>
    rw [right_comp, mat_comp, mat_comp, hf, hg, ← Matrix.mul_kronecker_mul, mul_one]

lemma reaxis_right :
    (f.right w).reaxis σ = (f.reaxis σ).right (w.reaxis σ) := by
  induction f with
  | atom | id => rfl
  | comp f g hf hg =>
    rw [right_comp, reaxis_comp, hf, hg]
    rfl

variable (g : WOp u v)

@[simp] lemma keys_tensor : (f.tensor g).keys = f.keys ++ g.keys := by simp [tensor]
@[simp] lemma fee_tensor : (f.tensor g).fee = f.fee ++ g.fee := by simp [tensor]
@[simp] lemma all_tensor :
    (f.tensor g).All P ↔ f.All (fun a => P (a.right u)) ∧ g.All (fun a => P (a.left y)) := by
  simp [tensor]
@[simp] lemma mat_tensor :
    (f.tensor g).mat p h = f.mat p h ⊗ₖ g.mat p h := by
  rw [tensor, mat_comp, mat_left, mat_right, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

lemma reaxis_tensor :
    (f.tensor g).reaxis σ = (f.reaxis σ).tensor (g.reaxis σ) := by
  rw [tensor, reaxis_comp, reaxis_left, reaxis_right]
  rfl

end WOp

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer

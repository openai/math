module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CxBasic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.Abel

/-! # Total cochain complex of a quadrant bicomplex -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

structure Bix where
  col : ℕ → Cx
  d (i : ℕ) : (col i).Hom (col (i+1))
  d_d (i j : ℕ) (x : (col i).X j) : (d (i+1)).f j ((d i).f j x) = 0

namespace Bix

attribute [simp] d_d

variable (A : Bix)

abbrev X (i j : ℕ) := (A.col i).X j

open Finset

abbrev entries {n : ℕ} (k : antidiagonal (A := ℕ) n) : Type 1 :=
  A.X k.val.1 k.val.2

abbrev totalX (n : ℕ) := (k : antidiagonal n) → A.entries k

variable {i j n : ℕ}

def index (e : i+j=n) : antidiagonal n := ⟨(i,j), mem_antidiagonal.mpr e⟩

def single (e : i+j=n) : A.X i j →+ A.totalX n :=
  AddMonoidHom.single A.entries (index e)

def coord (e : i+j=n) : A.totalX n →+ A.X i j :=
  Pi.evalAddMonoidHom _ (index e)

@[simp] lemma coord_single_same (e : i+j=n) (x : A.X i j) :
    A.coord e (A.single e x) = x :=
  Pi.single_eq_same (M := A.entries) (index e) x

lemma coord_single_other {i' j' : ℕ} (e' : i'+j'=n) (e : i+j=n)
    (x : A.X i j) (h : i' ≠ i) :
    A.coord e' (A.single e x) = 0 := by
  have h : index e' ≠ index e := fun eq => h (congrArg (fun z => z.val.1) eq)
  exact Pi.single_eq_of_ne (M := A.entries) h x

lemma ext {x y : A.totalX n}
    (h : ∀ i j (e : i+j=n), A.coord e x = A.coord e y) : x = y :=
  funext (fun k => h _ _ (mem_antidiagonal.mp k.property))

@[elab_as_elim]
lemma induction {P : A.totalX n → Prop} (x : A.totalX n)
    (add : ∀ x y, P x → P y → P (x+y))
    (single : ∀ i j (e : i+j=n) (x : A.X i j), P (A.single e x)) : P x :=
  Pi.single_induction P x (by simpa using single n 0 rfl 0) add
    (fun k => single _ _ (mem_antidiagonal.mp k.property))

variable {M : Type*} [AddCommGroup M]

def lift (f : ∀ i j, i+j=n → (A.X i j →+ M)) : A.totalX n →+ M :=
  (Pi.addMonoidHomAddEquiv A.entries M).symm
    (fun k => f _ _ (mem_antidiagonal.mp k.property))

@[simp]
lemma lift_single (f : ∀ i j, i+j=n → (A.X i j →+ M)) (e : i+j=n) (x : A.X i j) :
    A.lift f (A.single e x) = f i j e x :=
  DFunLike.congr_fun (congrFun ((Pi.addMonoidHomAddEquiv A.entries M).apply_symm_apply _) (index e)) x

def diff (n : ℕ) : A.totalX n →+ A.totalX (n+1) :=
  A.lift fun i j e => (A.single (by omega)).comp ((A.d i).f j) +
    sgn i • (A.single (by omega)).comp ((A.col i).d j)

lemma diff_single (e : i+j=n) (x : A.X i j) :
    A.diff n (A.single e x) =
      A.single (by omega) ((A.d i).f j x) +
      sgn i • A.single (by omega) ((A.col i).d j x) := by
  rw [diff, lift_single]
  rfl

@[instance_reducible]
def total : Cx where
  X n := .of (A.totalX n)
  d := A.diff
  d_d n x := by
    induction x using Bix.induction with
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | single i j e x =>
      simp [diff_single, map_zsmul, Cx.Hom.comm]

lemma d_single (e : i+j=n) (x : A.X i j) :
    A.total.d n (A.single e x) =
      A.single (by omega) ((A.d i).f j x) +
      sgn i • A.single (by omega) ((A.col i).d j x) := A.diff_single e x

variable (B : Bix)

@[ext]
structure Hom where
  col (i : ℕ) : (A.col i).Hom (B.col i)
  comm (i j : ℕ) (x : A.X i j) :
    (B.d i).f j ((col i).f j x) = (col _).f j ((A.d i).f j x)

namespace Hom

variable {A B} (f : A.Hom B)

def map (n : ℕ) : A.total.X n →+ B.total.X n :=
  AddMonoidHom.mk'
    (fun x k => (f.col _).f _ (x k))
    (fun x y => funext fun k => map_add ((f.col _).f _) (x k) (y k))

lemma coord_map (e : i+j=n) (x : A.totalX n) :
    B.coord e (f.map n x) = (f.col i).f j (A.coord e x) := rfl

lemma map_single (e : i+j=n) (x : A.X i j) :
    f.map n (A.single e x) = B.single e ((f.col i).f j x) := by
  apply B.ext
  intro i' j' e'
  rw [coord_map]
  obtain rfl | h := eq_or_ne i' i
  · obtain rfl : j' = j := by omega
    rw [coord_single_same, coord_single_same]
  · rw [coord_single_other _ _ _ _ h, coord_single_other _ _ _ _ h, map_zero]

def total : A.total.Hom B.total where
  f := f.map
  comm n x := by
    induction x using Bix.induction with
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single i j e x =>
      rw [map_single, d_single, d_single, map_add, map_zsmul, map_single, map_single,
        f.comm, Cx.Hom.comm]

lemma total_single (e : i+j=n) (x : A.X i j) :
    f.total.f n (A.single e x) = B.single e ((f.col i).f j x) :=
  f.map_single e x

end Hom

/-! ## Pairings -/

variable (C : Bix)

@[ext]
structure Pair where
  col {i k u : ℕ} (e : i+k=u) : (A.col i).Pair (B.col k) (C.col u)
  d_cup {i k u j l v : ℕ} (e : i+k=u) (e' : j+l=v)
      (x : A.X i j) (y : B.X k l) :
    (C.d u).f v ((col e).cup e' x y) =
      (col (by omega)).cup e' ((A.d i).f j x) y +
        sgn i • (col (by omega)).cup e' x ((B.d k).f l y)

namespace Pair

variable {A B C} (p : Pair A B C) {m k l q : ℕ}

def lifted (e : m+n=q) :
    A.totalX m →+ B.totalX n →+ C.totalX q :=
  A.lift fun i j _ => (B.lift fun k l _ =>
    bi (fun y x => sgn (j*k) • C.single (by omega) ((p.col rfl).cup rfl x y))
      (by intros; simp [smul_add])
      (by intros; simp [smul_add])).flip

lemma lifted_single (e : m+n=q) (e₁ : i+j=m) (e₂ : k+l=n)
    (x : A.X i j) (y : B.X k l) :
    p.lifted e (A.single e₁ x) (B.single e₂ y) =
      sgn (j*k) • C.single (by omega) ((p.col rfl).cup rfl x y) := by
  rw [lifted, lift_single, AddMonoidHom.flip_apply, lift_single]
  rfl

lemma lifted_single' {u v : ℕ} (e : m+n=q) (e₁ : i+j=m) (e₂ : k+l=n)
    (e₃ : i+k=u) (e₄ : j+l=v)
    (x : A.X i j) (y : B.X k l) :
    p.lifted e (A.single e₁ x) (B.single e₂ y) =
      sgn (j*k) • C.single (by omega) ((p.col e₃).cup e₄ x y) := by
  subst u v
  apply lifted_single

def total : Cx.Pair A.total B.total C.total where
  cup := p.lifted
  d_cup {m n q} e x y := by
    induction x using Bix.induction with
    | add _ _ hx hx' =>
      simp only [map_add, AddMonoidHom.add_apply, hx, hx', smul_add]
      abel
    | single i j e₁ x =>
      induction y using Bix.induction with
      | add _ _ hy hy' =>
        simp only [map_add, hy, hy', smul_add]
        abel
      | single k l e₂ y =>
        rw [lifted_single, map_zsmul, d_single, d_single, d_single, p.d_cup, Cx.Pair.d_cup]
        simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply]
        rw [lifted_single' _ _ _ _ (Nat.succ_add i k) rfl,
          lifted_single' _ _ _ _ rfl (Nat.succ_add j l),
          lifted_single, lifted_single]
        subst m
        simp only [Nat.succ_mul, Nat.mul_add, Nat.mul_one, sgn_add,
          smul_add, smul_smul]
        rw [mul_mul_mul_comm (sgn i) (sgn j) (sgn (j*k)) (sgn j), sgn_mul_self, mul_one]
        rw [add_add_add_comm]
        simp only [mul_assoc, mul_comm, mul_left_comm]

lemma total_single {u v : ℕ} (e : m+n=q) (e₁ : i+j=m) (e₂ : k+l=n)
    (e₃ : i+k=u) (e₄ : j+l=v)
    (x : A.X i j) (y : B.X k l) :
    p.total.cup e (A.single e₁ x) (B.single e₂ y) =
      sgn (j*k) • C.single (by omega) ((p.col e₃).cup e₄ x y) :=
  p.lifted_single' e e₁ e₂ e₃ e₄ x y

end Pair
end Bix
end OAI.AlgebraicGeometry.Langlands.EtaleTheory

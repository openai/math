module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Brush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Syntax
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroAPI

/-!
# Basic brushes and washes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Short
open P2 SharedCat
variable {I J : Type} {V V' : Set I} {W : Set J}
variable {x y z r t : Wrd I}

namespace Brush

/-- A global coefficient brush. -/
@[simps]
def coeff (V : Set I) (x y : Wrd I) (A : Matrix y.ι x.ι ℤ)
    (h : (WAtom.coeff x y A).op.Avail) : Brush V x y where
  op := (WAtom.coeff x y A).op
  avail := h
  fees := rfl
  keys := by simp [BrushKey]

def uniform (V : Set I) (A : Matrix y.ι x.ι ℤ) (h : WW.Uniform x y A) :
    Brush V x y :=
  coeff V x y A (by exact WOp.uniform_avail h)

@[simp] lemma uniform_op (A : Matrix y.ι x.ι ℤ) (h : WW.Uniform x y A) :
    (uniform V A h).op = (WAtom.coeff x y A).op := rfl

end Brush

namespace Wash

def weave (V : Set I) (w : WW.Weave x y) : Wash V x y where
  hom := .uniform V w.mat w.uniform
  inv := .uniform V w.symm.mat w.symm.uniform
  hom_inv p g := by
    simp only [Brush.uniform_op, WAtom.op, WOp.mat_atom, WAtom.coeff_mat]
    rw [← Matrix.castInt_mul, ← WW.Weave.mat_trans]
    simp
  inv_hom p g := by
    simp only [Brush.uniform_op, WAtom.op, WOp.mat_atom, WAtom.coeff_mat]
    rw [← Matrix.castInt_mul, ← WW.Weave.mat_trans]
    simp

@[simp] lemma weave_hom_op (w : WW.Weave x y) :
    (weave V w).hom.op = WOp.weave w := rfl

@[simp] lemma weave_inv_op (w : WW.Weave x y) :
    (weave V w).inv.op = WOp.weave w.symm := rfl

/-- At authored duration, when a slot listens on i. -/
@[simps]
def betti (x : Wrd I) (i : I) (h : x.axes ⊆ {i}) (s : Cut ℝ) :
    Wash {i} x (.base x.ι) where
  hom := {
    op := (WAtom.bettiOut x i s).op
    avail := by exact WOp.bettiOut_avail h s
    fees := rfl
    keys := by simp [BrushKey]
  }
  inv := {
    op := (WAtom.bettiIn x i s).op
    avail := by exact WOp.bettiIn_avail h s
    fees := rfl
    keys := by simp [BrushKey]
  }
  hom_inv p g := by
    change (WAtom.bettiIn x i s).mat p (g i) * (WAtom.bettiOut x i s).mat p (g i) = _
    exact WAtom.bettiIn_out ..
  inv_hom p g := by
    change (WAtom.bettiOut x i s).mat p (g i) * (WAtom.bettiIn x i s).mat p (g i) = _
    exact WAtom.bettiOut_in ..

/-- One-axis wash using a zero-duration Betti key. -/
def read (x : Wrd I) (i : I) (h : x.axes ⊆ {i}) : Wash {i} x (.base x.ι) :=
  betti x i h 0

/-- Wash the left letter. -/
def pop (a : Letter) (i : I) (c : ℝ) (w : Wrd I) :
    Wash {i} (Wrd.ins a i c * w) (WW.base a.ι * w) :=
  (read _ _ (by simp)).right w

variable (x : Wrd I) (i : I) (h : x.axes ⊆ {i}) (p : Nat.Primes) (g : I → GQ)

lemma read_hom_op :
    (read x i h).hom.op = (WAtom.bettiOut x i 0).op := rfl

lemma read_inv_op :
    (read x i h).inv.op = (WAtom.bettiIn x i 0).op := rfl

lemma read_hom_mat :
    (read x i h).hom.op.mat p g = x.coeff.act p (ArchSector.ofRep (g i)).gal := rfl

lemma read_inv_mat :
    (read x i h).inv.op.mat p g = x.coeff.act p ((ArchSector.ofRep (g i)).gal⁻¹) := rfl

lemma read_hom_reaxis (e : I ↪ J) (h' : (x.reaxis e).axes ⊆ {e i}) :
    (read x i h).hom.op.reaxis e = (read (x.reaxis e) (e i) h').hom.op := by
  simp [read_hom_op]

lemma read_inv_reaxis (e : I ↪ J) (h' : (x.reaxis e).axes ⊆ {e i}) :
    (read x i h).inv.op.reaxis e = (read (x.reaxis e) (e i) h').inv.op := by
  simp [read_inv_op]

lemma read_tensor_mat (y : Wrd I) (hy : y.axes ⊆ {i}) (h' : (x*y).axes ⊆ {i}) :
    ((read x i h).tensor (read y i hy)).hom.op.mat p g =
      (read (x*y) i h').hom.op.mat p g := by
  rw [tensor_hom, Brush.tensor_op, WOp.mat_tensor,
    read_hom_mat, read_hom_mat, read_hom_mat]
  simp

open scoped Kronecker

variable (a : Letter) (c : ℝ)

lemma pop_hom_mat :
    (pop a i c x).hom.op.mat p g =
      (a.coeff.act p (ArchSector.ofRep (g i)).gal) ⊗ₖ
      (1 : Matrix x.ι x.ι ℤ_[p]) := by
  simp [pop, read_hom_mat]

lemma pop_inv_mat :
    (pop a i c x).inv.op.mat p g =
      (a.coeff.act p ((ArchSector.ofRep (g i)).gal⁻¹)) ⊗ₖ
      (1 : Matrix x.ι x.ι ℤ_[p]) := by
  simp [pop, read_inv_mat]

lemma pop_hom_reaxis (e : I ↪ J) :
    (pop a i c x).hom.op.reaxis e = (pop a (e i) c (x.reaxis e)).hom.op := by
  simp only [pop, right_hom, Brush.right_op]
  rw [WOp.reaxis_right]
  simp [read_hom_op]

lemma pop_inv_reaxis (e : I ↪ J) :
    (pop a i c x).inv.op.reaxis e = (pop a (e i) c (x.reaxis e)).inv.op := by
  simp only [pop, right_inv, Brush.right_op]
  rw [WOp.reaxis_right]
  simp [read_inv_op]

end Wash

end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer

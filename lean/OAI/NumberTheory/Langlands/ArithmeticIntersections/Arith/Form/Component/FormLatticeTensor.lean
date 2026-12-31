module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component.FormLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormDomainTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricBip

/-!
# Tensor and biproducts on lattice components
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component

open scoped Ac

variable {R : Arith} {P Q : R.G} {L : Form P} {M : Form Q}
    (X Y : L.Component) (A B : M.Component)

def tensor (X : L.Component) (A : M.Component) : (L.tensor M).Component where
  val := X.val.tensor A.val
  finite := by
    refine (edist_triangle _ (L.tensor A.val) _).trans_lt ?_
    rw [edist_tensor_right X.finite, edist_tensor_left A.finite]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top X.finite,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top A.finite⟩

@[simp] theorem val_tensor : (X.tensor A).val = X.val.tensor A.val := rfl

@[simp] theorem deg_tensor :
    (X.tensor A).deg = R.rank P * A.deg + X.deg * R.rank Q :=
  Form.deg_tensor ..

theorem sup_tensor :
    (X ⊔ Y).tensor A = X.tensor A ⊔ Y.tensor A :=
  Component.ext ((lub_tensor (X.isLUB_val_sup Y) _).unique
    (isLUB_val_sup (X.tensor A) (Y.tensor A)))

theorem inf_tensor :
    (X ⊓ Y).tensor A = X.tensor A ⊓ Y.tensor A :=
  Component.ext ((glb_tensor (X.isGLB_val_inf Y) _).unique
    (isGLB_val_inf (X.tensor A) (Y.tensor A)))

theorem tensor_sup :
    X.tensor (A ⊔ B) = X.tensor A ⊔ X.tensor B :=
  Component.ext ((tensor_lub (A.isLUB_val_sup B) _).unique
    (isLUB_val_sup (X.tensor A) (X.tensor B)))

theorem tensor_inf :
    X.tensor (A ⊓ B) = X.tensor A ⊓ X.tensor B :=
  Component.ext ((tensor_glb (A.isGLB_val_inf B) _).unique
    (isGLB_val_inf (X.tensor A) (X.tensor B)))

theorem tensor_mono {X Y : L.Component} {A B : M.Component} (h : X ≤ Y) (g : A ≤ B) :
    X.tensor A ≤ Y.tensor B :=
  Form.tensor_mono h g

def bip (X : L.Component) (A : M.Component) : (L.bip M).Component where
  val := X.val.bip A.val
  finite := by
    rw [edist_bip]
    exact ENNReal.add_lt_top.mpr ⟨X.finite, A.finite⟩

@[simp] theorem val_bip : (X.bip A).val = X.val.bip A.val := rfl

@[simp] theorem deg_bip : (X.bip A).deg = X.deg + A.deg :=
  Form.deg_bip ..

theorem bip_sup : (X ⊔ Y).bip (A ⊔ B) = X.bip A ⊔ Y.bip B :=
  Component.ext ((lub_bip (X.isLUB_val_sup Y) (A.isLUB_val_sup B)).unique
    (isLUB_val_sup (X.bip A) (Y.bip B)))

theorem bip_inf : (X ⊓ Y).bip (A ⊓ B) = X.bip A ⊓ Y.bip B :=
  Component.ext ((glb_bip (X.isGLB_val_inf Y) (A.isGLB_val_inf B)).unique
    (isGLB_val_inf (X.bip A) (Y.bip B)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component

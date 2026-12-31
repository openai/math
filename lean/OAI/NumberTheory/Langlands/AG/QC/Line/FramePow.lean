module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul
public import OAI.NumberTheory.Langlands.AG.QC.Pow

/-!
# Frames on powers
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

/-- Recursion principle matching the reduction of `Line.pow`. -/
@[elab_as_elim]
def QC.Line.powRec {P : ℤ → Sort*} (zero : P 0) (one : P 1)
    (neg : P (-1)) (succ : ∀ n : ℕ, P (n+1) → P (n+2))
    (pred : ∀ n : ℕ, P (-(n+1)) → P (-(n+2))) : ∀ n, P n
  | .ofNat 0 => zero
  | .ofNat (n+1) => Nat.rec (motive := fun n => P (.ofNat (n+1))) one succ n
  | .negSucc n => Nat.rec (motive := fun n => P (.negSucc n)) neg pred n

namespace QC.Line.Frame

open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y : Space k}
  {L M : Line X} {A B : CommAlgCat.{0} k}
  {x : X A} {y : X B}

/-- Pointwise recursion using the original and dual coefficients. -/
def powAux {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (c : M ≃ₗ[R] R) (d : (M →ₗ[R] R) ≃ₗ[R] R) (n : ℤ) :
    (PointOp.power n).obj M ≃ₗ[R] R :=
  Line.powRec (LinearEquiv.refl R R) c d
    (fun _ t => TensorProduct.congr t c ≪≫ₗ TensorProduct.lid R R)
    (fun _ t => TensorProduct.congr t d ≪≫ₗ TensorProduct.lid R R) n

/-- Frame for a power. -/
def pow (e : L.Frame x) (n : ℤ) : (L.pow n).Frame x where
  coeffL := powAux (L.sheaf.obj x) e.coeffL e.dual.coeffL n

lemma pow_zero (e : L.Frame x) : e.pow 0 = one x := rfl
lemma pow_one (e : L.Frame x) : e.pow 1 = e := rfl
lemma pow_neg_one (e : L.Frame x) : e.pow (-1) = e.dual := rfl

lemma pow_succ_succ (e : L.Frame x) (n : ℕ) :
    e.pow (n+2) = (e.pow (n+1)).mul e := rfl

lemma pow_neg_succ_succ (e : L.Frame x) (n : ℕ) :
    e.pow (-(n+2)) = (e.pow (-(n+1))).mul e.dual := rfl

/-- Induction principle for a line power with its frame assignment.
Useful to avoid definitional equality costs in proofs involving the
recursion. -/
lemma pow_induction (L : Line X)
    (P : (n : ℤ) → (M : Line X) →
      (∀ {A} {x : X A}, L.Frame x → M.Frame x) → Prop)
    (zero : P 0 (Line.one X) (fun _ => one _))
    (one : P 1 L (fun e => e))
    (neg : P (-1) L.dual (fun e => e.dual))
    (succ : ∀ (n : ℕ) (M : Line X) (F : ∀ {A} {x : X A}, L.Frame x → M.Frame x),
      P (n+1) M F → P (n+2) (M.mul L) (fun e => (F e).mul e))
    (pred : ∀ (n : ℕ) (M : Line X) (F : ∀ {A} {x : X A}, L.Frame x → M.Frame x),
      P (-(n+1)) M F → P (-(n+2)) (M.mul L.dual) (fun e => (F e).mul e.dual))
    (n : ℤ) : P n (L.pow n) (fun e => e.pow n) := by
  induction n using Line.powRec with
  | zero => exact zero
  | one => exact one
  | neg => exact neg
  | succ n ih => exact succ n _ _ ih
  | pred n ih => exact pred n _ _ ih

lemma pow_map (e : L.Frame x) (n : ℤ) (φ : A ⟶ B) (h : X.map φ x = y) :
    (e.pow n).map φ h = (e.map φ h).pow n := by
  refine pow_induction L (fun _ _ F => (F e).map φ h = F (e.map φ h))
    (one_map φ h) rfl (dual_map e φ h) ?_ ?_ n
  · intro _ _ _ ih
    rw [mul_map, ih]
  · intro _ _ _ ih
    rw [mul_map, ih, dual_map]

@[simp] lemma scale_one (e : L.Frame x) : e.scale 1 = e := by
  apply ext
  simp

lemma pow_scale (e : L.Frame x) (a : Aˣ) (n : ℤ) :
    (e.scale a).pow n = (e.pow n).scale (a ^ n) := by
  refine pow_induction L (fun i _ F => F (e.scale a) = (F e).scale (a ^ i))
    ?_ ?_ ?_ ?_ ?_ n
  all_goals dsimp only
  · rw [zpow_zero, scale_one]
  · rw [zpow_one]
  · rw [zpow_neg_one, dual_scale]
  · intro i _ _ ih
    rw [ih, mul_scale, show (i : ℤ) + 2 = i + 1 + 1 by omega, zpow_add_one a (i+1)]
  · intro i _ _ ih
    rw [ih, dual_scale, mul_scale,
      show -((i : ℤ) + 2) = -(i+1) - 1 by omega, zpow_sub_one]

lemma pow_pull {P : Line Y} (f : X ⟶ Y) (e : P.Frame (f.app x)) (n : ℤ) :
    pull f (e.pow n) = (pull f e).pow n := rfl

end QC.Line.Frame

end OAI.NumberTheory.Langlands.AG

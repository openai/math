module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Trunc
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring

/-!
# Equivariance for packets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum

variable {R : Type} [CommRing R] (A : Spectrum R)

/-- Equivariance under substitutions. -/
class Resonates (E : Point) [Module E.R R] : Prop where
  equiv_one (m : E.M) : m • (1 : R) = 1
  equiv_mul (m : E.M) (x y : R) : m • (x * y) = (m • x) * (m • y)
  equiv_cut (a : ℝ) : E.Equivar (A.cut a)

variable (E : Point) [Module E.R R] [A.Resonates E]

include A

theorem smul_one (m : E.M) : m • (1 : R) = 1 := Resonates.equiv_one A m

theorem smul_mul (m : E.M) (x y : R) : m • (x * y) = (m • x) * (m • y) :=
  Resonates.equiv_mul A m x y

theorem equiv_cut (a : ℝ) : E.Equivar (A.cut a) := Resonates.equiv_cut a

/-- Substitution as ring endomorphism. -/
@[simps!] def act (m : E.M) : R →+* R where
  toFun := (m • ·)
  map_one' := A.smul_one E m
  map_mul' := A.smul_mul E m
  map_zero' := smul_zero m
  map_add' := smul_add m

theorem smul_pow (m : E.M) (x : R) (n : ℕ) : m • (x ^ n) = (m • x) ^ n :=
  map_pow (A.act E m) x n

theorem equiv_slice (I : Band) : E.Equivar (A.slice I) := by
  intro m x
  rw [slice_apply, A.equiv_cut E, A.equiv_cut E, slice_apply, smul_sub]

theorem cut_smul (a : ℝ) (p : E.R) (x : R) : A.cut a (p • x) = p • A.cut a x := by
  induction p using Point.R.induction with
  | gen m => exact A.equiv_cut E _ _ _
  | zero => rw [zero_smul, zero_smul, map_zero]
  | neg _ h => rw [neg_smul, map_neg, h, neg_smul]
  | add _ _ h h' => rw [add_smul, map_add, h, h', add_smul]

instance : Module E.R A.Trunc where
  smul p x := Trunc.mk (p • x.val) (by rw [Below, A.cut_smul E, x.below.eq])
  one_smul x := Trunc.ext (one_smul E.R x.val)
  mul_smul p q x := Trunc.ext (mul_smul p q x.val)
  smul_zero p := Trunc.ext (smul_zero p)
  smul_add p x y := Trunc.ext (smul_add p x.val y.val)
  add_smul p q x := Trunc.ext (add_smul p q x.val)
  zero_smul x := Trunc.ext (zero_smul E.R x.val)

theorem equiv_val : E.Equivar (Trunc.val : A.Trunc → R) := fun _ _ => rfl

@[simp] theorem val_smul (m : E.M) (x : A.Trunc) : (m • x).val = m • x.val := rfl

@[simp] theorem val_smul' (p : E.R) (x : A.Trunc) : (p • x).val = p • x.val := rfl

theorem equiv_truncate : E.Equivar A.truncate :=
  fun _ _ => Trunc.ext (A.equiv_cut E 1 _ _)

instance : A.onTrunc.Resonates E where
  equiv_one m := Trunc.ext (A.smul_one E m)
  equiv_mul m x y := Trunc.ext (by
    simp only [val_smul, Trunc.val_mul]
    rw [← A.smul_mul E, A.equiv_cut E])
  equiv_cut a := fun m x => Trunc.ext (A.equiv_cut E a m x.val)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum

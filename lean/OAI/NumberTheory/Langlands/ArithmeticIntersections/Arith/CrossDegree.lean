module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
public import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! # Pricing smaller crosses -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Bundle

variable {R : Arith} {A B : R.Bundle}

/-- A modular pair stays modular after shrinking along the fixed meet. -/
private theorem shrink {X Y Z I : A.Cut} (rx : A.Rational X)
    (hi : X ⊓ Y = I) (h : A.d (X ⊔ Y) + A.d I = A.d X + A.d Y)
    (lo : I ≤ Z) (up : Z ≤ X) :
    Z ⊓ Y = I ∧ A.d (Z ⊔ Y) + A.d I = A.d Z + A.d Y := by
  have hz : Z ⊓ Y = I :=
    le_antisymm ((inf_le_inf_right _ up).trans hi.le)
      (le_inf lo (hi.ge.trans inf_le_right))
  refine ⟨hz, le_antisymm ?_ (hz ▸ A.d_add_d_le Z Y)⟩
  have h₁ := A.d_add_d_le X (Z ⊔ Y)
  have hm : X ⊓ (Z ⊔ Y) = Z := by
    rw [sup_comm, ← inf_sup_assoc_of_le _ up, hi, sup_eq_right.mpr lo]
  rw [hm, ← sup_assoc, sup_eq_left.mpr up] at h₁
  have c : AddLECancellable (A.d X) := by
    rw [← EReal.coe_toReal (A.d_ne_top X) (d_ne_bot.mpr rx)]
    exact EReal.addLECancellable_coe _
  apply c
  rw [← add_assoc]
  refine (add_le_add h₁ le_rfl).trans ?_
  rw [add_right_comm, h]
  exact le_of_eq (by ac_rfl)

variable {X U : A.Cut} {Y V : B.Cut}

theorem d_cross_sub (hX : X ≤ U) (hY : Y ≤ V) (rx : A.Rational X) (ry : B.Rational Y) :
    (A.tensor B).d (X.tensor V ⊔ U.tensor Y) + (A.tensor B).d (X.tensor Y) =
      (A.tensor B).d (X.tensor V) + (A.tensor B).d (U.tensor Y) := by
  have he : X.tensor ⊤ ⊓ (⊤ : A.Cut).tensor Y = X.tensor Y := by
    rw [Sb.tensor_top, Sb.top_tensor, ← Sb.tensor_eq_inf]
  obtain ⟨h, h'⟩ := shrink (rx.tensor B.rational_top) he (d_cross rx ry)
    (Sb.tensor_mono le_rfl hY) (Sb.tensor_mono le_rfl le_top)
  rw [inf_comm] at h
  rw [sup_comm, add_comm ((A.tensor B).d (X.tensor V))] at h' ⊢
  exact (shrink (A.rational_top.tensor ry) h h' (Sb.tensor_mono hX le_rfl)
    (Sb.tensor_mono le_top le_rfl)).2

theorem rational_of_eq {x : ℝ} (dx : A.d X = x) : A.Rational X :=
  d_ne_bot.mp (dx.symm ▸ EReal.coe_ne_bot x)

theorem d_cross_formula {x y u v : ℝ} (hX : X ≤ U) (hY : Y ≤ V)
    (dx : A.d X = x) (dy : B.d Y = y)
    (du : A.d U = u) (dv : B.d V = v) :
    (A.tensor B).d (X.tensor V ⊔ U.tensor Y) =
      ↑(x * (R.rank V.obj - R.rank Y.obj) +
        (R.rank U.obj - R.rank X.obj) * y + u * R.rank Y.obj + R.rank X.obj * v) := by
  have rx := rational_of_eq dx
  have ry := rational_of_eq dy
  have h := d_cross_sub hX hY rx ry
  rw [d_tensor rx ry, d_tensor rx (rational_of_eq dv),
    d_tensor (rational_of_eq du) ry, dx, dy, du, dv] at h
  simp only [← EReal.coe_mul, ← EReal.coe_add] at h
  rw [← EReal.add_sub_cancel_right (a := (A.tensor B).d _)
    (b := x * R.rank Y.obj + y * R.rank X.obj), h,
    ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring

end Bundle

open scoped Ac

theorem Form.d_cross_formula {R : Arith} {P Q : R.G}
    {L : Form P} {M : Form Q} {X U : Sb P} {Y V : Sb Q}
    {x y u v : ℝ} (hX : X ≤ U) (hY : Y ≤ V)
    (dx : L.d X = x) (dy : M.d Y = y)
    (du : L.d U = u) (dv : M.d V = v) :
    (L.tensor M).d (X.tensor V ⊔ U.tensor Y) =
      ↑(x * (R.rank V.obj - R.rank Y.obj) +
        (R.rank U.obj - R.rank X.obj) * y + u * R.rank Y.obj + R.rank X.obj * v) := by
  rw [← L.form_rep, ← M.form_rep, Bundle.tensor_form, Bundle.d_form]
  exact Bundle.d_cross_formula (A := L.rep) (B := M.rep) hX hY dx dy du dv

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

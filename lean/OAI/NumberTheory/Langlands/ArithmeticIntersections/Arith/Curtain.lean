module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-!
# Scalar curtains

The panel of a nonpositive twist.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R : Arith}

/-- An integral scalar bound. -/
@[ext] structure Curtain (R : Arith) where
  twist : R.Twist
  nonpos : twist ≤ 0

namespace Curtain

instance : PartialOrder R.Curtain := PartialOrder.lift twist (fun _ _ => Curtain.ext)

instance : Zero R.Curtain := ⟨⟨0,le_rfl⟩⟩
instance : Add R.Curtain := ⟨fun c d => ⟨_,add_nonpos c.nonpos d.nonpos⟩⟩

variable (c d : R.Curtain) (A : R.Bundle)

theorem add_le_left : c + d ≤ c :=
  show c.twist + d.twist ≤ c.twist from add_le_of_nonpos_right d.nonpos
theorem add_le_right : c + d ≤ d :=
  show c.twist + d.twist ≤ d.twist from add_le_of_nonpos_left c.nonpos

def mass : ℝ := -c.twist.deg

theorem mass_nonneg : 0 ≤ c.mass :=
  neg_nonneg.mpr ((Twist.deg_mono c.nonpos).trans_eq Twist.deg_zero)

def panel : A.Panel :=
  .ofForm (c.twist.form +ᵥ A.form)
    ((Form.vadd_mono (show c.twist.form ≤ 0 from c.nonpos) le_rfl).trans_eq (zero_vadd _ _))

@[simp] theorem form_panel : (c.panel A).form = c.twist.form +ᵥ A.form :=
  Bundle.Panel.form_ofForm _ _

theorem form_panel_twist : (c.panel A).form = (A.twist c.twist).form := by
  rw [A.form_twist, form_panel]

theorem rk_panel : rk (c.panel A) = A.deg - c.mass * A.rank := by
  rw [← Bundle.Panel.deg_form, form_panel_twist, Bundle.deg_form, A.deg_twist, mass,
    neg_mul, sub_neg_eq_add]

theorem d_panel (X : A.Cut) :
    (c.panel A).form.d X = A.d X - ↑(c.mass * R.rank X.obj : ℝ) := by
  rw [form_panel_twist, Bundle.d_form, Bundle.d_twist, mass,
    neg_mul, EReal.coe_neg, sub_eq_add_neg, neg_neg]

theorem panel_mono : Monotone (fun c : R.Curtain => c.panel A) := by
  intro c d h
  rw [← Bundle.Panel.form_le_form, form_panel, form_panel]
  exact Form.vadd_mono h le_rfl

@[simp] theorem panel_zero : (0 : R.Curtain).panel A = ⊤ := by
  apply top_unique
  rw [← Bundle.Panel.form_le_form, Bundle.Panel.form_top, form_panel]
  change _ ≤ (0 : R.UnitForm) +ᵥ _
  rw [zero_vadd]

end Curtain

namespace Bundle.Panel

variable {A : R.Bundle}

def Bound (x : A.Panel) : Prop :=
  ∃ c : R.Curtain, c.panel A ≤ x

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Curtain.bound (c : R.Curtain) (A : R.Bundle) :
    (c.panel A).Bound := ⟨c,le_rfl⟩

theorem Bound.mono {x y : A.Panel} : x.Bound → x ≤ y → y.Bound
  | ⟨c,h⟩, h' => ⟨c,h.trans h'⟩

theorem Bound.inf {x y : A.Panel} : x.Bound → y.Bound → (x ⊓ y).Bound
  | ⟨c,h⟩, ⟨d,k⟩ => ⟨c+d, le_inf ((Curtain.panel_mono A (c.add_le_left d)).trans h)
      ((Curtain.panel_mono A (c.add_le_right d)).trans k)⟩

end Bundle.Panel
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

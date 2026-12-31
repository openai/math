module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Curtain
public import OAI.Combinatorics.Langlands.ScalesGap.ScalesGapLimit
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Tensor of panels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

open Combinatorics.Langlands

variable {R : Arith} {A B : R.Bundle} (x : A.Panel) (y : B.Panel)

def tensor : (A.tensor B).Panel :=
  .ofForm (x.form.tensor y.form)
    ((Form.tensor_mono x.form_le y.form_le).trans_eq (A.tensor_form B))

@[simp] theorem form_tensor : (x.tensor y).form = x.form.tensor y.form := form_ofForm ..

theorem sb_tensor : (x.tensor y).sb = x.sb.tensor y.sb := by
  rw [tensor, sb_ofForm, A.shadow_tensor B x.form_le y.form_le,
    shadow_form, shadow_form]

@[simp] theorem top_tensor_top : (⊤ : A.Panel).tensor (⊤ : B.Panel) = ⊤ :=
  sb_inj.mp (by rw [sb_tensor, sb_top, sb_top, Sb.top_tensor_top, sb_top])

theorem rk_tensor : rk (x.tensor y) = A.rank * rk y + rk x * B.rank := by
  rw [← deg_form, form_tensor, Form.deg_tensor, deg_form, deg_form]
  rfl

theorem tensor_mono {x x' : A.Panel} {y y' : B.Panel} (hx : x ≤ x') (hy : y ≤ y') :
    x.tensor y ≤ x'.tensor y' := by
  rw [← sb_le_sb, sb_tensor, sb_tensor]
  exact Sb.tensor_mono (sb_le_sb.mpr hx) (sb_le_sb.mpr hy)

theorem scalesGap_tensor_left : ScalesGap A.rank (x.tensor (B := B)) := by
  apply ScalesGap.of_sup
  · intro y y'
    rw [← sb_inj, sb_tensor, sb_sup, sb_sup, sb_tensor, sb_tensor, Sb.tensor_sup]
  · intro y y'
    rw [rk_tensor, rk_tensor]
    ring

theorem scalesGap_tensor_right : ScalesGap B.rank (fun u : A.Panel => u.tensor y) := by
  apply ScalesGap.of_sup
  · intro x x'
    rw [← sb_inj, sb_tensor, sb_sup, sb_sup, sb_tensor, sb_tensor, Sb.sup_tensor]
  · intro x x'
    rw [rk_tensor, rk_tensor]
    ring

theorem form_inj {x y : A.Panel} : x.form = y.form ↔ x = y := by simp [le_antisymm_iff]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Bundle.Panel

variable {R : Arith}

namespace Curtain

variable (c d : R.Curtain) (A B : R.Bundle)

theorem panel_tensor_top : (c.panel A).tensor (⊤ : B.Panel) = c.panel (A.tensor B) := by
  rw [← form_inj, form_tensor, form_panel, form_top, Form.vadd_tensor, form_panel, A.tensor_form]

theorem top_tensor_panel : (⊤ : A.Panel).tensor (c.panel B) = c.panel (A.tensor B) := by
  rw [← form_inj, form_tensor, form_panel, form_top, Form.tensor_vadd, form_panel, A.tensor_form]

theorem panel_tensor_panel :
    (c.panel A).tensor (d.panel B) = (c + d).panel (A.tensor B) := by
  rw [← form_inj, form_tensor, form_panel, form_panel, Form.vadd_tensor, Form.tensor_vadd,
    form_panel, A.tensor_form, ← add_vadd]
  rfl

end Curtain

theorem Bundle.Panel.Bound.tensor {A B : R.Bundle} {x : A.Panel} {y : B.Panel}
    (hx : x.Bound) (hy : y.Bound) : (x.tensor y).Bound := by
  obtain ⟨c,hc⟩ := hx
  obtain ⟨d,hd⟩ := hy
  exact ⟨_,(c.panel_tensor_panel d A B).symm.trans_le (tensor_mono hc hd)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.TintLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.TintPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-!
# Eclipse losses by evaluation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory
open scoped Ac

variable {R : Arith} {v : R.Place} {Y Z : R.C}

namespace Place.Eval

variable (e : v.Eval) {p : Mor Y Z}

private theorem ker_len (hy : v.IsLocal Y) (hp : p.Epic) :
    e.len Y = e.len p.ker.obj + e.len Z :=
  e.len_exact hy ⟨p.ker.incl_monic,p.exact_ker, hp⟩

theorem zero_len_epic (hy : v.IsLocal Y) (hp : p.Epic) (h : e.len Y = 0) : e.len Z = 0 :=
  (add_eq_zero_iff_of_nonneg (e.len_nonneg _) (e.len_nonneg _)).mp
    ((ker_len e hy hp).symm.trans h) |>.2

theorem zero_len_tensor (hy : v.IsLocal Y) (h : e.len Y = 0) (X : R.C) :
    e.len (X ⊗ₒ Y) = 0 := by
  obtain ⟨A,p,hA,hp⟩ := R.cover' X
  have : IsBundle A := ⟨hA⟩
  refine e.zero_len_epic (hy.tensor_left A) ((R.rightExact_right Y).map_epic hp)
    ((e.len_tensor (.of A) hy).trans ?_)
  rw [h,mul_zero]

theorem len_tensor_epic (hy : v.IsLocal Y) (hp : p.Epic) (h : e.len Y = e.len Z) (X : R.C) :
    e.len (X ⊗ₒ Y) = e.len (X ⊗ₒ Z) := by
  have hk := hy.of_monic p.ker.incl_monic
  have hz : e.len p.ker.obj = 0 := by linarith [ker_len e hy hp]
  obtain ⟨hh,hp'⟩ := R.rightExact_left X p.exact_ker hp
  refine (ker_len e (hy.tensor_left _) hp').trans ?_
  rw [← hh.range,e.zero_len_epic (hk.tensor_left _) (Mor.factor_epic _)
    (e.zero_len_tensor hk hz X),zero_add]
  rfl

end Place.Eval

open Place

namespace Tint

private abbrev shadow (a : v.Lat R.unit) : Sb (tUnit R.C) :=
  R.unit.shadow a.form

private theorem edge {a : v.Lat R.unit} (ha : a ≤ 0) : a.Edge 0 (shadow a).quot :=
  Form.Edge.of_shadow R.unit ha _ (shadow a).proj_epic (Sb.ker_proj _)

private theorem same {a b : v.Lat R.unit} (e : v.Eval)
    (h : a ≤ b) (hb : b ≤ 0) (he : e.value a = e.value b) (X : R.C) :
    e.len (X ⊗ₒ (shadow a).quot) = e.len (X ⊗ₒ (shadow b).quot) := by
  have ha := h.trans hb
  exact e.len_tensor_epic (edge ha).isLocal
    (Sb.quotOfLE_epic ((R.unit.shadow_le_shadow ha hb).mpr h))
    (by rw [← e.value_sub (edge ha), ← e.value_sub (edge hb),he]) X

private theorem scalar {d : ℝ} (hd : 0 ≤ d) :
    (v.scalarLat R.unit (-d)).Edge 0 (v.window (-d) 0) := by
  have h := Form.Edge.of_short (v.lineBundle (-d)) (v.lineBundle 0) (.refl _)
    (v.windowProj_short (neg_nonpos.mpr hd)) (v.map_step (neg_nonpos.mpr hd))
  rw [Form.reframe_refl,form_lineBundle,form_lineBundle,v.path_zero] at h
  change Form.Edge _ _ _
  rw [form_scalarLat,Form.shift]
  change Form.Edge (v.path (-d) + 0) _ _
  rw [add_zero]
  exact h

private theorem quot_iso (a : v.Lat R.unit) (X : R.C) :
    Nonempty (IsoA (a.form.eclipse (⊤ : Sb X)).quot (X ⊗ₒ (shadow a).quot)) := by
  let S := a.form.eclipse (⊤ : Sb X)
  suffices Nonempty (IsoA S.quot ((shadow a).quot ⊗ₒ X)) from ⟨this.some.trans (tBraid ..)⟩
  refine ⟨((tLUnit X).hom_epic.seq S.proj_epic).iso
    ((R.rightExact_right X).map_epic (shadow a).proj_epic) ?_⟩
  rw [Mor.ker_seq, Sb.ker_proj, ← (R.rightExact_right X).sub_eq_ker_proj,
    ← Sb.tensor_top]
  unfold S
  rw [Form.eclipse, Mor.pull_push, (tLUnit X).hom_monic.ker, sup_bot_eq]

theorem len_eclipse {a : v.Lat R.unit} (ha : a ≤ 0) (e : v.Eval)
    (hs : ∀ x y : v.Lat R.unit, e.value (x ⊔ y) = max (e.value x) (e.value y))
    (X : R.C) :
    e.len (a.form.eclipse (⊤ : Sb X)).quot = e.trace X (-e.value a) := by
  rw [e.isState.iso (quot_iso a X).some]
  let d := -e.value a
  have hd : 0 ≤ d := neg_nonneg.mpr ((e.value_mono ha).trans_eq (e.value_zero))
  let b := v.scalarLat R.unit (-d)
  have hw : b.Edge 0 _ := scalar hd
  have hb := hw.le
  have he : e.value b = e.value a := by
    rw [e.value_scalar, show R.unit.rank = 1 from R.rank_unit,one_mul,neg_neg]
  rw [same e le_sup_left (sup_le ha hb) (by rw [hs,he,max_self]),
    ← same e le_sup_right (sup_le ha hb) (by rw [hs,he,max_self])]
  exact e.isState.iso ((IsoA.refl X).tensor ((edge hb).unique hw).some)

theorem loss_integral {a : v.Lat R.unit} (ha : a ≤ 0)
    (hs : ∀ e : v.Eval, ∀ x y : v.Lat R.unit,
      e.value (x ⊔ y) = max (e.value x) (e.value y))
    (X : R.C) :
    loss a.form X = (∫ e : v.Eval, e.trace X (-e.value a) ∂v.law) * v.weight := by
  have h : v.IsLocal (a.form.eclipse (⊤ : Sb X)).quot :=
    ((edge ha).isLocal.tensor_left X).of_iso (quot_iso a X).some
  simp_rw [← fun e => len_eclipse ha e (hs e)]
  rw [v.integral_len h,Place.len,div_mul_cancel₀ _ v.weight_pos.ne',R.deg_quot]
  rfl

end Tint

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

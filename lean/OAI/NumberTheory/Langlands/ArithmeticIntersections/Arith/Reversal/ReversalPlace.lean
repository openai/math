module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line

/-!
# Reversal of places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

variable {P : R.G}

def scalar (u : R.UnitForm) : S.UnitForm := (r.form u).reframe r.unit.symm

theorem scalar_reframe (u : R.UnitForm) : (r.scalar u).reframe r.unit = r.form u := by
  rw [scalar, ← Form.reframe_trans, IsoA.symm_trans_self, Form.reframe_refl]

theorem form_vadd (u : R.UnitForm) (L : Form P) :
    r.form (u +ᵥ L) = r.scalar u +ᵥ r.form L := by
  rw [Form.vadd_def, form_reframe, form_tensor, ← scalar_reframe,
    Form.tensor_reframe_left, Form.vadd_def, ← Form.reframe_trans, ← Form.reframe_trans]
  exact congrArg _ (IsoA.ext (r.mon.lunit P))

theorem scalar_zero : r.scalar 0 = 0 := by
  change (r.form R.unit.form).reframe _ = S.unit.form
  rw [form_unit, ← Form.reframe_trans, IsoA.self_trans_symm, Form.reframe_refl]

theorem scalar_add (u u' : R.UnitForm) : r.scalar (u + u') = r.scalar u + r.scalar u' := by
  change (r.form (u +ᵥ u')).reframe _ = _
  rw [form_vadd, Form.vadd_reframe]; rfl

theorem symm_scalar_scalar (u : R.UnitForm) : r.symm.scalar (r.scalar u) = u := by
  rw [scalar, scalar, form_reframe, symm_form_form, ← Form.reframe_trans, ← Form.reframe_trans]
  have e : r.bounce (tUnit R.G) =
      r.symm.unit.trans (r.symm.g.iso r.unit.symm) :=
    IsoA.ext r.ret.respects.unit.symm
  have h : (r.bounce (tUnit R.G)).symm =
      (r.symm.g.iso r.unit.symm).symm.trans r.symm.unit.symm := by rw [e]; rfl
  rw [← h, IsoA.self_trans_symm, Form.reframe_refl]

theorem scalar_antitone : Antitone r.scalar :=
  fun _ _ h => Form.reframe_mono (r.form_le_form.mpr h) _

/-- Transport place by reversal. -/
def place (v : R.Place) : S.Place where
  path a := r.scalar (v.path (-a))
  weight := v.weight
  weight_pos := v.weight_pos
  path_mono _ _ h := r.scalar_antitone (v.path_mono (neg_le_neg h))
  path_zero := by rw [neg_zero, v.path_zero]; exact r.scalar_zero
  path_add a b := by rw [neg_add, v.path_add]; exact r.scalar_add _ _
  path_deg a := by rw [scalar, Form.deg_reframe, deg_form, v.path_deg, mul_neg, neg_neg]

theorem reflects (v : R.Place) : r.Reflects v (r.place v) where
  weight := rfl
  fits := by
    intro a b hab
    rw [Bundle.fits_iff_form, Place.form_lineBundle,
      ← r.form_form, Place.form_lineBundle]
    rw [show a = -b from (eq_neg_iff_add_eq_zero.mpr hab)]
    exact r.scalar_reframe _

variable {r} {v : R.Place} {w : S.Place}

theorem Reflects.path_eq (h : r.Reflects v w) {a b : ℝ} (e : a + b = 0) :
    r.scalar (v.path a) = w.path b := by
  have t := (h.fits e).form_eq
  rw [Place.form_lineBundle, ← r.form_form, Place.form_lineBundle] at t
  rw [scalar, ← t, ← Form.reframe_trans, IsoA.self_trans_symm, Form.reframe_refl]

theorem Reflects.form_shift (h : r.Reflects v w) (L : Form P) {a b : ℝ} (e : a + b = 0) :
    r.form (L.shift v a) = (r.form L).shift w b := by
  rw [Form.shift, Form.shift, form_vadd, h.path_eq e]

private theorem place_ext {v w : R.Place} (h : v.path = w.path) (h' : v.weight = w.weight) :
    v = w := by
  cases v; cases w; simp_all

theorem Reflects.place_eq (h : r.Reflects v w) : r.place v = w :=
  place_ext (funext fun _ => h.path_eq (neg_add_cancel _)) h.weight.symm

theorem reflects_iff : r.Reflects v w ↔ r.place v = w :=
  ⟨Reflects.place_eq, fun e => e ▸ r.reflects v⟩

variable (r)

@[simp] theorem symm_place_place (v : R.Place) : r.symm.place (r.place v) = v :=
  (r.reflects v).symm.place_eq

namespace Reflects

variable {r} (h : r.Reflects v w)
include h

/-- Reversal commutes with shift up to iso integral over identity. -/
theorem fits_shift (A : R.Bundle) {a b : ℝ} (e : a + b = 0) :
    ((r.bundle A).shift w b).Fits (r.bundle (A.shift v a)) (.refl _) := by
  rw [Bundle.fits_iff_form, Form.reframe_refl, ← r.form_form, ← Bundle.shift_form,
    ← Bundle.shift_form, ← r.form_form, h.form_shift _ e]

def shiftIso (A : R.Bundle) {a b : ℝ} (e : a + b = 0) :
    IsoA (w.shift b (r.bundle A).obj) (r.bundle (A.shift v a)).obj :=
  (h.fits_shift A e).lift

def lineIso {a b : ℝ} (e : a + b = 0) :
    IsoA (w.line b) (r.bundle (v.lineBundle a)).obj :=
  (h.fits e).lift

end Reflects

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

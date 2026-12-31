module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PathUnit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip

/-!
# Shifts of forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {P Q : R.G}

namespace Form

variable (L : Form P) (M : Form Q)

theorem vadd_bip (u : R.UnitForm) :
    u +ᵥ (L.bip M) = (u +ᵥ L).bip (u +ᵥ M) := by
  refine le_antisymm ((le_bip_iff ..).mpr ?_) ((bip_le_iff ..).mpr ?_)
  · exact ⟨(L.integral_fst M).vadd le_rfl, (L.integral_snd M).vadd le_rfl⟩
  · exact ⟨(L.integral_inl M).vadd le_rfl, (L.integral_inr M).vadd le_rfl⟩

variable (v : R.Place)

/-- Shift at v (by tensoring with the line). -/
def shift (a : ℝ) : Form P := v.path a +ᵥ L

@[simp] theorem shift_zero : L.shift v 0 = L := by
  unfold shift
  rw [v.path_zero]
  exact zero_vadd _ _

@[simp] theorem shift_shift (a b : ℝ) : (L.shift v a).shift v b = L.shift v (a + b) := by
  rw [add_comm]
  unfold shift
  rw [← add_vadd, v.path_add]
  rfl

theorem shift_comm (w : R.Place) (a b : ℝ) :
    (L.shift v a).shift w b = (L.shift w b).shift v a := by
  unfold shift
  rw [← add_vadd, add_comm, add_vadd]

theorem shift_mono {L M : Form P} {a b : ℝ} (h : L ≤ M) (k : a ≤ b) :
    L.shift v a ≤ M.shift v b :=
  vadd_mono (v.path_mono k) h

theorem Integral.shift {L : Form P} {M : Form Q} {f : Mor P Q} (h : L.Integral M f)
    {a b : ℝ} (k : a ≤ b) :
    (L.shift v a).Integral (M.shift v b) f :=
  h.vadd (v.path_mono k)

@[simp] theorem integral_shift_iff (a : ℝ) (f : Mor P Q) :
    (L.shift v a).Integral (M.shift v a) f ↔ L.Integral M f :=
  ⟨fun h => by simpa using h.shift v (le_refl (-a)), fun h => h.shift v le_rfl⟩

@[simp] theorem shift_le_shift (Y : Form P) (a : ℝ) :
    L.shift v a ≤ Y.shift v a ↔ L ≤ Y := by simp [le_iff]

theorem shift_reframe (e : IsoA P Q) (a : ℝ) :
    (L.shift v a).reframe e = (L.reframe e).shift v a :=
  vadd_reframe ..

theorem shift_tensor (a : ℝ) :
    (L.shift v a).tensor M = (L.tensor M).shift v a :=
  vadd_tensor ..

theorem tensor_shift (a : ℝ) :
    L.tensor (M.shift v a) = (L.tensor M).shift v a :=
  tensor_vadd ..

theorem shift_tensor_shift (a b : ℝ) :
    (L.shift v a).tensor (M.shift v b) = (L.tensor M).shift v (a + b) := by
  rw [tensor_shift, shift_tensor, shift_shift]

theorem shift_bip (a : ℝ) :
    (L.bip M).shift v a = (L.shift v a).bip (M.shift v a) :=
  vadd_bip ..

end Form

theorem Bundle.shift_form (A : R.Bundle) (v : R.Place) (a : ℝ) :
    A.form.shift v a = (A.shift v a).form :=
  (A.form_shift v a).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Line forms under tensor product

`R.UnitForm` : a form on the generic unit. An additive monoid, acting
on forms. The tensor action uses the left unitor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

/-- Form on the generic unit. -/
abbrev UnitForm (R : Arith) := Form (tUnit R.G)

variable {R : Arith} {P Q S : R.G}

namespace Form

open CategoryTheory.Langlands

variable (L : Form P) (M : Form Q) (N : Form S)

theorem reframe_tLUnit :
    (R.unit.form.tensor L).reframe (tLUnit P) = L := by
  induction L using Form.induction with
  | _ A =>
    rw [Bundle.tensor_form, reframe_eq_iff, Bundle.integral_form, Bundle.integral_form]
    exact ⟨⟨_, A.map_tLUnit_hom⟩, _, A.map_tLUnit_inv⟩

theorem reframe_tRUnit :
    (L.tensor R.unit.form).reframe (tRUnit P) = L := by
  induction L using Form.induction with
  | _ A =>
    rw [Bundle.tensor_form, reframe_eq_iff, Bundle.integral_form, Bundle.integral_form]
    exact ⟨⟨_, A.map_tRUnit_hom⟩, _, A.map_tRUnit_inv⟩

theorem reframe_tBraid :
    (L.tensor M).reframe (tBraid P Q) = M.tensor L := by
  induction L using Form.induction; rename_i A
  induction M using Form.induction; rename_i B
  rw [Bundle.tensor_form, Bundle.tensor_form, reframe_eq_iff,
    Bundle.integral_form, Bundle.integral_form]
  exact ⟨⟨_, A.map_tBraid_hom B⟩, _, A.map_tBraid_inv B⟩

theorem reframe_tAssoc :
    ((L.tensor M).tensor N).reframe (tAssoc P Q S) = L.tensor (M.tensor N) := by
  induction L using Form.induction; rename_i A
  induction M using Form.induction; rename_i B
  induction N using Form.induction; rename_i C
  simp only [Bundle.tensor_form, reframe_eq_iff, Bundle.integral_form]
  exact ⟨⟨_, A.map_tAssoc_hom B C⟩, _, A.map_tAssoc_inv B C⟩

theorem tensor_reframe_left (e : IsoA P S) :
    (L.reframe e).tensor M = (L.tensor M).reframe (e.tensor (.refl Q)) := by
  rw [← tensor_reframe, reframe_refl]

theorem tensor_reframe_right (e : IsoA Q S) :
    L.tensor (M.reframe e) = (L.tensor M).reframe ((IsoA.refl P).tensor e) := by
  rw [← tensor_reframe, reframe_refl]

/-! ## Additive structure -/

instance : Zero R.UnitForm := ⟨R.unit.form⟩
instance : VAdd R.UnitForm (Form P) := ⟨fun a L => (a.tensor L).reframe (tLUnit P)⟩
instance : Add R.UnitForm := ⟨(· +ᵥ ·)⟩

theorem vadd_def (a : R.UnitForm) (L : Form P) :
    a +ᵥ L = (a.tensor L).reframe (tLUnit P) := rfl

theorem vadd_def' (a : R.UnitForm) (L : Form P) :
    a +ᵥ L = (L.tensor a).reframe (tRUnit P) := by
  rw [vadd_def, ← a.reframe_tBraid L, ← reframe_trans]
  exact congrArg _ (IsoA.ext (tBraid_tRUnit P).symm)

variable (a b : R.UnitForm)

theorem vadd_reframe (e : IsoA P Q) :
    (a +ᵥ L).reframe e = a +ᵥ L.reframe e := by
  rw [vadd_def, vadd_def, tensor_reframe_right, ← reframe_trans, ← reframe_trans]
  exact congrArg _ (IsoA.ext (tLUnit_nat e.hom).symm)

theorem vadd_tensor :
    (a +ᵥ L).tensor M = a +ᵥ L.tensor M := by
  rw [vadd_def, tensor_reframe_left, vadd_def,
      ← reframe_tAssoc, ← reframe_trans]
  exact congrArg _ (IsoA.ext (tAssoc_tLUnit P Q).symm)

theorem tensor_vadd :
    L.tensor (a +ᵥ M) = a +ᵥ L.tensor M := by
  rw [← reframe_tBraid, vadd_tensor, vadd_reframe, reframe_tBraid]

theorem vadd_assoc' (a b : R.UnitForm) (L : Form P) :
    (a + b) +ᵥ L = a +ᵥ (b +ᵥ L) := by
  change ((a +ᵥ b).tensor L).reframe _ = _
  rw [vadd_tensor, vadd_reframe]; rfl

instance : AddCommMonoid R.UnitForm where
  zero_add := reframe_tLUnit
  add_zero a := by
    change ((a.tensor R.unit.form).reframe (tLUnit (tUnit R.G))) = _
    rw [tLUnit_tUnit, reframe_tRUnit]
  add_assoc := vadd_assoc'
  add_comm a b := by
    change a +ᵥ b = b +ᵥ a
    rw [vadd_def, vadd_def', tLUnit_tUnit]
  nsmul := nsmulRec

instance : AddAction R.UnitForm (Form P) where
  zero_vadd := reframe_tLUnit
  add_vadd := vadd_assoc'

theorem vadd_mono {a b : R.UnitForm} {L M : Form P} (h : a ≤ b) (g : L ≤ M) :
    a +ᵥ L ≤ b +ᵥ M :=
  reframe_mono (tensor_mono h g) _

instance : IsOrderedAddMonoid R.UnitForm where
  add_le_add_left := fun _ _ h _ => vadd_mono h le_rfl

theorem Integral.vadd {a b : R.UnitForm} {L : Form P} {M : Form Q} {f : Mor P Q}
    (hf : L.Integral M f) (h : a ≤ b) :
    (a +ᵥ L).Integral (b +ᵥ M) f := by
  rw [le_iff] at h
  have t := ((a.tensor L).integral_reframe_inv (tLUnit P)).seq
    ((h.tensor hf).seq ((b.tensor M).integral_reframe_hom (tLUnit Q)))
  simpa [vadd_def, tLUnit_nat] using t

end Form
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

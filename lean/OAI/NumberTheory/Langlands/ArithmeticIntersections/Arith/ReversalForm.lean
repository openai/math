module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-!
# Reversal of forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

theorem Bundle.fits_iff_form (A B : R.Bundle) (e : IsoA A.gen B.gen) :
    A.Fits B e ↔ A.form.reframe e = B.form := by
  rw [Form.reframe_eq_iff, integral_form, integral_form]
  exact ⟨fun h => ⟨h.hom, h.inv⟩, fun h => ⟨h.1, h.2⟩⟩

theorem Bundle.Fits.form_eq {A B : R.Bundle} {e : IsoA A.gen B.gen} (h : A.Fits B e) :
    A.form.reframe e = B.form :=
  (A.fits_iff_form B e).mp h

namespace Reversal

open CategoryTheory.Langlands

variable {S : Arith} (r : Reversal R S) {P Q : R.G}

def form (L : Form P) : Form (r.g P) := (r.bundle L.rep).form

theorem deg_form (L : Form P) : (r.form L).deg = -L.deg :=
  (r.bundle L.rep).deg_form.trans (r.deg_bundle L.rep)

theorem integral_form (L : Form P) (M : Form Q) (f : Mor P Q) :
    (r.form M).Integral (r.form L) (r.g.map f) ↔ L.Integral M f := by
  unfold form
  rw [Bundle.integral_form]
  exact r.integral_iff L.rep M.rep f

theorem form_le_form {L M : Form P} : r.form M ≤ r.form L ↔ L ≤ M := by
  rw [Form.le_iff, Form.le_iff, ← r.g.map_aid, integral_form]

theorem form_form (A : R.Bundle) : r.form A.form = (r.bundle A).form := by
  have h₁ := (r.integral_iff _ _ _).mpr A.integral_toRep
  have h₂ := (r.integral_iff _ _ _).mpr A.integral_ofRep
  rw [Contra.map_aid] at h₁ h₂
  unfold form
  rw [le_antisymm_iff, Form.le_iff, Form.le_iff, Bundle.integral_form, Bundle.integral_form]
  exact ⟨h₁, h₂⟩

theorem form_reframe (L : Form P) (e : IsoA P Q) :
    r.form (L.reframe e) = (r.form L).reframe (r.g.iso e).symm := by
  rw [eq_comm, Form.reframe_eq_iff, IsoA.symm_hom, IsoA.symm_inv, Contra.iso_inv,
    Contra.iso_hom, integral_form, integral_form]
  exact ⟨L.integral_reframe_inv e, L.integral_reframe_hom e⟩

theorem form_tensor (L : Form P) (M : Form Q) :
    r.form (L.tensor M) = ((r.form L).tensor (r.form M)).reframe (r.mul P Q) := by
  induction L using Form.induction with
  | _ A =>
    induction M using Form.induction with
    | _ B =>
      rw [Bundle.tensor_form, form_form, form_form, form_form, Bundle.tensor_form]
      exact (r.fits_mul A B).form_eq.symm

theorem form_unit : r.form R.unit.form = S.unit.form.reframe r.unit := by
  rw [form_form]
  exact (r.fits_unit).form_eq.symm

theorem symm_form_form (L : Form P) : r.symm.form (r.form L) = L.reframe (r.bounce P) := by
  induction L using Form.induction with
  | _ A =>
    rw [form_form, form_form]
    exact (r.fits_bounce A).form_eq.symm

theorem form_symm_form (M : Form (r.g P)) :
    r.form ((r.symm.form M).reframe (r.bounce P).symm) = M := by
  have e : (r.symm.bounce (r.g P)).trans (r.g.iso (r.bounce P).symm).symm = .refl _ :=
    IsoA.ext (by simp [tri])
  have h : r.form (r.symm.form M) = _ := r.symm.symm_form_form M
  rw [form_reframe, h, ← Form.reframe_trans, e, Form.reframe_refl]

def formEquiv (P : R.G) : Form P ≃o (Form (r.g P))ᵒᵈ where
  toFun := r.form
  invFun M := (r.symm.form M).reframe (r.bounce P).symm
  left_inv L := by
    dsimp only
    rw [symm_form_form, ← Form.reframe_trans, IsoA.self_trans_symm, Form.reframe_refl]
  right_inv M := r.form_symm_form M
  map_rel_iff' := r.form_le_form

theorem form_surjective : Function.Surjective (r.form (P := P)) :=
  (r.formEquiv P).surjective

end Reversal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

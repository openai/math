module

import Mathlib.Algebra.Algebra.Basic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Maps

/-! # dlog on units -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

variable {R A S B : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    (f : R →+* A) {g : S →+* B}

def dlog (u : Aˣ) : Forms f := (↑u⁻¹ : A) • D f (u : A)

lemma dlog_mem (u : Aˣ) : dlog f u ∈ grade f 1 :=
  (grade f 1).smul_mem _ (D_mem ..)

lemma smul_dlog (u : Aˣ) : (u : A) • dlog f u = D f (u : A) := by
  rw [dlog, ← mul_smul, Units.mul_inv, one_smul]

lemma dlog_mul (u v : Aˣ) : dlog f (u*v) = dlog f u + dlog f v := by
  apply (u*v).isUnit.smul_left_cancel.mp
  rw [smul_dlog, Units.val_mul, D_mul, smul_add, mul_smul _ _ (dlog f v), mul_comm (u:A),
    mul_smul, smul_dlog, smul_dlog, add_comm]

@[simp] lemma dlog_one : dlog f 1 = 0 := by simp [dlog,D_one]

@[simp] lemma dlog_inv (u : Aˣ) : dlog f u⁻¹ = -dlog f u := by
  rw [eq_neg_iff_add_eq_zero, ← dlog_mul, inv_mul_cancel, dlog_one]

@[simp] lemma d_dlog (u : Aˣ) : d f (dlog f u) = 0 := by
  have z := congrArg (d f) (smul_dlog f u)
  have m : D f ↑u * dlog f u = 0 := by
    rw [dlog, mul_smul_comm, D_sq, smul_zero]
  apply u.isUnit.smul_left_cancel.mp
  simpa only [d_smul, d_D, m, zero_add, smul_zero] using z

variable {f}

lemma map_dlog (i : A →+* B) (allow : Allows f g i) (u : Aˣ) :
    map i allow (dlog f u) = dlog g (Units.map i.toMonoidHom u) := by
  rw [dlog, map_form_smul, map_D]
  rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

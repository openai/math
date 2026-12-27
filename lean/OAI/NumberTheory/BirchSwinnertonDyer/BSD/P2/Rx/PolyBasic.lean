module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Poly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic

/-!
# Section polynomials of prescriptions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx

variable (P Q : Rx) (D : Pole × Pole)


@[simp] lemma predLen_zero (a b) : predLen 0 a b = a * b := by simp [predLen]

@[simp] lemma B_zero : B 0 D = D.1.width * D.2.width := predLen_zero ..

lemma B_def :
    P.B D = (D.1.width - P.mu) * (D.2.width - P.nu) - P.seam.energy := rfl

lemma B_le : P.B D ≤ (D.1.width - P.mu) * (D.2.width - P.nu) :=
  sub_le_self _ P.seam.energy_nonneg

lemma B_ofSeam (p : Profile) :
    (ofSeam p).B D = (D.1.width - p.mu) * (D.2.width - p.nu) - p.energy := by
  simp [B_def]

lemma B_ofX (x : Pole) : (ofX x).B D = (D.1.width - x.width) * D.2.width := by
  simp [B_def]

lemma B_ofY (y : Pole) : (ofY y).B D = D.1.width * (D.2.width - y.width) := by
  simp [B_def]


lemma B_ofPins (A : Pole × Pole) :
    (ofPins A).B D = (D.1.width - A.1.width) * (D.2.width - A.2.width) := by
  simp [B_def]

@[simp] lemma predLen_transpose (a b) :
    P.transpose.predLen a b = P.predLen b a := by
  simp only [predLen, mu_transpose, nu_transpose, seam_transpose, Profile.energy_transpose]
  rw [mul_comm]

@[simp] lemma B_transpose : P.transpose.B D = P.B D.swap :=
  P.predLen_transpose ..

lemma predLen_smul (a b r : ℝ) :
    (r • P).predLen (r*a) (r*b) = r^2 * P.predLen a b := by
  simp [predLen]
  ring

lemma B_smul (r : ℝ) : (r • P).B (r • D) = r^2 * P.B D := by
  simpa only [B, Prod.smul_fst, Prod.smul_snd, Pole.width_smul]
    using P.predLen_smul D.1.width D.2.width r

lemma B_add_pins (A : Pole × Pole) :
    (P + ofPins A).B D = P.B (D - A) := by
  simp [B_def]
  ring

lemma B_absorb : P.B D = (ofSeam P.seam).B (D - P.pins) := by
  rw [← B_add_pins, decomp]

lemma B_add_x (x : Pole) :
    P.B (D + (x,0)) = P.B D + x.width * (D.2.width - P.nu) := by
  simp [B_def]
  ring

lemma B_add_y (y : Pole) :
    P.B (D + (0,y)) = P.B D + y.width * (D.1.width - P.mu) := by
  simp [B_def]
  ring

lemma B_sub_x (x : Pole) :
    P.B (D - (x,0)) = P.B D - x.width * (D.2.width - P.nu) := by
  simp [B_def]
  ring

lemma B_sub_y (y : Pole) :
    P.B (D - (0,y)) = P.B D - y.width * (D.1.width - P.mu) := by
  simp [B_def]
  ring

lemma predLen_add (a b) :
    (P+Q).predLen a b =
      P.predLen a b + Q.predLen a b - a * b + P.contact Q := by
  rw [predLen, predLen, predLen, mu_add, nu_add, seam_add,
    Profile.energy_add, contact]
  ring

lemma B_add : (P+Q).B D = P.B D + Q.B D - B 0 D + P.contact Q := by
  rw [B_zero]
  exact P.predLen_add Q _ _

lemma contact_eq : P.contact Q = (P+Q).B D - P.B D - Q.B D + B 0 D := by
  rw [B_add]
  ring

@[simp] lemma contact_zero : P.contact 0 = 0 := by simp [contact]

@[simp] lemma zero_contact : contact 0 P = 0 := by simp [contact]

@[simp] lemma contact_ofX (x) : P.contact (ofX x) = P.nu * x.width := by simp [contact]
@[simp] lemma contact_ofY (y) : P.contact (ofY y) = P.mu * y.width := by simp [contact]

lemma contact_self : P.contact P = 2 * (P.mu * P.nu - P.seam.energy) := by
  rw [contact, Profile.cross_self]
  ring

@[simp] lemma contact_transpose : P.transpose.contact Q.transpose = P.contact Q := by
  simp [contact, Profile.cross, ← Profile.transpose_add, add_comm]


lemma contact_smul (r : ℝ) :
    (r • P).contact (r • Q) = r^2 * P.contact Q := by
  rw [contact, contact, Profile.cross, Profile.cross, seam_smul, seam_smul, ← smul_add]
  simp only [Profile.energy_smul, mu_smul, nu_smul]
  ring

section Bilinear

variable {P Q} {R : Rx}

lemma contact_add_left (hp : P.seam.BV) (hq : Q.seam.BV) (hr : R.seam.BV) :
    (P+Q).contact R = P.contact R + Q.contact R := by
  rw [contact, contact, contact, mu_add, nu_add, seam_add, hp.cross_add_left hq hr]
  ring

lemma contact_add_right (hp : P.seam.BV) (hq : Q.seam.BV) (hr : R.seam.BV) :
    P.contact (Q+R) = P.contact Q + P.contact R := by
  rw [contact_comm, contact_add_left hq hr hp, contact_comm Q, contact_comm R]

lemma contact_smul_left (hp : P.seam.BV) (hq : Q.seam.BV) (r : ℝ) :
    (r • P).contact Q = r * P.contact Q := by
  rw [contact, contact, mu_smul, nu_smul, seam_smul, hp.cross_smul_left hq]
  ring

lemma contact_smul_right (hp : P.seam.BV) (hq : Q.seam.BV) (r : ℝ) :
    P.contact (r • Q) = r * P.contact Q := by
  rw [contact_comm, contact_smul_left hq hp, contact_comm]

end Bilinear

@[simp] lemma wide_transpose : P.transpose.Wide D ↔ P.Wide D.swap := by
  simp [Wide, and_comm]

@[simp] lemma wide_zero : Wide 0 D ↔ 0 < D.1.width ∧ 0 < D.2.width := by simp [Wide]

lemma wide_add_pins (A) : (P + ofPins A).Wide D ↔ P.Wide (D - A) := by
  simp [Wide, lt_sub_iff_add_lt]

lemma wide_absorb : P.Wide D ↔ (ofSeam P.seam).Wide (D - P.pins) := by
  rw [← wide_add_pins, decomp]

lemma wide_smul {r : ℝ} (hr : 0 < r) :
    (r • P).Wide (r • D) ↔ P.Wide D := by
  simp [Wide, hr]

variable {P Q D} {D' : Pole × Pole}

lemma Wide.mono (h : P.Wide D) (hle : D ≤ D') : P.Wide D' :=
  ⟨h.1.trans_le (Pole.width_le_width hle.1), h.2.trans_le (Pole.width_le_width hle.2)⟩

lemma Wide.of_le (h : Q.Wide D) (hle : P ≤ Q) : P.Wide D :=
  ⟨(mu_mono hle).trans_lt h.1, (nu_mono hle).trans_lt h.2⟩

lemma Wide.transpose (h : P.Wide D) : P.transpose.Wide D.swap :=
  (wide_transpose P _).mpr h

lemma Wide.widths_pos (h : P.Wide D) (hp : 0 ≤ P) :
    0 < D.1.width ∧ 0 < D.2.width :=
  (wide_zero D).mp (h.of_le hp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx

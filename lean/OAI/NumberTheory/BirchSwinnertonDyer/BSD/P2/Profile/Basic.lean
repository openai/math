module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Core.Core


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile

open P1 Common
open scoped Matrix Matrix.Norms.Frobenius

variable {p q : Profile} {F : Level}

lemma AtLevel.energy_eq_spectral (hp : p.AtLevel F) :
    p.energy = spectralEnergy F (p.signalDown F) := by
  exact Core.energy_eq_spectral hp

/-- The energy may be calculated at any level to which the profile descends. -/
lemma AtLevel.energy_eq (hp : p.AtLevel F) :
    p.energy = (∑ r : Irr F.G, ∑' y : ℝ, (mult r y : ℝ) * ‖p.fourier F r y‖ ^ 2) / 2 :=
  hp.energy_eq_spectral

lemma AtLevel.isNull_iff (hp : p.AtLevel F) :
    p.IsNull ↔ ∀ (r : Irr F.G) (y : ℝ), mult r y ≠ 0 → p.fourier F r y = 0 := by
  exact Core.isNull_iff hp

lemma BV.fourier_summable (hp : p.BV) (F : Level) (r : Irr F.G) :
    Summable (fun y : ℝ => (mult r y : ℝ) * ‖p.fourier F r y‖ ^ 2) := by
  exact Core.fourier_summable hp F r

section

variable (p q) (F : Level) (r : Irr F.G) (y : ℝ)

@[simp] lemma fourier_add : (p+q).fourier F r y = p.fourier F r y + q.fourier F r y := by
  exact Core.fourier_add p q F r y

@[simp] lemma fourier_smul (a : ℝ) : (a • p).fourier F r y = a • p.fourier F r y := by
  exact Core.fourier_smul p F r y a

def fourierLinear : Profile →ₗ[ℝ] r.Mat where
  toFun p := p.fourier F r y
  map_add' _ _ := fourier_add ..
  map_smul' _ _ := fourier_smul ..

@[simp] lemma fourierLinear_apply : fourierLinear F r y p = p.fourier F r y := rfl
@[simp] lemma fourier_zero : fourier 0 F r y = 0 := map_zero (fourierLinear F r y)
@[simp] lemma fourier_neg : (-p).fourier F r y = -p.fourier F r y := map_neg (fourierLinear F r y) p
@[simp] lemma fourier_sub : (p-q).fourier F r y = p.fourier F r y - q.fourier F r y :=
  map_sub (fourierLinear F r y) p q

lemma fourier_sum {ι : Type*} (s : Finset ι) (p : ι → Profile) :
    (∑ i ∈ s, p i).fourier F r y = ∑ i ∈ s, (p i).fourier F r y := map_sum (fourierLinear F r y) ..

end

namespace IsNull

@[simp] lemma zero : IsNull 0 := by
  simp [isNull_def]

lemma fourier_eq_zero (hp : p.IsNull) (hpF : p.AtLevel F)
    (r : Irr F.G) (y : ℝ) : mult r y ≠ 0 → p.fourier F r y = 0 :=
  hpF.isNull_iff.mp hp r y

lemma add (hp : p.IsNull) (hq : q.IsNull) : (p + q).IsNull := by
  obtain ⟨F,hpF,hqF⟩ := p.common_level q
  refine (hpF.add hqF).isNull_iff.mpr fun r y hy ↦ ?_
  rw [fourier_add, hp.fourier_eq_zero hpF r y hy, hq.fourier_eq_zero hqF r y hy, add_zero]

lemma smul (hp : p.IsNull) (a : ℝ) : (a • p).IsNull := by
  obtain ⟨F,hpF⟩ := p.level
  refine (hpF.smul a).isNull_iff.mpr fun r y hy ↦ ?_
  rw [fourier_smul, hp.fourier_eq_zero hpF r y hy, smul_zero]

end IsNull

def nulls : Submodule ℝ Profile where
  carrier := {p | p.IsNull}
  zero_mem' := IsNull.zero
  add_mem' := IsNull.add
  smul_mem' a _ hp := IsNull.smul hp a

@[simp] lemma mem_nulls : p ∈ nulls ↔ p.IsNull := .rfl

lemma IsNull.neg (hp : p.IsNull) : (-p).IsNull := nulls.neg_mem hp

lemma IsNull.sub (hp : p.IsNull) (hq : q.IsNull) : (p-q).IsNull := nulls.sub_mem hp hq

lemma IsNull.sum {ι : Type*} {s : Finset ι} {p : ι → Profile}
    (h : ∀ i ∈ s, (p i).IsNull) : (∑ i ∈ s, p i).IsNull :=
  nulls.sum_mem h

@[simp] lemma isNull_neg_iff : (-p).IsNull ↔ p.IsNull := nulls.neg_mem_iff

lemma AtLevel.isNull_sub_iff (hp : p.AtLevel F) (hq : q.AtLevel F) :
    (p-q).IsNull ↔ ∀ (r : Irr F.G) (y : ℝ), mult r y ≠ 0 →
      p.fourier F r y = q.fourier F r y := by
  simp only [(hp.sub hq).isNull_iff, fourier_sub, sub_eq_zero]

lemma AtLevel.isNull_sub_iff_packetEq (hp : p.AtLevel F) (hq : q.AtLevel F) :
    (p-q).IsNull ↔ PacketEq F (p.signalDown F) (q.signalDown F) := hp.isNull_sub_iff hq

lemma isNull_sub_comm : (p-q).IsNull ↔ (q-p).IsNull := by
  rw [← isNull_neg_iff, neg_sub]

lemma IsNull.energy_eq (h : (p-q).IsNull) : p.energy = q.energy := by
  obtain ⟨F,hp,hq⟩ := p.common_level q
  rw [hp.energy_eq_spectral, hq.energy_eq_spectral]
  exact ((hp.isNull_sub_iff_packetEq hq).mp h).spectralEnergy_eq

@[simp] lemma energy_zero : energy 0 = 0 := by
  obtain ⟨F,hF⟩ := (0 : Profile).level
  simp [hF.energy_eq]

lemma IsNull.energy_eq_zero (hp : p.IsNull) : p.energy = 0 :=
  (IsNull.energy_eq (q := 0) (by simpa using hp)).trans energy_zero

lemma BV.fourier_le_energy (hp : p.BV) (hpF : p.AtLevel F) (r : Irr F.G) (y : ℝ) :
    (mult r y : ℝ) * ‖p.fourier F r y‖ ^ 2 ≤ 2 * p.energy := by
  rw [hpF.energy_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ((hp.fourier_summable F r).le_tsum y (fun _ _ ↦ by positivity)).trans
    (Finset.single_le_sum (f := fun r => ∑' y, (mult r y : ℝ) * ‖p.fourier F r y‖ ^ 2)
      (fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity) (Finset.mem_univ r))

lemma BV.energy_eq_zero (hp : p.BV) : p.energy = 0 ↔ p.IsNull := by
  refine ⟨fun he ↦ ?_, IsNull.energy_eq_zero⟩
  obtain ⟨F,hF⟩ := p.level
  refine hF.isNull_iff.mpr fun r y hy ↦ ?_
  have h := hp.fourier_le_energy hF r y
  rw [he, mul_zero] at h
  by_contra hn
  exact (not_lt_of_ge h) (by positivity)

/-- Transport when all squared norms scale in the same way. -/
lemma transfer_sq (hp : p.AtLevel F) (hq : q.AtLevel F) (c : ℝ)
    (he : ∀ (r : Irr F.G) (y : ℝ), ‖p.fourier F r y‖ ^ 2 = c * ‖q.fourier F r y‖ ^ 2) :
    p.energy = c * q.energy ∧ (q.IsNull → p.IsNull) := by
  constructor
  · rw [hp.energy_eq, hq.energy_eq, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun y ↦ by rw [he, mul_left_comm]
  · intro h
    refine hp.isNull_iff.mpr fun r y hy ↦ ?_
    have he' := he r y
    rw [h.fourier_eq_zero hq r y hy] at he'
    simpa using he'

@[simp] lemma energy_smul (p : Profile) (a : ℝ) : (a • p).energy = a^2 * p.energy := by
  obtain ⟨F,hp⟩ := p.level
  exact (transfer_sq (hp.smul a) hp (a^2) (fun r y ↦ by
    rw [fourier_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])).1

@[simp] lemma energy_neg (p : Profile) : (-p).energy = p.energy := by
  simpa using energy_smul p (-1)

namespace AtLevel

lemma fourier_transpose (hp : p.AtLevel F) (r : Irr F.G) (y : ℝ) :
    p.transpose.fourier F r y = (p.fourier F r y)ᴴ := by
  exact Core.fourier_transpose hp r y

lemma fourier_left (hp : p.AtLevel F) (r : Irr F.G) (y : ℝ) (z : TimeAxis) :
    (p.left z).fourier F r y =
      Complex.exp (center y * z.t) • (p.fourier F r y * r.matrix ((F.res z.g)⁻¹)) := by
  exact Core.fourier_left hp r y z

lemma fourier_right (hp : p.AtLevel F) (r : Irr F.G) (y : ℝ) (z : TimeAxis) :
    (p.right z).fourier F r y =
      Complex.exp (center y * z.t) • (r.matrix ((F.res z.g)⁻¹) * p.fourier F r y) := by
  exact Core.fourier_right hp r y z

lemma fourier_U (hp : p.AtLevel F) (r : Irr F.G) (y : ℝ) (z : TimeAxis) :
    (p.U z).fourier F r y =
      Complex.exp (Complex.I*y*z.t) • (r.matrix ((F.res z.g)⁻¹) * p.fourier F r y) := by
  rw [Profile.U, fourier_smul, hp.fourier_right, ← Complex.coe_smul (Real.exp _),
    Complex.ofReal_exp, smul_smul, ← Complex.exp_add]
  rw [center]
  push_cast
  ring_nf

end AtLevel

private lemma transfer_transpose (p : Profile) :
    p.transpose.energy = p.energy ∧ (p.IsNull → p.transpose.IsNull) := by
  obtain ⟨F,hp⟩ := p.level
  simpa only [one_mul] using transfer_sq hp.transpose hp 1 (fun r y ↦ by
    rw [hp.fourier_transpose, Matrix.frobenius_norm_conjTranspose, one_mul])

@[simp] lemma energy_transpose (p : Profile) : p.transpose.energy = p.energy :=
  (transfer_transpose p).1

lemma IsNull.transpose (h : p.IsNull) : p.transpose.IsNull :=
  (transfer_transpose p).2 h

@[simp] lemma isNull_transpose_iff : p.transpose.IsNull ↔ p.IsNull :=
  ⟨fun h ↦ by simpa using h.transpose, IsNull.transpose⟩

private lemma center_exp_sq (y : ℝ) (z : TimeAxis) :
    ‖Complex.exp (center y * z.t)‖ ^ 2 = z.R := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul, TimeType.R]
  congr 1
  simp

private lemma transfer_left (p : Profile) (z : TimeAxis) :
    (p.left z).energy = z.R * p.energy ∧ (p.IsNull → (p.left z).IsNull) := by
  obtain ⟨F,hp⟩ := p.level
  refine transfer_sq (hp.left z) hp _ (fun r y ↦ ?_)
  rw [hp.fourier_left, norm_smul, norm_mul_of_unitary, mul_pow, center_exp_sq]
  rw [← r.matrix_inv, ← map_mul, mul_inv_cancel, map_one]

private lemma transfer_right (p : Profile) (z : TimeAxis) :
    (p.right z).energy = z.R * p.energy ∧ (p.IsNull → (p.right z).IsNull) := by
  obtain ⟨F,hp⟩ := p.level
  refine transfer_sq (hp.right z) hp _ (fun r y ↦ ?_)
  rw [hp.fourier_right, norm_smul, norm_mul_of_unitary_left, mul_pow, center_exp_sq]
  rw [← r.matrix_inv, ← map_mul, inv_mul_cancel, map_one]

@[simp] lemma energy_left (p : Profile) (z : TimeAxis) : (p.left z).energy = z.R * p.energy :=
  (transfer_left p z).1

@[simp] lemma energy_right (p : Profile) (z : TimeAxis) : (p.right z).energy = z.R * p.energy :=
  (transfer_right p z).1

@[simp] lemma energy_U (p : Profile) (z : TimeAxis) : (p.U z).energy = p.energy := by
  rw [U, energy_smul, energy_right, TimeType.R, ← Real.exp_nat_mul, ← mul_assoc,
    ← Real.exp_add]
  push_cast
  ring_nf
  simp

lemma IsNull.left (h : p.IsNull) (z : TimeAxis) : (p.left z).IsNull :=
  (transfer_left p z).2 h

lemma IsNull.right (h : p.IsNull) (z : TimeAxis) : (p.right z).IsNull :=
  (transfer_right p z).2 h

lemma IsNull.U (h : p.IsNull) (z : TimeAxis) : (p.U z).IsNull := (h.right z).smul _

@[simp] lemma cross_zero (p : Profile) : p.cross 0 = 0 := by simp [cross]
@[simp] lemma zero_cross (p : Profile) : cross 0 p = 0 := by simp [cross]
@[simp] lemma cross_self (p : Profile) : p.cross p = 2 * p.energy := by
  rw [cross, ← two_smul ℝ, energy_smul]
  ring

namespace BV

lemma cross_add_left {s : Profile} (hp : p.BV) (hq : q.BV) (hs : s.BV) :
    (p + q).cross s = p.cross s + q.cross s := by
  exact Core.cross_add_left hp hq hs

lemma cross_smul_left (hp : p.BV) (hq : q.BV) (a : ℝ) :
    (a • p).cross q = a * p.cross q := by
  exact Core.cross_smul_left hp hq a

lemma abs_cross_le (hp : p.BV) (hq : q.BV) :
    |p.cross q| ≤ 2 * √(p.energy) * √(q.energy) := by
  exact Core.abs_cross_le hp hq

lemma cross_add_right {s : Profile} (hp : p.BV) (hq : q.BV) (hs : s.BV) :
    p.cross (q + s) = p.cross q + p.cross s := by
  rw [cross_comm, hq.cross_add_left hs hp, cross_comm q, cross_comm s]

lemma cross_smul_right (hp : p.BV) (hq : q.BV) (a : ℝ) :
    p.cross (a • q) = a * p.cross q := by
  rw [cross_comm, hq.cross_smul_left hp, cross_comm q]

lemma cross_neg_left (hp : p.BV) (hq : q.BV) : (-p).cross q = -p.cross q := by
  simpa using hp.cross_smul_left hq (-1)

lemma cross_neg_right (hp : p.BV) (hq : q.BV) : p.cross (-q) = -p.cross q := by
  simpa using hp.cross_smul_right hq (-1)

lemma energy_sub (hp : p.BV) (hq : q.BV) :
    (p-q).energy = p.energy + q.energy - p.cross q := by
  rw [sub_eq_add_neg, energy_add, energy_neg, hp.cross_neg_right hq, sub_eq_add_neg]

lemma sqrt_energy_add_le (hp : p.BV) (hq : q.BV) :
    √((p+q).energy) ≤ √(p.energy) + √(q.energy) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt p.energy_nonneg, Real.sq_sqrt q.energy_nonneg, energy_add]
  linarith [(le_abs_self _).trans (hp.abs_cross_le hq)]

lemma energy_add_le (hp : p.BV) (hq : q.BV) :
    (p+q).energy ≤ 2 * (p.energy + q.energy) := by
  have h := (p-q).energy_nonneg
  rw [hp.energy_sub hq] at h
  rw [energy_add]
  linarith

lemma abs_sqrt_energy_sub_le (hp : p.BV) (hq : q.BV) :
    |√(p.energy) - √(q.energy)| ≤ √((p-q).energy) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs, sub_sq, Real.sq_sqrt p.energy_nonneg, Real.sq_sqrt q.energy_nonneg, hp.energy_sub hq]
  linarith [(le_abs_self _).trans (hp.abs_cross_le hq)]

end BV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile

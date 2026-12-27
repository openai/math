module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Packet

/-!
# Displacements at diagonal markings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

open Polar
open scoped Common.Analytic

variable {N D : ℕ} {E : EC ℚ}

structure Pinch (N D : ℕ) where
  n : ℕ
  ok : n.Coprime D
  clean : n ≡ 1 [MOD N]

instance : One (Pinch N D) := ⟨1, Nat.coprime_one_left _, rfl⟩

@[simp] lemma Pinch.n_one : (1 : Pinch N D).n = 1 := rfl

namespace Pinch

variable (u : Pinch N D)

/-- Inverse multiplier. -/
def tooth : (ZMod D)ˣ := ((ZMod.isUnit_iff_coprime ..).mpr u.ok).unit⁻¹

lemma cancel : (u.tooth.val) * u.n = 1 := Units.inv_mul _

lemma clean_tooth (p : N ∣ D) : trim p u.tooth.val = 1 := by
  have h := congrArg (trim p) u.cancel
  simpa [(ZMod.natCast_eq_natCast_iff ..).mpr u.clean] using h

lemma tooth_one : (1 : Pinch N D).tooth = 1 :=
  Units.ext (by simpa using (1 : Pinch N D).cancel)

lemma trim_tooth {R} (p : R ∣ D) :
    trim p u.tooth.val = (u.n : ZMod R)⁻¹ := by
  have h := congrArg (trim p) u.cancel
  rw [map_mul, map_natCast, map_one] at h
  have e : (u.n : ZMod R) * (u.n : ZMod R)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr (u.ok.of_dvd_right p))
  exact left_inv_eq_right_inv h e

end Pinch

def Style.dress (t : Style) (Y : Label D) : Label D := tagger D t.move * Y

def plate (u v : Pinch N D) := diagonal u.tooth v.tooth

lemma diagonal_val (u v : (ZMod D)ˣ) :
    (diagonal u v).val = !![u.val, 0;0, v.val] := rfl

lemma plate_one : plate (1 : Pinch N D) 1 = 1 := by
  apply Units.ext; simp [plate, Pinch.tooth_one, diagonal_val, one_fin_two]

namespace Band

lemma align_square (γ : Mob) (b : Band N 1 D) (u v : Pinch N D) :
    b.Align ((Style.square γ).dress (plate u v)) γ := by
  constructor
  · exact Subsingleton.elim ..
  · simp [Style.dress, Style.move, plate, diagonal_val, Matrix.mul_apply,
      Fin.sum_univ_two, Pinch.clean_tooth, tagger_apply, adjugate_fin_two, -map_inv]
    ring

variable {R : ℕ} [NeZero R]

lemma align_plus (a : ZMod R) (b : Band N R D) (u v : Pinch N D) :
    b.Align ((Style.plus a).dress (plate u v))
      (shear (a * u.n * (v.n : ZMod R)⁻¹).val) := by
  constructor
  · simp [Style.dress, Style.move, plate, diagonal_val, Matrix.mul_apply,
      Fin.sum_univ_two, tagger_apply, shear, adjugate_fin_two, -map_inv]
    have h := congrArg (trim b.extra) u.cancel
    rw [map_mul, map_natCast, map_one] at h
    rw [v.trim_tooth]
    linear_combination -a * (v.n : ZMod R)⁻¹ * h
  · simp [Style.dress, Style.move, plate, diagonal_val, Matrix.mul_apply,
      Fin.sum_univ_two, tagger_apply, shear, adjugate_fin_two, -map_inv]

def axis (b : Band E.conductor R D) (Y : Label D) :=
  b.hop Y (0 : ℚ) ∞

lemma axis_neg (b : Band E.conductor R D) (Y : Label D) :
    b.axis (-Y) = b.axis Y := by
  obtain ⟨γ, a⟩ := b.exists_aligned Y
  have a' : b.Align (-Y) γ := by
    constructor
    · rw [neg_mul, Units.val_neg, Matrix.neg_apply, map_neg, a.top, neg_zero]
    · rw [neg_mul, Units.val_neg, Matrix.neg_apply, map_neg, a.bottom, neg_zero]
  rw [axis, axis, b.hop_align a', b.hop_align a]

lemma axis_J (b : Band E.conductor R D) (Y : Label D) :
    b.axis (Y * frostJ D) = conj (b.axis Y) := by
  obtain ⟨γ, a⟩ := b.exists_aligned Y
  have t : frostJ D * tagger D (twirl γ)⁻¹ = tagger D γ⁻¹ * frostJ D := by
    apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [-map_inv, Matrix.mul_apply, Fin.sum_univ_two, tagger_apply, twirl, adjugate_fin_two]
  have a' : b.Align (Y * frostJ D) (twirl γ) := by
    rw [Align, mul_assoc, t, ←mul_assoc]
    unfold Align at a
    generalize Y * tagger D γ⁻¹ = Z at a ⊢
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a.top, a.bottom]
  obtain ⟨l, r⟩ := farey_reflect γ (fun x => E.bob (scale R • x))
    (fun x => conj (E.bob (scale R • x)))
    (fun x => by
      simp [scale, GQ.smul_coe, GL2.cuspOf, NeZero.ne R, neg_div, E.bob_reflect])
    (by simp [scale, GQ.smul_infty, E.bob_infty])
  rw [axis, axis, b.hop_align a', b.hop_align a]
  simp only [shaft, mul_smul, l, r, map_sub]

lemma plate_value (c : Pin E) (t : Style) (b : Band E.conductor t.level D)
    (u v : Pinch E.conductor D) :
    c.purl (b.axis (t.dress (plate u v))) = E.perZ (c.tipVec t u.n v.n) := by
  cases t with
  | square γ =>
    change Band E.conductor 1 D at b
    change c.purl (b.axis ((Style.square γ).dress (plate u v))) = _
    rw [axis, b.hop_align (b.align_square γ u v)]
    have e : scale 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [scale]
    simp [shaft, e, Pin.tipVec, Pin.drumVec, c.shockVec_per]
    abel
  | @plus L _ a =>
    change Band E.conductor L D at b
    change c.purl (b.axis ((Style.plus a).dress (plate u v))) = _
    rw [axis, b.hop_align (b.align_plus a u v)]
    simp [GQ.smul_zero, GQ.smul_infty, shaft, scale, GQ.mul_apply, shear,
      GL2.cuspOf, NeZero.ne L, E.bob_infty, Pin.tipVec, Pin.strokeVec, c.shockVec_per]

end Band

namespace Comb
variable (c : Comb E)

/-- Two polarizations of tone. -/
def echo (i : Bool) : ℂ →ₗ[ℝ] ℂ :=
  let h : ℂ →ₗ[ℝ] ℂ := ((E.sheer c.y).extendRCLike.comp c.purl).restrictScalars ℝ
  if i then Complex.conjAe.toLinearEquiv.toLinearMap.comp h else h

lemma echo_mate (z) : c.echo true z = conj (c.echo false z) := rfl

lemma echo_re (i) (z) : (c.echo i z).re = c.tone z := by
  have h := Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) (E.sheer c.y) (c.purl z)
  cases i
  · exact h
  · rw [echo_mate, Complex.conj_re]; exact h

lemma echo_im (z) : (c.echo false z).im = -c.tone (Complex.I * z) := by
  rw [tone_apply, ← smul_eq_mul, map_smul]
  exact Module.Dual.im_extendRCLike_apply (𝕜 := ℂ) (E.sheer c.y) (c.purl z)

lemma echo_reflect (i) (z) :
    c.echo i (conj z) = c.η * conj (c.echo i z) := by
  have h : c.echo false (conj z) = c.η * conj (c.echo false z) := by
    apply Complex.ext
    · simp [echo_re, c.tone_reflect]
    · rw [echo_im, show Complex.I * conj z = -conj (Complex.I * z) by simp,
        map_neg, c.tone_reflect]
      simp [echo_im]
  cases i
  · exact h
  · simp [echo_mate, h]

lemma echo_plate (i) (t : Style) (b : Band E.conductor t.level D)
    (u v : Pinch E.conductor D) :
    (c.echo i (b.axis (t.dress (plate u v)))).re = c.tip t u.n v.n := by
  rw [echo_re, tone_apply, b.plate_value, E.sheer_perZ, tip_pair]

end Comb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

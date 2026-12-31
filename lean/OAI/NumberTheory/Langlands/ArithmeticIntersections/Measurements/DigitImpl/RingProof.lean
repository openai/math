module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraAPI
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ring
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitRing.Residue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitImpl.Depth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FlatStep

/-!
# Closure of the algebra laws
-/


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter
open scoped ENNReal

namespace DigitImpl

open ArithmeticGeometry.Langlands Langlands

attribute [local instance 1] digitQp

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
local notation "F" => unitBall (Tilt p A)
local notation "K" => Tilt p (Cp p)
local notation "W" => Ainf p A
local notation "C" => AinfC p
local notation "L" => Real.log p
local notation "ι" => algebraMap C W

lemma dvd_res {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p] (x : WittVector p R) :
    (p : WittVector p R) ∣ x ↔ x.coeff 0 = 0 := by
  simpa [WittVector.digit_zero_eq] using dvd_step 1 x 0

lemma pivot (α : Type 1) [Fintype α] : FlatStep.Pivot (p : C) α := by
  intro f hf
  obtain ⟨k,hk⟩ := not_forall.mp hf
  have : Nonempty α := ⟨k⟩
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => ‖(f j).coeff 0‖)
  have hn : 0 < ‖(f i).coeff 0‖ :=
    (norm_pos_iff.mpr (mt (dvd_res _).mpr hk)).trans_le (hi k)
  have nz := norm_pos_iff.mp hn
  refine ⟨i, mt (dvd_res _).mp nz, fun j => ?_⟩
  let a := ((f i).coeff 0).val
  let b := ((f j).coeff 0).val
  have ha : 0 < ‖a‖ := hn
  let z : unitBall K := ⟨b / a, by
    change ‖b / a‖ ≤ 1
    rw [norm_div, div_le_one ha]
    exact hi j⟩
  refine ⟨WittVector.teichmuller p z, (dvd_res _).mpr ?_⟩
  change WittVector.constantCoeff (f j - f i * WittVector.teichmuller p z) = 0
  rw [map_sub, map_mul, sub_eq_zero]
  change _ = (f i).coeff 0 * (WittVector.teichmuller p z).coeff 0
  rw [WittVector.teichmuller_coeff_zero]
  exact Subtype.ext (mul_div_cancel₀ b (norm_pos_iff.mp ha)).symm

lemma reg (r : C) (s : W) :
    ¬ (p : C) ∣ r → ι p ∣ r • s → ι p ∣ s := by
  rw [map_natCast, dvd_res, dvd_res, dvd_res, Algebra.smul_def, map_apply,
    WittVector.mul_coeff_zero, WittVector.map_coeff]
  intro hr h
  have h' := congrArg (fun z : F => z.val) h
  rw [scaled] at h'
  exact Subtype.ext ((smul_eq_zero.mp h').resolve_left (fun hz => hr (Subtype.ext hz)))

lemma cancel : IsLeftRegular (ι p) := by
  rw [map_natCast]
  intro x y h
  apply WittVector.ext_digit
  intro i
  rw [← x.digit_mul_pow_add i 1, ← y.digit_mul_pow_add i 1,
    pow_one, mul_comm x, mul_comm y, show (p : W)*x = _ from h]

lemma flat : DigitFlat p C W :=
  fun n x y hn h => FlatStep.vanish pivot reg cancel n hn x y h

lemma idem_exists {x : A} (hx : IsIdempotentElem x) :
    ∃ w : W, ∀ i, gw i w = x := by
  have hp := (Fact.out : p.Prime).ne_zero
  let z : F := ⟨⟨fun _ => x, fun _ => hx.pow_eq hp⟩, by
    change ‖(_ : Tilt p A)‖ ≤ 1
    rw [← Tilt.norm_val_pow_eq_norm _ 0, pow_zero, pow_one]
    change ‖x‖ ≤ 1
    have h : ‖x‖^2 = ‖x‖ := by rw [← norm_pow_eq, hx.pow_eq]; norm_num
    nlinarith⟩
  refine ⟨WittVector.teichmuller p z, fun i => ?_⟩
  rw [show i = ↑i.toNat - ↑(-i).toNat by omega, gw_teich]
  exact hx.pow_eq (pow_ne_zero _ hp)

open DigitRing

lemma idem_apply (i : ℤ) {x : A} (hx : IsIdempotentElem x) :
    ghost i (idem p x) = x := by
  have h : ∃ w : DigitRing p A, ∀ i, ghost i w = x := idem_exists hx
  rw [idem, dite_eq_left h]
  exact h.choose_spec i

lemma res_zero (x : DigitRing p A) :
    residue x = 0 ↔ ∀ k, 0 < depth k x :=
  (show residue x = 0 ↔ x ∈ quietIdeal p A from Ideal.Quotient.eq_zero_iff_mem).trans
    (mem_residue (p := p) (A := A) x)

lemma res_dvd (k : ℕ) (x : DigitRing p A) :
    (p : Residue p A)^k ∣ residue x ↔ 0 < depth k x := by
  have h : (∃ y, ∀ l, 0 < depth l (x - (p : DigitRing p A)^k*y)) ↔ 0 < depth k x :=
    near_residue (p := p) (A := A) k x
  rw [← h, dvd_def, residue_surjective.exists]
  refine exists_congr fun y => ?_
  rw [← res_zero, map_sub, sub_eq_zero, map_mul, map_pow, map_natCast]

lemma dep_bound (b : ℝ) (k : ℕ) (x : DigitRing p A) :
    ENNReal.ofReal b ≤ depth k x ↔ Bound (p := p) (A := A) k x b :=
  dep_iff

variable (p A)

public theorem ring_laws : DigitRing.Laws p A where
  ghost_ext := gw_ext (p := p) (A := A)
  ghost_idem := idem_apply
  ghost_algebraMap i x := gw_map (A := A) x i
  phi_algebraMap i x := by
    rw [boxPhi_eq]
    exact phi_map (A := A) x i
  phi_mod := DigitImpl.phi_mod (p := p) (A := A)
  depth_add := dep_add (p := p) (A := A)
  depth_mul := dep_mul (p := p) (A := A)
  depth_anti := dep_anti (p := p) (A := A)
  depth_eq_top := dep_top (p := p) (A := A)
  depth_p_mul := dep_p (p := p) (A := A)
  depth_phi_zpow := dep_phi (p := p) (A := A)
  depth_bracket := dep_smul (p := p) (A := A)
  depth_rect k r x := (dep_bound _ k x).trans (bound_rect _ _ _)
  grade_theta_iff r x := by
    rw [← ghost_zero]
    exact grade_rect (p := p) (A := A) r x
  grade_theta k _ _ hb h := by
    rw [← ghost_zero]
    exact ((dep_bound _ _ _).mp h).grade hb
  depth_gain _ _ _ hb hg h := by
    rw [← ghost_zero] at hg
    exact (dep_bound _ _ _).mpr (bound_gain hb hg ((dep_bound _ _ _).mp h))
  depth_ghostTest hb hz := (dep_bound _ _ _).trans (bound_test hb hz)
  flat := DigitImpl.flat (p := p) (A := A)
  residue_eq_zero := res_zero
  dvd_residue := res_dvd

end DigitImpl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

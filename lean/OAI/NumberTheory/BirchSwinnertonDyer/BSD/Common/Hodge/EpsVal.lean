module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Flat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.CycloVal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ValpInt

/-!
# Valuations of differences of cyclotomic tilt elements
-/

noncomputable section
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable (p : Nat.Primes)

lemma zetaPow_primitive (n : ℕ) {a : ℤ_[p]} (ha : IsUnit a) :
    IsPrimitiveRoot (zetaPow p n a) ((p : ℕ)^n) := by
  exact (zeta_primitive p n).pow_of_coprime _
    (ZMod.val_coe_unit_coprime (ha.map (PadicInt.toZModPow n)).unit)

lemma TiltInt.valp_sharp_sub_of_lt {p : Nat.Primes} (x y : TiltInt p)
    (h : Cp.v ((sharp x).val - (sharp y).val) < 1) :
    Tilt.v (x.val-y.val) = Cp.v ((sharp x).val - (sharp y).val) := by
  have hd := sharp_add_mod (x-y) y
  rw [sub_add_cancel, add_comm, ← sub_sub, ← valp_le_iff_dvd p] at hd
  have hl : 1 ≤ Cp.v (((sharp x).val - (sharp y).val) - (sharp (x-y)).val) := by
    simpa using hd
  rw [← Tilt.valp_sharp]
  simpa only [sub_sub_cancel] using! Cp.v.map_sub_eq_of_lt_left (h.trans_le hl)

lemma v_epsPow_sub_one_of_unit {a : ℤ_[p]} (ha : IsUnit a) :
    Tilt.v ((epsPow p a).val - 1) = ↑((p : ℕ)/((p : ℕ) - (1 : ℝ))) := by
  obtain ⟨x,hx⟩ := (iterateFrobeniusEquiv _ (p : ℕ) 2).surjective (epsPow p a)
  change x ^ ((p : ℕ)^2) = _ at hx
  have hζ : IsPrimitiveRoot (TiltInt.sharp x).val ((p : ℕ)^(1+1)) := by
    rw [TiltInt.coe_sharp, ← Tilt.coord_pow _ 2, ← map_pow,
      show x.val ^ ((p : ℕ)^2) = _ from congrArg Subtype.val hx, epsPow_coord]
    exact (zetaPow_primitive p _ ha).map_of_injective (algebraMap (PadicAlgCl p) (Cp p)).injective
  have e := valp_cyclo' p hζ
  rw [pow_one] at e
  have hp : 2 ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have hp' : 1 < ((p : ℕ) : ℝ) := by linarith
  have hv : Tilt.v (x.val - 1) = Cp.v ((TiltInt.sharp x).val - 1) := by
    simpa using TiltInt.valp_sharp_sub_of_lt x 1 (by
      rw [map_one]
      change Cp.v ((TiltInt.sharp x).val - 1) < 1
      rw [e, ← WithTop.coe_one, WithTop.coe_lt_coe,
        div_lt_one (mul_pos (by linarith : (0:ℝ) < (p:ℕ)) (sub_pos.mpr hp'))]
      nlinarith)
  rw [← hx]
  change Tilt.v (x.val ^ ((p : ℕ)^2) - 1) = _
  rw [← one_pow ((p : ℕ)^2) (M := Tilt p), ← sub_pow_char_pow,
    AddValuation.map_pow, hv, e, ← WithTop.coe_nsmul,
    WithTop.coe_eq_coe, nsmul_eq_mul, Nat.cast_pow]
  field_simp

lemma v_epsilon_sub_one :
    Tilt.v ((epsilon p).val - 1) = ↑((p : ℕ)/((p : ℕ) - (1 : ℝ))) :=
  v_epsPow_sub_one_of_unit _ isUnit_one

lemma v_epsPow (a : ℤ_[p]) : Tilt.v (epsPow p a).val = 0 := by
  rw [← Tilt.valp_sharp, ← TiltInt.coe_sharp, sharp_epsPow]
  exact Cp.v.map_one

lemma epsPow_power (a : ℤ_[p]) (n : ℕ) :
    epsPow p (a*n) = epsPow p a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, epsPow_add, ih, pow_succ]

lemma v_epsPow_sub_one {a : ℤ_[p]} (ha : a ≠ 0) :
    Tilt.v ((epsPow p a).val - 1) =
      ↑((p : ℕ)^a.valuation * ((p : ℕ)/((p : ℕ) - (1 : ℝ)))) := by
  conv_lhs => rw [PadicInt.unitCoeff_spec ha]
  rw [← Nat.cast_pow, epsPow_power]
  change Tilt.v ((epsPow p _).val ^ ((p : ℕ)^_) - 1) = _
  rw [← one_pow ((p : ℕ)^a.valuation) (M := Tilt p), ← sub_pow_char_pow,
    AddValuation.map_pow, v_epsPow_sub_one_of_unit p (Units.isUnit _),
    ← WithTop.coe_nsmul, nsmul_eq_mul, Nat.cast_pow]

lemma v_epsPow_sub {a b : ℤ_[p]} (h : a ≠ b) :
    Tilt.v ((epsPow p a).val - (epsPow p b).val) =
      ↑((p : ℕ)^(a-b).valuation * ((p : ℕ)/((p : ℕ) - (1 : ℝ)))) := by
  have e : ((epsPow p (a-b)).val - 1) * (epsPow p b).val =
      (epsPow p a).val - (epsPow p b).val := by
    rw [sub_mul, one_mul]
    change ((epsPow p (a-b) * epsPow p b).val) - _ = _
    rw [← epsPow_add, sub_add_cancel]
  rw [← e, AddValuation.map_mul, v_epsPow, add_zero]
  exact v_epsPow_sub_one _ (sub_ne_zero.mpr h)

lemma v_epsPow_sub_ge {a b : ℤ_[p]} (n : ℕ) :
    ↑((p : ℕ)^n * ((p : ℕ)/((p : ℕ) - (1 : ℝ)))) ≤
      Tilt.v ((epsPow p a).val - (epsPow p b).val) ↔
    PadicInt.toZModPow n a = PadicInt.toZModPow n b := by
  by_cases h : a = b
  · simp [h]
  have hp : 1 < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt
  rw [v_epsPow_sub p h, WithTop.coe_le_coe, mul_le_mul_iff_left₀ (by positivity),
    pow_le_pow_iff_right₀ hp, ← PadicInt.mem_span_pow_iff_le_valuation _ (sub_ne_zero.mpr h),
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

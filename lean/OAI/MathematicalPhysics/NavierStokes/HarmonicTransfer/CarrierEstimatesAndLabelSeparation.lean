module

public import Mathlib.Analysis.Normed.Group.Ultra
public import OAI.Analysis.AsymptoticField.Point
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frequency
import Mathlib.Analysis.Normed.Ring.Ultra
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Carrier estimates and label separation

The key mechanism:

* The phase speed of a K label is infinitesimally close to 1; of a D label to 2.
  Thus if two such labels both resonate near the same speed, they must belong to the same class.
* For K, next-order expansion detects the ratio b/a at resolution D/K. Thus the two vectors
  of counts are proportional (using separation of the fixed alphabet).
* Subtracting integer multiples reduces to lower classes — but preserving resonance,
  impossible unless this difference is exactly zero.

-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField
open scoped FastCol

lemma separate_one_two [Scale] {q : 𝓡} (h : ‖q - 1‖ < 1) : 1 ≤ ‖q - 2‖ := by
  have u := um_sub_max (q - 1) (q - 2)
  rw [show q - 1 - (q - 2) = 1 by ring, norm_one, le_max_iff] at u
  exact u.resolve_left h.not_ge

namespace Label
open IsUltrametricDist

variable {l l' : Label}

lemma isK_iff : isK l ↔ idx l ≠ 0 := Iff.rfl
lemma isD_iff : isD l ↔ idx l = 0 ∧ j l ≠ 0 := Iff.rfl
lemma low_iff : low l ↔ idx l = 0 ∧ j l = 0 := Prod.ext_iff

lemma cases (l : Label) : isK l ∨ isD l ∨ low l := by
  rw [isK_iff, isD_iff, low_iff]
  tauto

@[simp] lemma not_isK_zero : ¬isK 0 := by simp [isK_iff]
@[simp] lemma not_isD_zero : ¬isD 0 := by simp [isD_iff]
@[simp] lemma low_zero : low 0 := by simp [low_iff]
@[simp] lemma isK_neg : isK (-l) ↔ isK l := by simp [isK_iff]
@[simp] lemma isD_neg : isD (-l) ↔ isD l := by simp [isD_iff]
@[simp] lemma low_neg : low (-l) ↔ low l := by simp [low_iff]

lemma isK.not_isD (hl : isK l) : ¬isD l := fun hd => hl hd.1
lemma isK.not_low (hl : isK l) : ¬low l := fun h => hl (low_iff.mp h).1
lemma isD.not_isK (hl : isD l) : ¬isK l := fun h => h hl.1
lemma isD.not_low (hl : isD l) : ¬low l := fun h => hl.2 (low_iff.mp h).2

lemma low.not_isK (hl : low l) : ¬isK l := fun h => h.not_low hl
lemma low.not_isD (hl : low l) : ¬isD l := fun h => h.not_low hl
lemma isK.ne_zero (hl : isK l) : l ≠ 0 := by rintro rfl; exact not_isK_zero hl
lemma isD.ne_zero (hl : isD l) : l ≠ 0 := by rintro rfl; exact not_isD_zero hl

lemma low.add (h : low l) (h' : low l') : low (l + l') := by
  rw [low, map_add, h, h', add_zero]

lemma charge_eq_zero (hl : ¬isK l) : charge l = 0 := by
  have : idx l = 0 := not_not.mp hl
  exact (congrArg (Finsupp.liftAddHom (fun _ : ℕ => AddMonoidHom.id ℤ)) this).trans (map_zero _)

@[simp] lemma tl_ofTL (l : TL) : tl (ofTL l) = l := rfl
@[simp] lemma m_ofTL (l : TL) : m (ofTL l) = 0 := rfl
@[simp] lemma h_ofTL (l : TL) : h (ofTL l) = 0 := by
  change ((0 : ℚ) : ℝ) + Real.sqrt 2 * (0 : ℤ) = _
  simp

@[simp] lemma tl_plate : tl plate = TL.plate := rfl
@[simp] lemma m_plate : m plate = 0 := rfl
@[simp] lemma h_plate : h plate = 0 := h_ofTL _
@[simp] lemma isD_plate : isD plate := ⟨rfl, one_ne_zero⟩
@[simp] lemma charge_plate : charge plate = 0 := charge_eq_zero isD_plate.not_isK

@[simp] lemma tl_shift (n : ℤ) (r : ℚ) : tl (shift n r) = 0 := rfl
@[simp] lemma m_shift (n : ℤ) (r : ℚ) : m (shift n r) = n := rfl
lemma h_shift (n : ℤ) (r : ℚ) : h (shift n r) = r + Real.sqrt 2 * n := rfl
@[simp] lemma low_shift (n : ℤ) (r : ℚ) : low (shift n r) := rfl
@[simp] lemma charge_shift (n : ℤ) (r : ℚ) : charge (shift n r) = 0 :=
  charge_eq_zero (low_shift n r).not_isK

lemma a_eq_zero : a l = 0 ↔ ¬isK l := by
  rw [isK_iff, not_not]
  exact TL.alphabet.inj.eq_iff' (map_zero _)

lemma b_eq_zero (hl : ¬isK l) : b l = 0 := by
  change TL.alphabet.b (idx l) = _
  rw [show idx l = 0 from not_not.mp hl, map_zero]

@[simp] lemma j_plate : j plate = 1 := rfl

variable [Scale]

lemma low.ω_eq (hl : low l) : ω l = 0 := by
  change TL.ω (tl l) = _
  rw [hl, map_zero]

lemma low.k_eq (hl : low l) : k l = fixed (h l) := by
  change TL.k0 (tl l) + fixed (h l) = _
  rw [hl, map_zero, zero_add]

@[simp] lemma ω_plate : ω plate = 2 * kd := by
  simp [ω_apply, a_eq_zero.mpr isD_plate.not_isK]
@[simp] lemma k_plate : k plate = kd := by
  simp [k_apply, a_eq_zero.mpr isD_plate.not_isK, b_eq_zero isD_plate.not_isK]

/-! ## Carrier size -/

private lemma norm_dominant {u v : 𝓡} {b : ℝ} (hu : ‖u‖ = b) (hv : ‖v‖ < b) :
    ‖u + v‖ = b := by
  subst b
  rw [norm_add_eq_max_of_norm_ne_norm hv.ne', max_eq_left hv.le]

lemma D_lt_K : ‖D‖ < ‖K‖ := by tfast
lemma one_lt_plate : 1 < ‖kd‖ := by tfast
lemma plate_lt_D : ‖kd‖ < ‖D‖ := by tfast
lemma plate_lt_K : ‖kd‖ < ‖K‖ := plate_lt_D.trans D_lt_K
lemma one_lt_K : 1 < ‖K‖ := one_lt_plate.trans plate_lt_K

private lemma norm_plate_le (z : ℤ) : ‖(z : 𝓡) * kd‖ ≤ ‖kd‖ :=
  um_mul_left (norm_intCast_le_one ..) le_rfl

lemma isK.norm_ω (hl : isK l) : ‖ω l‖ = ‖K‖ := by
  rw [ω_apply, mul_assoc]
  apply norm_dominant
  · rw [norm_mul, norm_fixed (mt a_eq_zero.mp (not_not.mpr hl)), mul_one]
  · rw [norm_mul, norm_ofNat_col, one_mul]
    exact (norm_plate_le _).trans_lt plate_lt_K

lemma k_sub_ω (l : Label) :
    k l - ω l = D * fixed (b l) + (fixed (h l) - j l * kd) := by
  rw [k_apply, ω_apply]
  ring

private lemma norm_remainder (l : Label) : ‖fixed (h l) - j l * kd‖ ≤ ‖kd‖ :=
  um_sub ((norm_fixed_le _).trans one_lt_plate.le) (norm_plate_le _)

lemma norm_k_sub_ω_le (l : Label) : ‖k l - ω l‖ ≤ ‖D‖ := by
  rw [k_sub_ω]
  exact um_add (um_mul_right le_rfl (norm_fixed_le _)) ((norm_remainder _).trans plate_lt_D.le)

/-- Shorthand. -/
lemma isK.norm_k_sub_ω_le (_hl : isK l) : ‖k l - ω l‖ ≤ ‖D‖ :=
  Label.norm_k_sub_ω_le l

lemma isK.norm_k (hl : isK l) : ‖k l‖ = ‖K‖ := by
  rw [show k l = ω l + (k l - ω l) by ring]
  exact norm_dominant hl.norm_ω ((Label.norm_k_sub_ω_le _).trans_lt D_lt_K)

lemma isD.ω_eq (hl : isD l) : ω l = 2 * j l * kd := by
  simp [ω_apply, a_eq_zero.mpr hl.not_isK]

lemma isD.k_eq (hl : isD l) : k l = j l * kd + fixed (h l) := by
  simp [k_apply, a_eq_zero.mpr hl.not_isK, b_eq_zero hl.not_isK]

lemma isD.two_k_sub_ω (hl : isD l) : 2 * k l - ω l = 2 * fixed (h l) := by
  rw [hl.ω_eq, hl.k_eq]
  ring

lemma isD.norm_two_k_sub_ω_le (hl : isD l) : ‖2 * k l - ω l‖ ≤ 1 := by
  rw [hl.two_k_sub_ω, norm_mul, norm_ofNat_col, one_mul]
  exact norm_fixed_le _

lemma isD.norm_ω (hl : isD l) : ‖ω l‖ = ‖kd‖ := by
  rw [hl.ω_eq, norm_mul, norm_mul, norm_intCast_col (n := j l) hl.2, norm_ofNat_col, mul_one, one_mul]

lemma isD.norm_k (hl : isD l) : ‖k l‖ = ‖kd‖ := by
  rw [hl.k_eq]
  apply norm_dominant
  · rw [norm_mul, norm_intCast_col (n := j l) hl.2, one_mul]
  · exact (norm_fixed_le _).trans_lt one_lt_plate

omit [Scale] in
lemma low.h_ne (hl : low l) (hne : l ≠ 0) : h l ≠ 0 := by
  intro hh
  change (l.2 : ℝ) + Real.sqrt 2 * m l = 0 at hh
  have hm : m l = 0 := by
    by_contra hm
    apply irrational_sqrt_two.ne_rat (-l.2 / m l)
    push_cast
    exact (eq_div_iff (Int.cast_ne_zero.mpr hm)).mpr (eq_neg_of_add_eq_zero_right hh)
  have hs : l.2 = 0 := by simpa [hm] using hh
  exact hne (Prod.ext (Prod.ext hl hm) hs)

lemma low.norm_k (hl : low l) (hne : l ≠ 0) : ‖k l‖ = 1 := by
  rw [hl.k_eq, norm_fixed (hl.h_ne hne)]

lemma norm_ω_le (l : Label) : ‖ω l‖ ≤ ‖K‖ := by
  rcases cases l with h | h | h
  · exact h.norm_ω.le
  · exact h.norm_ω.le.trans plate_lt_K.le
  · rw [h.ω_eq, norm_zero]; exact norm_nonneg _

lemma norm_k_le (l : Label) : ‖k l‖ ≤ ‖K‖ := by
  rcases cases l with h | h | h
  · exact h.norm_k.le
  · exact h.norm_k.le.trans plate_lt_K.le
  · rw [h.k_eq]
    exact (norm_fixed_le _).trans one_lt_K.le

lemma norm_ω_eq_norm_k (hl : ¬low l) : ‖ω l‖ = ‖k l‖ := by
  rcases cases l with h | h | h
  · rw [h.norm_ω, h.norm_k]
  · rw [h.norm_ω, h.norm_k]
  · exact (hl h).elim

lemma norm_ω_le_norm_k (l : Label) : ‖ω l‖ ≤ ‖k l‖ := by
  by_cases hl : low l
  · simp [hl.ω_eq]
  · exact (norm_ω_eq_norm_k hl).le

lemma one_le_norm_k (hl : l ≠ 0) : 1 ≤ ‖k l‖ := by
  rcases cases l with h | h | h
  · exact one_lt_K.le.trans h.norm_k.ge
  · exact one_lt_plate.le.trans h.norm_k.ge
  · exact (h.norm_k hl).ge

lemma le_norm_ω (hl : ¬low l) : 1 ≤ ‖ω l‖ := by
  rw [norm_ω_eq_norm_k hl]
  refine one_le_norm_k ?_
  rintro rfl
  exact hl low_zero

@[simp] lemma k_eq_zero : k l = 0 ↔ l = 0 := by
  refine ⟨not_imp_not.mp fun hl => ?_, by rintro rfl; exact map_zero _⟩
  exact norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_k hl))

@[simp] lemma ω_eq_zero : ω l = 0 ↔ low l :=
  ⟨not_imp_not.mp fun hl => norm_pos_iff.mp (zero_lt_one.trans_le (le_norm_ω hl)), low.ω_eq⟩

lemma k_injective : Function.Injective k := by
  intro l l' h
  rw [← sub_eq_zero, ← k_eq_zero, map_sub, h, sub_self]

lemma ω_eq : ω l = ω l' ↔ tl l = tl l' := by
  rw [← sub_eq_zero, ← map_sub, ω_eq_zero, low, map_sub, sub_eq_zero]

/-! ## Speed localization and detuning -/

variable {p : 𝓡}

private lemma near {a : ℝ} {c : 𝓡} (hk : ‖k l‖ = a)
    (hp : ‖k l * p - ω l‖ < a) (hc : ‖c * k l - ω l‖ < a) :
    ‖p - c‖ < 1 := by
  apply lt_of_mul_lt_mul_left _ (norm_nonneg (k l))
  rw [mul_one, ← norm_mul, mul_sub, mul_comm _ c, hk]
  exact um_trans_lt' hp hc

lemma isK.norm_sub_one_lt (hl : isK l) (hp : ‖k l * p - ω l‖ < ‖K‖) :
    ‖p - 1‖ < 1 :=
  near hl.norm_k hp (by rw [one_mul]; exact hl.norm_k_sub_ω_le.trans_lt D_lt_K)

lemma isD.norm_sub_two_lt (hl : isD l) (hp : ‖k l * p - ω l‖ < ‖kd‖) :
    ‖p - 2‖ < 1 :=
  near hl.norm_k hp (hl.norm_two_k_sub_ω_le.trans_lt one_lt_plate)

private lemma abs_fixed {u : 𝓡} (h : ‖u‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    |u| < fixed ε :=
  col_abs_lt (by simpa using fixed_le.mpr hε.le) (h.trans_eq (norm_fixed hε.ne').symm)

lemma isK.close (hl : isK l) (hp : ‖k l * p - ω l‖ < ‖K‖)
    {ε : ℝ} (hε : 0 < ε) : |p - 1| < fixed ε :=
  abs_fixed (hl.norm_sub_one_lt hp) hε

lemma isD.close (hl : isD l) (hp : ‖k l * p - ω l‖ < ‖kd‖)
    {ε : ℝ} (hε : 0 < ε) : |p - 2| < fixed ε :=
  abs_fixed (hl.norm_sub_two_lt hp) hε

private lemma norm_eq_of_cancel {u v : 𝓡} (h : ‖u - v‖ < max ‖u‖ ‖v‖) : ‖u‖ = ‖v‖ := by
  rw [sub_eq_add_neg, ← norm_neg v] at h
  by_contra h'
  exact h.ne (norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg]))

lemma detuned (hp : p ∉ Set.Icc (9/10) (21/10)) (l : Label) :
    ‖k l * p - ω l‖ = max (‖k l‖ * ‖p‖) ‖ω l‖ := by
  rw [← norm_mul]
  refine le_antisymm (um_sub_max ..) ?_
  by_contra! hh
  rw [norm_eq_of_cancel hh, max_self] at hh
  have nope {c : 𝓡} (hc : ‖p - c‖ < 1) (h₁ : 1 ≤ c) (h₂ : c ≤ 2) : False := by
    have h := abs_fixed hc (show (0 : ℝ) < 1/10 by norm_num)
    rw [fixed_div, fixed_one, fixed_ofNat, abs_lt] at h
    apply hp
    constructor
    · linear_combination h.1 + h₁
    · linear_combination h.2 + h₂
  rcases cases l with hl | hl | hl
  · rw [hl.norm_ω] at hh
    exact nope (hl.norm_sub_one_lt hh) le_rfl one_le_two
  · rw [hl.norm_ω] at hh
    exact nope (hl.norm_sub_two_lt hh) one_le_two le_rfl
  · rw [hl.ω_eq, norm_zero] at hh
    exact hh.not_ge (norm_nonneg _)

lemma norm_eq_one (hl : ¬low l) (hp : ‖k l * p - ω l‖ < ‖ω l‖) : ‖p‖ = 1 := by
  have he := norm_eq_of_cancel (hp.trans_le (le_max_right ..))
  rw [norm_mul, ← norm_ω_eq_norm_k hl] at he
  exact mul_left_cancel₀ (zero_lt_one.trans_le (le_norm_ω hl)).ne' (by rwa [mul_one])

/-! ## Near-collisions force proportionality -/

private lemma K_mod (l : Label) (hp : ‖p‖ = 1) (hl : ‖k l * p - ω l‖ < ‖D‖) :
    ‖K * fixed (a l) * (p - 1) + D * fixed (b l) * p‖ < ‖D‖ := by
  rw [show K * fixed (a l) * (p - 1) + D * fixed (b l) * p =
    (k l * p - ω l) - ((j l * kd + fixed (h l)) * p - 2 * (j l * kd)) by
      rw [k_apply, ω_apply]; ring]
  refine um_sub_lt hl (lt_of_le_of_lt (um_sub ?_ ?_) plate_lt_D)
  · rw [norm_mul, hp, mul_one]
    exact um_add (norm_plate_le _) ((norm_fixed_le _).trans one_lt_plate.le)
  · rw [norm_mul, norm_ofNat_col, one_mul]
    exact norm_plate_le _

private lemma mul_lt_left_unit {u v : 𝓡} {b : ℝ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ < b) :
    ‖u * v‖ < b := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt hv

/-- Near resonance below detuning scale D: K-counts proportional. -/
lemma proportional_idx {p : 𝓡} (hk : isK l) (hk' : isK l')
    (hl : ‖k l * p - ω l‖ < ‖D‖) (hl' : ‖k l' * p - ω l'‖ < ‖D‖) :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ m • idx l = n • idx l' := by
  have hp := norm_eq_one hk.not_low (hl.trans (D_lt_K.trans_eq hk.norm_ω.symm))
  have he : a l * b l' = a l' * b l := by
    have hu : ‖D * fixed (a l * b l' - a l' * b l) * p‖ < ‖D‖ := by
      rw [show D * fixed (a l * b l' - a l' * b l) * p =
        fixed (a l) * (K * fixed (a l') * (p - 1) + D * fixed (b l') * p) -
        fixed (a l') * (K * fixed (a l) * (p - 1) + D * fixed (b l) * p) by
          rw [fixed_sub, fixed_mul, fixed_mul]
          ring]
      exact um_sub_lt (mul_lt_left_unit (norm_fixed_le _) (K_mod l' hp hl'))
        (mul_lt_left_unit (norm_fixed_le _) (K_mod l hp hl))
    by_contra hn
    rw [norm_mul, hp, mul_one, norm_mul, norm_fixed (sub_ne_zero.mpr hn), mul_one] at hu
    exact lt_irrefl _ hu
  obtain ⟨i, hi⟩ : ∃ i, idx l i ≠ 0 := by
    by_contra! hu
    exact hk (Finsupp.ext hu)
  have hs : a l * idx l' i = a l' * idx l i := TL.alphabet.separate _ _ he i
  refine ⟨idx l' i, idx l i, ?_, hi, ?_⟩
  · intro hz
    rw [hz, Int.cast_zero, mul_zero] at hs
    exact mul_ne_zero (mt a_eq_zero.mp (not_not.mpr hk')) (Int.cast_ne_zero.mpr hi) hs.symm
  · apply TL.alphabet.inj
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    exact (mul_comm ..).trans (hs.trans (mul_comm ..))

-- Any integer combination still nearly resonant.
private lemma res_sub {p : 𝓡} {r : ℝ}
    (hl : ‖k l * p - ω l‖ < r) (hl' : ‖k l' * p - ω l'‖ < r)
    (m n : ℤ) : ‖k (m • l - n • l') * p - ω (m • l - n • l')‖ < r := by
  rw [show k (m • l - n • l') * p - ω (m • l - n • l') =
    m * (k l * p - ω l) - n * (k l' * p - ω l') by
      simp only [map_sub, map_zsmul, zsmul_eq_mul]
      ring]
  exact um_sub_lt (mul_lt_left_unit (norm_intCast_le_one ..) hl)
    (mul_lt_left_unit (norm_intCast_le_one ..) hl')

/-- Near resonance to below the plate scale: temporal labels proportional. -/
lemma proportional_tl {p : 𝓡} (hk : ¬low l) (hk' : ¬low l')
    (hl : ‖k l * p - ω l‖ < ‖kd‖) (hl' : ‖k l' * p - ω l'‖ < ‖kd‖) :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ low (m • l - n • l') := by
  by_cases h : ‖p - 1‖ < 1
  · have nd {l} (hl : ‖k l * p - ω l‖ < ‖kd‖) (hd : isD l) : False :=
      (hd.norm_sub_two_lt hl).not_ge (separate_one_two h)
    have hK := (cases l).resolve_right (fun g => nd hl (g.resolve_right hk))
    have hK' := (cases l').resolve_right (fun g => nd hl' (g.resolve_right hk'))
    obtain ⟨m, n, hm, hn, e⟩ := proportional_idx hK hK' (hl.trans plate_lt_D) (hl'.trans plate_lt_D)
    refine ⟨m, n, hm, hn, ((cases _).resolve_left ?_).resolve_left (nd (res_sub hl hl' m n))⟩
    rw [isK_iff, not_not, map_sub, sub_eq_zero, map_zsmul, map_zsmul, e]
  · have hd {l} (hk : ¬low l) (hl : ‖k l * p - ω l‖ < ‖kd‖) : isD l :=
      ((cases l).resolve_left (fun g => h (g.norm_sub_one_lt (hl.trans plate_lt_K)))).resolve_right hk
    obtain ⟨hi, hj⟩ := isD_iff.mp (hd hk hl)
    obtain ⟨hi', hj'⟩ := isD_iff.mp (hd hk' hl')
    refine ⟨_, _, hj', hj, low_iff.mpr ⟨?_, ?_⟩⟩
    · rw [map_sub, sub_eq_zero, map_zsmul, map_zsmul, hi, hi', smul_zero, smul_zero]
    · rw [map_sub, sub_eq_zero, map_zsmul, map_zsmul]
      exact mul_comm ..

/-- Near resonance to below shift scale: full labels proportional. -/
lemma proportional {p : 𝓡} (hk : ¬low l) (hk' : ¬low l')
    (hl : ‖k l * p - ω l‖ < 1) (hl' : ‖k l' * p - ω l'‖ < 1) :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ m • l = n • l' := by
  have hp := norm_eq_one hk (hl.trans_le (le_norm_ω hk))
  obtain ⟨m, n, hm, hn, h⟩ := proportional_tl hk hk'
    (hl.trans one_lt_plate) (hl'.trans one_lt_plate)
  refine ⟨m, n, hm, hn, sub_eq_zero.mp ?_⟩
  by_contra ne
  have H := res_sub hl hl' m n
  rw [h.ω_eq, sub_zero, norm_mul, hp, mul_one, h.norm_k ne] at H
  exact lt_irrefl _ H

lemma m_omega_eq {p : 𝓡} (hk : ¬low l) (hk' : ¬low l')
    (hl : ‖k l * p - ω l‖ < 1) (hl' : ‖k l' * p - ω l'‖ < 1) :
    (m l : 𝓡) * ω l' = (m l' : 𝓡) * ω l := by
  obtain ⟨i, j, hi, hj, e⟩ := proportional hk hk' hl hl'
  have em := congrArg m e
  have ew := congrArg ω e
  simp only [map_zsmul, zsmul_eq_mul] at em ew
  have em' : (i : 𝓡) * (m l : 𝓡) = j * (m l' : 𝓡) := by exact_mod_cast em
  apply mul_left_cancel₀ (Int.cast_ne_zero (α := 𝓡) |>.mpr hi)
  rw [← mul_assoc, em', mul_left_comm (i : 𝓡), ew]
  ring

end Label

/-! ## Width-dependent estimates -/

namespace Width

variable [Scale] (w : Width) {i : Label}

@[simp] theorem κ_narrow : narrow.κ = Label.k := rfl

theorem κ_wide (i : Label) : wide.κ i = TL.k0 (Label.tl i) := rfl

theorem κ_wide_low (h : i.low) : wide.κ i = 0 := by rw [κ_wide, h, map_zero]

theorem k_clean (i : TL) : Label.k (Label.ofTL i) = TL.k0 i := by
  change TL.k0 (Label.tl _) + fixed (Label.h _) = _
  rw [Label.tl_ofTL, Label.h_ofTL, fixed_zero, add_zero]

theorem norm_κ_wide (i : Label) : ‖wide.κ i‖ = ‖Label.ω i‖ := by
  by_cases h : i.low
  · rw [κ_wide_low h, h.ω_eq]
  · rw [κ_wide, ← k_clean]
    exact (Label.norm_ω_eq_norm_k (l := Label.ofTL (Label.tl i)) h).symm

theorem norm_κ_eq (h : ¬i.low) : ‖w.κ i‖ = ‖Label.k i‖ := by
  cases w
  · rfl
  · rw [norm_κ_wide, Label.norm_ω_eq_norm_k h]

theorem norm_κ_le_k (i : Label) : ‖w.κ i‖ ≤ ‖Label.k i‖ := by
  cases w
  · rfl
  · rw [norm_κ_wide]; exact Label.norm_ω_le_norm_k i

theorem norm_ω_le_κ (i : Label) : ‖Label.ω i‖ ≤ ‖w.κ i‖ := by
  cases w
  · exact Label.norm_ω_le_norm_k i
  · exact (norm_κ_wide _).ge

theorem norm_κ_le (i : Label) : ‖w.κ i‖ ≤ ‖K‖ :=
  (w.norm_κ_le_k i).trans (Label.norm_k_le i)

theorem norm_κ_sub_k (i : Label) : ‖w.κ i - Label.k i‖ ≤ 1 := by
  cases w
  · simp
  · change ‖_ - (TL.k0 (Label.tl i) + fixed (Label.h i))‖ ≤ 1
    rw [norm_sub_rev, κ_wide, add_sub_cancel_left]
    exact norm_fixed_le _

theorem norm_κ_sub_ω (w : Width) (i) : ‖w.κ i - Label.ω i‖ ≤ ‖D‖ :=
  um_trans ((w.norm_κ_sub_k i).trans (Label.one_lt_plate.trans Label.plate_lt_D).le)
    (Label.norm_k_sub_ω_le i)

theorem closeK {w : Width} {i} {q : 𝓡} (hk : Label.isK i)
    (h : ‖w.κ i * q - Label.ω i‖ ≤ ‖D‖) : ‖q - 1‖ ≤ ‖D‖ / ‖K‖ := by
  rw [le_div_iff₀' (zero_lt_one.trans Label.one_lt_K), ← hk.norm_k,
    ← w.norm_κ_eq hk.not_low, ← norm_mul, mul_sub, mul_one]
  exact um_trans' h (w.norm_κ_sub_ω i)

lemma detuning_gap {q : 𝓡} (w : Width) (i) (hq : ‖q‖ ≤ 1) :
    ‖w.κ i * q - Label.ω i - (Label.k i * q - Label.ω i)‖ ≤ 1 := by
  rw [sub_sub_sub_cancel_right, ← sub_mul]
  exact um_mul_right (w.norm_κ_sub_k i) hq

lemma detuning_lt {q : 𝓡} (w : Width) {i} {a : ℝ} (ha : 1 < a) (hq : ‖q‖ ≤ 1)
    (h : ‖w.κ i * q - Label.ω i‖ < a) :
    ‖Label.k i * q - Label.ω i‖ < a := by
  exact um_pass_lt (um_symm_lt ((w.detuning_gap i hq).trans_lt ha)) h

-- Nonzero carrier dominates envelope bandwidth.

theorem nonlow_norm_κ (w : Width) (h : ¬i.low) : ‖kd‖ ≤ ‖w.κ i‖ := by
  rw [w.norm_κ_eq h]
  rcases Label.cases i with hi | hi | hi
  · exact Label.plate_lt_K.le.trans hi.norm_k.ge
  · rw [hi.norm_k]
  · exact (h hi).elim

theorem one_lt_norm_κ (w : Width) (h : ¬i.low) : 1 < ‖w.κ i‖ :=
  Label.one_lt_plate.trans_le (w.nonlow_norm_κ h)

variable {w : Width}

theorem one_le_norm_κ (h : w.κ i ≠ 0) : 1 ≤ ‖w.κ i‖ := by
  cases w with
  | narrow => exact Label.one_le_norm_k (by rintro rfl; exact h (map_zero _))
  | wide => exact (wide.one_lt_norm_κ (fun hi => h (κ_wide_low hi))).le

theorem zMax_le_mul_κ (h : w.κ i ≠ 0) : w.zMax ≤ ‖rho‖ * ‖w.κ i‖ := by
  cases w with
  | narrow => exact le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_κ h)
  | wide => exact le_trans (by tfast) (mul_le_mul_of_nonneg_left
      (wide.nonlow_norm_κ (fun hi => h (κ_wide_low hi))) (norm_nonneg _))

theorem zMax_lt_norm_κ (h : w.κ i ≠ 0) : w.zMax < ‖w.κ i‖ :=
  (zMax_le_mul_κ h).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) (by tfast))

end Width
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

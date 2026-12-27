module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Height
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.PoissonSummation


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open scoped FourierTransform

variable {n : ℕ+}

/-- Standard positive additive character. -/
def eMod (n : ℕ+) (x : ZMod n) : ℂ := ZMod.stdAddChar x

@[simp]
lemma eNorm (x : ZMod n) : ‖eMod n x‖ = 1 := by
  simp [eMod, ZMod.stdAddChar_apply]

@[simp]
lemma eZero (n : ℕ+) : eMod n 0 = 1 :=
  ZMod.stdAddChar.map_zero_eq_one

lemma eAdd (x y : ZMod n) : eMod n (x+y) = eMod n x * eMod n y :=
  ZMod.stdAddChar.map_add_eq_mul _ _

lemma eCast (n : ℕ+) (x : ℤ) :
    eMod n x = cexp (2 * π * Complex.I * x / n) :=
  ZMod.stdAddChar_coe _

/-- Finite Fourier transform with positive sign and average normalization. -/
def tf (n : ℕ+) (w : ZMod n → ℂ) (k : ZMod n) : ℂ :=
  (∑ x, w x * eMod n (k*x)) / n

lemma tf_zero (w : ZMod n → ℂ) : tf n w 0 = (∑ x, w x) / n := by simp [tf]

lemma e_sum (b : ZMod n) :
    ∑ x, eMod n (x * b) = if b = 0 then (n : ℂ) else 0 := by
  unfold eMod
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  split <;> simp

lemma tf_norm {w : ZMod n → ℂ} {C : ℝ} (hw : ∀ x, ‖w x‖ ≤ C) (k : ZMod n) :
    ‖tf n w k‖ ≤ C := by
  rw [tf, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  apply (norm_sum_le_of_le _ (n := fun _ => C) fun x _ => by simpa using hw x).trans
  simp [ZMod.card, mul_comm]

lemma tf_const_mul (c : ℂ) (w : ZMod n → ℂ) (k : ZMod n) :
    tf n (fun x => c * w x) k = c * tf n w k := by
  simp_rw [tf, mul_assoc, ← Finset.mul_sum]
  ring

lemma tf_inversion (w : ZMod n → ℂ) (k : ZMod n) :
    ∑ x, tf n w x * eMod n (k*x) = w (-k) := by
  unfold tf
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul, mul_assoc, ← eAdd,
    ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, mul_comm k, ← mul_add, e_sum, add_eq_zero_iff_eq_neg]
  simp

lemma tf_tf (w : ZMod n → ℂ) (k : ZMod n) :
    tf n (tf n w) k = w (-k) / n := by rw [tf, tf_inversion]

lemma unit_perm {u : ZMod n} (h : IsUnit u) : Function.Bijective (u * ·) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ => h.mul_right_inj.mp, rfl⟩

lemma tf_unit {u : ZMod n} (h : IsUnit u) (w : ZMod n → ℂ) (k : ZMod n) :
    tf n (fun x => w (u*x)) (u*k) = tf n w k := by
  unfold tf
  congr 1
  exact Fintype.sum_bijective _ (unit_perm h) _ _ fun x => by rw [mul_comm u k, mul_assoc]

lemma tf_hasSum {α : Type*} {w : α → ZMod n → ℂ} {v : ZMod n → ℂ}
    (h : ∀ x, HasSum (fun i => w i x) (v x)) (k : ZMod n) :
    HasSum (fun i => tf n (w i) k) (tf n v k) := by
  unfold tf
  refine (hasSum_sum ?_).div_const _
  exact fun x _ => (h x).mul_right _

variable {a b : ℕ+}

def red (h : b ∣ n) : ZMod n →+* ZMod b :=
  ZMod.castHom (PNat.dvd_iff.mp h) _

lemma e_stride (h : a*b = n) (i : ℤ) :
    eMod n (a*(i : ZMod n)) = eMod b i := by
  subst n
  simpa only [Int.cast_mul, Int.cast_natCast] using (show
      eMod (a*b) ((a*i : ℤ)) = eMod b i by
    rw [eCast, eCast]
    push_cast
    congr 1
    have : (a : ℂ) ≠ 0 := by simp
    field_simp)

/-- Include the smaller modulus by a stride. -/
def stride (_h : a*b = n) (x : ZMod b) : ZMod n := a * (x.val : ZMod n)

lemma e_stride_apply (h : a*b = n) (x : ZMod b) :
    eMod n (stride h x) = eMod b x := by
  simpa only [stride, Int.cast_natCast, ZMod.natCast_zmod_val] using e_stride h x.val

lemma stride_int (h : a*b = n) (i : ℤ) :
    stride h i = a * (i : ZMod n) :=
  ZMod.injective_stdAddChar ((e_stride_apply h i).trans (e_stride h i).symm)

lemma stride_inj (h : a*b = n) : Function.Injective (stride h) := by
  intro x y e
  apply ZMod.injective_stdAddChar
  show eMod b x = eMod b y
  rw [← e_stride_apply h, ← e_stride_apply h y, e]

lemma stride_mem (h : a*b = n) (i : ℤ) :
    (i : ZMod n) ∈ Set.range (stride h) ↔ (a : ℤ) ∣ i := by
  constructor
  · rintro ⟨x, hx⟩
    have d : a ∣ n := ⟨_, h.symm⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_intCast (red d), ← hx,
      stride, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · rintro ⟨k, rfl⟩
    exact ⟨k, by rw [stride_int, Int.cast_mul, Int.cast_natCast]⟩

lemma e_stride_mul (h : a*b = n) (k : ℤ) (x : ZMod b) :
    eMod n (k * stride h x) = eMod b (k*x) := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  rw [stride_int, mul_left_comm, ← Int.cast_mul, e_stride h, Int.cast_mul]

/-- Extend a function by zero using the stride inclusion. -/
def stretch (h : a*b = n) (v : ZMod b → ℂ) : ZMod n → ℂ :=
  Function.extend (stride h) v 0

lemma stretch_stride (h : a*b = n) (v : ZMod b → ℂ) (x : ZMod b) :
    stretch h v (stride h x) = v x :=
  (stride_inj h).extend_apply _ _ _

lemma stretch_away (h : a*b = n) (v : ZMod b → ℂ)
    {y : ZMod n} (hy : y ∉ Set.range (stride h)) : stretch h v y = 0 :=
  Function.extend_apply' v (0 : ZMod n → ℂ) y hy

lemma stretch_yes (h : a*b = n) (v : ZMod b → ℂ) (x : ℕ+) :
    stretch h v (a * x : ℕ+) = v x := by
  rw [PNat.mul_coe, Nat.cast_mul, ← Int.cast_natCast (R := ZMod n) x, ← stride_int h,
    stretch_stride, Int.cast_natCast]

lemma stretch_no (h : a*b = n) (v : ZMod b → ℂ) {x : ℕ+} (hx : ¬ a ∣ x) :
    stretch h v x = 0 := by
  apply stretch_away
  rw [← Int.cast_natCast, stride_mem, Int.natCast_dvd_natCast, ← PNat.dvd_iff]
  exact hx

lemma stretch_norm (h : a*b = n) {v : ZMod b → ℂ} (hv : ∀ x, ‖v x‖ ≤ 1)
    (y : ZMod n) : ‖stretch h v y‖ ≤ 1 := by
  by_cases hy : y ∈ Set.range (stride h)
  · obtain ⟨x, rfl⟩ := hy
    rw [stretch_stride]; exact hv x
  · simp [stretch_away h v hy]

lemma tf_stretch (h : a*b = n) (v : ZMod b → ℂ) (k : ℤ) :
    tf n (stretch h v) k = tf b v k / a := by
  unfold tf
  rw [← div_mul_eq_div_div, mul_comm (b : ℂ), show (a : ℂ) * b = n by simp [← h]]
  congr 1
  apply (hasSum_fintype _).unique
  refine listVia (hasSum_fintype _) _ (stride_inj h) ?_ ?_
  · intro y hy
    by_contra hn
    exact hy (by rw [stretch_away h v hn, zero_mul])
  · intro x; rw [stretch_stride, e_stride_mul]

lemma tf_inj (n : ℕ+) : Function.Injective (tf n) := by
  intro v w e
  ext1 k
  simpa only [neg_neg] using show v (- -k) = w (- -k) by
    rw [← tf_inversion v, ← tf_inversion w, e]

lemma tf_lift (h : a*b = n) (v : ZMod b → ℂ) (w : ZMod n → ℂ)
    (hw : ∀ i : ℤ, w i = v i) :
    tf n w = stretch h (tf b v) := by
  apply tf_inj
  ext1 k
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective k
  rw [tf_tf, tf_stretch, tf_tf, ← Int.cast_neg, ← Int.cast_neg, hw]
  subst n
  rw [PNat.mul_coe, Nat.cast_mul, mul_comm, div_mul_eq_div_div]

lemma crt_stride (h : a*b = n) (cp : a.Coprime b) :
    Function.Bijective (fun p : ZMod a × ZMod b =>
      stride ((mul_comm b a).trans h) p.1 + stride h p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [ZMod.card, ← h]⟩
  rintro ⟨x, y⟩ ⟨x', y'⟩ he
  change stride _ x + stride _ y = stride _ x' + stride _ y' at he
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (PNat.coprime_coe.mpr cp.symm)
  have hx := congrArg (red (show a ∣ n from ⟨_, h.symm⟩)) he
  simp only [stride, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val] at hx
  obtain rfl := hu.mul_right_inj.mp hx
  obtain rfl := stride_inj h (add_left_cancel he)
  rfl

lemma tf_crt (h : a*b = n) (cp : a.Coprime b)
    (w : ZMod n → ℂ) (u : ZMod a → ℂ) (v : ZMod b → ℂ)
    (hw : ∀ i : ℤ, w i = u i * v i) (k : ℤ) :
    tf n w k = tf a (fun x => u (b*x)) k * tf b (fun x => v (a*x)) k := by
  unfold tf
  rw [div_mul_div_comm, show (a : ℂ) * b = n by simp [← h], Fintype.sum_mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_bijective _ (crt_stride h cp) _ _ ?_
  rintro ⟨x, y⟩
  rw [mul_add, eAdd, e_stride_mul, e_stride_mul]
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
  have hx := hw (b*i + a*j)
  push_cast at hx
  rw [stride_int, stride_int, hx, ZMod.natCast_self, ZMod.natCast_self]
  simp only [zero_mul, add_zero, zero_add]
  ring

/-! ## Archimedean Poisson summation -/

def Decay (f : ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ * x^2 ≤ C

variable {f : ℝ → ℂ}

open Asymptotics in
private lemma Decay.big (h : Decay f) : f =O[cocompact ℝ] (|·| ^ (-(2 : ℝ))) := by
  obtain ⟨C, hC⟩ := h
  refine isBigO_iff.mpr ⟨C, ?_⟩
  have e : ∀ᶠ x in cocompact ℝ, x ≠ 0 :=
    (isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact
  filter_upwards [e] with x hx
  rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, Real.norm_of_nonneg (by positivity),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact hC x

lemma Decay.summable (h : Decay f) : Summable (fun k : ℤ => f k) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (h.big.comp_tendsto Int.tendsto_coe_cofinite)

lemma Decay.scale (h : Decay f) {t : ℝ} (ht : 0 < t) : Decay (fun x => f (t*x)) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C / t^2, fun x => ?_⟩
  rw [le_div_iff₀ (by positivity), mul_assoc, mul_comm (x^2), ← mul_pow]
  exact hC _

lemma Decay.mul (h : Decay f) (a : ℂ) : Decay (fun x => a * f x) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨‖a‖ * C, fun x => ?_⟩
  rw [norm_mul, mul_assoc]
  gcongr
  exact hC _

lemma Decay.periodic_mul (h : Decay f) (w : ZMod n → ℂ) :
    Summable (fun k : ℤ => f k * w k) := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun x => ‖w x‖)
  refine (h.summable.norm.mul_right C).of_norm_bounded fun k => ?_
  rw [norm_mul]
  gcongr; exact hC _

open MeasureTheory in
lemma fourier_scale (f : ℝ → ℂ) {t : ℝ} (ht : 0 < t) (k : ℝ) :
    𝓕 (fun x => f (t*x)) k = (t : ℂ)⁻¹ * 𝓕 f (t⁻¹ * k) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← Complex.ofReal_inv, ← Complex.real_smul, ← abs_of_pos (inv_pos.mpr ht)]
  rw [← Measure.integral_comp_mul_left]
  congr 1
  ext1 x
  rw [abs_of_pos (inv_pos.mpr ht),
    show -2 * π * (t*x) * (t⁻¹ * k) = -2 * π * x * k by field_simp]

private lemma poisson_aux (hc : Continuous f) (hd : Decay f) (hF : Decay (𝓕 f))
    (w : ZMod n → ℂ) (x : ZMod n) :
    HasSum (fun k : ℤ => 𝓕 f k * eMod n (k*x) * w x)
      (∑' i : {i : ℤ // (i : ZMod n) = x}, f (i/n) * w i.val) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  let p (j : ℤ) : {i : ℤ // (i : ZMod n) = a} := ⟨a + n*j, by simp⟩
  have hp : Function.Bijective p := by
    constructor
    · intro i j e
      have := add_left_cancel (congrArg Subtype.val e)
      exact mul_left_cancel₀ (by positivity) this
    rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp hi.symm)
    exact ⟨j, Subtype.ext ((add_comm ..).trans (eq_sub_iff_add_eq.mp hj.symm))⟩
  have he : (∑' i : {i : ℤ // (i : ZMod n) = a}, f (i/n) * w i.val)
      = (∑' j : ℤ, f (a / n + j)) * w a := by
    rw [← (Equiv.ofBijective p hp).tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    change f ((p j).1 / n) * w (p j).1 = _
    rw [(p j).2]
    congr 2
    simp only [p]
    push_cast
    field_simp
  rw [he, Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two hd.big hF.summable]
  apply HasSum.mul_right
  have h := hF.periodic_mul (fun k : ZMod n => eMod n (k*a))
  convert! h.hasSum using 1
  refine tsum_congr fun k => ?_
  rw [fourier_coe_apply, ← Int.cast_mul, eCast]
  push_cast
  ring_nf

private lemma poisson_join (hc : Continuous f) (hd : Decay f) (hF : Decay (𝓕 f))
    (w : ZMod n → ℂ) :
    HasSum (fun k : ℤ => n * 𝓕 f k * tf n w k)
      (∑' i : ℤ, f (i/n) * w i) := by
  have hs : Summable (fun i : ℤ => f (i/n) * w i) := by
    simp_rw [div_eq_inv_mul]
    exact (hd.scale (by positivity)).periodic_mul w
  rw [← (hs.hasSum.tsum_fiberwise (Int.cast (R := ZMod n))).tsum_eq, tsum_fintype]
  refine (hasSum_sum (fun x _ => poisson_aux hc hd hF w x)).congr_fun fun k => ?_
  rw [tf, mul_assoc, mul_div_assoc', mul_div_cancel₀ _ (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Poisson summation with a periodic factor, on scale R. -/
theorem poisson (hc : Continuous f) (hd : Decay f) (hF : Decay (𝓕 f))
    (w : ZMod n → ℂ) {R : ℝ} (hR : 0 < R) :
    HasSum (fun k : ℤ => R * 𝓕 f (R * k / n) * tf n w k)
      (∑' i : ℤ, f (i/R) * w i) := by
  have ht : 0 < (n : ℝ) / R := by positivity
  have he : (𝓕 (fun x => f ((n/R)*x))) =
      (fun k => ((n/R : ℝ) : ℂ)⁻¹ * 𝓕 f ((n/R)⁻¹ * k)) :=
    funext (fourier_scale f ht)
  have h := poisson_join (by fun_prop) (hd.scale ht)
    (by rw [he]; exact (hF.scale (by positivity)).mul _) w
  rw [he] at h
  have hstep {x : ℝ} : n/R * (x/n) = x/R := by field_simp
  simp only [hstep] at h
  refine h.congr_fun fun k => ?_
  rw [show ((n : ℝ)/R)⁻¹ * k = R*k/n by field_simp, ← mul_assoc (n : ℂ)]
  congr 2
  push_cast
  have : (n : ℂ) ≠ 0 := by simp
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

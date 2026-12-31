module

public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.SlackFactors

/-!
# Archimedean and related comparisons in Col

Here `x ≼ₐ y` allows ordinary constant losses.
Compare also the tactics `ctrop` and `actrop`.
For polylogarithmic losses, we include basic properties
of the log scale `clogN`. The `VScale` API abstracts
over these two loss classes. Finally for general sub-power losses,
see `countable_bound`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace StandardScale

open Filter

variable [Scale]

/-! ## A logarithmic scale -/

theorem represents_clogN : Represents (fun i => Real.log (Scale.n i)) clogN :=
  DCol.represents_lift growth_log_n.polyGrowth

theorem fixed_lt_clogN (x : ℝ) : fixed x < clogN := by
  refine (fixed_lt.mpr (lt_add_one x)).trans_le <| (represents_fixed _).le represents_clogN ?_
  exact (Real.tendsto_log_atTop.comp Scale.tendsto).eventually (eventually_ge_atTop _)

theorem natCast_lt_clogN (n : ℕ) : (n : 𝓡) < clogN := by
  simpa only [fixed_natCast] using fixed_lt_clogN n

theorem two_lt_clogN : 2 < clogN := by simpa using natCast_lt_clogN 2

theorem one_lt_clogN : 1 < clogN := one_lt_two.trans two_lt_clogN

theorem clogN_pos : 0 < clogN := zero_lt_one.trans one_lt_clogN

@[simp] theorem norm_clogN : ‖clogN‖ = 1 := by
  apply le_antisymm
  · simpa only [Real.exp_zero] using represents_clogN.norm_le_exp_iff.mpr growth_log_n
  · simpa only [norm_one] using norm_mono zero_le_one one_lt_clogN.le

/-! ## Constant or polylogarithmic losses -/

/-- Two options for loss scales. -/
inductive VScale where
  | arch | poly

@[reducible] def VScale.le : VScale → (𝓡 → 𝓡 → Prop)
  | .arch => Arch
  | .poly => PolyLog

namespace VScale

variable {v : VScale} {a b c d : 𝓡}

/-- Losses by powers of 2 or powers of the log scale. -/
def base : VScale → 𝓡
  | .arch => 2
  | .poly => clogN

theorem base_two (v : VScale) : 2 ≤ v.base := by
  cases v
  · exact le_rfl
  · exact two_lt_clogN.le

theorem rule : v.le a b ↔ ∃ k : ℕ, |a| ≤ v.base ^ k * |b| := by
  cases v <;> exact Iff.rfl

theorem of_abs (v : VScale) (h : |a| ≤ |b|) : v.le a b :=
  rule.mpr ⟨0, by rw [pow_zero, one_mul]; exact h⟩

theorem refl (v : VScale) (a : 𝓡) : v.le a a := v.of_abs le_rfl

theorem of_le (v : VScale) (ha : 0 ≤ a) (h : a ≤ b) : v.le a b :=
  v.of_abs ((abs_of_nonneg ha).le.trans (h.trans (le_abs_self _)))

theorem zero (v : VScale) (a : 𝓡) : v.le 0 a := v.of_abs (abs_zero.le.trans (abs_nonneg _))

theorem total (v : VScale) (a b : 𝓡) : v.le a b ∨ v.le b a :=
  (le_total |a| |b|).imp v.of_abs v.of_abs

theorem of_arch (v : VScale) (h : a ≼ₐ b) : v.le a b := by
  obtain ⟨k, h⟩ := h
  exact rule.mpr ⟨k, h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ zero_le_two (base_two v) k) (abs_nonneg _))⟩

theorem le.trans (h : v.le a b) (h' : v.le b c) : v.le a c := by
  obtain ⟨m, h⟩ := rule.mp h
  obtain ⟨n, h'⟩ := rule.mp h'
  refine rule.mpr ⟨m + n, h.trans ?_⟩
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left h' (pow_nonneg (zero_le_two.trans (base_two _)) _)

theorem le.mul (h : v.le a b) (h' : v.le c d) : v.le (a * c) (b * d) := by
  obtain ⟨m, h⟩ := rule.mp h
  obtain ⟨n, h'⟩ := rule.mp h'
  refine rule.mpr ⟨m + n, ?_⟩
  rw [pow_add, abs_mul, abs_mul, mul_mul_mul_comm (v.base ^ m)]
  exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

theorem abs_left : v.le |a| b ↔ v.le a b := by rw [rule, rule, abs_abs]
theorem abs_right : v.le a |b| ↔ v.le a b := by rw [rule, rule, abs_abs]
theorem zero_right : v.le a 0 ↔ a = 0 := by
  rw [rule]
  simp

theorem le.ne (h : v.le a b) (ha : a ≠ 0) : b ≠ 0 := by
  rintro rfl; exact ha (zero_right.mp h)

theorem le.inv (h : v.le a b) (ha : a ≠ 0) : v.le b⁻¹ a⁻¹ := by
  have k := h.mul (v.refl (a⁻¹ * b⁻¹))
  rwa [← mul_assoc, mul_inv_cancel₀ ha, one_mul, mul_left_comm b,
    mul_inv_cancel₀ (h.ne ha), mul_one] at k

theorem le.max (h : v.le a c) (h' : v.le b c) : v.le (max a b) c := by
  rcases max_choice a b with e | e <;> rwa [e]

theorem le.add (h : v.le a c) (h' : v.le b c) : v.le (a + b) c := by
  let m := Max.max |a| |b|
  have hm : v.le m c := (abs_left.mpr h).max (abs_left.mpr h')
  have ht : v.le 2 1 := rule.mpr ⟨1, by simpa using base_two v⟩
  have k := ht.mul hm
  rw [one_mul, two_mul] at k
  exact (v.of_abs ((abs_add_le ..).trans
    ((add_le_add (le_max_left ..) (le_max_right ..)).trans (le_abs_self _)))).trans k

theorem le.norm (h : v.le a b) : ‖a‖ ≤ ‖b‖ := by
  have hv : ‖v.base‖ = 1 := by
    cases v
    · exact norm_ofNat_col 2
    · exact norm_clogN
  obtain ⟨k, h⟩ := rule.mp h
  have h' := norm_mono (abs_nonneg _) h
  rwa [norm_mul, norm_pow, hv, one_pow, one_mul, norm_abs_eq_norm,
    norm_abs_eq_norm] at h'

end VScale

/-! ## Archimedean API -/

namespace Arch

variable {x y z u v : 𝓡}

theorem of_abs_le (h : |x| ≤ |y|) : x ≼ₐ y := VScale.of_abs .arch h

theorem refl (x : 𝓡) : x ≼ₐ x := VScale.refl .arch x

theorem of_le (hx : 0 ≤ x) (h : x ≤ y) : x ≼ₐ y := VScale.of_le .arch hx h

theorem total (x y : 𝓡) : x ≼ₐ y ∨ y ≼ₐ x := VScale.total .arch x y

theorem zero (x : 𝓡) : 0 ≼ₐ x := VScale.zero .arch x

theorem eq_zero (h : x ≼ₐ 0) : x = 0 := (VScale.zero_right (v := .arch)).mp h

theorem trans (h : x ≼ₐ y) (h' : y ≼ₐ z) : x ≼ₐ z := VScale.le.trans (v := .arch) h h'

theorem mul (h : x ≼ₐ y) (h' : u ≼ₐ v) : x * u ≼ₐ y * v := VScale.le.mul (v := .arch) h h'

theorem pow (h : x ≼ₐ y) (n : ℕ) : x ^ n ≼ₐ y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact mul ih h

theorem add (h : x ≼ₐ z) (h' : y ≼ₐ z) : x + y ≼ₐ z := VScale.le.add (v := .arch) h h'

theorem norm_le (h : x ≼ₐ y) : ‖x‖ ≤ ‖y‖ := VScale.le.norm (v := .arch) h

theorem of_norm_lt (h : ‖x‖ < ‖y‖) : x ≼ₐ y :=
  (total x y).resolve_right (fun e => h.not_ge (norm_le e))

theorem natCast (n : ℕ) : (n : 𝓡) ≼ₐ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero _
  | succ n ih => rw [Nat.cast_succ]; exact add ih (refl _)

theorem two : (2 : 𝓡) ≼ₐ 1 := by simpa using natCast 2

theorem neg (h : x ≼ₐ y) : -x ≼ₐ y :=
  trans (of_abs_le (abs_neg _).le) h

theorem sub (h : x ≼ₐ z) (h' : y ≼ₐ z) : x - y ≼ₐ z := by
  rw [sub_eq_add_neg]
  exact add h (neg h')

theorem self_abs (x : 𝓡) : x ≼ₐ |x| :=
  of_abs_le (abs_abs _).ge

theorem abs (h : x ≼ₐ y) : |x| ≼ₐ y :=
  trans (of_abs_le (abs_abs _).le) h

theorem mul_unit (h : x ≼ₐ 1) (h' : u ≼ₐ v) : x * u ≼ₐ v := by simpa using mul h h'

theorem fixed_left (a : ℝ) : fixed a ≼ₐ 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt |a|
  have e : |(fixed a : 𝓡)| ≤ n := by
    rw [abs_le, ← fixed_natCast, ← fixed_neg, fixed_le, fixed_le]
    exact abs_le.mp hn.le
  exact trans (of_abs_le (e.trans (le_abs_self _))) (natCast n)

theorem mul_unit_right (h : x ≼ₐ y) (h' : u ≼ₐ 1) : x * u ≼ₐ y := by simpa using mul h h'

theorem pow_unit (h : x ≼ₐ 1) (n : ℕ) : x ^ n ≼ₐ 1 := by simpa using pow h n

theorem ne_zero (h : 1 ≼ₐ x) : x ≠ 0 := VScale.le.ne (v := .arch) h one_ne_zero

theorem inv_unit (h : 1 ≼ₐ x) : x⁻¹ ≼ₐ 1 := by
  simpa only [inv_one] using VScale.le.inv (v := .arch) h one_ne_zero

theorem fixed_right {a : ℝ} (ha : a ≠ 0) : 1 ≼ₐ fixed a := by
  have h := mul_unit (fixed_left a⁻¹) (refl (fixed a))
  rwa [← fixed_mul, inv_mul_cancel₀ ha, fixed_one] at h

end Arch

/-! ## Sub-power losses -/

/-- A countable family of norm bounds ≤ 1 admits a common slow order bound. -/
theorem countable_bound {ι : Type} [Countable ι] {x : ι → 𝓡} (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ K : 𝓡, 1 ≤ K ∧ ‖K‖ = 1 ∧ ∀ i, x i ≤ K := by
  have n : NClosed (fun c : RepresentativeSequence ℝ => ∀ i, Ev j, reprSeq (x i) j ≤ c j) :=
    NClosed.forall_countable fun i => NClosed.ev (fun j z => reprSeq (x i) j ≤ z)
  obtain ⟨c, s, h⟩ := n.exists_slack (fun ε hε i =>
    ((represents_reprSeq _).eventually_lt ((hx i).trans_lt (Real.one_lt_exp_iff.mpr hε))).mono
      (fun _ hj => (le_abs_self _).trans (le_of_lt hj)))
  have g : c ≼ scalePower 0 := scalePower_zero.symm ▸ s.growth
  have r := DCol.represents_lift g.polyGrowth
  have b := Represents.one.le r (.of_forall s.one_le)
  refine ⟨_, b, le_antisymm ?_ (norm_one.symm.trans_le (norm_mono zero_le_one b)),
    fun i => (represents_reprSeq _).le r (h i)⟩
  exact (r.norm_le_exp_iff.mpr g).trans_eq Real.exp_zero

end StandardScale

end

end OAI.Analysis.AsymptoticField

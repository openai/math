module

public import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac.Engine
public import OAI.Analysis.AsymptoticField.StandardScale.ArchBase
public import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.Representatives


open OAI.Analysis.AsymptoticField.SequenceGrowth OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

public noncomputable section

namespace AsymptoticField.GrowthTac.Col

open LossCone

variable [Scale]

/-! ## Comparison for the ordered field -/

/-- Losses by factors representing one. -/
def colSharp : LossCone where
  ok a := ∃ r, Represents r (1 : 𝓡) ∧ Ev i, scalePower (a i) i ≤ r i
  zero := ⟨_, Represents.one, holds_of_all fun i => by simp⟩
  mono := by
    rintro a b h ⟨r, hr, hb⟩
    refine ⟨_, hr, ?_⟩
    internal i
    exact (scalePower_mono h i).trans hb
  add := by
    rintro a b ⟨r, hr, ha⟩ ⟨s, hs, hb⟩
    have hm := hr.mul hs
    rw [one_mul] at hm
    refine ⟨_, hm, ?_⟩
    internal i
    rw [Pi.add_apply, scalePower_add_apply]
    exact mul_le_mul ha hb (scalePower_pos ..).le ((scalePower_pos ..).le.trans ha)

theorem colSharp_arch : colSharp.Refines arch := by
  rintro a ⟨r, hr, ha⟩
  have h2 : Ev i, r i < 2 :=
    hr.lt (represents_fixed 2) (by simpa only [fixed_one] using fixed_lt.mpr one_lt_two)
  refine ⟨1, ?_⟩
  internal i
  simpa only [pow_one] using ha.trans h2.le

theorem colSharp_one : ¬ colSharp.ok 1 := fun h => arch_one (colSharp_arch h)

variable {u v : RepresentativeSequence ℝ} {x y : 𝓡}

structure Clean (u : RepresentativeSequence ℝ) (x : 𝓡) : Prop where
  rep : Represents u x
  vanish : x = 0 → Ev i, u i = 0

def clean (x : 𝓡) : RepresentativeSequence ℝ := if x = 0 then 0 else reprSeq x

theorem clean_of_ne (hu : Represents u x) (h : x ≠ 0) : Clean u x :=
  ⟨hu, fun hx => (h hx).elim⟩

theorem isClean (x : 𝓡) : Clean (clean x) x := by
  unfold clean
  split
  next h =>
    subst x
    exact ⟨Represents.zero, fun _ => holds_of_all fun _ => rfl⟩
  next h => exact clean_of_ne (represents_reprSeq x) h

theorem Clean.pos (hu : Clean u x) (h : x ≠ 0) : Ev i, 0 < |u i| :=
  Represents.zero.lt hu.rep.abs (abs_pos.mpr h)

/-- Turn a bound on magnitudes into a multiplicative loss representing one.
When the denominator is nonzero, take the ratio (or one, if larger). -/
private theorem bound (hu : Clean u x) (hv : Clean v y) (h : |x| ≤ |y|) :
    ∃ r, Represents r (1 : 𝓡) ∧ Ev i, |u i| ≤ r i * |v i| := by
  by_cases hy : y = 0
  · have hz := hu.vanish (by simpa [hy] using h)
    refine ⟨_, Represents.one, ?_⟩
    internal i
    simp [hz]
  · have hy' := abs_pos.mpr hy
    have hm := (hu.rep.abs.div hv.rep.abs hy'.ne').max Represents.one
    rw [max_eq_right ((div_le_one hy').mpr h)] at hm
    refine ⟨_, hm, ?_⟩
    have hpos := hv.pos hy
    internal i
    exact (div_le_iff₀ hpos).mp (le_max_left ..)

theorem clean_below (hu : Clean u x) (hv : Clean v y) :
    colSharp.Below u v ↔ |x| ≤ |y| := by
  constructor
  · intro h
    obtain ⟨a, ⟨r, hr, ha⟩, h⟩ := colSharp.val_le_iff.mp h
    have hm := hr.mul hv.rep.abs
    rw [one_mul] at hm
    apply hu.rep.abs.le hm
    internal i
    exact h.trans (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
  · intro h
    obtain ⟨r, hr, h⟩ := bound hu hv h
    obtain ⟨a, ha⟩ := exists_scalePower_eq _ (Represents.zero.lt hr zero_lt_one)
    refine colSharp.val_le_iff.mpr ⟨a, ⟨_, hr, ha.mono fun _ e => e.le⟩, ?_⟩
    internal i
    rw [ha]
    exact h

theorem sharp_clean :
    colSharp.Below (clean x) (clean y) ↔ |x| ≤ |y| :=
  clean_below (isClean x) (isClean y)

theorem mono {c : LossCone} (hc : colSharp.Refines c) (h : |x| ≤ |y|) :
    Ev i, c.val (clean x) i ≤ c.val (clean y) i :=
  (sharp_clean.mpr h).weaken hc

theorem cong {c : LossCone} (hc : colSharp.Refines c) (h : |x| = |y|) :
    Ev i, c.val (clean x) i = c.val (clean y) i := by
  simp only [le_antisymm_iff, holds_and]
  exact ⟨mono hc h.le, mono hc h.ge⟩

theorem change_rep {c : LossCone} (hc : colSharp.Refines c) (hu : Clean u x) :
    Ev i, c.val (clean x) i = c.val u i := by
  simp only [le_antisymm_iff, holds_and]
  exact ⟨((clean_below (isClean x) hu).mpr le_rfl).weaken hc,
    ((clean_below hu (isClean x)).mpr le_rfl).weaken hc⟩

/-! ## Archimedean and polylogarithmic losses -/

private theorem by_powers_clean {w : RepresentativeSequence ℝ} {z : 𝓡}
    (hr : Represents w z) (hz : 1 < z) :
    (byPowers w).Below (clean x) (clean y) ↔ ∃ k : ℕ, |x| ≤ z ^ k * |y| := by
  rw [Below, byPowers_val_le (Represents.zero.lt hr (zero_lt_one.trans hz))]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (isClean x).rep.abs.le ((hr.pow k).mul (isClean y).rep.abs) hk⟩
  · rintro ⟨k, hk⟩
    by_cases hy : y = 0
    · have hx := (isClean x).vanish (by simpa [hy] using hk)
      exact ⟨0, hx.mono fun _ hx => by simp [hx]⟩
    have hk' := hk.trans_lt (mul_lt_mul_of_pos_right
      (pow_lt_pow_right₀ hz (Nat.lt_succ_self k)) (abs_pos.mpr hy))
    have hlt := (isClean x).rep.abs.lt ((hr.pow _).mul (isClean y).rep.abs) hk'
    exact ⟨_, hlt.mono fun _ h => h.le⟩

theorem arch_iff : x ≼ₐ y ↔ arch.Below (clean x) (clean y) :=
  (by_powers_clean (Represents.ofNat 2) one_lt_two).symm

theorem arch_lt_iff : x ≺ₐ y ↔ ¬ arch.Below (clean y) (clean x) :=
  not_congr arch_iff

private theorem log_two : Ev i, 2 ≤ Real.log (Scale.n i) :=
  ((Represents.ofNat 2).lt represents_clogN two_lt_clogN).mono fun _ h => h.le

def polylog : LossCone :=
  byPowers (fun i => Real.log (Scale.n i))

theorem polylog_iff : x ≼ₚ y ↔ polylog.Below (clean x) (clean y) :=
  (by_powers_clean represents_clogN one_lt_clogN).symm

theorem polylog_lt_iff : x ≺ₚ y ↔ ¬ polylog.Below (clean y) (clean x) :=
  not_congr polylog_iff

theorem polylog_absorbs : polylog.Absorbs :=
  byPowers_absorbs log_two

theorem arch_polylog : arch.Refines polylog := polylog_absorbs.arch_refines

theorem polylog_fine : polylog.Refines fine := by
  rintro a ⟨k, hk⟩ ε hε
  have hh : ‖clogN ^ k‖ < Real.exp ε := by
    rw [norm_pow, norm_clogN, one_pow, Real.one_lt_exp_iff]
    exact hε
  have hlt := (represents_clogN.pow k).eventually_lt hh
  internal i
  have h := hk.trans (le_abs_self _)
  exact le_of_not_gt fun hgt => (h.trans_lt hlt).not_ge (scalePower_mono hgt.le i)

theorem polylog_one : ¬ polylog.ok 1 := fun h => fine_one (polylog_fine h)

/-! ## Vanishing and ultrametric norm -/

theorem zero (c : LossCone) :
    Ev i, c.val (clean 0) i = 0 := by
  have h := (isClean 0).vanish rfl
  internal i
  rw [c.val_eq_zero, h, norm_zero]

theorem of_ne (c : LossCone) (hx : ¬ x = 0) :
    Ev i, 0 < c.val (clean x) i :=
  ((isClean x).pos hx).mono fun _ h => (c.val_pos ..).mpr h

theorem of_ne' (c : LossCone) (hx : ¬ 0 = x) :
    Ev i, 0 < c.val (clean x) i :=
  of_ne c (Ne.symm hx)

theorem fine_norm (x : 𝓡) :
    Ev i, fine.val (clean x) i = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, norm_zero]
    exact zero fine
  let s := Real.log ‖x‖
  have he : Real.exp s = ‖x‖ := Real.exp_log (norm_pos_iff.mpr hx)
  have hu := isClean x
  have le := fine_growth.mpr (hu.rep.norm_le_exp_iff.mp he.ge)
  have ge : Ev i, ¬ fine.val (clean x) i < fine.val (scalePower s) i := by
    rw [holds_not, fine_smaller, ← hu.rep.norm_lt_exp_iff, he]
    exact lt_irrefl _
  internal i
  rw [le.antisymm (not_lt.mp ge), fine.val_scalePower_exp fine_one, he]

end AsymptoticField.GrowthTac.Col

end

public section

namespace AsymptoticField.GrowthTac.Col

open LossCone

variable [Scale] {x y z : 𝓡}

/-! ## Exact comparisons -/

theorem of_le (hx : 0 ≤ x) (h : x ≤ y) :
    colSharp.Below (clean x) (clean y) :=
  sharp_clean.mpr ((abs_of_nonneg hx).le.trans (h.trans (le_abs_self _)))

theorem of_lt (hx : 0 ≤ x) (h : x < y) :
    ¬ colSharp.Below (clean y) (clean x) := by
  rw [sharp_clean, abs_of_nonneg hx]
  exact (h.trans_le (le_abs_self _)).not_ge

theorem of_eq (c : LossCone) (h : x = y) :
    Ev i, c.val (clean x) i = c.val (clean y) i := by
  subst y
  exact holds_of_all fun _ => rfl

/-! ## Algebraic operations -/

variable {c : LossCone} (hc : colSharp.Refines c)

local notation "ν[" x "]" => c.val (clean x)

section
include hc

theorem abs_eq : Ev i, ν[|x|] i = ν[x] i := cong hc (abs_abs _)

theorem neg_eq : Ev i, ν[-x] i = ν[x] i := cong hc (abs_neg _)

theorem one : Ev i, ν[1] i = 1 := by
  simpa only [val_unit] using change_rep (u := 1) hc
    (clean_of_ne Represents.one (one_ne_zero (α := 𝓡)))

theorem mul_eq : Ev i, ν[x*y] i = ν[x] i * ν[y] i := by
  have h : Clean (fun i => clean x i * clean y i) (x*y) := by
    exact ⟨(isClean x).rep.mul (isClean y).rep, fun e =>
      (mul_eq_zero.mp e).elim
        (fun hx => ((isClean x).vanish hx).mono fun _ hi => mul_eq_zero.mpr (.inl hi))
        (fun hy => ((isClean y).vanish hy).mono fun _ hi => mul_eq_zero.mpr (.inr hi))⟩
  have he := change_rep hc h
  have hm := c.val_mul_eq (holds_of_all fun i => norm_mul (clean x i) (clean y i))
  internal i
  exact he.trans hm

theorem smul_eq : Ev i, ν[x • y] i = ν[x] i * ν[y] i := mul_eq hc

theorem rpow_eq (t : ℝ) : Ev i, ν[crpow x t] i = ν[x] i ^ t := by
  by_cases hx : x = 0
  · by_cases ht : t = 0
    · simpa only [ht, crpow_zero, Real.rpow_zero] using one hc
    · have hz := zero c
      internal i
      rw [hx, zero_crpow ht, hz, Real.zero_rpow ht]
  · have he := change_rep hc (clean_of_ne ((isClean x).rep.crpow hx t) (crpow_pos hx t).ne')
    have hp := c.val_rpow_eq (u := clean x) (v := fun i => |clean x i| ^ t) (a := t)
      (holds_of_all fun i => abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (clean x i)) t))
    internal i
    exact he.trans hp

theorem sqrt_eq (hx : 0 ≤ x) : Ev i, ν[csqrt x] i = Real.sqrt (ν[x] i) := by
  simpa only [Real.sqrt_eq_rpow, ← crpow_one_div_two hx] using rpow_eq (x := x) hc (1/2)

theorem zpow_eq (n : ℤ) : Ev i, ν[x^n] i = ν[x] i ^ n := by
  have eq : crpow x n = |x^n| := by
    rw [abs_zpow]
    cases n with
    | ofNat n => simp
    | negSucc n => rw [zpow_negSucc, Int.cast_negSucc, crpow_neg, crpow_natCast]
  have hp := rpow_eq (x := x) hc n
  simp only [eq, Real.rpow_intCast] at hp
  have h := abs_eq (x := x^n) hc
  internal i
  exact h.symm.trans hp

theorem pow_eq (n : ℕ) : Ev i, ν[x^n] i = ν[x] i ^ n := zpow_eq hc n

theorem inv_eq : Ev i, ν[x⁻¹] i = (ν[x] i)⁻¹ := by
  simpa only [zpow_neg, zpow_one] using zpow_eq (x := x) hc (-1)

theorem div_eq : Ev i, ν[x/y] i = ν[x] i / ν[y] i := by
  have hm := mul_eq (x := x) (y := y⁻¹) hc
  have hi := inv_eq (x := y) hc
  simp only [div_eq_mul_inv]
  internal i
  rw [hm, hi]

/-! ## Order and addition -/

theorem nn_mono (hx : 0 ≤ x) (h : x ≤ y) :
    Ev i, ν[x] i ≤ ν[y] i :=
  (of_le hx h).weaken hc

theorem max_eq (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Ev i, ν[max x y] i = max (ν[x] i) (ν[y] i) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact (nn_mono hc hx h).mono fun _ hi => (max_eq_right hi).symm
  · rw [max_eq_left h]
    exact (nn_mono hc hy h).mono fun _ hi => (max_eq_left hi).symm

theorem min_eq (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Ev i, ν[min x y] i = min (ν[x] i) (ν[y] i) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact (nn_mono hc hx h).mono fun _ hi => (min_eq_left hi).symm
  · rw [min_eq_right h]
    exact (nn_mono hc hy h).mono fun _ hi => (min_eq_right hi).symm

theorem add_ge (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Ev i, ν[x+y] i ≥ ν[x] i ∧ ν[x+y] i ≥ ν[y] i :=
  (nn_mono hc hx (le_add_of_nonneg_right hy)).and (nn_mono hc hy (le_add_of_nonneg_left hx))

private theorem tri (h : |z| ≤ |x| + |y|) :
    Ev i, ν[z] i ≤ ν[2] i * ν[x] i ∨ ν[z] i ≤ ν[2] i * ν[y] i := by
  have claim {w : 𝓡} (hw : |x| + |y| ≤ 2 * |w|) :
      Ev i, ν[z] i ≤ ν[2] i * ν[w] i := by
    have hle := mono hc (y := 2 * w) (h.trans (hw.trans (by rw [abs_mul, abs_two])))
    have hm := mul_eq (x := 2) (y := w) hc
    internal i
    exact hle.trans_eq hm
  rw [holds_or]
  rcases le_total |x| |y| with e | e
  · exact .inr (claim (by rw [two_mul]; exact add_le_add e le_rfl))
  · exact .inl (claim (by rw [two_mul]; exact add_le_add le_rfl e))

end

/-- Triangle inequalities, with the reverse directions as lower-priority
facts for the solver. -/
abbrev Triangle (fee a b d : ℝ) : Prop :=
  (d ≤ fee * a ∨ d ≤ fee * b) ∧
  Trop.Defer ((a ≤ fee * d ∨ a ≤ fee * b) ∧ (b ≤ fee * d ∨ b ≤ fee * a))

section
include hc

theorem triangle (hz : |z| ≤ |x| + |y|) (hx : |x| ≤ |z| + |y|) (hy : |y| ≤ |z| + |x|) :
    Ev i, Triangle (ν[2] i) (ν[x] i) (ν[y] i) (ν[z] i) :=
  (tri hc hz).and ((tri hc hx).and (tri hc hy))

theorem add_tri :
    Ev i, Trop.Trigger (ν[x+y] i)
      (Triangle (ν[2] i) (ν[x] i) (ν[y] i) (ν[x+y] i)) :=
  triangle hc (abs_add_le ..)
    (by simpa using abs_add_le (x+y) (-y))
    (by rw [add_comm x]; simpa using abs_add_le (y+x) (-x))

theorem sub_tri :
    Ev i, Trop.Trigger (ν[x-y] i)
      (Triangle (ν[2] i) (ν[x] i) (ν[y] i) (ν[x-y] i)) :=
  triangle hc (by simpa [sub_eq_add_neg] using abs_add_le x (-y))
    (by simpa using abs_add_le (x-y) y)
    (by rw [abs_sub_comm]; simpa using abs_add_le (y-x) x)

/-! ## Standard and special elements -/

theorem scale (hc' : ¬ c.ok 1) (t : ℝ) :
    Ev i, ν[cpowN t] i = Real.exp t := by
  simpa only [c.val_scalePower_exp hc'] using
    change_rep hc (clean_of_ne (represents_cpowN t) (cpowN_pos t).ne')

private theorem fixed_of_ne (hc' : c.Absorbs) {r : ℝ} (hr : r ≠ 0) :
    Ev i, ν[fixed r] i = 1 := by
  have he := change_rep hc (clean_of_ne (represents_fixed r) (by simpa using fixed_injective.ne hr))
  have hv := c.val_const_eq hc' r (norm_pos_iff.mpr hr)
  internal i
  exact he.trans hv

theorem fixed_eq (hc' : c.Absorbs) (r : ℝ) :
    Ev i, ν[fixed r] i ≤ 1 ∧
      (‖r‖ ≤ 0 ∨ 1 ≤ ν[fixed r] i) ∧ (ν[fixed r] i ≤ 0 ∨ 0 < ‖r‖) := by
  by_cases hr : r = 0
  · have hz := zero c
    internal i
    simp [hr, hz]
  · have hv := fixed_of_ne hc hc' hr
    internal i
    exact ⟨hv.le, .inr hv.ge, .inr (norm_pos_iff.mpr hr)⟩

theorem numeral (hc' : c.Absorbs) (n : ℕ) [n.AtLeastTwo] :
    Ev i, ν[ofNat(n)] i = 1 := by
  have h : (n : ℝ) ≠ 0 := (show (0 : ℝ) < ofNat(n) from Nat.ofNat_pos).ne'
  have e := fixed_of_ne hc hc' h
  rw [fixed_natCast] at e
  exact e

end

theorem cast_eq (c : LossCone) (n : ℕ) :
    Ev i, c.val (clean n) i = c.val (clean (fixed (n : ℝ))) i :=
  of_eq c (fixed_natCast n).symm

theorem numeral_sharp (n : ℕ) [n.AtLeastTwo] :
    Ev i, colSharp.val (clean ofNat(n)) i > 1 := by
  have hlt := not_below.mp (of_lt zero_le_one (Nat.one_lt_ofNat (n := n)))
  have ho := one (.refl colSharp)
  internal i
  exact ho.symm.trans_lt hlt

section
include hc

theorem log_gt (hr : c.Refines arch) :
    Ev i, ν[clogN] i > 1 := by
  have h : (1 : 𝓡) ≺ₐ clogN := by
    rintro ⟨k, hk⟩
    have : (2 : 𝓡) ^ k < clogN := by simpa using natCast_lt_clogN (2^k)
    exact this.not_ge (by simpa only [abs_one, mul_one, abs_of_pos clogN_pos] using hk)
  have hlt := export_lt hr (arch_lt_iff.mp h)
  have ho := one hc
  internal i
  exact ho.symm.trans_lt hlt

theorem log_eq (hr : polylog.Refines c) :
    Ev i, ν[clogN] i = 1 := by
  have h : clogN ≼ₚ 1 := ⟨1, by rw [pow_one, abs_one, mul_one, abs_of_pos clogN_pos]⟩
  have hle := export_le hr (polylog_iff.mp h)
  have hge := nn_mono hc zero_le_one one_lt_clogN.le
  have ho := one hc
  internal i
  exact (hle.antisymm hge).trans ho

end

/-! ## Nonnegativity rules -/

theorem nn_step_le (hx : 0 ≤ x) (h : x ≤ y) : 0 ≤ y := hx.trans h
theorem nn_step_lt (hx : 0 ≤ x) (h : x < y) : 0 ≤ y := hx.trans h.le

theorem nn_zero : (0 : 𝓡) ≤ 0 := le_rfl
theorem nn_one : (0 : 𝓡) ≤ 1 := zero_le_one
theorem nn_numeral (n : ℕ) [n.AtLeastTwo] : (0 : 𝓡) ≤ ofNat(n) := Nat.ofNat_pos.le
theorem nn_cast (n : ℕ) : (0 : 𝓡) ≤ n := Nat.cast_nonneg _
theorem nn_abs : 0 ≤ |x| := abs_nonneg _
theorem nn_sq : 0 ≤ x^2 := sq_nonneg _
theorem nn_scale (t : ℝ) : 0 ≤ cpowN t := (cpowN_pos t).le
theorem nn_log : 0 ≤ clogN := clogN_pos.le

variable (hx : 0 ≤ x) (hy : 0 ≤ y)
include hy in
theorem nn_max_right : 0 ≤ max x y := hy.trans (le_max_right ..)
include hx
theorem nn_max_left : 0 ≤ max x y := hx.trans (le_max_left ..)
theorem nn_pow (n : ℕ) : 0 ≤ x^n := pow_nonneg hx _
theorem nn_zpow (n : ℤ) : 0 ≤ x^n := zpow_nonneg hx _
theorem nn_inv : 0 ≤ x⁻¹ := inv_nonneg.mpr hx

include hy
theorem nn_min : 0 ≤ min x y := le_min hx hy
theorem nn_add : 0 ≤ x+y := add_nonneg hx hy
theorem nn_mul : 0 ≤ x*y := mul_nonneg hx hy
theorem nn_div : 0 ≤ x/y := div_nonneg hx hy
theorem nn_smul : 0 ≤ x • y := nn_mul hx hy

end AsymptoticField.GrowthTac.Col

end

/-! ## Tactic -/

public meta section

namespace AsymptoticField.GrowthTac.Col

open Lean Meta LossCone

def precisions : Array GrowthTac.Precision := #[
  ⟨`sharp, ``colSharp, [``colSharp_one], ``colSharp_arch⟩,
  ⟨`arch, ``arch, [``arch_one, ``arch_absorbs], ``arch_polylog⟩,
  ⟨`polylog, ``polylog, [``polylog_one, ``polylog_absorbs], ``polylog_fine⟩,
  ⟨`fine, ``fine, [``fine_one, ``fine_absorbs], .anonymous⟩
]

def bridges : List GrowthTac.Bridge := [
  ⟨``Arch, `arch, ``arch_iff⟩,
  ⟨``ArchLT, `arch, ``arch_lt_iff⟩,
  ⟨``PolyLog, `polylog, ``polylog_iff⟩,
  ⟨``PolyLogLT, `polylog, ``polylog_lt_iff⟩
]

def rules : Name → List Name
  | ``OfNat.ofNat => [``zero, ``one, ``numeral, ``numeral_sharp]
  | ``Nat.cast => [``cast_eq]
  | ``abs => [``abs_eq]
  | ``Neg.neg => [``neg_eq]
  | ``Max.max => [``max_eq]
  | ``Min.min => [``min_eq]
  | ``HAdd.hAdd => [``add_tri]
  | ``HSub.hSub => [``sub_tri]
  | ``HMul.hMul => [``mul_eq]
  | ``HSMul.hSMul => [``smul_eq]
  | ``HDiv.hDiv => [``div_eq]
  | ``Inv.inv => [``inv_eq]
  | ``HPow.hPow => [``pow_eq, ``zpow_eq]
  | ``fixed => [``fixed_eq]
  | ``cpowN => [``scale]
  | ``clogN => [``log_gt, ``log_eq]
  | ``crpow => [``rpow_eq]
  | ``csqrt => [``sqrt_eq]
  | _ => []

def groups (op : GrowthTac.Op) : List (List Name) :=
  let lower := if op.head == ``HAdd.hAdd then [``add_ge] else []
  let norm := if op.mode == `fine then [``fine_norm] else []
  [rules op.head, lower, norm]

def nnRules : Name → List Name
  | ``OfNat.ofNat => [``nn_zero, ``nn_one, ``nn_numeral]
  | ``Nat.cast => [``nn_cast]
  | ``abs => [``nn_abs]
  | ``Max.max => [``nn_max_left, ``nn_max_right]
  | ``Min.min => [``nn_min]
  | ``HAdd.hAdd => [``nn_add]
  | ``HMul.hMul => [``nn_mul]
  | ``HSMul.hSMul => [``nn_smul]
  | ``HDiv.hDiv => [``nn_div]
  | ``Inv.inv => [``nn_inv]
  | ``HPow.hPow => [``nn_sq, ``nn_pow, ``nn_zpow]
  | ``cpowN => [``nn_scale]
  | ``clogN => [``nn_log]
  | ``crpow => [``crpow_nonneg]
  | ``csqrt => [``csqrt_nonneg]
  | ``cexp => [``cexp_nonneg]
  | _ => []

def kit : GrowthTac.Kit where
  chain := precisions
  bridges := bridges
  defaultMode := `arch
  rep? := some ``clean
  leRule := ``of_le
  ltRule := ``of_lt
  eqRules := [``of_eq]
  neRules := [``of_ne, ``of_ne']
  rules := groups
  nnRules := nnRules
  nnStepLe := ``nn_step_le
  nnStepLt := ``nn_step_lt

/-- Metaprogramming entry point for `ctrop`. No metavariables. -/
def prove (goal : Expr) (facts : Array Expr) (mode : Name := `auto) : MetaM Expr :=
  kit.prove goal facts mode

elab &"ctrop" args:GrowthTac.growthArgs : tactic =>
  kit.tactic `ctrop args

end AsymptoticField.GrowthTac.Col

end

end OAI.Analysis

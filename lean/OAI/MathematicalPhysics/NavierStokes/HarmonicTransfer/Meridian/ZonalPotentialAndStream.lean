module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.BigOperators.Field
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.WeightedPolynomials
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.PlaneCoordinatesAndAreaCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.Meridian

open scoped FastNormed

variable {k : ℕ}

section
variable {R : Type*}

def zonCoeff (R : Type*) [Field R] (k : ℕ) : ℕ → R
  | 0 => 1
  | i + 1 =>
    -zonCoeff R k i * ↑(k - 2 * i : ℕ) / ↑(2 * (i + 1) : ℕ)
      * ↑(k + 1 - 2 * (i + 1) : ℕ) / ↑(i + 2 : ℕ)

def zpotCoeff (R : Type*) [Field R] (k : ℕ) : ℕ → R
  | 0 => 1 / (k + 1 : R)
  | i + 1 => -zonCoeff R k i * ↑(k - 2 * i : ℕ) / ↑(2 * (i + 1) : ℕ)

/-- `G_{k+2}/a`: homogeneous regular solution of
`2 a ∂aa + 4 ∂a + ∂zz = 0` normalized with `z^k` coefficient one. -/
def zon (R : Type*) [Field R] (k : ℕ) : Bin k R := fun i => zonCoeff R k i.val

/-- Potential polynomial generating the zonal stream field. -/
def zpot (R : Type*) [Field R] (k : ℕ) : Bin (k + 1) R := fun i => zpotCoeff R k i.val

section Field
variable [Field R] {i : ℕ}

theorem zonCoeff_eq_zero (hi : k < 2 * i) : zonCoeff R k i = 0 := by
  cases i with
  | zero => omega
  | succ i => simp [zonCoeff, show k + 1 - 2 * (i + 1) = 0 by omega]

theorem zpotCoeff_eq_zero (hi : k + 1 < 2 * i) : zpotCoeff R k i = 0 := by
  cases i with
  | zero => omega
  | succ i => simp [zpotCoeff, show k - 2 * i = 0 by omega]

variable [CharZero R]

theorem zonCoeff_ne_zero (hi : 2 * i ≤ k) : zonCoeff R k i ≠ 0 := by
  induction i with
  | zero => simp [zonCoeff]
  | succ i ih =>
    rw [zonCoeff]
    simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, neg_eq_zero, Nat.cast_eq_zero,
      not_or]
    exact ⟨⟨⟨⟨ih (by omega), by omega⟩, by omega⟩, by omega⟩, by omega⟩

theorem zon_ne_zero (i : Fin (k / 2 + 1)) : zon R k i ≠ 0 := zonCoeff_ne_zero (by omega)

theorem zpotCoeff_axial (k i : ℕ) :
    zpotCoeff R k i * ↑(k + 1 - 2 * i : ℕ) = zonCoeff R k i * ↑(i + 1 : ℕ) := by
  cases i with
  | zero =>
    have h : (k : R) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    simp [zpotCoeff, zonCoeff, h]
  | succ i =>
    rw [zonCoeff, div_mul_cancel₀ _ (by exact_mod_cast (i + 1).succ_ne_zero), zpotCoeff]

end Field

variable [NontriviallyNormedField R]

theorem Bin.eval_range {n : ℕ} (p : ℕ → R) (hz : ∀ i, k < 2 * i → p i = 0)
    (hn : k / 2 < n) :
    Bin.eval (k := k) (fun i => p i.val) =
    fun x => ∑ i ∈ Finset.range n, p i * x.1 ^ i * x.2 ^ (k - 2 * i) := by
  ext x
  refine (Fin.sum_univ_eq_sum_range (fun i => p i * x.1 ^ i * x.2 ^ (k - 2 * i)) _).trans ?_
  refine Finset.sum_subset (Finset.range_mono hn) fun i _ h => ?_
  simp only [Finset.mem_range] at h
  simp [hz i (by omega)]

theorem fderiv_terms {ι : Type*} (s : Finset ι) (p : ι → R) (a z : ι → ℕ) (x v) :
    fderiv R (fun y : R × R => ∑ i ∈ s, p i * y.1 ^ a i * y.2 ^ z i) x v =
      ∑ i ∈ s, (p i * a i * x.1 ^ (a i - 1) * x.2 ^ z i * v.1 +
        p i * z i * x.1 ^ a i * x.2 ^ (z i - 1) * v.2) := by
  rw [fderiv_fun_sum, sum_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_mul, fderiv_const_mul, fderiv_fun_pow, fderiv_fun_pow]
    · simp [fderiv_fst, fderiv_snd]
      ring
    all_goals fun_prop
  · intro i _
    fun_prop

theorem zon_range (n : ℕ) (h : k / 2 < n) :
    (zon R k).eval = fun x =>
      ∑ i ∈ Finset.range n, zonCoeff R k i * x.1 ^ i * x.2 ^ (k - 2 * i) :=
  Bin.eval_range _ (fun _ => zonCoeff_eq_zero) h

theorem zpot_range (n : ℕ) (h : (k + 1) / 2 < n) :
    (zpot R k).eval = fun x =>
      ∑ i ∈ Finset.range n, zpotCoeff R k i * x.1 ^ i * x.2 ^ (k + 1 - 2 * i) :=
  Bin.eval_range _ (fun _ => zpotCoeff_eq_zero) h

variable [CharZero R]

theorem zpot_axial (k : ℕ) (x : R × R) :
    fderiv R (zpot R k).eval x (0, 1) =
      fderiv R (fun y => y.1 * (zon R k).eval y) x (1, 0) := by
  have hr : (fun y => y.1 * (zon R k).eval y) = fun y =>
      ∑ i ∈ Finset.range (k + 2), zonCoeff R k i * y.1 ^ (i + 1) * y.2 ^ (k - 2 * i) := by
    rw [zon_range (k + 2) (by omega)]
    ext y
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [zpot_range (k + 2) (by omega), hr, fderiv_terms, fderiv_terms]
  simp only [mul_one, mul_zero, add_zero, zero_add, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show k + 1 - 2 * i - 1 = k - 2 * i by omega, zpotCoeff_axial]

theorem zpot_radial (k : ℕ) (x : R × R) :
    fderiv R (zpot R k).eval x (1, 0) =
      - fderiv R (zon R k).eval x (0, 1) / 2 := by
  rw [zon_range (k + 1) (by omega), zpot_range (k + 2) (by omega), fderiv_terms, fderiv_terms,
    Finset.sum_range_succ']
  simp only [mul_one, mul_zero, add_zero, zero_add, Nat.add_sub_cancel, Nat.cast_zero, zero_mul,
    ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zpotCoeff, show k + 1 - 2 * (i + 1) = k - 2 * i - 1 by omega]
  push_cast
  have hi : (i : R) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ hi]
  ring

end

/-! ## Sphere equations -/

section
variable {R : Type*} [NontriviallyNormedField R]

theorem Bin.euler (P : Bin k R) (a z : R) :
    2 * a * fderiv R P.eval (a, z) (1, 0) + z * fderiv R P.eval (a, z) (0, 1) =
      k * P.eval (a, z) := by
  have d (x : R) := hasDerivAt_id' x
  have g := (((d 1).pow 2).mul_const a).prodMk ((d 1).mul_const z)
  have h := (P.diff _).hasFDerivAt.comp_hasDerivAt _ g
  simp only [Function.comp_def, Pi.pow_apply, P.eval_scale] at h
  have e := h.unique ((hasDerivAt_pow k (1 : R)).mul_const _)
  rw [plane_apply] at e
  simpa using e

theorem Bin.eval_equator (P : Bin k R) (hk : Even k) (a : R) :
    P.eval (a, 0) = P (Fin.last _) * a ^ (k / 2) := by
  obtain ⟨n, hn⟩ := hk
  unfold eval
  rw [Finset.sum_eq_single (Fin.last _)]
  · simp [show k - 2 * (k / 2) = 0 by omega]
  · intro i _ hi
    have : i.val ≠ k / 2 := fun h => hi (Fin.ext h)
    simp [zero_pow (show k - 2 * i.val ≠ 0 by omega)]
  · simp

theorem zpot_spin (k : ℕ) [CharZero R] (a z : R) :
    fderiv R (zpot R k).eval (a, z) (0, 1) - z * fderiv R (zpot R k).eval (a, z) (1, 0) =
      (k + 2) / 2 * (zon R k).eval (a, z) := by
  rw [zpot_axial, zpot_radial,
    fderiv_fun_mul differentiableAt_fst ((zon R k).diff _)]
  simp [fderiv_fst]
  linear_combination (zon R k).euler a z / 2

end

namespace ZSphere

variable (k : ℕ) (r : ℝ)

def a (z : ℝ) := r - z ^ 2 / 2

def P (z : ℝ) := (zpot ℝ k).eval (a r z, z)

def Z (z : ℝ) := (zon ℝ k).eval (a r z, z)

theorem da (z : ℝ) : HasDerivAt (a r) (-z) z := by
  convert! (hasDerivAt_const z r).sub ((hasDerivAt_pow 2 z).div_const 2) using 1
  norm_num

theorem dP (z : ℝ) : HasDerivAt (P k r) ((k + 2) / 2 * Z k r z) z := by
  have h := ((zpot ℝ k).diff _).hasFDerivAt.comp_hasDerivAt _
    ((da r z).prodMk (hasDerivAt_id' z))
  rw [plane_apply] at h
  unfold Z
  rw [← zpot_spin]
  convert! h using 1
  simp
  ring

theorem dS (z : ℝ) : HasDerivAt (fun t => a r t * Z k r t)
    (-(k + 1) * P k r z) z := by
  have hd : Differentiable ℝ (fun x => x.1 * (zon ℝ k).eval x) :=
    differentiable_fst.mul (zon ℝ k).diff
  convert! (hd _).hasFDerivAt.comp_hasDerivAt _ ((da r z).prodMk (hasDerivAt_id' z)) using 1
  rw [plane_apply, ← zpot_axial, fderiv_fun_mul differentiableAt_fst ((zon ℝ k).diff _)]
  have e := (zpot ℝ k).euler (a r z) z
  rw [zpot_radial] at e
  push_cast at e
  simp [fderiv_fst, P]
  linear_combination e

def energy (z : ℝ) := (k + 1) * P k r z ^ 2 + (k + 2) / 2 * (a r z * Z k r z ^ 2)

theorem dE (z : ℝ) :
    HasDerivAt (energy k r) ((k + 2) / 2 * (z * Z k r z ^ 2)) z := by
  have diff : DifferentiableAt ℝ (Z k r) z :=
    ((zon ℝ k).diff _).comp z ((da r z).differentiableAt.prodMk differentiableAt_id)
  have d := diff.hasDerivAt
  convert! (((dP k r z).pow 2).const_mul ((k : ℝ) + 1)).add
    (((da r z).mul (d.pow 2)).const_mul (((k : ℝ) + 2) / 2)) using 1
  have e := (dS k r z).unique ((da r z).mul d)
  simp
  linear_combination (k + 2) * Z k r z * e

theorem energy_pos (hk : Even k) (hr : 0 < r) (z : ℝ) : 0 < energy k r z := by
  have ha : 0 < a r 0 := by simpa [a] using hr
  have hz : Z k r 0 ≠ 0 := by
    rw [Z, Bin.eval_equator _ hk]
    exact mul_ne_zero (zon_ne_zero _) (pow_ne_zero _ ha.ne')
  have h : 0 < energy k r 0 := by unfold energy; positivity
  apply h.trans_le
  have d (t : ℝ) : HasDerivAt (fun s => energy k r (s * z))
      (((k + 2) / 2 * t) * (z * Z k r (t * z)) ^ 2) t := by
    convert! (dE k r (t * z)).comp t ((hasDerivAt_id' t).mul_const z) using 1
    ring
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
  rw [← sub_nonneg]
  simp only [one_mul, zero_mul, sub_zero, div_one] at e
  have := ht.1
  rw [← e]; positivity

end ZSphere

theorem zpot_nondeg_real (hk : Even k) {a z : ℝ} (ha : 0 ≤ a) (h : 0 < 2 * a + z ^ 2) :
    0 < (fderiv ℝ (zpot ℝ k).eval (a, z) (0, 1)) ^ 2 +
      2 * a * (fderiv ℝ (zpot ℝ k).eval (a, z) (1, 0)) ^ 2 := by
  have e := ZSphere.energy_pos k (a + z ^ 2 / 2) hk (by linarith) z
  simp only [ZSphere.energy, ZSphere.a, ZSphere.P, ZSphere.Z, add_sub_cancel_right] at e
  apply pos_of_mul_pos_right _ h.le
  have hp : (k : ℝ) + 1 ≤ (k + 1) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) k]
  have hz : ((k : ℝ) + 2) / 2 ≤ 2 *
    ((k + 2) / 2) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) k]
  have he := (zpot ℝ k).euler a z
  push_cast at he
  calc
    _ < ((k : ℝ) + 1) ^ 2 * (zpot ℝ k).eval (a, z) ^ 2 +
        2 * ((k + 2) / 2) ^ 2 * (a * (zon ℝ k).eval (a, z) ^ 2) := e.trans_le (by gcongr)
    _ = _ := by
      rw [← mul_pow, mul_assoc 2, mul_left_comm _ a, ← mul_pow, ← zpot_spin, ← he]
      ring

/-! ## Oscillation on the unit sphere -/

namespace ZSphere
open Real

local notation "A" => a (1 / 2)
local notation "p" => P k (1 / 2)
local notation "u" => Z k (1 / 2)

theorem oscillate (hk : Even k) (hk' : 200 ≤ k)
    {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 9 / 10) {s : ℝ} (hs : s ≠ 0) :
    ∃ z ∈ Ioo x (x + 1 / 10), s * u z < 0 := by
  by_contra! bad
  let D := Ioo x (x + 1 / 10)
  let S z := A z * u z
  have pos z (hz : z ∈ D) : 0 < A z := by unfold a; nlinarith [hz.1, hz.2]
  -- With no sign change there can be no zero either, by energy.
  have ne z (hz : z ∈ D) : S z ≠ 0 := by
    intro e
    have m : IsLocalMin (fun t => s * S t) z := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
      rw [e, mul_zero]
      unfold S; rw [mul_left_comm]
      exact mul_nonneg (pos _ ht).le (bad t ht)
    have h := m.hasDerivAt_eq_zero ((dS k _ z).const_mul s)
    have kn : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [mul_eq_zero, hs, false_or, neg_eq_zero, kn] at h
    have H := energy_pos k (1 / 2) hk (by norm_num) z
    rw [energy, h, (mul_eq_zero.mp e).resolve_left (pos _ hz).ne'] at H
    simp at H
  -- But the phase rotates much too fast.
  let θ z := arctan (p z / S z)
  have d z (hz : z ∈ D) : HasDerivAt θ (energy k (1 / 2) z / (p z ^ 2 + S z ^ 2)) z := by
    have dsz : HasDerivAt S _ z := dS k _ z
    have sn := ne z hz
    convert! ((dP k _ z).fun_div dsz sn).arctan using 1
    field_simp
    unfold energy S
    ring
  have fast z (hz : z ∈ D) : 100 ≤ deriv θ z := by
    rw [(d z hz).deriv]
    have az := pos z hz
    have sn := ne z hz
    apply (le_div_iff₀ (by positivity)).mpr
    unfold S energy
    rw [mul_add, mul_pow]
    have aa : (A z) ^ 2 ≤ A z := pow_le_of_le_one az.le (by unfold a; nlinarith) (by decide)
    have hk'' : (200 : ℝ) ≤ k := by exact_mod_cast hk'
    gcongr <;> linarith only [hk'']
  have h := (convex_Ioo ..).mul_sub_le_image_sub_of_le_deriv
    (fun z hz => (d z hz).continuousAt.continuousWithinAt)
    (fun z hz => (d z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => fast z (interior_subset hz))
    (x + 1 / 40) ⟨by linarith, by linarith⟩ (x + 3 / 40) ⟨by linarith, by linarith⟩ (by linarith)
  have lt z : θ z < π / 2 := arctan_lt_pi_div_two _
  have gt z : -(π / 2) < θ z := neg_pi_div_two_lt_arctan _
  linarith [lt (x + 3 / 40), gt (x + 1 / 40), pi_le_four]

theorem alternating (hk : Even k) (hk' : 200 ≤ k) :
    ∃ c t v w : ℝ, c ≤ 1 ∧ 0 < c ∧ c < t ∧ t < v ∧ v < w ∧
      (zon ℝ k).eval (c, 1) < 0 ∧ (zon ℝ k).eval (t, 1) < 0 ∧
      0 < (zon ℝ k).eval (v, 1) ∧ (zon ℝ k).eval (w, 1) < 0 := by
  let B (z : ℝ) := z⁻¹ ^ 2 / 2 - 1 / 2
  have anti {x y : ℝ} (hx : 0 < x) (l : x < y) : B y < B x := by
    have := hx.trans l; unfold B; gcongr
  let test (c : ℝ) := (zon ℝ k).eval (c, 1)
  have osc (x y s : ℝ) : (0 < x ∧ x ≤ 9 / 10 ∧ x + 1 / 10 = y ∧ s ≠ 0) →
      ∃ c, B y < c ∧ c < B x ∧ s * test c < 0 := by
    rintro ⟨lo, hi, e, hs⟩
    obtain ⟨z, ⟨a, b⟩, h⟩ := oscillate hk hk' lo.le hi hs
    have hz := lo.trans a
    refine ⟨B z, anti hz (e ▸ b), anti lo a, ?_⟩
    have E : B z = z⁻¹ ^ 2 * A z := by unfold B ZSphere.a; field_simp
    unfold test
    rw [E]
    conv => enter [1, 2, 2, 2]; rw [← inv_mul_cancel₀ hz.ne']
    rw [Bin.eval_scale, mul_left_comm]
    exact mul_neg_of_pos_of_neg (by positivity) h
  obtain ⟨c, c₀, c₁, C⟩ := osc (9 / 10) 1 1 (by norm_num)
  obtain ⟨t, t₀, t₁, T⟩ := osc (8 / 10) (9 / 10) 1 (by norm_num)
  obtain ⟨v, v₀, v₁, V⟩ := osc (7 / 10) (8 / 10) (-1) (by norm_num)
  obtain ⟨w, w₀, -, W⟩ := osc (6 / 10) (7 / 10) 1 (by norm_num)
  simp [test] at C T V W
  rw [show B 1 = 0 by norm_num [B]] at c₀
  have hc := c₁.le.trans (show B (9 / 10) ≤ 1 by norm_num [B])
  exact ⟨c, t, v, w, hc, c₀, c₁.trans t₀, t₁.trans v₀, v₁.trans w₀, C, T, V, W⟩

end ZSphere

end HarmonicTransfer.Meridian

end

end OAI.MathematicalPhysics.NavierStokes

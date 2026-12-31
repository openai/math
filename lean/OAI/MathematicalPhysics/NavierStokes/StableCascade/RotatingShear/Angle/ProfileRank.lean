module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.Angle.AngleKernel
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.Angle.SignalsModuloPolynomials
import Mathlib.Analysis.Calculus.Deriv.Pow
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.ElemBasic

/-!
# Rank of the shear profile

Paper IV, CF. The frozen-profile calculation needed to invert the shear
scan against envelope tests times harmonics. We integrate the unit-metric
profile against the carrier cosine in `y`, and add a second profile against
the carrier sine (phase shift). Suppose we can't see this angular signal,
modulo polynomials. Then the profile inputs are small — assuming their
metric component is symmetric, with negligible trace and negligible `01`
entry (infinitesimal time change has already been accounted for).

Instead of going through complex frequencies and dyadic multipliers,
we take polynomial combinations of the output to progressively identify
the inputs. The key is finding combinations that are even in `y` (up
to already negligible inputs), so that we can focus just on the carrier
cosine and use scalar high-derivative detectors.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.RotatingShear.Angle

open Analysis.AsymptoticField Set Matrix
open scoped Matrix.Norms.Elementwise FastCol FastMatrix

variable [Scale]

@[expose] public def cw (k : ℤ) (y : 𝓡) : 𝓡 := ccos (k / 2 * y)
@[expose] public def sw (k : ℤ) (y : 𝓡) : 𝓡 := csin (k / 2 * y)

theorem cw_regular (k : ℤ) : Regular (cw k) :=
  ((RegularOn.const _).mul (.id)).wave.cre

theorem cw_ni (k : ℤ) {s : Set 𝓡} : NearlyInternalOn (cw k) s :=
  (cw_regular k).ni.onSet

theorem cw_norm (k : ℤ) (y : 𝓡) : ‖cw k y‖ ≤ 1 := norm_ccos_le_one _

theorem sw_ni (k : ℤ) {s : Set 𝓡} : NearlyInternalOn (sw k) s :=
  ((NearlyInternalOn.const _).mul .id).wave.cim

theorem sw_norm (k : ℤ) (y : 𝓡) : ‖sw k y‖ ≤ 1 := norm_csin_le_one _

theorem sw_neg (k : ℤ) (y : 𝓡) : sw k (-y) = -sw k y := by simp [sw]

theorem norm_radius {R : 𝓡} (hr : 1 ≤ R) : 1 ≤ ‖R‖ :=
  (norm_one (α := 𝓡)).symm.trans_le (norm_mono zero_le_one hr)

public theorem length_norm (R : 𝓡) : ‖R - -R‖ = ‖R‖ := by simp [← two_mul]

/-!
## Scalar detectors for the shear scanner

Some combinations of oscillatory angular profiles whose coefficients are
still visible modulo polynomials. Here

* `base y q` is squared length `1 + y² + q²`;
* `density j d` is `d ^ (-(j + 1/2))`;
* `phi` integrates `density j (base y q)` against the carrier cosine in
  `y`, on a symmetric interval at least unit size.

High even derivatives at zero are robustly non-zero, since after
differentiation we face high powers of the kernel, concentrating at the
cosine's central lobe. This replaces a Fourier transform computation
in CF. The scalar detectors use these derivatives to separate
coefficients.
-/

section Scalar

local notation "D" => dirDerivWithin univ (1 : 𝓡)

theorem base_comm (y q : 𝓡) : base y q = base q y := add_right_comm ..

theorem base_norm (y q : 𝓡) :
    ‖base y q‖ = max (max 1 (‖y‖ ^ 2)) (‖q‖ ^ 2) := by
  rw [base, norm_add_of_nonneg (add_nonneg zero_le_one (sq_nonneg y)) (sq_nonneg q),
    norm_add_of_nonneg zero_le_one (sq_nonneg y), norm_one, norm_pow, norm_pow]

theorem base_jet (y q : 𝓡) : JetBound disk (base y) q ‖base y q‖ := by
  have idj : JetBound disk (fun x => x) q (max 1 ‖q‖) :=
    .id (le_max_right ..) (fun _ h => le_trans h (le_max_left ..))
  refine (((JetBound.const 1).add ((JetBound.const y).pow 2)).add (idj.pow 2)).mono ?_
  rw [base_norm, norm_one]
  rcases le_total 1 ‖q‖ with h | h <;> simp [h]

def weight (j : ℕ) (y q : 𝓡) : 𝓡 := density j (base y q)

theorem weight_pos (j : ℕ) (y q : 𝓡) : 0 < weight j y q :=
  density_pos j (base_pos y q)

theorem weight_comm (j : ℕ) (y q : 𝓡) : weight j y q = weight j q y := by
  rw [weight, weight, base_comm]

theorem weight_step (j : ℕ) (y q : 𝓡) : weight j y q = base y q * weight (j + 1) y q :=
  density_step j (base_pos ..)

theorem weight_jet (j : ℕ) (y q : 𝓡) : JetBound disk (weight j y) q 1 := by
  refine ((density_jet j (base_pos y q)).comp_ball (base_jet y q)).mono ?_
  have e : 1 ≤ csqrt (base y q) := by
    simpa using csqrt_le_csqrt (base_one y q)
  exact pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by simpa using norm_mono zero_le_one e))

theorem weight_deriv (j : ℕ) (y q : 𝓡) :
    HasDerivAt (weight j y) (-((2 * j : 𝓡) + 1) * (q * weight (j + 1) y q)) q := by
  have h : HasDerivAt (base y) (2 * q) q := by
    apply HasDerivAt.const_add
    simpa using! hasDerivAt_pow 2 q
  refine ((density_deriv j (base_pos y q)).comp q h).congr_deriv ?_
  unfold weight factor
  ring

theorem weight_regular (j : ℕ) : Regular (fun p : 𝓡 × 𝓡 => weight j p.2 p.1) :=
  (density_reg j).comp
    (.add (.add (.const _) (.pow (.snd .id) _)) (.pow (.fst .id) _))
    (fun _ _ => base_pos ..)

theorem weight_ni (j : ℕ) (q : 𝓡) {s : Set 𝓡} : NearlyInternalOn (fun y => weight j y q) s :=
  (weight_regular j).ni.after (f := fun y => (q, y)) (.prod (.const q) .id)

variable (R : 𝓡) (k : ℤ)

def phi (j : ℕ) (q : 𝓡) : 𝓡 := intervalIntegral (-R) R (fun y => cw k y * weight j y q)

theorem reg_aux (j : ℕ) :
    RegularOn (fun p : 𝓡 × 𝓡 => cw k p.2 * weight j p.2 p.1) (univ ×ˢ uIcc (-R) R) :=
  ((cw_regular k).after (.snd .id)).mul ((weight_regular j).onSet)

theorem phi_regular (j : ℕ) : Regular (phi R k j) :=
  RegularOn.intervalIntegral_const_open (reg_aux R k j) isOpen_univ

theorem phi_jet (j : ℕ) (q : 𝓡) : JetBound disk (phi R k j) q ‖R‖ := by
  have e := JetBound.ci (f := fun q y => cw k y * weight j y q)
    (reg_aux R k j) isOpen_univ (mem_univ q)
    (fun y _ => ((JetBound.const _).mul (weight_jet j y q)).mono ((mul_one _).le.trans (cw_norm k y)))
  rwa [length_norm, mul_one] at e

theorem phi_bdd (j : ℕ) : DiskBdd (phi R k j) 1 :=
  ⟨phi_regular R k j, _, fun q _ => phi_jet R k j q⟩

theorem phi_diff (j : ℕ) :
    D (phi R k j) = fun q => -((2 * j : 𝓡) + 1) * (q * phi R k (j + 1) q) := by
  funext q
  let c := -((2 * j : 𝓡) + 1)
  have e := RegularOn.cds_intervalIntegral_const_open (f := fun q y => cw k y * weight j y q)
    (reg_aux R k j) isOpen_univ (mem_univ q) [1]
  rw [cds_singleton] at e
  rw [← mul_assoc]
  refine e.trans (Eq.trans (intervalIntegral_congr ?_)
    (intervalIntegral_smul ((cw_ni k).mul (weight_ni (j + 1) q)) (c * q)))
  intro y _
  dsimp only
  rw [cds_singleton, dirDerivWithin_of_hasDerivAt ((weight_deriv j y q).const_mul (cw k y)),
    smul_eq_mul, ← mul_assoc c, mul_left_comm]

variable {R}

/-! ### High moments

The first step is positivity and an absolute lower bound at q = 0 when
the kernel power is high. For the cosine integral we compare against the
weight's own total mass. Use cos x ≥ 1 − x²/2 and estimate the second
moment by integration by parts.

Then pass to high derivative order using a recursion, including control
of the alternating sign.
-/

theorem mass_nonneg (j : ℕ) {a b : 𝓡} (hab : a ≤ b) :
    0 ≤ intervalIntegral a b (fun y => weight j y 0) :=
  intervalIntegral_nonneg hab (weight_ni ..) (fun _ _ => (weight_pos ..).le)

theorem mass_lower (j : ℕ) (hr : 1 ≤ R) :
    1 ≤ ‖intervalIntegral (-R) R (fun y => weight j y 0)‖ := by
  have e := (weight_ni j 0).norm_intervalIntegral_rect (fun _ _ => (weight_pos ..).le)
    (neg_nonpos.mpr (zero_le_one.trans hr)) zero_le_one hr (C := 1) (fun y hy => by
      have n : ‖base y 0‖ = 1 := by
        simp [base_norm, pow_le_one₀ (norm_nonneg y) (col_unit_le hy)]
      rw [weight, density, norm_pow, norm_inv, norm_csqrt (base_pos ..).le, n]
      simp)
  simpa using e

theorem ibp_aux (j : ℕ) (hR : 0 ≤ R) :
    0 ≤ intervalIntegral (-R) R (fun y => (1 - (2 * j : 𝓡) * y ^ 2) * weight (j + 1) y 0) := by
  rw [intervalIntegral_eq_sub (.mul .id (weight_ni j 0))]
  · exact sub_nonneg.mpr (le_trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR) (weight_pos ..).le)
      (mul_nonneg hR (weight_pos ..).le))
  intro y _
  have h := (hasDerivAt_id' y).mul (weight_deriv j 0 y)
  rw [weight_step j 0, base] at h
  apply HasDerivAt.hasDerivWithinAt
  simp_rw [weight_comm _ _ 0]
  refine h.congr_deriv ?_
  ring

theorem cos_bump (j : ℕ) (hj : (k / 2 : 𝓡) ^ 2 ≤ 2 * j) (hR : 0 ≤ R) :
    intervalIntegral (-R) R (fun y => weight (j + 1) y 0) ≤ 2 * phi R k (j + 1) 0 := by
  rw [← sub_nonneg, phi, ← smul_eq_mul, ← intervalIntegral_smul ((cw_ni k).mul (weight_ni ..)),
    ← intervalIntegral_sub (.smul (.const _) ((cw_ni k).mul (weight_ni ..))) (weight_ni ..)]
  refine (ibp_aux j hR).trans (intervalIntegral_mono ((neg_nonpos.mpr hR).trans hR)
    (.mul (.sub (.const _) (.mul (.const _) (.pow .id _))) (weight_ni ..))
    (.sub (.smul (.const _) ((cw_ni k).mul (weight_ni ..))) (weight_ni ..))
    (fun y _ => ?_))
  rw [smul_eq_mul, ← mul_assoc, ← sub_one_mul]
  refine mul_le_mul_of_nonneg_right ?_ (weight_pos ..).le
  have e := one_sub_sq_div_two_le_ccos (k / 2 * y)
  unfold cw
  rw [mul_pow] at e
  linarith only [e, mul_le_mul_of_nonneg_right hj (sq_nonneg y)]

theorem phi_lower (j : ℕ) (hj : (k / 2 : 𝓡) ^ 2 ≤ 2 * j) (hr : 1 ≤ R) :
    0 ≤ phi R k (j + 1) 0 ∧ 1 ≤ ‖phi R k (j + 1) 0‖ := by
  have hR := zero_le_one.trans hr
  have hm := mass_nonneg (j + 1) ((neg_nonpos.mpr hR).trans hR)
  have e := cos_bump k j hj hR
  exact ⟨nonneg_of_mul_nonneg_right (hm.trans e) zero_lt_two,
    by simpa using (mass_lower (j + 1) hr).trans (norm_mono hm e)⟩

variable (R)

theorem moment_rec (n j : ℕ) :
    moment (n + 1 + 1) (phi R k j) =
      -((2 * j : 𝓡) + 1) * ((n + 1) * moment n (phi R k (j + 1))) := by
  rw [moment_succ, phi_diff,
    moment_mul (.mul .id (phi_regular R k (j + 1))), moment_q (phi_regular R k (j + 1))]

theorem moment_odd (m j : ℕ) : moment (2 * m + 1) (phi R k j) = 0 := by
  induction m generalizing j with
  | zero =>
    rw [Nat.mul_zero, moment_succ, phi_diff, moment_zero, zero_mul, mul_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by omega, moment_rec, ih, mul_zero, mul_zero]

theorem norm_nat_add_one (n : ℕ) : ‖(n + 1 : 𝓡)‖ = 1 := by
  simpa using norm_natCast_col (𝕜 := ℝ) (Nat.succ_ne_zero n)

public theorem norm_double_add_one (n : ℕ) : ‖(2 * n + 1 : 𝓡)‖ = 1 := by
  simpa using norm_nat_add_one (2 * n)

variable {R}

theorem moment_alt (hr : 1 ≤ R) (m j : ℕ)
    (hm : (k / 2 : 𝓡) ^ 2 ≤ 2 * ((m : 𝓡) + j)) :
    0 ≤ (-1 : 𝓡) ^ m * moment (2 * m) (phi R k (j + 1)) ∧
      1 ≤ ‖moment (2 * m) (phi R k (j + 1))‖ := by
  induction m generalizing j with
  | zero =>
    simpa only [Nat.mul_zero, pow_zero, one_mul, moment_zero] using
      phi_lower k j (by simpa using hm) hr
  | succ m ih =>
    push_cast at hm
    obtain ⟨hs, hn⟩ := ih (j + 1) (by
      push_cast
      rwa [add_comm (j : 𝓡) 1, ← add_assoc])
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, moment_rec]
    constructor
    · rw [pow_succ, mul_neg_one, neg_mul _ (_ * _), neg_mul, mul_neg, neg_neg,
        mul_left_comm, mul_left_comm ((-1 : 𝓡) ^ m)]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hs)
    · rwa [norm_mul, norm_neg, norm_double_add_one, norm_mul, norm_nat_add_one, one_mul, one_mul]

/-- The high even moments alternate and are not small in valuation. -/
theorem high_even (hr : 1 ≤ R) (m : ℕ) (hm : k.natAbs ^ 2 ≤ m) :
    0 ≤ (-1 : 𝓡) ^ m * moment (2 * m) (phi R k 1) ∧
      1 ≤ ‖moment (2 * m) (phi R k 1)‖ := by
  refine moment_alt k hr m 0 ?_
  have h : k ^ 2 ≤ (m : ℤ) := by rw [← Int.natAbs_sq]; exact_mod_cast hm
  have h' : (k : 𝓡) ^ 2 ≤ (m : 𝓡) := by exact_mod_cast h
  push_cast
  rw [add_zero, div_pow]
  exact (div_le_self (sq_nonneg _) (by norm_num)).trans
    (h'.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

/-! ### Detection -/

variable {k} {a b : 𝓡} {ε : ℝ}

theorem even_lower (hr : 1 ≤ R) (m : ℕ) (hm : k.natAbs ^ 2 ≤ m) {z : 𝓡} (hz : 0 ≤ z) :
    1 ≤ ‖moment (2 * m + 1 + 1) (phi R k 1) - z * moment (2 * m) (phi R k 1)‖ := by
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
  let x := moment (2 * (m + 1)) (phi R k 1)
  let y := moment (2 * m) (phi R k 1)
  obtain ⟨sx, nx⟩ := high_even k hr (m + 1) (Nat.le_succ_of_le hm)
  have e : (-1) ^ (m + 1) * x ≤ (-1) ^ (m + 1) * (x - z * y) := by
    rw [mul_sub, pow_succ, mul_neg_one, neg_mul _ (z * y), sub_neg_eq_add, mul_left_comm _ z]
    exact le_add_of_nonneg_right (mul_nonneg hz (high_even k hr m hm).1)
  exact nx.trans (by simpa using norm_mono sx e)

-- Both coefficients detectable: b by odd derivatives, a by even.
-- For a, the moment measured is a combination of neighboring even
-- moments; the alternating sign prevents cancellation (`even_lower`).
theorem detect_quad (hr : 1 ≤ R)
    (h : ModPoly (fun q => (a * (1 - q ^ 2) + b * q) * phi R k 1 q) ε) :
    ‖a‖ ≤ ε ∧ ‖b‖ ≤ ε := by
  rw [← max_le_iff]
  refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
  let P := phi R k 1
  let X := fun q => q * P q
  let Y := fun q => P q - q * X q
  have hx : DiskBdd X 1 := .mul .id (phi_bdd R k 1)
  have hy : DiskBdd Y 1 := .sub (phi_bdd R k 1) (.mul .id hx)
  have ha := (DiskBdd.const a).mul hy
  have hb := (DiskBdd.const b).mul hx
  have ht : ModPoly (fun q => a * Y q + b * X q) ε :=
    h.congr (fun q _ => by dsimp [X, Y, P]; ring)
  obtain ⟨n, hn⟩ := ht.high (ha.add hb) he
  have aux (j : ℕ) (hj : n ≤ j + 1 + 1) :
      ‖a * (moment (j + 1 + 1) P - ((j + 1 : ℕ) + 1 : 𝓡) * ((j + 1) * moment j P)) +
        b * (((j + 1 : ℕ) + 1 : 𝓡) * moment (j + 1) P)‖ ≤ e := by
    have en := hn _ hj
    rw [moment_add ha.reg hb.reg, moment_mul hy.reg, moment_mul hx.reg] at en
    unfold Y at en
    have hp : Regular P := phi_regular R k 1
    rw [moment_sub hp (.mul .id hx.reg), moment_q hx.reg] at en
    unfold X at en
    rwa [moment_q hp, moment_q hp] at en
  let m := max (k.natAbs ^ 2) n
  have hm : k.natAbs ^ 2 ≤ m := le_max_left ..
  have hn' : n ≤ m := le_max_right ..
  unfold P at aux
  apply max_le
  · have ev := aux (2 * m) (by omega)
    rw [moment_odd, mul_zero, mul_zero, add_zero,
      ← mul_assoc _ _ (moment (2 * m) _), norm_mul] at ev
    exact le_trans (le_mul_of_one_le_right (norm_nonneg _) (even_lower hr m hm (by positivity))) ev
  · have od := aux (2 * m + 1) (by omega)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, moment_odd, moment_odd,
      mul_zero, mul_zero, sub_zero, mul_zero, zero_add, norm_mul, norm_mul,
      norm_nat_add_one, one_mul] at od
    exact (le_mul_of_one_le_right (norm_nonneg _) (high_even k hr (m + 1) (by omega)).2).trans od

theorem detect (hr : 1 ≤ R) (h : ModPoly (fun q => a * phi R k 1 q) ε) : ‖a‖ ≤ ε :=
  (detect_quad (k := k) (a := 0) (b := a) hr (h.smul_q.congr (fun q _ => by
    simp [mul_left_comm, mul_assoc]))).2

-- Apply the high odd derivative; the Euler operator just scales the even moment.
theorem detect_euler (hr : 1 ≤ R)
    (h : ModPoly (fun q => a * (q * (3 * phi R k 1 q + q * D (phi R k 1) q))) ε) :
    ‖a‖ ≤ ε := by
  refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
  have hp := phi_bdd R k 1
  have hf := (DiskBdd.const 3).mul hp
  have hg := DiskBdd.id.mul hp.diff
  have hy := DiskBdd.id.mul (hf.add hg)
  obtain ⟨n, hn⟩ := h.high (.mul (.const _) hy) he
  let m := max (k.natAbs ^ 2) n
  have ev := hn (2 * m + 1 + 1 + 1) (by unfold m; omega)
  rw [moment_mul hy.reg, moment_q (hf.add hg).reg, moment_add hf.reg hg.reg,
      moment_mul hp.reg, moment_q hp.diff.reg, ← moment_succ, ← add_mul,
      norm_mul, norm_mul, norm_nat_add_one, one_mul, norm_mul] at ev
  have aux (j : ℕ) : ‖3 + (j + 1 : 𝓡)‖ = 1 := by
    simpa [← add_assoc] using norm_nat_add_one (3 + j)
  rw [aux, one_mul, show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at ev
  exact (le_mul_of_one_le_right (norm_nonneg _) (high_even k hr (m + 1)
    (Nat.le_succ_of_le (le_max_left ..))).2).trans ev

/-- A pair of scalar measurements used for the remaining diagonal mode.
We differentiate the second and add q times the first to cancel a. -/
theorem detect_pair (hr : 1 ≤ R)
    (h₁ : ModPoly (fun q => a * phi R k 1 q + 3 * b * (1 + q ^ 2) * phi R k 2 q) ε)
    (h₂ : ModPoly (fun q => a * phi R k 0 q + b * (1 + 3 * q ^ 2) * phi R k 1 q) ε) :
    ‖b‖ ≤ ε ∧ ‖a‖ ≤ ε * ‖R‖ := by
  let J := fun q => a * phi R k 0 q + b * (1 + 3 * q ^ 2) * phi R k 1 q
  have hJ : DiskBdd J 1 := by
    simp only [J, sq]
    exact .add (.mul (.const _) (phi_bdd ..))
      (.mul (.mul (.const _) (.add (.const _) (.mul (.const _) (.mul .id .id)))) (phi_bdd ..))
  have hb : ‖(2 : 𝓡) * b‖ ≤ ε := by
    apply detect_euler (k := k) hr
    refine (((h₂.diff hJ).add h₁.smul_q).mono (max_le le_rfl le_rfl)).congr ?_
    intro q _
    have dp (j : ℕ) := hasDerivAt_dirDerivWithin ((phi_regular R k j).atPoint (x := q)).diff
    have e : D J q = _ := dirDerivWithin_of_hasDerivAt (((dp 0).const_mul a).add
      (((((hasDerivAt_pow 2 q).const_mul (3 : 𝓡)).const_add 1).const_mul b).mul (dp 1)))
    dsimp only
    rw [e, phi_diff, phi_diff, smul_eq_mul]
    push_cast
    ring
  simp only [norm_mul, norm_ofNat_col, one_mul] at hb
  refine ⟨hb, detect (k := k) hr ?_⟩
  have he : ModPoly (fun q => 3 * b * (1 + q ^ 2) * phi R k 2 q) (ε * ‖R‖) :=
    .of_bound fun q hq => by
      change ‖q‖ ≤ 1 at hq
      trop [hb, hq, (phi_jet R k 2 q).norm]
  simpa only [add_sub_cancel_right] using (h₁.sub he).mono
    (max_le (le_mul_of_one_le_right h₁.nonneg (norm_radius hr)) le_rfl)

end Scalar

/-! ## Matrix detector

### Imprint calculus

An imprint is a small signal, modulo polynomials, after integrating in
`y` against cosine and sine carriers. The `shift` lemma lets us analyze
polynomial combinations of this angular signal (without cutoff on degree).
-/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

public theorem ModPoly.lin {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] {f : 𝓡 → X} {L : X → Y} {m c : ℝ} (hf : ModPoly f m) (h : Lin L c) :
    ModPoly (fun q => L (f q)) (c * m) :=
  hf.map ⟨⟨L, h.add⟩, h.smul⟩ h.nonneg h.bound

/-- Cosine and sine mix; `r` is a phase. -/
@[expose] public def mix (k : ℤ) (F : 𝓡 → 𝓡 → 𝓡 → X) (r q y : 𝓡) : X :=
  cw k y • F r q y + sw k y • F (r + cpi / 2) q y

/-- Small imprint of a family of profiles. -/
structure Imprint (R : 𝓡) (k : ℤ) (F : 𝓡 → 𝓡 → 𝓡 → X) (m : ℝ) : Prop where
  ni : ∀ r q, NearlyInternalOn (F r q) (uIcc (-R) R)
  poly : ∀ r, ModPoly (fun q => intervalIntegral (-R) R (mix k F r q)) m

variable {R : 𝓡} {k : ℤ} {m n : ℝ} {F G : 𝓡 → 𝓡 → 𝓡 → X}

public theorem mix_ni [ModelVectorSpace X X₀]
    (h : ∀ r q, NearlyInternalOn (F r q) (uIcc (-R) R)) (k : ℤ) (r q : 𝓡) :
    NearlyInternalOn (mix k F r q) (uIcc (-R) R) :=
  .add ((cw_ni k).smul (h _ _)) ((sw_ni k).smul (h _ _))

namespace Imprint

theorem mono (h : Imprint R k F m) (l : m ≤ n) : Imprint R k F n :=
  ⟨h.ni, fun r => (h.poly r).mono l⟩

theorem congr (h : Imprint R k F m) (e : ∀ r q y, F r q y = G r q y) : Imprint R k G m :=
  (show F = G from funext fun _ => funext fun _ => funext (e _ _)) ▸ h

variable [ModelVectorSpace X X₀]

theorem sub (h : Imprint R k F m) (l : Imprint R k G m) :
    Imprint R k (fun r q y => F r q y - G r q y) m where
  ni r q := (h.ni r q).sub (l.ni r q)
  poly r := by
    have : IsUltrametricDist X := ModelVectorSpace.ultraDist
    refine (((h.poly r).sub (l.poly r)).mono (max_self _).le).congr (fun q _ => ?_)
    dsimp only
    rw [← intervalIntegral_sub (mix_ni h.ni ..) (mix_ni l.ni ..)]
    refine intervalIntegral_congr (fun y _ => ?_)
    unfold mix
    rw [smul_sub, smul_sub, add_sub_add_comm]

theorem add (h : Imprint R k F m) (l : Imprint R k G m) :
    Imprint R k (fun r q y => F r q y + G r q y) m := by
  simpa only [sub_self, zero_sub, sub_neg_eq_add] using h.sub ((h.sub h).sub l)

theorem shift (h : Imprint R k F m) :
    Imprint R k (fun r q y => q • F r q y) m where
  ni r q := .smul (.const _) (h.ni r q)
  poly r := by
    refine (h.poly r).smul_q.congr fun q _ => ?_
    dsimp only
    rw [← intervalIntegral_smul (mix_ni h.ni ..)]
    simp only [mix, smul_add, smul_comm q]
    rfl

theorem of_bound (hn : ∀ r q, NearlyInternalOn (F r q) (uIcc (-R) R))
    (h : ∀ r q y, ‖F r q y‖ ≤ m) : Imprint R k F (m * ‖R‖) where
  ni := hn
  poly r := .of_bound fun q _ => by
    have : IsUltrametricDist X := ModelVectorSpace.ultraDist
    rw [mul_comm, ← length_norm]
    exact norm_intervalIntegral_le (mix_ni hn k r q) (fun y _ =>
      um_add (um_smul_left (cw_norm ..) (h ..)) (um_smul_left (sw_norm ..) (h ..)))

theorem entry {F : 𝓡 → 𝓡 → 𝓡 → AsymptoticMatrix3} (h : Imprint R k F m) (i j : Fin 3) :
    Imprint R k (fun r q y => F r q y i j) m where
  ni r q := (h.ni r q).entry i j
  poly r := by
    refine (((h.poly r).lin (.entry i j)).mono (one_mul _).le).congr fun q _ => ?_
    exact (Lin.entry i j).intervalIntegral_map (mix_ni h.ni ..)

end Imprint
end

variable {R : 𝓡} {k : ℤ} {m n : ℝ}

theorem odd_zero {f : 𝓡 → 𝓡} (h : NearlyInternalOn f (uIcc (-R) R)) (hf : ∀ y, f (-y) = -f y) :
    intervalIntegral (-R) R f = 0 := by
  have e := intervalIntegral_affine (a := -R) (b := R) (c := 0) (d := -1) (f := f)
    (by simpa [uIcc_comm] using h)
  simp only [mul_neg_one, zero_add, neg_neg, neg_smul, one_smul, hf] at e
  rw [intervalIntegral_neg h, neg_neg, intervalIntegral_symm h] at e
  exact self_eq_neg.mp e

theorem even {F : 𝓡 → 𝓡 → 𝓡 → 𝓡} (h : Imprint R k F m)
    (p : ∀ r q y, F r q (-y) = F r q y) (r : 𝓡) :
    ModPoly (fun q => intervalIntegral (-R) R (fun y => cw k y * F r q y)) m := by
  refine (h.poly r).congr fun q _ => ?_
  have hs := (sw_ni k).mul (h.ni (r + cpi / 2) q)
  have e := intervalIntegral_add ((cw_ni k).mul (h.ni r q)) hs
  rw [odd_zero hs (fun y => by rw [sw_neg, p, neg_mul]), add_zero] at e
  exact e.symm

theorem weight_symm (j : ℕ) (q y : 𝓡) : weight j (-y) q = weight j y q := by
  simp [weight, base]

theorem two_weights (i j : ℕ) (a b : 𝓡 → 𝓡 → 𝓡)
    (h : Imprint R k (fun r q y => a r q * weight i y q + b r q * weight j y q) m)
    (r : 𝓡) :
    ModPoly (fun q => a r q * phi R k i q + b r q * phi R k j q) m := by
  refine (even h (by simp [weight_symm]) r).congr fun q _ => ?_
  have g l := (cw_ni k (s := uIcc (-R) R)).mul (weight_ni l q)
  change a r q • (intervalIntegral (-R) R _ : 𝓡) + b r q • (intervalIntegral (-R) R _ : 𝓡) = _
  rw [← intervalIntegral_smul (g i), ← intervalIntegral_smul (g j),
    ← intervalIntegral_add ((NearlyInternalOn.const _).smul (g i))
      ((NearlyInternalOn.const _).smul (g j))]
  refine intervalIntegral_congr fun y _ => ?_
  rw [mul_add, mul_left_comm (cw _ _) (a ..), mul_left_comm (cw _ _) (b ..)]
  rfl

theorem one_weight (a : 𝓡 → 𝓡 → 𝓡)
    (h : Imprint R k (fun r q y => a r q * weight 1 y q) m)
    (r : 𝓡) :
    ModPoly (fun q => a r q * phi R k 1 q) m := by
  simpa using two_weights (R := R) (k := k) (m := m) 1 1 a (fun _ _ => 0) (by simpa) r

/-! ### Triangularization -/

namespace Rank

/-- Lower-block projection. -/
def pick (P : AsymptoticMatrix3) (q : 𝓡) (i : Fin 3) : 𝓡 := P i 2 - q * P i 1

theorem read_pick {F : 𝓡 → 𝓡 → 𝓡 → AsymptoticMatrix3} (h : Imprint R k F m) (i : Fin 3) :
    Imprint R k (fun r q y => pick (F r q y) q i) m :=
  (h.entry i 2).sub (h.entry i 1).shift

variable (P : AsymptoticMatrix3) (H : Ivar) (y q : 𝓡) (i j : Fin 3)

theorem row :
    (shear y * P) i j = P i j + if i = 0 then y * P 1 j else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [shear]

theorem col :
    (P * (shear y)ᵀ) i j = P i j + if j = 0 then y * P i 1 else 0 := by
  change (P * (shear y)ᵀ)ᵀ j i = _
  rw [transpose_mul, transpose_transpose, row]
  rfl

def zed : 𝓡 := vd 1 1 (ray y q) H

/-- Non-radial part. -/
def wing : AsymptoticMatrix3 := weight 1 y q • H.1 - zed H y q • 1

theorem split :
    profile 1 y q H =
      (3 * vd 2 1 (ray y q) H) • vecMulVec (ray 0 q) (ray 0 q) + boost y (wing H y q) := by
  rw [profile, M, inv_one, Matrix.one_mul, Matrix.mul_one, quad_one_ray,
    sub_add_eq_add_sub, add_sub_assoc, boost_add, boost_smul, boost_dyad, shear_ray, sub_self]
  rfl

theorem lower (hi : i ≠ 0) :
    pick (profile 1 y q H) q i = pick (wing H y q) q i := by
  simp +decide only [pick, split, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, boost, col, row, hi, ↓reduceIte, add_zero,
    show ray 0 q 1 = 1 from rfl, show ray 0 q 2 = q from rfl]
  ring

theorem center :
    profile 1 y q H i 0 = boost y (wing H y q) i 0 := by
  have h : ray 0 q 0 = 0 := neg_zero
  rw [split, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, h, mul_zero, smul_zero, zero_add]

theorem cross (h : H.1.IsSymm) :
    pick (profile 1 y q H) q 1 + q * pick (profile 1 y q H) q 2 =
      (H.1 1 2 * (1 - q ^ 2) + (H.1 2 2 - H.1 1 1) * q) * weight 1 y q := by
  rw [lower _ _ _ _ (by decide), lower _ _ _ _ (by decide)]
  simp +decide only [pick, wing, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, ↓reduceIte]
  rw [h.apply 1 2]
  ring

/-- Axis template, with optional tilt `z`. -/
def ax (l f z : 𝓡) : Ivar :=
  ( !![-2 * l, 0, z; 0, l, 0; z, 0, l], f)

variable (l f z : 𝓡)

theorem tilt : profile 1 y q (ax l f z) 2 0 = z * weight 1 y q := by
  rw [center, boost, col, row, row]
  change (_ * z - _ * 0 + 0) + _ * (_ * 0 - _ * 0 + 0) = _
  simp [mul_comm]

theorem short :
    pick (profile 1 y q (ax l f 0)) q 2 = weight 1 y q * l - zed (ax l f 0) y q := by
  rw [lower _ _ _ _ (by decide)]
  unfold pick wing
  change (_ * l - _ * 1) - q * (_ * 0 - _ * 0) = _
  simp

theorem along :
    profile 1 y q (ax l f 0) 0 0 = (1 + y ^ 2) * pick (profile 1 y q (ax l f 0)) q 2 -
      3 * l * weight 1 y q := by
  rw [short, center, boost, col, row, row]
  change (_ * (-2 * l) - _ * 1 + y * (_ * 0 - _ * 0)) +
    y * (_ * 0 - _ * 0 + y * (_ * l - _ * 1)) = _
  ring

def c (l f : 𝓡) : 𝓡 := -2 * l - f

def d (l : 𝓡) : 𝓡 := 3 * l / 2

theorem quad_ax :
    quad (ax l f 0).1 (ray y q) = l * (1 + q ^ 2 - 2 * y ^ 2) := by
  simp only [quad, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  change -y * ((-2 * l) * (-y) + 0 * 1 + 0 * q) +
      1 * (0 * (-y) + l * 1 + 0 * q) + q * (0 * (-y) + 0 * 1 + l * q) = _
  ring

theorem short_wave :
    pick (profile 1 y q (ax l f 0)) q 2 =
      c l f * weight 1 y q + 3 * d l * (1 + q ^ 2) * weight 2 y q := by
  rw [short, zed, vd, quad_one_ray, quad_ax]
  change _ - (f * weight 1 y q + _ * (_ * weight 2 y q)) = _
  rw [weight_step 1, factor]
  unfold c d base
  push_cast
  norm_num
  ring

theorem long_wave :
    profile 1 y q (ax l f 0) 0 0 + q * (q * pick (profile 1 y q (ax l f 0)) q 2) =
      c l f * weight 0 y q + d l * (1 + 3 * q ^ 2) * weight 1 y q := by
  rw [along, sub_add_eq_add_sub, ← mul_assoc q, ← add_mul, ← sq q, ← base, short_wave,
    weight_step 0, weight_step 1]
  unfold d
  norm_num
  ring

end Rank

open Rank

/-! ### Recovering the modes in order

* First the cross and diagonal difference within the lower block.
* Then tilt (20 entry).
* Then the remaining axisymmetric diagonal mode and scalar.

The radius `R` will be just slightly large in valuation. We lose one
factor of its norm for each subtracted contribution.
-/

/-- Small imprint of unit-metric profiles. -/
def Blur (R : 𝓡) (k : ℤ) (H : 𝓡 → Ivar) (m : ℝ) : Prop :=
  Imprint R k (fun r q y => profile 1 y q (H r)) m

variable {H : 𝓡 → Ivar}

theorem Blur.cross (h : Blur R k H m) (s : ∀ r, (H r).1.IsSymm) (hr : 1 ≤ R) (r : 𝓡) :
    ‖(H r).1 1 2‖ ≤ m ∧ ‖(H r).1 2 2 - (H r).1 1 1‖ ≤ m :=
  detect_quad hr (one_weight (fun r q =>
    (H r).1 1 2 * (1 - q ^ 2) + ((H r).1 2 2 - (H r).1 1 1) * q)
    (((read_pick h 1).add (read_pick h 2).shift).congr fun r _ _ => Rank.cross _ _ _ (s r)) r)

theorem Blur.tilt {l f z : 𝓡 → 𝓡}
    (h : Blur R k (fun r => ax (l r) (f r) (z r)) m) (hr : 1 ≤ R) (r : 𝓡) :
    ‖z r‖ ≤ m :=
  detect hr (one_weight (fun r _ => z r)
    ((Imprint.entry h 2 0).congr fun _ _ _ => Rank.tilt ..) r)

theorem neg_two (x : 𝓡) : ‖-2 * x‖ = ‖x‖ := by
  rw [norm_mul, norm_neg, norm_ofNat_col, one_mul]

theorem Blur.axis {l f : 𝓡 → 𝓡}
    (h : Blur R k (fun r => ax (l r) (f r) 0) m) (hr : 1 ≤ R) (r : 𝓡) :
    ‖l r‖ ≤ m ∧ ‖f r‖ ≤ m * ‖R‖ := by
  have p := read_pick h 2
  let a := fun r (_ : 𝓡) => c (l r) (f r)
  obtain ⟨hl, hf⟩ := detect_pair hr
    (two_weights 1 2 a (fun r q => 3 * d (l r) * (1 + q ^ 2))
      (p.congr fun _ _ _ => short_wave ..) r)
    (two_weights 0 1 a (fun r q => d (l r) * (1 + 3 * q ^ 2))
      (((Imprint.entry h 0 0).add p.shift.shift).congr fun _ _ _ => long_wave ..) r)
  rw [d, norm_div, norm_mul, norm_ofNat_col, norm_ofNat_col, one_mul, div_one] at hl
  refine ⟨hl, ?_⟩
  rw [← sub_sub_cancel (-2 * l r) (f r)]
  refine um_sub ?_ hf
  rw [neg_two]
  exact hl.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hl) (norm_radius hr))

theorem Blur.change {J : 𝓡 → Ivar} (h : Blur R k H m)
    (contract : ∀ y q v, ‖profile 1 y q v‖ ≤ ‖v‖)
    (e : ∀ r, ‖H r - J r‖ ≤ n) (l : m ≤ n * ‖R‖) : Blur R k J (n * ‖R‖) := by
  have b : Blur R k (fun r => H r - J r) (n * ‖R‖) :=
    Imprint.of_bound (fun _ _ =>
      ni_profile (.const _) (fun _ _ => Pos.one) .id (.const _) (.const _)) fun r q y =>
        (contract y q _).trans (e r)
  refine ((Imprint.mono h l).sub b).congr fun r q y => ?_
  dsimp only
  rw [sub_eq_iff_eq_add, ← profile_add, add_sub_cancel]

theorem close_ax (x : Ivar) (z : 𝓡) (s : x.1.IsSymm)
    (tr : ‖x.1.trace‖ ≤ m) (xy : ‖x.1 0 1‖ ≤ m)
    (yz : ‖x.1 1 2‖ ≤ m) (diff : ‖x.1 2 2 - x.1 1 1‖ ≤ m) (hz : ‖x.1 2 0 - z‖ ≤ m) :
    ‖x - ax (x.1 1 1) x.2 z‖ ≤ m := by
  have hm := (norm_nonneg _).trans tr
  have same (a : 𝓡) : ‖a - a‖ ≤ m := by rw [sub_self, norm_zero]; exact hm
  have zero {a : 𝓡} (h : ‖a‖ ≤ m) : ‖a - 0‖ ≤ m := by rwa [sub_zero]
  rw [Prod.norm_def, Prod.fst_sub]
  refine max_le ((Matrix.norm_le_iff hm).mpr fun i j => ?_) (same x.2)
  rw [Matrix.sub_apply]
  fin_cases i <;> fin_cases j
  · change ‖x.1 0 0 - (-2 * x.1 1 1)‖ ≤ m
    rw [show x.1 0 0 - (-2 * x.1 1 1) = x.1.trace - (x.1 2 2 - x.1 1 1) by
      rw [trace_fin_three]; ring]
    exact um_sub tr diff
  · exact zero xy
  · rw [s.apply]; exact hz
  · rw [s.apply]; exact zero xy
  · exact same _
  · exact zero yz
  · exact hz
  · rw [s.apply]; exact zero yz
  · exact diff

theorem norm_ax {l f : 𝓡} (hl : ‖l‖ ≤ m) (hf : ‖f‖ ≤ m) :
    ‖ax l f 0‖ ≤ m := by
  have hm := (norm_nonneg _).trans hl
  have h0 : ‖(0 : 𝓡)‖ ≤ m := by rw [norm_zero]; exact hm
  rw [Prod.norm_def]
  refine max_le ((Matrix.norm_le_iff hm).mpr fun i j => ?_) hf
  fin_cases i <;> fin_cases j <;> first | exact h0 | exact hl | exact (neg_two l).trans_le hl

/-- Invert the mixed harmonic imprint of the frozen profile.

Here we use the pointwise estimate `contract` to subtract off
already-estimated components. The analytic estimate itself follows
easily from the stronger weak stability estimate in `DualScan`. -/
public theorem profile_rank (contract : ∀ y q v, ‖profile 1 y q v‖ ≤ ‖v‖)
    (h : ∀ r, ModPoly (fun q =>
      intervalIntegral (-R) R (mix k (fun r q y => profile 1 y q (H r)) r q)) m)
    (s : ∀ r, (H r).1.IsSymm)
    (tr : ∀ r, ‖(H r).1.trace‖ ≤ m) (xy : ∀ r, ‖(H r).1 0 1‖ ≤ m)
    (hr : 1 ≤ R) (r : 𝓡) : ‖H r‖ ≤ m * ‖R‖ ^ 3 := by
  have h : Blur R k H m :=
    ⟨fun _ _ => ni_profile (.const _) (fun _ _ => Pos.one) .id (.const _) (.const _), h⟩
  have hm := (norm_nonneg _).trans (tr r)
  have a := le_mul_of_one_le_right hm (norm_radius hr)
  have b := mul_le_mul_of_nonneg_right a (norm_nonneg R)
  have c := mul_le_mul_of_nonneg_right b (norm_nonneg R)
  have cross := h.cross s hr
  let l r := (H r).1 1 1
  let f r := (H r).2
  let z r := (H r).1 2 0
  have tilt : Blur R k (fun r => ax (l r) (f r) (z r)) (m * ‖R‖) :=
    h.change contract (fun r => close_ax _ _ (s r) (tr r) (xy r) (cross r).1 (cross r).2
      (by simpa [z])) a
  have e r : ‖H r - ax (l r) (f r) 0‖ ≤ m * ‖R‖ :=
    close_ax _ _ (s r) ((tr r).trans a) ((xy r).trans a) ((cross r).1.trans a)
      ((cross r).2.trans a) (by rw [sub_zero]; exact tilt.tilt hr r)
  obtain ⟨hl, hf⟩ := (h.change contract e (a.trans b)).axis hr r
  rw [pow_succ, sq, ← mul_assoc, ← mul_assoc]
  exact um_pass ((e r).trans (b.trans c)) (norm_ax (hl.trans c) hf)

end StableCascade.RotatingShear.Angle

end

end OAI.MathematicalPhysics.NavierStokes

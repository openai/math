module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Ray Hamiltonian: pointwise algebra
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Est

open Function Set Filter Topology

variable {n : ℕ}

/-! ## Coordinates on the mass shell -/

section

variable {g : Mat (n+1)} {μ : ℝ} {p : X n}

lemma radicand_pos (hg : Temporal g) (hm : 0 < μ) (p : X n) : 0 < radicand g μ p := /-impl-/
  add_pos_of_nonneg_of_pos (hg.slice_posDef.inv.nonneg p) hm

lemma radicand_zero_pos (hg : Temporal g) :
    0 < radicand g 0 p ↔ p ≠ 0 := /-impl-/ by
  rw [radicand, add_zero]
  exact ⟨by rintro h rfl; simp at h, hg.slice_posDef.inv.pos p⟩

lemma radicand_nonneg (hg : Temporal g) (hm : 0 ≤ μ) (p : X n) : 0 ≤ radicand g μ p := /-impl-/
  add_nonneg (hg.slice_posDef.inv.nonneg p) hm

lemma energy_pos : 0 < energy g μ p ↔ 0 < radicand g μ p := /-impl-/
  Real.sqrt_pos

lemma energy_sq (hr : 0 ≤ radicand g μ p) : energy g μ p ^ 2 = radicand g μ p := /-impl-/
  Real.sq_sqrt hr

lemma clock_pos (hg : Temporal g) (hr : 0 < radicand g μ p) : 0 < clock g μ p := /-impl-/
  div_pos hg.lapse_pos (energy_pos.mpr hr)

lemma vel_zero (hg : Temporal g) (μ : ℝ) (p : X n) :
    vel g μ p 0 = energy g μ p / g.lapse := /-impl-/ by
  rw [vel, hg.inv_mv_zero, cov, X.tail_cons, X.cons_zero, ham]
  field_simp [hg.lapse_pos.ne']
  ring

lemma vel_eq (hg : Temporal g) (μ : ℝ) (p : X n) :
    vel g μ p = energy g μ p • g.normal + X.cons 0 (g.slice.inv.mv p) := /-impl-/ by
  apply X.ext_tail
  · simp [vel_zero hg, hg.normal_zero, div_eq_mul_inv]
  · have ht := vel_zero hg μ p
    rw [vel] at ht ⊢
    rw [hg.inv_mv_tail, ht, cov, X.tail_cons, X.tail_add, X.tail_smul, hg.normal_tail,
      X.tail_cons, div_eq_mul_inv]
    module

lemma vel_pos (hg : Temporal g) (hr : 0 < radicand g μ p) : 0 < vel g μ p 0 := /-impl-/ by
  rw [vel_zero hg]
  exact div_pos (energy_pos.mpr hr) hg.lapse_pos

lemma clock_eq (hg : Temporal g) (μ : ℝ) (p : X n) : clock g μ p = (vel g μ p 0)⁻¹ := /-impl-/ by
  rw [clock, vel_zero hg, inv_div]

lemma mv_vel (hg : Temporal g) (μ : ℝ) (p : X n) : g.mv (vel g μ p) = cov g μ p := /-impl-/
  Mat.mv_inv_mv hg.lorentz.det _

-- begin internal

private lemma energy_neg : energy g μ (-p) = energy g μ p := by
  simp [energy, radicand]

-- end internal

lemma inv_bil_cons (hg : Temporal g) (hr : 0 ≤ radicand g μ p) (s : ℝ) :
    g.inv.bil (X.cons s p) (X.cons s p) + μ =
      g.inv 0 0 * (s + ham g μ p) * (s - ham g μ (-p)) := /-impl-/ by
  have he := energy_sq hr
  rw [radicand] at he
  rw [hg.inv_bil, X.cons_zero, X.tail_cons, hg.inv_zero, ham, ham, energy_neg, dotProduct_neg,
    add_assoc, ← he]
  field_simp [hg.lapse_pos.ne']; ring

lemma ham_add_neg (g : Mat (n+1)) (μ : ℝ) (p : X n) :
    ham g μ p + ham g μ (-p) = 2 * g.lapse * energy g μ p := /-impl-/ by
  rw [ham, ham, energy_neg, dotProduct_neg]; ring

lemma inv_bil_cov (hg : Temporal g) (hr : 0 ≤ radicand g μ p) :
    g.inv.bil (cov g μ p) (cov g μ p) = -μ := /-impl-/ by
  rw [eq_neg_iff_add_eq_zero, cov, inv_bil_cons hg hr, neg_add_cancel, mul_zero, zero_mul]

lemma bil_vel (hg : Temporal g) (hr : 0 ≤ radicand g μ p) :
    g.bil (vel g μ p) (vel g μ p) = -μ := /-impl-/ by
  rw [vel, hg.lorentz.isMetric.bil_inv_mv, inv_bil_cov hg hr]

lemma future_vel (hg : Temporal g) (hm : 0 ≤ μ) (p : X n) :
    Future g dtCov (vel g μ p) := /-impl-/ by
  unfold Future
  rw [bil_vel hg (radicand_nonneg hg hm _), dtCov_dot, vel_zero hg]
  exact ⟨neg_nonpos.mpr hm, div_nonneg (Real.sqrt_nonneg _) hg.lapse_pos.le⟩

lemma lightlike_vel (hg : Temporal g) (hp : p ≠ 0) :
    Lightlike g dtCov (vel g 0 p) := /-impl-/ by
  have hr := (radicand_zero_pos hg).mpr hp
  rw [Lightlike, bil_vel hg hr.le, dtCov_dot]
  exact ⟨neg_zero, vel_pos hg hr⟩

lemma timelike_vel (hg : Temporal g) (hm : 0 < μ) (p : X n) :
    Timelike g dtCov (vel g μ p) := /-impl-/ by
  have hr := radicand_pos hg hm p
  rw [Timelike, bil_vel hg hr.le, dtCov_dot]
  exact ⟨neg_neg_of_pos hm, vel_pos hg hr⟩

-- begin internal

private lemma radicand_tail (hg : Temporal g) {q : X (n+1)}
    (hb : g.inv.bil q q = -μ) :
    radicand g μ (X.tail q) = (g.lapse * g.inv.mv q 0)^2 := by
  rw [radicand, ← neg_neg μ, ← hb, hg.inv_bil, hg.inv_mv_zero]
  field_simp [hg.lapse_pos.ne']; ring

-- end internal

lemma cov_tail (hg : Temporal g) {q : X (n+1)}
    (hb : g.inv.bil q q = -μ) (ht : 0 ≤ g.inv.mv q 0) :
    cov g μ (X.tail q) = q := /-impl-/ by
  apply X.ext_tail
  · rw [cov, X.cons_zero, ham, energy, radicand_tail hg hb,
      Real.sqrt_sq (mul_nonneg hg.lapse_pos.le ht), hg.inv_mv_zero]
    field_simp [hg.lapse_pos.ne']; ring
  · exact X.tail_cons ..

lemma vel_tail (hg : Temporal g) {v : X (n+1)}
    (hb : g.bil v v = -μ) (ht : 0 ≤ v 0) :
    vel g μ (X.tail (g.mv v)) = v := /-impl-/ by
  have he := Mat.inv_mv_mv hg.lorentz.det v
  have hh : g.inv.bil (g.mv v) (g.mv v) = -μ := by
    rw [← hg.lorentz.isMetric.bil_inv_mv, he, hb]
  rw [vel, cov_tail hg hh (by rwa [he]), he]

lemma radicand_tail_pos (hg : Temporal g) {q : X (n+1)}
    (hb : g.inv.bil q q = -μ) (ht : g.inv.mv q 0 ≠ 0) :
    0 < radicand g μ (X.tail q) := /-impl-/ by
  rw [radicand_tail hg hb]
  exact sq_pos_of_ne_zero (mul_ne_zero hg.lapse_pos.ne' ht)

/-! ## Scaling -/

variable (g μ) {a : ℝ}

lemma radicand_dil (a : ℝ) (p : X n) :
    radicand g (a^2 * μ) (a • p) = a^2 * radicand g μ p := /-impl-/ by
  rw [radicand, radicand, Mat.bil_smul_left, Mat.bil_smul_right]
  ring

lemma energy_dil (ha : 0 ≤ a) (p : X n) :
    energy g (a^2 * μ) (a • p) = a * energy g μ p := /-impl-/ by
  rw [energy, energy, radicand_dil, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

lemma ham_dil (ha : 0 ≤ a) (p : X n) :
    ham g (a^2 * μ) (a • p) = a * ham g μ p := /-impl-/ by
  rw [ham, ham, energy_dil g μ ha, dotProduct_smul, smul_eq_mul]; ring

lemma cov_dil (ha : 0 ≤ a) (p : X n) :
    cov g (a^2 * μ) (a • p) = a • cov g μ p := /-impl-/ by
  rw [cov, cov, ham_dil g μ ha, ← mul_neg, X.cons_smul]

lemma vel_dil (ha : 0 ≤ a) (p : X n) :
    vel g (a^2 * μ) (a • p) = a • vel g μ p := /-impl-/ by
  rw [vel, cov_dil g μ ha, Mat.mv_smul, vel]

lemma clock_dil (ha : 0 ≤ a) (p : X n) :
    clock g (a^2 * μ) (a • p) = a⁻¹ * clock g μ p := /-impl-/ by
  rw [clock, clock, energy_dil g μ ha, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]; ring

-- Frequently useful null case.

lemma ham_dil_null (ha : 0 ≤ a) (p : X n) :
    ham g 0 (a • p) = a * ham g 0 p := /-impl-/ by
  simpa only [mul_zero] using ham_dil g 0 ha p

lemma cov_dil_null (ha : 0 ≤ a) (p : X n) :
    cov g 0 (a • p) = a • cov g 0 p := /-impl-/ by
  simpa only [mul_zero] using cov_dil g 0 ha p

lemma vel_dil_null (ha : 0 ≤ a) (p : X n) :
    vel g 0 (a • p) = a • vel g 0 p := /-impl-/ by
  simpa only [mul_zero] using vel_dil g 0 ha p

lemma clock_dil_null (ha : 0 ≤ a) (p : X n) :
    clock g 0 (a • p) = a⁻¹ * clock g 0 p := /-impl-/ by
  simpa only [mul_zero] using clock_dil g 0 ha p

lemma radicand_conf (ha : 0 < a) (p : X n) :
    radicand (a • g) μ p = a⁻¹ * radicand g (a * μ) p := /-impl-/ by
  rw [radicand, radicand, Mat.slice_smul, Mat.inv_smul, Mat.smul_bil, smul_eq_mul]
  field_simp

lemma energy_conf (ha : 0 < a) (p : X n) :
    energy (a • g) μ p = (Real.sqrt a)⁻¹ * energy g (a * μ) p := /-impl-/ by
  rw [energy, energy, radicand_conf g μ ha, Real.sqrt_mul (inv_pos.mpr ha).le,
    Real.sqrt_inv]

lemma ham_conf (ha : 0 < a) (p : X n) :
    ham (a • g) μ p = ham g (a * μ) p := /-impl-/ by
  rw [ham, ham, Mat.lapse_smul ha, energy_conf g μ ha, Mat.shift_smul ha.ne']
  field_simp

lemma cov_conf (ha : 0 < a) (p : X n) :
    cov (a • g) μ p = cov g (a * μ) p := /-impl-/ by
  rw [cov, cov, ham_conf g μ ha]

lemma vel_conf (ha : 0 < a) (p : X n) :
    vel (a • g) μ p = a⁻¹ • vel g (a * μ) p := /-impl-/ by
  rw [vel, cov_conf g μ ha, Mat.inv_smul, Mat.smul_mv, vel]

lemma clock_conf (ha : 0 < a) (p : X n) :
    clock (a • g) μ p = a * clock g (a * μ) p := /-impl-/ by
  rw [clock, clock, energy_conf g μ ha, Mat.lapse_smul ha]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  linear_combination g.lapse * (energy g (a*μ) p)⁻¹ * Real.sq_sqrt ha.le

end

lemma cov_zero_zero (g : Mat (n+1)) : cov g 0 0 = 0 := /-impl-/ by
  simpa using cov_dil_null g (le_refl 0) 0

lemma exists_cov_null {g : Mat (n+1)} {ξ : X (n+1)} (hg : Temporal g)
    (hn : ξ ≠ 0) (hb : g.inv.bil ξ ξ = 0) :
    ∃ p : X n, p ≠ 0 ∧ ∃ a : ℝ, a ≠ 0 ∧ ξ = a • cov g 0 p := /-impl-/ by
  suffices ∃ p, ∃ a : ℝ, ξ = a • cov g 0 p by
    obtain ⟨p, a, rfl⟩ := this
    exact ⟨p, by rintro rfl; simp [cov_zero_zero] at hn, a, by rintro rfl; simp at hn, rfl⟩
  rcases le_total 0 (g.inv.mv ξ 0) with hp | hp
  · exact ⟨ξ.tail, 1, by rw [one_smul, cov_tail hg (hb.trans neg_zero.symm) hp]⟩
  · have he : cov g 0 (-ξ).tail = -ξ :=
      cov_tail hg (by simp [hb]) (by rw [Mat.mv_neg]; exact neg_nonneg.mpr hp)
    exact ⟨_, -1, by rw [he, neg_smul, one_smul, neg_neg]⟩

/-! ## Regularity of the pointwise operations -/

section

variable {g : Mat (n+1)} {μ : ℝ} {p : X n}

-- begin internal

attribute [local est] CAt.mv CAt.bil CAt.matInv

-- end internal

lemma radicand_reg (hg : Temporal g) (μ : ℝ) (p : X n) :
    CAt ⊤ (fun q => radicand q.1 q.2.1 q.2.2) (g, μ, p) := /-impl-/ by
  unfold radicand Mat.slice
  est
  exact hg.slice_posDef.det

lemma energy_reg (hg : Temporal g) (hr : 0 < radicand g μ p) :
    CAt ⊤ (fun q => energy q.1 q.2.1 q.2.2) (g, μ, p) := /-impl-/ by
  unfold energy
  est [radicand_reg hg μ p]
  exact hr.ne'

lemma ham_reg (hg : Temporal g) (hr : 0 < radicand g μ p) :
    CAt ⊤ (fun q => ham q.1 q.2.1 q.2.2) (g, μ, p) := /-impl-/ by
  unfold ham
  est [energy_reg hg hr, hg.lapse_reg, hg.shift_reg]

lemma cov_reg (hg : Temporal g) (hr : 0 < radicand g μ p) :
    CAt ⊤ (fun q => cov q.1 q.2.1 q.2.2) (g, μ, p) := /-impl-/ by
  unfold cov
  est [ham_reg hg hr]

lemma vel_reg (hg : Temporal g) (hr : 0 < radicand g μ p) :
    CAt ⊤ (fun q => vel q.1 q.2.1 q.2.2) (g, μ, p) := /-impl-/ by
  unfold vel
  est [cov_reg hg hr]
  exact hg.lorentz.det

lemma clock_reg (hg : Temporal g) (hr : 0 < radicand g μ p) :
    CAt ⊤ (fun q => clock q.1 q.2.1 q.2.2) (g, μ, p) := /-impl-/ by
  unfold clock
  est [hg.lapse_reg, energy_reg hg hr]
  exact (energy_pos.mpr hr).ne'

end

/-! ## Frequency and direction -/

variable {z : Phase n} {a : ℝ}

lemma freq_pos : 0 < freq z ↔ z.2 ≠ 0 := /-impl-/
  len_pos

lemma freq_dil (ha : 0 ≤ a) (z : Phase n) : freq (dil a z) = a * freq z := /-impl-/ by
  simp [freq, dil, len_smul, abs_of_nonneg ha]

lemma freq_dir (hz : z.2 ≠ 0) : freq (dir z) = 1 := /-impl-/ by
  have hp := freq_pos.mpr hz
  rw [dir, freq_dil (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']

lemma dir_ne (hz : z.2 ≠ 0) : (dir z).2 ≠ 0 := /-impl-/
  freq_pos.mp (by rw [freq_dir hz]; norm_num)

lemma dil_one (z : Phase n) : dil 1 z = z := /-impl-/ by
  simp [dil]

lemma dil_mul (a b : ℝ) (z : Phase n) : dil (a * b) z = dil a (dil b z) := /-impl-/ by
  simp [dil, mul_smul]

lemma dir_of_freq (hz : freq z = 1) : dir z = z := /-impl-/ by
  rw [dir, hz, inv_one, dil_one]

lemma dir_dil (ha : 0 < a) (z : Phase n) : dir (dil a z) = dir z := /-impl-/ by
  rw [dir, freq_dil ha.le, mul_inv_rev, ← dil_mul, mul_assoc,
    inv_mul_cancel₀ ha.ne', mul_one, dir]

lemma dil_dir (z : Phase n) : dil (freq z) (dir z) = z := /-impl-/ by
  by_cases hz : z.2 = 0
  · exact Prod.ext rfl (by simp [dir, dil, hz])
  rw [dir, ← dil_mul, mul_inv_cancel₀ (freq_pos.mpr hz).ne', dil_one]

lemma freq_reg (hz : z.2 ≠ 0) : CAt ⊤ freq z := /-impl-/ by
  unfold freq; est

lemma dir_reg (hz : z.2 ≠ 0) : CAt ⊤ dir z := /-impl-/ by
  unfold dir dil
  est [freq_reg hz]
  exact (freq_pos.mpr hz).ne'

lemma dil_reg (a : ℝ) (z : Phase n) : CAt ⊤ (uncurry dil) (a, z) := /-impl-/ by
  unfold uncurry dil; est

lemma event_reg (t : ℝ) (z : Phase n) : CAt ⊤ (uncurry event) (t, z) := /-impl-/ by
  unfold uncurry event; est

/-! ## Symplectic identities -/

lemma omega_flip (z w : Phase n) : omega z w = -omega w z := /-impl-/ by
  rw [omega, omega]; ring

lemma omega_ext {z w : Phase n} (h : ∀ y, omega y z = omega y w) : z = w := /-impl-/ by
  apply Prod.ext
  · funext i
    simpa [omega, taut] using h (0, Pi.single i 1)
  · funext i
    simpa [omega, taut] using h (Pi.single i 1, 0)

lemma omega_hamil (f : Phase n → ℝ) (z w : Phase n) :
    omega w (hamil f z) = fderiv ℝ f z w := /-impl-/ by
  rw [fderiv_eq_sum, Fintype.sum_sum_type]
  simp [omega, taut, hamil, dotProduct, mul_comm, add_comm]

lemma omega_ext_left {z w : Phase n} (h : ∀ y, omega z y = omega w y) : z = w := /-impl-/
  omega_ext fun y => by rw [omega_flip, h, ← omega_flip]

/-- Bilinear form of `omega`, in the same argument order. -/
def omegaForm : Phase n →ₗ[ℝ] Phase n →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ omega ?_ ?_ ?_ ?_
  all_goals
    intros
    simp only [omega, taut, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      add_sub_add_comm, mul_sub]

variable (u v w : Phase n) (r : ℝ)

lemma omega_vertical (p : X n) (w : Phase n) : omega (0, p) w = p ⬝ᵥ w.1 := /-impl-/ by
  simp [omega, taut]

lemma omega_radial : omega (0, u.2) v = taut u v := /-impl-/
  omega_vertical ..

lemma omega_self : omega u u = 0 := /-impl-/ sub_self _

lemma omega_zero_L : omega 0 w = 0 := /-impl-/
  map_zero (omegaForm.flip w)

lemma omega_add_L : omega (u + v) w = omega u w + omega v w := /-impl-/
  map_add (omegaForm.flip w) u v

lemma omega_sub_L : omega (u - v) w = omega u w - omega v w := /-impl-/
  map_sub (omegaForm.flip w) u v

lemma omega_smul_L : omega (r • u) w = r * omega u w := /-impl-/
  map_smul (omegaForm.flip w) r u

lemma omega_zero_R : omega u 0 = 0 := /-impl-/
  map_zero (omegaForm u)

lemma omega_add_R : omega u (v + w) = omega u v + omega u w := /-impl-/
  map_add (omegaForm u) v w

lemma omega_sub_R : omega u (v - w) = omega u v - omega u w := /-impl-/
  map_sub (omegaForm u) v w

lemma omega_smul_R : omega u (r • v) = r * omega u v := /-impl-/
  map_smul (omegaForm u) r v

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

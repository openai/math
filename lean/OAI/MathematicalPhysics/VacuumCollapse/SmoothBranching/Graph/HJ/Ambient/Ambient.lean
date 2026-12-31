module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Ambient extension of sphere coefficients for the Hamilton–Jacobi construction

The graph transform uses Euclidean derivatives. For it we extend the
sphere Hamiltonian artificially. On the sphere it is unchanged; near it
the model angular ODE becomes an exact product with a *forward expanding*
radial flow, so no radial derivative interferes with backward bunching.
We also allow a large artificial normal contraction of graph heights
away from the sphere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Ambient

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

local notation "X₃" => V 3

def bump : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def chi (x : X₃) : ℝ := bump (rad x) * rad x

def beta (x : X₃) : X₃ := chi x • (((rad x - 1) / rad x) • dir x)

def err (x : X₃) : ℝ := (rad x ^ 2 - 1) ^ 2

variable {x : X₃}

lemma chi_nonneg (x : X₃) : 0 ≤ chi x := mul_nonneg bump.nonneg (rad_nonneg _)

lemma chi_eq (h : |rad x - 1| ≤ 1 / 4) : chi x = rad x := by
  rw [chi, bump.one_of_mem_closedBall h, one_mul]

lemma chi_eq_one (h : rad x = 1) : chi x = 1 :=
  (chi_eq (by rw [h]; norm_num)).trans h

lemma chi_zero (h : 1 / 2 ≤ |rad x - 1|) : chi x = 0 := by
  rw [chi, bump.zero_of_le_dist h, zero_mul]

lemma chi_far (h : 2 ≤ ‖x‖) : chi x = 0 :=
  chi_zero ((show 1 / 2 ≤ rad x - 1 by linarith [norm_le_rad x]).trans (le_abs_self _))

lemma chi_zero_nhds : ∀ᶠ x in 𝓝 (0 : X₃), chi x = 0 := by
  have h : Continuous (fun x : X₃ => |rad x - 1|) := (continuous_rad.sub continuous_const).abs
  exact (h.continuousAt.eventually (le_mem_nhds (show 1 / 2 < |rad (0 : X₃) - 1| by
    rw [rad_zero]; norm_num))).mono fun _ => chi_zero

lemma chi_ne_zero_imp (h : chi x ≠ 0) : x ≠ 0 :=
  fun e => h (e ▸ chi_zero_nhds.self_of_nhds)

lemma beta_eq (h : |rad x - 1| ≤ 1 / 4) : beta x = (rad x - 1) • dir x := by
  have h' : 0 < rad x := by linarith [(abs_le.mp h).1]
  rw [beta, chi_eq h, smul_smul, mul_div_cancel₀ _ h'.ne']

lemma beta_eq_zero (h : rad x = 1) : beta x = 0 := by
  rw [beta, h, sub_self, zero_div, zero_smul, smul_zero]

lemma beta_zero (h : chi x = 0) : beta x = 0 := by rw [beta, h, zero_smul]

lemma err_nonneg (x : X₃) : 0 ≤ err x := sq_nonneg _

lemma err_zero : err x = 0 ↔ rad x = 1 := by
  rw [err, sq_eq_zero_iff, sub_eq_zero, ← sq_eq_sq₀ (rad_nonneg x) zero_le_one, one_pow]

lemma contDiff_err {n : ℕ∞ω} : ContDiff ℝ n err :=
  (contDiff_sq_rad.sub contDiff_const).pow 2

lemma contDiff_chi : ContDiff ℝ ∞ chi := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain rfl | hx := eq_or_ne x 0
  · exact contDiffAt_const.congr_of_eventuallyEq chi_zero_nhds
  exact (bump.contDiff.contDiffAt.comp x (contDiffAt_rad hx)).mul (contDiffAt_rad hx)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}

lemma contDiffAt_chi_smul (hn : n ≤ ∞) {g : E → X₃} {f : E → F} {z : E}
    (hg : ContDiffAt ℝ n g z) (hf : g z ≠ 0 → ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (fun z => chi (g z) • f z) z := by
  by_cases h : g z = 0
  · have h0 : ∀ᶠ z in 𝓝 z, chi (g z) = 0 := hg.continuousAt.eventually (h ▸ chi_zero_nhds)
    exact contDiffAt_const.congr_of_eventuallyEq
      (h0.mono fun _ hy => by dsimp; rw [hy, zero_smul])
  exact ((contDiff_chi.of_le hn).contDiffAt.comp z hg).smul (hf h)

lemma contDiff_beta : ContDiff ℝ ∞ beta := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact contDiffAt_chi_smul le_rfl contDiffAt_id fun hx =>
    (((contDiffAt_rad hx).sub contDiffAt_const).div (contDiffAt_rad hx)
      (rad_eq_zero.not.mpr hx)).smul (contDiffAt_dir hx)

/-- Shell extension. -/
def ext (f : ℝ × X₃ → F) (q : ℝ × X₃) : F := chi q.2 • f (q.1, dir q.2)

/-- Ambient angular vector field. -/
def B (b : ℝ × X₃ → X₃) (q : ℝ × X₃) : X₃ := ext b q + beta q.2

def A (K : ℝ) (a : ℝ × X₃ → ℝ) (q : ℝ × X₃) : ℝ := ext a q - K * err q.2

variable {f : ℝ × X₃ → F} {a : ℝ × X₃ → ℝ} {b : ℝ × X₃ → X₃} {P t K : ℝ}

lemma ext_eq (hx : rad x = 1) : ext f (t, x) = f (t, x) := by
  simp only [ext, dir_eq hx, chi_eq_one hx, one_smul]

lemma ext_zero (hx : chi x = 0) : ext f (t, x) = 0 := by simp only [ext, hx, zero_smul]

lemma B_eq (hx : rad x = 1) : B b (t, x) = b (t, x) := by
  simp only [B, ext_eq hx, beta_eq_zero hx, add_zero]

lemma B_zero (hx : chi x = 0) : B b (t, x) = 0 := by
  simp only [B, ext_zero hx, beta_zero hx, add_zero]

lemma A_eq (hx : rad x = 1) : A K a (t, x) = a (t, x) := by
  simp only [A, ext_eq hx, err_zero.mpr hx, mul_zero, sub_zero]

lemma A_nonpos (ha : ∀ t x, rad x = 1 → a (t, x) ≤ 0) (hK : 0 ≤ K) (q : ℝ × X₃) :
    A K a q ≤ 0 := by
  apply sub_nonpos.mpr
  refine le_trans ?_ (mul_nonneg hK (err_nonneg q.2))
  by_cases h : chi q.2 = 0
  · simp only [ext, h, zero_smul, le_refl]
  exact mul_nonpos_of_nonneg_of_nonpos (chi_nonneg _) (ha _ _ (rad_dir (chi_ne_zero_imp h)))

lemma ext_period (hf : ∀ t x, rad x = 1 → f (t + P, x) = f (t, x)) (t : ℝ) (x : X₃) :
    ext f (t + P, x) = ext f (t, x) := by
  by_cases h : chi x = 0
  · rw [ext_zero h, ext_zero h]
  simp only [ext, hf _ _ (rad_dir (chi_ne_zero_imp h))]

lemma B_period (hb : ∀ t x, rad x = 1 → b (t + P, x) = b (t, x)) (t : ℝ) (x : X₃) :
    B b (t + P, x) = B b (t, x) := by simp only [B, ext_period hb]

lemma A_period (ha : ∀ t x, rad x = 1 → a (t + P, x) = a (t, x)) (t : ℝ) (x : X₃) :
    A K a (t + P, x) = A K a (t, x) := by simp only [A, ext_period ha]

lemma contDiff_ext (hn : n ≤ ∞) (hf : ∀ t x, rad x = 1 → ContDiffAt ℝ n f (t, x)) :
    ContDiff ℝ n (ext f) :=
  contDiff_iff_contDiffAt.mpr fun q =>
    contDiffAt_chi_smul hn contDiffAt_snd fun h =>
      (hf _ _ (rad_dir h)).comp q
        (contDiffAt_fst.prodMk ((contDiffAt_dir h).comp q contDiffAt_snd))

lemma contDiff_B (hn : n ≤ ∞) (hb : ∀ t x, rad x = 1 → ContDiffAt ℝ n b (t, x)) :
    ContDiff ℝ n (B b) :=
  (contDiff_ext hn hb).add ((contDiff_beta.of_le hn).comp contDiff_snd)

lemma contDiff_A (hn : n ≤ ∞) (ha : ∀ t x, rad x = 1 → ContDiffAt ℝ n a (t, x)) :
    ContDiff ℝ n (A K a) :=
  (contDiff_ext hn ha).sub (contDiff_const.mul (contDiff_err.comp contDiff_snd))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Ambient

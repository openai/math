module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination

/-!
# Sphere angles and great circles

Elementary spherical geometry (e.g. for the causal order on the
conformal boundary of empty AdS).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph

set_option autoImplicit false

@[expose] public section
noncomputable section

open Real Filter Set
open scoped Topology ContDiff Matrix

variable {n : ℕ}

def angle (p q : sph n) : ℝ := arccos (incl p ⬝ᵥ incl q)

theorem abs_dot_incl_le (p q : sph n) : |incl p ⬝ᵥ incl q| ≤ 1 := by
  simpa only [rad_incl, one_mul] using abs_dotProduct_le (incl p) (incl q)

theorem dot_incl_self (p : sph n) : incl p ⬝ᵥ incl p = 1 := p.prop

theorem angle_nonneg (p q : sph n) : 0 ≤ angle p q := arccos_nonneg _
theorem angle_le_pi (p q : sph n) : angle p q ≤ π := arccos_le_pi _

theorem angle_self (p : sph n) : angle p p = 0 := by rw [angle, dot_incl_self, arccos_one]

theorem angle_comm (p q : sph n) : angle p q = angle q p :=
  congrArg arccos (dotProduct_comm ..)

theorem cos_angle (p q : sph n) : cos (angle p q) = incl p ⬝ᵥ incl q :=
  (abs_le.mp (abs_dot_incl_le p q)).elim cos_arccos

theorem continuous_angle :
    Continuous (fun p : sph n × sph n => angle p.1 p.2) :=
  continuous_arccos.comp ((isometry_incl.continuous.comp continuous_fst).dotProduct
    (isometry_incl.continuous.comp continuous_snd))

private def project (p q : sph n) : V (n + 1) :=
  incl q - cos (angle p q) • incl p

private theorem dot_project (p q : sph n) : incl p ⬝ᵥ project p q = 0 := by
  rw [project, dotProduct_sub, dotProduct_smul, dot_incl_self, smul_eq_mul, mul_one,
    cos_angle, sub_self]

private theorem dot_projects (q p r : sph n) :
    project q p ⬝ᵥ project q r =
      cos (angle p r) - cos (angle q p) * cos (angle q r) := by
  rw [project, sub_dotProduct, smul_dotProduct, dot_project, smul_zero, sub_zero,
    project, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm (incl p) (incl q),
    ← cos_angle, ← cos_angle, mul_comm]

private theorem rad_project (p q : sph n) : rad (project p q) = sin (angle p q) := by
  apply (sq_eq_sq₀ (rad_nonneg _) (sin_nonneg_of_nonneg_of_le_pi
    (angle_nonneg p q) (angle_le_pi p q))).mp
  rw [rad_sq, dot_projects, angle_self, cos_zero, ← sq, sin_sq]

theorem angle_eq_zero {p q : sph n} : angle p q = 0 ↔ p = q := by
  constructor
  · intro h
    have H : project p q = 0 := rad_eq_zero.mp (by rw [rad_project, h, sin_zero])
    rw [project, h, cos_zero, one_smul, sub_eq_zero] at H
    exact isometry_incl.injective H.symm
  · rintro rfl; exact angle_self p

theorem angle_triangle (p q r : sph n) : angle p r ≤ angle p q + angle q r := by
  rw [angle_comm p q]
  by_contra! h
  have c := strictAntiOn_cos
    ⟨add_nonneg (angle_nonneg q p) (angle_nonneg q r), h.le.trans (angle_le_pi p r)⟩
    ⟨angle_nonneg p r, angle_le_pi p r⟩ h
  have d := (abs_le.mp (abs_dotProduct_le (project q p) (project q r))).1
  rw [cos_add] at c
  rw [rad_project, rad_project, dot_projects] at d
  exact c.not_ge (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp d))

/-! ## Great circles -/

/-- Ambient coordinates of a unit tangent vector at p. -/
def IsDir (p : sph n) (v : V (n + 1)) := incl p ⬝ᵥ v = 0 ∧ v ⬝ᵥ v = 1

def great (p : sph n) (v : V (n + 1)) (t : ℝ) : sph n := by
  classical
  exact if h : IsDir p v then
    ⟨cos t • incl p + sin t • v, by
      simp only [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, h.1, h.2,
        dotProduct_comm v (incl p), dot_incl_self, smul_eq_mul, mul_one, mul_zero, zero_add,
        add_zero]
      rw [← sq, ← sq, cos_sq_add_sin_sq]⟩
  else p

variable {p : sph n} {v : V (n + 1)}

theorem IsDir.incl_great (h : IsDir p v) (t : ℝ) :
    incl (great p v t) = cos t • incl p + sin t • v := by
  rw [great, dite_eq_left h]
  rfl

theorem IsDir.zero (h : IsDir p v) : great p v 0 = p := by
  apply isometry_incl.injective
  rw [h.incl_great, cos_zero, sin_zero, one_smul, zero_smul, add_zero]

theorem IsDir.cd (h : IsDir p v) : Cd line (sph n) ∞ (great p v) := by
  rw [cd_iff_incl, cd_iff_contDiff, funext (show ∀ t, (incl ∘ great p v) t = _ from h.incl_great)]
  exact (contDiff_cos.smul contDiff_const).add (contDiff_sin.smul contDiff_const)

theorem IsDir.deriv_incl (h : IsDir p v) (t : ℝ) :
    deriv (incl ∘ great p v) t = -sin t • incl p + cos t • v := by
  simp only [Function.comp_def, h.incl_great]
  exact (((hasDerivAt_cos t).smul_const _).add ((hasDerivAt_sin t).smul_const _)).deriv

theorem IsDir.deriv_deriv_incl (h : IsDir p v) (t : ℝ) :
    deriv (deriv (incl ∘ great p v)) t = -incl (great p v t) := by
  rw [funext h.deriv_incl, h.incl_great, neg_add, ← neg_smul, ← neg_smul]
  exact (((hasDerivAt_sin t).neg.smul_const _).add ((hasDerivAt_cos t).smul_const _)).deriv

private theorem col_zero (A : Mat n 1) : A.col 0 = A *ᵥ 1 := by
  ext; simp [Matrix.mulVec, dotProduct]

theorem deriv_incl_curve {γ : ℝ → sph n} {t : ℝ} (h : CdAt line (sph n) 1 γ t) :
    deriv (incl ∘ γ) t = frame (γ t) *ᵥ vel (sph n) γ t := by
  rw [vel, col_zero, Matrix.mulVec_mulVec, frame, ← jac_comp _ (cd_incl 1 _) h, jac_mulVec]
  rfl

theorem IsDir.unit_speed (h : IsDir p v) (t : ℝ) :
    let w := vel (sph n) (great p v) t
    w ⬝ᵥ round (great p v t) *ᵥ w = 1 := by
  dsimp only
  rw [dot_round, ← deriv_incl_curve ((h.cd t).of_le (by simp)), h.deriv_incl]
  simp only [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, h.1, h.2,
    dotProduct_comm v (incl p), dot_incl_self, smul_eq_mul, mul_one, mul_zero, zero_add,
    add_zero, neg_mul_neg]
  rw [← sq, ← sq, sin_sq_add_cos_sq]

private theorem dir_of_ortho (hv : v ≠ 0) (h : incl p ⬝ᵥ v = 0) : IsDir p (dir v) :=
  ⟨by rw [dir, dotProduct_smul, h, smul_zero], rad_eq_one.mp (rad_dir hv)⟩

theorem exists_dir [NeZero n] (p : sph n) : ∃ v, IsDir p v := by
  have h : frame p *ᵥ (1 : V n) ≠ 0 := by
    rw [← Matrix.mulVec_zero (frame p)]
    exact (frame_injective p).ne one_ne_zero
  exact ⟨_, dir_of_ortho h (dot_frame p _)⟩

theorem exists_great [NeZero n] (p q : sph n) :
    ∃ v, IsDir p v ∧ great p v (angle p q) = q := by
  have : ∃ v, IsDir p v ∧ sin (angle p q) • v = project p q := by
    rw [← rad_project]
    by_cases h : project p q = 0
    · rw [h, rad_zero]
      exact (exists_dir p).imp fun _ hv => ⟨hv, zero_smul _ _⟩
    · exact ⟨_, dir_of_ortho h (dot_project p q), rad_smul_dir _⟩
  obtain ⟨v, hv, e⟩ := this
  refine ⟨v, hv, isometry_incl.injective ?_⟩
  rw [hv.incl_great, e, project, add_sub_cancel]

/-! ## Speed bound -/

/-- Lipschitz bound for smoothed arccos on sphere, along tangent vectors. -/
private theorem smooth_angle_bound (p q : sph n) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (v : V (n + 1)) (hv : incl q ⬝ᵥ v = 0) :
    -(1 / √(1 - (s * (incl p ⬝ᵥ incl q)) ^ 2)) * (s * (incl p ⬝ᵥ v)) ≤ rad v := by
  have hs2 : s ^ 2 < 1 := by simpa using pow_lt_pow_left₀ hs.2 hs.1.le (by decide : 2 ≠ 0)
  have he : 1 - (s * (incl p ⬝ᵥ incl q)) ^ 2 = (1 - s ^ 2) + (s * rad (project q p)) ^ 2 := by
    rw [← cos_angle, angle_comm, rad_project, mul_pow, mul_pow, sin_sq]
    ring
  let B := √(1 - (s * (incl p ⬝ᵥ incl q)) ^ 2)
  have hb : 0 < B := sqrt_pos_of_pos (he.symm ▸ add_pos_of_pos_of_nonneg (sub_pos.mpr hs2)
    (sq_nonneg _))
  have hb' : s * rad (project q p) ≤ B :=
    le_sqrt_of_sq_le (by rw [he]; exact le_add_of_nonneg_left (sub_nonneg.mpr hs2.le))
  have h : -(incl p ⬝ᵥ v) ≤ rad (project q p) * rad v := by
    rw [show incl p ⬝ᵥ v = project q p ⬝ᵥ v by
      rw [project, sub_dotProduct, smul_dotProduct, hv, smul_zero, sub_zero]]
    exact (neg_le_abs _).trans (abs_dotProduct_le _ _)
  rw [one_div, neg_mul, ← mul_neg, ← mul_neg, inv_mul_le_iff₀ hb]
  refine (mul_le_mul_of_nonneg_left h hs.1.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb' (rad_nonneg _)

/-- To bound an angle it suffices to bound the variation of smooth test
functions with derivative bounded by one. We approximate angle functions
by such tests, regularizing arccos at both endpoints. -/
theorem angle_le_of_test {p q : sph n} {c : ℝ}
    (test : ∀ f : sph n → ℝ, Cd (sph n) line ∞ f →
      (∀ r v, (jac (sph n) line f r *ᵥ v) 0 ≤ √(v ⬝ᵥ round r *ᵥ v)) → f q - f p ≤ c) :
    angle p q ≤ c := by
  let L : V (n + 1) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := (incl p ⬝ᵥ ·)
        map_add' := dotProduct_add _
        map_smul' := fun _ _ => dotProduct_smul .. }
  let f (s : ℝ) := arccos ∘ (s • L)
  have tend (r) : Tendsto (fun s => f s (incl r)) (𝓝[<] 1) (𝓝 (angle p r)) := by
    have h : Continuous (fun s => f s (incl r)) :=
      continuous_arccos.comp (continuous_id.mul continuous_const)
    have ht : f 1 (incl r) = angle p r := by unfold f; rw [one_smul]; rfl
    rw [← ht]
    exact h.continuousWithinAt
  rw [← sub_zero (angle _ _), ← angle_self p]
  refine le_of_tendsto ((tend q).sub (tend p)) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  have he (r) : (s • L) (incl r) ∈ Ioo (-1) 1 := by
    apply abs_lt.mp
    change |s * (incl p ⬝ᵥ incl r)| < 1
    rw [abs_mul, abs_of_pos hs.1]
    exact (mul_le_of_le_one_right hs.1.le (abs_dot_incl_le _ _)).trans_lt hs.2
  have hf (r) {k} : CdAt (flat (n + 1)) line k (f s) (incl r) := by
    rw [cdAt_iff_contDiffAt]
    exact (contDiffAt_arccos (he r).1.ne' (he r).2.ne).comp _ (s • L).contDiff.contDiffAt
  apply test (f s ∘ incl) (fun r => (hf r).comp _ (cd_incl _ _))
  intro r v
  rw [jac_comp _ (hf r) (cd_incl _ _), ← Matrix.mulVec_mulVec, jac_mulVec, dot_round]
  unfold f
  rw [((hasDerivAt_arccos (he r).1.ne' (he r).2.ne).hasFDerivAt.comp _ (s • L).hasFDerivAt).fderiv]
  exact (mul_comm _ _).trans_le (smooth_angle_bound p r hs _ (dot_frame r v))

theorem angle_le {γ : ℝ → sph n} {τ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn γ (Icc a b)) (htc : ContinuousOn τ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, CdAt line (sph n) 1 γ t)
    (htd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ τ t)
    (hspeed : ∀ t ∈ Ioo a b,
      let w := vel (sph n) γ t
      √(w ⬝ᵥ round (γ t) *ᵥ w) ≤ deriv τ t) :
    angle (γ a) (γ b) ≤ τ b - τ a := by
  apply angle_le_of_test
  intro f hf he
  have hm : MonotoneOn (τ - f ∘ γ) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => deriv τ t - deriv (f ∘ γ) t) (convex_Icc a b)
    · exact htc.sub (hf.continuous.comp_continuousOn hc)
    · intro t ht
      rw [interior_Icc] at ht
      have h := ((hf _).of_le (by simp)).comp _ (hd t ht)
      rw [cdAt_iff_contDiffAt] at h
      exact ((htd t ht).hasDerivAt.sub
        (h.differentiableAt one_ne_zero).hasDerivAt).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      apply sub_nonneg.mpr
      have d := (he _ _).trans (hspeed t ht)
      rw [vel, col_zero, Matrix.mulVec_mulVec,
        ← jac_comp _ ((hf _).of_le (by simp)) (hd t ht), jac_mulVec] at d
      exact d
  have e := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [Pi.sub_apply, Function.comp_apply] at e
  linear_combination e

theorem rad_le_angle (p q : sph n) : rad (incl p - incl q) ≤ angle p q := by
  apply le_of_sq_le_sq _ (angle_nonneg p q)
  rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (incl q) (incl p), dot_incl_self, dot_incl_self, ← cos_angle]
  have h : 1 - angle p q ^ 2 / 2 ≤ cos (angle p q) := by apply one_sub_sq_div_two_le_cos
  linear_combination 2 * h

theorem dist_le_angle (p q : sph n) : dist p q ≤ angle p q := by
  rw [← isometry_incl.dist_eq, dist_eq_norm]
  exact (norm_le_rad _).trans (rad_le_angle p q)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph

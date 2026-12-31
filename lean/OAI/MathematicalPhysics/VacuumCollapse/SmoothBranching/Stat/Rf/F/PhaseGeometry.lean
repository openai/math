module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.PhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Base
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Dispersion geometry

+ The square-root phase formula.
+ The orientation criterion for angular alignment and vanishing through
  first order of the three-wave phase gap there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix VRing

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

/-! ## Square-root law -/

def lapseSq (m : Mat 4 4) := -((metric m)⁻¹ 0 0)⁻¹

def phaseMat (m : Mat 4 4) := lapseSq m • (metric m)⁻¹

def drift (m : Mat 4 4) := sp (phaseMat m 0)

def speedForm (m : Mat 4 4) : Mat 3 3 :=
  Matrix.of fun i j => phaseMat m i.succ j.succ + drift m i * drift m j

variable {m : Mat 4 4} {ξ : V 3}

section
open SmoothBranching.Extensions
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {z : Z} {M : Z → Mat 4 4} {k : ℕ∞ω}
  (cdM : ContDiffAt ℝ k M z)
  (hM : TimeFrame (M z))
include cdM hM

lemma cd_phaseMat : ContDiffAt ℝ k (fun y => phaseMat (M y)) z := by
  have cd := (cd_metric cdM).matrix_inv (sliced hM).det_ne
  exact ((contDiffAt_matrix.mp cd 0 0).inv (sliced hM).inv_neg.ne).neg.smul cd

lemma cd_drift : ContDiffAt ℝ k (fun y => drift (M y)) z :=
  contDiffAt_pi.mpr fun i => contDiffAt_matrix.mp (cd_phaseMat cdM hM) 0 i.succ

lemma cd_speedForm : ContDiffAt ℝ k (fun y => speedForm (M y)) z :=
  contDiffAt_matrix.mpr fun i j =>
    (contDiffAt_matrix.mp (cd_phaseMat cdM hM) i.succ j.succ).add
      ((contDiffAt_pi.mp (cd_drift cdM hM) i).mul
        (contDiffAt_pi.mp (cd_drift cdM hM) j))

end

lemma lapseSq_pos (hm : TimeFrame m) : 0 < lapseSq m :=
  neg_pos.mpr (inv_neg''.mpr (sliced hm).inv_neg)

lemma phaseMat_symm (hm : TimeFrame m) : (phaseMat m).IsSymm :=
  (sliced hm).inv.isSymm.smul _

lemma speedForm_symm (hm : TimeFrame m) : (speedForm m).IsSymm := by
  ext i j
  exact congrArg₂ (· + ·) ((phaseMat_symm hm).apply i.succ j.succ) (mul_comm _ _)

lemma phaseMat_time (hm : TimeFrame m) : phaseMat m 0 0 = -1 := by
  change lapseSq m * _ = _
  rw [lapseSq, neg_mul, inv_mul_cancel₀ (sliced hm).inv_neg.ne]

lemma phi_drift (hm : TimeFrame m) (σ : Bool) (ξ : V 3) :
    phi m σ ξ - drift m ⬝ᵥ ξ = -(lapseSq m * raised m σ ξ 0) := by
  have hr : phaseMat m *ᵥ root m σ ξ = lapseSq m • raised m σ ξ :=
    Matrix.smul_mulVec ..
  have aux (A : Mat 4 4) (p : ℝ) :
      (A *ᵥ join p ξ) 0 = A 0 0 * p + sp (A 0) ⬝ᵥ ξ := by vring
  rw [← smul_eq_mul, ← Pi.smul_apply, ← hr, root_join, aux, phaseMat_time hm,
    drift, neg_one_mul, neg_add_rev, neg_neg]
  exact (sub_eq_add_neg ..).trans (add_comm ..)

lemma bil_phaseMat (hm : TimeFrame m) (p : ℝ) (ξ : V 3) :
    bil (phaseMat m) (join p ξ) (join p ξ) =
      bil (speedForm m) ξ ξ - (p - drift m ⬝ᵥ ξ)^2 := by
  have eq : (phaseMat m).col 0 = phaseMat m 0 :=
    funext fun i => (phaseMat_symm hm).apply 0 i
  have h :
      bil (phaseMat m) (join p ξ) (join p ξ) =
        bil (speedForm m) ξ ξ - (p - drift m ⬝ᵥ ξ)^2 +
        (phaseMat m 0 0 + 1) * p^2 +
        p * ((sp ((phaseMat m).col 0) - drift m) ⬝ᵥ ξ) := by
    unfold speedForm drift
    generalize phaseMat m = A
    vring
  rw [h, phaseMat_time hm, neg_add_cancel, zero_mul, add_zero, eq, drift,
    sub_self, zero_dotProduct, mul_zero, add_zero]

lemma speedForm_sq (hm : TimeFrame m) (hξ : ξ ≠ 0) (σ : Bool) :
    bil (speedForm m) ξ ξ = (phi m σ ξ - drift m ⬝ᵥ ξ)^2 := by
  rw [← sub_eq_zero, ← bil_phaseMat hm, ← root_join, bil, phaseMat,
    Matrix.smul_mulVec, dotProduct_smul, ← bil, null hm hξ, smul_zero]

lemma speedForm_pos (hm : TimeFrame m) (hξ : ξ ≠ 0) :
    0 < bil (speedForm m) ξ ξ := by
  rw [speedForm_sq hm hξ true, phi_drift hm]
  exact sq_pos_of_ne_zero (neg_ne_zero.mpr
    (mul_ne_zero (lapseSq_pos hm).ne' (raised_ne hm hξ)))

lemma phi_sqrt (hm : TimeFrame m) (hξ : ξ ≠ 0) (σ : Bool) :
    phi m σ ξ = drift m ⬝ᵥ ξ + phaseSign σ * Real.sqrt (bil (speedForm m) ξ ξ) := by
  rw [← sub_eq_iff_eq_add', speedForm_sq hm hξ σ, Real.sqrt_sq_eq_abs, phi_drift hm]
  cases σ
  · rw [abs_neg, abs_of_pos (mul_pos (lapseSq_pos hm) (raised_false_pos hm hξ))]
    exact (neg_one_mul _).symm
  · rw [abs_of_pos (neg_pos.mpr
      (mul_neg_of_pos_of_neg (lapseSq_pos hm) (raised_true_neg hm hξ)))]
    exact (one_mul _).symm

/-! ## Angular alignment -/

private lemma align (m : Mat 4 4) (σ : Bool) (hξ : ξ ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ oriented σ ξ = c • ξ ∧
      (∀ p, root m true (c • p) = c • root m σ p) ∧
      normal m true (c • ξ) = normal m σ ξ := by
  have he : eucl ξ = rad ξ := by simp only [eucl, rad, dotProduct, sq]
  have hr : 0 < (eucl ξ)⁻¹ := inv_pos.mpr (he.symm ▸ rad_pos_iff.mpr hξ)
  unfold oriented
  cases σ
  · refine ⟨-(eucl ξ)⁻¹, neg_ne_zero.mpr hr.ne', ?_, fun p => ?_, ?_⟩
    · rw [phaseSign]
      simp only [Bool.false_eq_true, ↓reduceIte, neg_div, one_div]
    · rw [neg_smul, ← Bool.not_false, root_reverse m false, root_scale _ _ _ hr.le, neg_smul]
    · rw [neg_smul, ← Bool.not_false, normal_reverse m false, normal_scale _ _ _ hr]
  · refine ⟨_, hr.ne', ?_, fun p => root_scale _ _ _ hr.le, normal_scale _ _ _ hr⟩
    exact congrArg (· • ξ) (one_div _)

lemma normal_oriented (m : Mat 4 4) (σ : Bool) (hξ : ξ ≠ 0) :
    normal m true (oriented σ ξ) = normal m σ ξ := by
  obtain ⟨_, -, e, -, h⟩ := align m σ hξ
  rwa [e]

lemma diff_root (hm : TimeFrame m) (σ : Bool) (hξ : ξ ≠ 0) :
    DifferentiableAt ℝ (root m σ) ξ :=
  (cd_root σ (k := 1) contDiffAt_const contDiffAt_id hm hξ).differentiableAt one_ne_zero

lemma root_self (hm : TimeFrame m) (σ : Bool) (hξ : ξ ≠ 0) :
    fderiv ℝ (root m σ) ξ ξ = root m σ ξ := by
  have hs (v : V 3) := (hasDerivAt_id (1:ℝ)).smul_const v
  have hh := (diff_root hm σ hξ).hasFDerivAt
  have hh' : HasFDerivAt (root m σ) (fderiv ℝ (root m σ) ξ)
      ((fun t => id t • ξ) (1:ℝ)) := by simpa only [id, one_smul] using hh
  have h := hh'.comp_hasDerivAt 1 (hs ξ)
  have h₂ := ((hasDerivAt_id (1:ℝ)).smul_const (root m σ ξ)).congr_of_eventuallyEq
    (f₁ := root m σ ∘ (fun t => id t • ξ))
    ((eventually_gt_nhds (zero_lt_one' ℝ)).mono fun _ hr => root_scale m σ ξ hr.le)
  simpa only [one_smul] using h.unique h₂

lemma root_oriented_fderiv (hm : TimeFrame m) (σ : Bool) (hξ : ξ ≠ 0) :
    fderiv ℝ (root m true) (oriented σ ξ) = fderiv ℝ (root m σ) ξ := by
  obtain ⟨c, hc, e, h, -⟩ := align m σ hξ
  have h₁ := (diff_root hm true (smul_ne_zero hc hξ)).hasFDerivAt.comp ξ
    ((hasFDerivAt_id ξ).const_smul c)
  rw [show root m true ∘ (c • ·) = c • root m σ from funext h] at h₁
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h₁
  rw [e]
  exact smul_right_injective _ hc (h₁.unique ((diff_root hm σ hξ).hasFDerivAt.const_smul c))

lemma align_zero (hm : TimeFrame m) {σ τ υ : Bool} {z : ℝ}
    {p q : ℝ → V 3} (dp : DifferentiableAt ℝ p z) (dq : DifferentiableAt ℝ q z)
    (hp : p z ≠ 0) (hq : q z ≠ 0) (hs : p z + q z ≠ 0)
    (ap : oriented σ (p z) = oriented υ (p z + q z))
    (aq : oriented τ (q z) = oriented υ (p z + q z)) :
    let f t := root m σ (p t) + root m τ (q t) - root m υ (p t + q t)
    f z = 0 ∧ HasDerivAt f 0 z := by
  have e₁ := (root_oriented_fderiv hm σ hp).symm
  have e₂ := (root_oriented_fderiv hm τ hq).symm
  rw [ap, root_oriented_fderiv hm _ hs] at e₁
  rw [aq, root_oriented_fderiv hm _ hs] at e₂
  constructor
  · dsimp only
    rw [← root_self hm σ hp, ← root_self hm τ hq, ← root_self hm υ hs, e₁, e₂,
      map_add, sub_self]
  · have h := (((diff_root hm σ hp).hasFDerivAt.comp_hasDerivAt z dp.hasDerivAt).add
      ((diff_root hm τ hq).hasFDerivAt.comp_hasDerivAt z dq.hasDerivAt)).sub
      ((diff_root hm υ hs).hasFDerivAt.comp_hasDerivAt z (dp.hasDerivAt.add dq.hasDerivAt))
    rw [e₁, e₂, map_add, sub_self] at h
    exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

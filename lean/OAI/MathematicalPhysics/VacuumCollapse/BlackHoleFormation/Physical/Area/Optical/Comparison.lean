module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorProjection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Optical.Optical
import Mathlib.Analysis.Matrix.Order
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Raychaudhuri and comparison
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Optical

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

/-!
## Linear algebra of a null screen

Projecting to two spacelike columns preserves pairings of vectors orthogonal to the null
direction, and preserves the trace of certain operators (including the tidal operator).
-/

section
open _root_.Matrix
open scoped SmoothBranching.FastInstances

public structure Frame (g : Mat 4 4) (k : V 4) (A : Mat 4 2) : Prop where
  lor : Lorentz g
  ne : k ≠ 0
  null : bil g k k = 0
  orth : ∀ i, bil g k (A.col i) = 0
  rank : (pull g A).det ≠ 0

namespace Frame

variable {g : Mat 4 4} {k x : V 4} {A : Mat 4 2} (h : Frame g k A)
include h

lemma perp (v : V 2) : bil g (A *ᵥ v) k = 0 :=
  perp_iff_col.mpr (fun i => by rw [h.lor.bil_comm, h.orth]) v

lemma proj_k : proj g A *ᵥ k = 0 := proj_zero_of_perp h.perp

lemma split (hx : bil g x k = 0) : ∃ r : ℝ, x = r • k + A *ᵥ proj g A *ᵥ x := by
  obtain ⟨n, hn⟩ := h.lor.exists_neg
  let L : ℝ × ℝ × V 2 →ₗ[ℝ] V 4 := {
    toFun := fun t => (t.1 • n + t.2.1 • k) + A *ᵥ t.2.2
    map_add' := by
      intros
      simp only [Prod.fst_add, Prod.snd_add, add_smul, mulVec_add]
      abel
    map_smul' := by
      intros
      simp [smul_add, mul_smul, mulVec_smul] }
  have van {a r : ℝ} {v : V 2} (hv : bil g (L (a, r, v)) k = 0) : a = 0 := by
    change bil g ((a • n + r • k) + A *ᵥ v) _ = _ at hv
    rw [bil_add_left, h.perp, add_zero, bil_add_left, bil_smul_left, bil_smul_left, h.null,
      mul_zero, add_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_right (h.lor.bil_ne hn h.null.le h.ne)
  have calcL (r : ℝ) (v : V 2) : L (0, r, v) = r • k + A *ᵥ v := by simp [L]
  have pr (r : ℝ) (v : V 2) : proj g A *ᵥ L (0, r, v) = v := by
    rw [calcL, mulVec_add, mulVec_smul, h.proj_k, smul_zero, zero_add, proj_mulVec_mulVec h.rank]
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, r, v⟩ he
    have : a = 0 := van (r := r) (v := v) (by rw [he, bil_zero_left])
    subst a
    have : v = 0 := by rw [← pr r v, he, mulVec_zero]
    subst v
    rw [calcL, mulVec_zero, add_zero] at he
    have := (smul_eq_zero.mp he).resolve_right h.ne
    subst r
    rfl
  obtain ⟨⟨a, r, v⟩, rfl⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [V])).mp inj x
  obtain rfl := van hx
  exact ⟨r, by rw [pr, calcL]⟩

public lemma parallel (hx : bil g x k = 0) (ha : ∀ i, bil g x (A.col i) = 0) :
    ∃ r : ℝ, x = r • k := by
  obtain ⟨r, hr⟩ := h.split hx
  refine ⟨r, ?_⟩
  rw [proj_zero_of_perp (perp_iff_col.mpr (fun i => by rw [h.lor.bil_comm, ha])),
      mulVec_zero, add_zero] at hr
  exact hr

public lemma psd : (pull g A).PosSemidef := by
  rw [posSemidef_iff_bil]
  refine ⟨h.lor.isSymm.pull _, fun v => ?_⟩
  rw [bil_pull]
  exact h.lor.perp_nonneg' h.null.le h.ne (by rw [h.lor.bil_comm, h.perp])

/-- Pair the columns of C by projecting to the screen first. -/
public lemma gram_identity {C : Mat 4 2} {B : Mat 2 2}
    (hc : ∀ i, bil g (C.col i) k = 0) (hs : B.IsSymm)
    (hb : ∀ i j, B i j = bil g (A.col i) (C.col j)) :
    pull g C = B * (pull g A)⁻¹ * B := by
  have e : B = Aᵀ * (g * C) := Matrix.ext fun i j => hb i j
  have d : B = Cᵀ * (g * A) := Matrix.ext fun i j => by
    rw [hs.apply j i, hb, h.lor.bil_comm]
    rfl
  have eq : B * (pull g A)⁻¹ * B = Cᵀ * (g * (A * (proj g A * C))) := by
    nth_rw 1 [d]
    rw [e, proj]
    simp only [Matrix.mul_assoc]
  rw [eq]
  ext i j
  rw [pull_apply]
  change bil g (C.col i) (C.col j) = bil g (C.col i) (A *ᵥ proj g A *ᵥ C.col j)
  obtain ⟨r, hr⟩ := h.split (hc j)
  nth_rw 1 [hr]
  rw [bil_add_right, bil_smul_right, hc, mul_zero, zero_add]

/-- Trace in a null screen. -/
lemma trace_eq {T : Mat 4 4} {R : Mat 2 2}
    (ho : ∀ x, bil g (T *ᵥ x) k = 0) (hz : T *ᵥ k = 0)
    (hr : ∀ i j, R i j = bil g (A.col i) (T *ᵥ A.col j)) :
    ((pull g A)⁻¹ * R).trace = T.trace := by
  let N := projPerp g A * T
  have hn : IsNilpotent N := by
    refine ⟨2, mat_ext_mulVec (fun x => ?_)⟩
    obtain ⟨r, hx⟩ := h.split (ho x)
    have : N *ᵥ x = r • k := by
      rw [show N = projPerp g A * T from rfl, ← mulVec_mulVec, projPerp_mulVec]
      exact sub_eq_iff_eq_add.mpr hx
    rw [pow_two, ← mulVec_mulVec, this, show N = projPerp g A * T from rfl, ← mulVec_mulVec,
      mulVec_smul, hz, smul_zero, mulVec_zero, zero_mulVec]
  have nt : N.trace = 0 :=
    isNilpotent_iff_eq_zero.mp (isNilpotent_trace_of_isNilpotent hn)
  dsimp only [N, projPerp] at nt
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, sub_eq_zero] at nt
  rw [nt, Matrix.mul_assoc, trace_mul_comm A, proj]
  rw [show R = Aᵀ * (g * (T * A)) from Matrix.ext hr]
  simp only [Matrix.mul_assoc]

end Frame

public lemma Frame.ricci [CurvatureAPI] {M : Mfd 4} {g : M → Mat 4 4} {p : M} {k : V 4}
    {A : Mat 4 2} {R : Mat 2 2} (h : Frame (g p) k A) (hg : M.IsMetricAt 2 g p)
    (hr : ∀ i j, R i j = bil (g p) (A.col i) (M.riemannOp g p k (A.col j) k)) :
    ((pull (g p) A)⁻¹ * R).trace = bil (M.ricci g p) k k := by
  obtain ⟨T, tx⟩ : ∃ T : Mat 4 4, ∀ x, T *ᵥ x = M.riemannOp g p k x k := by
    let L := IsLinearMap.mk' (fun x => M.riemannOp g p k x k) Mfd.riemannOp_linear2
    refine ⟨LinearMap.toMatrix' L, fun x => ?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hz : T *ᵥ k = 0 := by
    refine ext_bil_right h.lor.det_ne (fun u => ?_)
    rw [tx, M.bil_riemannOp, bil_zero_right]
    linarith only [hg.riemannApply_skew_right u k k k]
  have ho (x) : bil (g p) (T *ᵥ x) k = 0 := by
    rw [h.lor.bil_comm, tx, M.bil_riemannOp]
    linarith only [hg.riemannApply_skew_left k k x k]
  rw [h.trace_eq (R := R) ho hz (by intros; rw [tx, hr]), M.bil_ricci]
  simp only [← tx, mulVec_single_one]
  rfl

lemma trace_sq_le {S : Mat 2 2} (h : S.IsSymm) :
    S.trace ^ 2 / 2 ≤ (S * S).trace := by
  simp only [trace, Fin.sum_univ_two, diag_apply, mul_apply, h.apply 0 1]
  linarith only [sq_nonneg (S 0 0 - S 1 1), sq_nonneg (S 0 1)]

open scoped MatrixOrder in
public lemma trace_bound {W B : Mat 2 2} (hw : W.PosSemidef) (hb : B.IsSymm) :
    (W⁻¹ * B).trace ^ 2 / 2 ≤ (W⁻¹ * B * W⁻¹ * B).trace := by
  obtain ⟨X, hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hw.inv.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hx
  have s : (X * B * Xᵀ).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, hb.eq, transpose_transpose,
      Matrix.mul_assoc]
  rw [hx]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Xᵀ, trace_mul_comm Xᵀ]
  simpa only [Matrix.mul_assoc] using trace_sq_le s

end

/-!
## Optical tube differential calculus

Along a smooth map σ from a three-dimensional region ("tube") use straight lines for
covariant differentiation. Deduce commuting of derivatives from the two-parameter API
using planar restrictions.
-/

section
open _root_.Set _root_.Filter
open scoped _root_.Matrix Topology _root_.ContDiff SmoothBranching.FastInstances

variable {M : Mfd 4} {g : Lor M} {σ : ℝ × V 2 → M} {z : ℝ × V 2}

public abbrev D := ℝ × V 2
public abbrev e : D := (1, 0)

@[expose] public def step (z u : D) (t : ℝ) : D := z + t • u

@[simp] public lemma step_zero (z u : D) : step z u 0 = z := by simp [step]

public lemma step_e (z : D) (t : ℝ) : step z e t = (z.1 + t, z.2) := by
  ext <;> simp [step, e]

public lemma cd_step {k : ℕ∞ω} (z u : D) (t : ℝ) :
    CdAt line domain k (step z u) t := by
  rw [cdAt_iff_contDiffAt]
  exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)

public lemma tends_step (z u : D) : Tendsto (step z u) (𝓝 0) (𝓝 z) :=
  by simpa only [ContinuousAt, step_zero] using (cd_step (k := 1) z u 0).continuousAt

public lemma hasVel_col {c : ℝ → D} {u : D} {t : ℝ}
    (hσ : CdAt domain M 1 σ (c t)) (hc : HasDerivAt c u t) :
    HasVelAt M (σ ∘ c) (col σ (c t) u) t := by
  apply (hσ.hasJacAt le_rfl).comp_hasVelAt
  rwa [hasVelAt_iff_hasDerivAt, ContinuousLinearEquiv.symm_apply_apply]

public lemma deriv_step (z u : D) (t : ℝ) : HasDerivAt (step z u) u t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const u).const_add z

public lemma vel_step (hσ : CdAt domain M 1 σ z) (u : D) :
    vel M (σ ∘ step z u) 0 = col σ z u := by
  simpa only [step_zero] using
    (hasVel_col (σ := σ) (by rwa [step_zero]) (deriv_step z u 0)).vel

public lemma cd_col {k : ℕ∞ω} (hr : Reg M 2)
    (hσ : CdAt domain M (k + 1) σ z) (v : D) :
    CdAt domain (M.TM hr) k (fun y => ⟨σ y, col σ y v⟩) z := by
  let q (y : D) : Tangent domain := ⟨y, linChart domain v⟩
  have hq : CdAt domain (domain.TM (reg_linear domain)) k q z := by
    rw [cdAt_tangent_iff]
    refine ⟨(reg_linear domain (k := k)) z, fun p _ => ?_⟩
    rw [linChart_eq]
    simp only [Function.comp_def, Tangent.coord, q, jac_mulVec,
      ContinuousLinearEquiv.fderiv]
    exact cdAt_const
  have ht := CdAt.tangentMap (p := q z) hσ (reg_linear _) hr
  have h := ht.comp (M := domain) z hq
  exact h

@[expose] public def cov (g : Lor M) (σ : D → M) (z u : D) (X : D → V 4) : V 4 :=
  M.covAlong g.mat (σ ∘ step z u) (X ∘ step z u) 0

@[expose] public def Has (g : Lor M) (σ : D → M) (z u : D) (X : D → V 4)
    (w : V 4) : Prop :=
  M.HasCovAt g.mat (σ ∘ step z u) (X ∘ step z u) (col σ z u) w 0

@[expose] public def hess (g : Lor M) (σ : D → M) (z u v : D) : V 4 :=
  cov g σ z u (fun y => col σ y v)

variable {u v : D} {X Y : D → V 4} {r s : V 4}

section
variable [ConnectAPI]

lemma has_of_cd {X : D → V 4} {hr : Reg M 2} (hσ : CdAt domain M 1 σ z)
    (hc : CdAt line (M.TM hr) 1 ((fun y => (⟨σ y, X y⟩ : Tangent M)) ∘ step z u) 0) :
    Has g σ z u X (cov g σ z u X) := by
  unfold Has cov
  rw [← vel_step hσ]
  exact CdAt.hasCovAt hc g.mat

public lemma has_col (g : Lor M) (hr : Reg M 2) (hσ : CdAt domain M 2 σ z)
    (u v : D) : Has g σ z u (fun y => col σ y v) (hess g σ z u v) := by
  refine has_of_cd (hr := hr) (hσ.of_le (by decide)) ?_
  apply CdAt.comp _ _ (cd_step ..)
  rw [step_zero]
  exact cd_col hr hσ _

public lemma Has.bil_deriv (hx : Has g σ z u X r) (hy : Has g σ z u Y s)
    (hg : M.IsMetricAt 1 g.mat (σ z)) :
    HasDerivAt ((fun y => bil (g.mat (σ y)) (X y) (Y y)) ∘ step z u)
      (bil (g.mat (σ z)) r (Y z) + bil (g.mat (σ z)) (X z) s) 0 := by
  have d := ConnectAPI.hasDeriv_bil hx hy (by rwa [Function.comp_apply, step_zero])
  simpa only [Function.comp_def, step_zero, hasDerivWithinAt_univ] using d

public lemma Has.of_orth (hx : Has g σ z u X r) (hy : Has g σ z u Y s)
    (hg : M.IsMetricAt 1 g.mat (σ z))
    (ho : ∀ᶠ y in 𝓝 z, bil (g.mat (σ y)) (X y) (Y y) = 0) :
    bil (g.mat (σ z)) r (Y z) + bil (g.mat (σ z)) (X z) s = 0 :=
  (hx.bil_deriv hy hg).unique
    ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ((tends_step z u).eventually ho))

end

lemma cov_congr {X Y : ℝ → V 4} {c : ℝ → M} {t : ℝ} (hc : X =ᶠ[𝓝 t] Y) :
    M.covAlong g.mat c X t = M.covAlong g.mat c Y t := by
  unfold Mfd.covAlong
  rw [hc.eq_of_nhds, EventuallyEq.deriv_eq]
  filter_upwards [hc] with t ht
  rw [ht]

public lemma hess_self (g : Lor M) (hr : Reg M 2)
    (hσ : CdAt domain M 2 σ z) (u : D) :
    hess g σ z u u = M.accel g.mat (σ ∘ step z u) 0 := by
  apply cov_congr
  filter_upwards [(tends_step z u).eventually
    (hσ.eventually (reg_linear _) hr (by decide))] with t ht
  exact (hasVel_col (ht.of_le (by decide)) (deriv_step ..)).vel.symm

def rect (z u v : D) (p : ℝ × ℝ) : D := step (step z u p.1) v p.2

lemma rect_left (t s : ℝ) : rect z u v (t, s) = step (step z v s) u t :=
  add_right_comm ..

lemma rect_right (t s : ℝ) : rect z u v (t, s) = step (step z u t) v s := rfl

lemma rect_zero (z u v : D) : rect z u v (0, 0) = z := by
  simp only [rect_right, step_zero]

lemma cd_rect {k : ℕ∞ω} (z u v : D) :
    CdAt (line ×ᵐ line) domain k (rect z u v) (0, 0) := by
  rw [cdAt_iff_contDiffAt]
  exact (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)).add
    (contDiffAt_snd.smul contDiffAt_const)

lemma vel₁ (v : D) (s : ℝ) (hc : CdAt domain M 1 σ (step z v s)) :
    M.vel₁ (σ ∘ rect z u v) (0, s) = col σ (step z v s) u := by
  simpa only [Mfd.vel₁, Function.comp_def, rect_left] using vel_step hc u

lemma vel₂ (u : D) (t : ℝ) (hc : CdAt domain M 1 σ (step z u t)) :
    M.vel₂ (σ ∘ rect z u v) (t, 0) = col σ (step z u t) v := vel_step hc v

public lemma hess_comm [VariationAPI] (hr : Reg M 2)
    (hσ : CdAt domain M 2 σ z) (hg : M.IsMetricAt 1 g.mat (σ z)) (u v : D) :
    hess g σ z u v = hess g σ z v u := by
  have hc : CdAt (line ×ᵐ line) M 2 (σ ∘ rect z u v) (0, 0) :=
    CdAt.comp _ (by rwa [rect_zero]) (cd_rect ..)
  have h := hc.torsion hr (g := g.mat) (by rwa [Function.comp_apply, rect_zero])
  have ev := hσ.eventually (reg_linear _) hr (by decide)
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [Mfd.cov₁, Function.comp_def, rect_right, step_zero]
    apply cov_congr
    filter_upwards [(tends_step z u).eventually ev] with t ht
    exact (vel₂ u t (ht.of_le (by decide))).symm
  · simp only [Mfd.cov₂, Function.comp_def, rect_right, step_zero]
    apply cov_congr
    filter_upwards [(tends_step z v).eventually ev] with t ht
    exact vel₁ v t (ht.of_le (by decide))

variable [VariationAPI]

lemma comm_core {hr : Reg M 2}
    (hc : CdAt domain (M.TM hr) 2 (fun y => ⟨σ y, X y⟩) z)
    (hg : ∀ᶠ y in 𝓝 z, M.IsMetricAt 2 g.mat (σ y)) (u v : D) :
    cov g σ z u (fun y => cov g σ y v X) - cov g σ z v (fun y => cov g σ y u X) =
        M.riemannOp g.mat (σ z) (X z) (col σ z u) (col σ z v) ∧
    CdAt line (M.TM hr) 1
      ((fun y => (⟨σ y, cov g σ y v X⟩ : Tangent M)) ∘ step z u) 0 := by
  let F := σ ∘ rect z u v
  let A := X ∘ rect z u v
  have hp : CdAt (line ×ᵐ line) (M.TM hr) 2 (fun p => ⟨F p, A p⟩) (0, 0) := by
    refine CdAt.comp (N := domain) (P := M.TM hr)
      (g := fun y => (⟨σ y, X y⟩ : Tangent M)) _ ?_ (cd_rect ..)
    rwa [rect_zero]
  have hm : ∀ᶠ p in 𝓝 (0, 0), M.IsMetricAt 2 g.mat (F p) := by
    have t := (cd_rect (k := 1) z u v).continuousAt.tendsto
    rw [rect_zero] at t
    exact t.eventually hg
  constructor
  · have h := hp.cov_comm hm
    have hs : CdAt domain M 1 σ z := hc.tangentBase.of_le (by decide)
    have m₁ : M.vel₁ F (0, 0) = col σ z u := by
      rw [vel₁, step_zero]
      rwa [step_zero]
    have m₂ : M.vel₂ F (0, 0) = col σ z v := by
      rw [vel₂, step_zero]
      rwa [step_zero]
    rw [m₁, m₂] at h
    have hz : (fun t => M.cov₁ g.mat F A (0, t)) = fun t => cov g σ (step z v t) u X := by
      simp only [Mfd.cov₁, F, A, Function.comp_def, rect_left, cov]
    unfold Mfd.cov₂ at h
    dsimp only at h
    rw [hz] at h
    simpa only [Mfd.cov₁, F, A, Function.comp_def, rect_right, step_zero, cov] using h
  · have h := hp.cd_cov₂ (k := 1) hm
    have ax : CdAt line (line ×ᵐ line) 1 (fun t => (t, 0)) 0 := by
      rw [cdAt_iff_contDiffAt]
      exact contDiffAt_id.prodMk contDiffAt_const
    simpa only [Mfd.cov₂, F, A, Function.comp_def, rect_right, step_zero, cov] using
      h.comp (M := line) (N := line ×ᵐ line) (f := fun t => (t, 0)) 0 ax

public lemma comm [ConnectAPI] (hr : Reg M 2)
    (hσ : CdAt domain M 3 σ z)
    (hg : ∀ᶠ y in 𝓝 z, M.IsMetricAt 2 g.mat (σ y)) (u v w : D) :
    ∃ r s, Has g σ z u (fun y => hess g σ y v w) r ∧
      Has g σ z v (fun y => hess g σ y u w) s ∧
      r - s = M.riemannOp g.mat (σ z) (col σ z w) (col σ z u) (col σ z v) := by
  have h := comm_core (cd_col (k := 2) hr hσ w) hg
  exact ⟨_, _, has_of_cd (hσ.of_le (by decide)) (h u v).2,
    has_of_cd (hσ.of_le (by decide)) (h v u).2, (h u v).1⟩

end

/-!
## Raychaudhuri inequality

On a regular tube with radical time direction. The parameter need not be affine; its
inaffinity is continuous along each ray.
-/

section
open _root_.Set _root_.Filter
open scoped _root_.Matrix Topology _root_.ContDiff Matrix.Norms.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances

section
variable {M : Mfd 4} (g : Lor M) (U : Set M) (σ : D → M)

public structure Null (z : D) : Prop where
  rg : g.Regular 2 U
  mem : σ z ∈ U
  cd : CdAt domain M 2 σ z
  null : ∀ᶠ y in 𝓝 z, bil (g.mat (σ y)) (ray σ y) (ray σ y) = 0

public structure Tube (z : D) : Prop extends Null g U σ z where
  rad : ∀ᶠ y in 𝓝 z, Radical g σ y

public structure Full (z : D) : Prop extends Tube g U σ z where
  smooth : CdAt domain M 3 σ z
  rank : 0 < (gram g σ z).det
  vac : M.ricci g.mat (σ z) = 0

@[expose] public def pairing (z u v : D) : ℝ :=
  bil (g.mat (σ z)) (col σ z u) (col σ z v)

/-- Null second form, χ(u, v) = g(u, ∇ᵥ k). -/
@[expose] public def second (z u v : D) : ℝ :=
  bil (g.mat (σ z)) (col σ z u) (hess g σ z v e)

@[expose] public def spatial (i : Fin 2) : D := (0, Pi.single i 1)

@[expose] public def cols (z : D) : Mat 4 2 :=
  .of fun a i => col σ z (spatial i) a

@[expose] public def chi (z : D) : Mat 2 2 :=
  .of fun i j => second g σ z (spatial i) (spatial j)

@[expose] public def expansion (z : D) : ℝ :=
  ((gram g σ z)⁻¹ * chi g σ z).trace

@[expose] public def kappa (z : D) : ℝ :=
  Classical.epsilon (fun r : ℝ => hess g σ z e e = r • ray σ z)

public lemma gram_eq (z : D) : gram g σ z = pull (g.mat (σ z)) (cols σ z) :=
  Matrix.ext fun i j => (pull_apply (g.mat _) (cols σ z) i j).symm

end

lemma time_deriv {f : D → ℝ} {d : ℝ} {z : D}
    (h : HasDerivAt (f ∘ step z e) d 0) :
    HasDerivAt (fun t => f (t, z.2)) d z.1 := by
  have h' : HasDerivAt (f ∘ step z e) d (z.1 - z.1) := by rwa [sub_self]
  simpa [Function.comp_def, step_e] using
    h'.comp z.1 (h := fun t => t - z.1) ((hasDerivAt_id' z.1).sub_const z.1)

variable {M : Mfd 4} {g : Lor M} {U : Set M} {σ : D → M} {z : D}

namespace Null

variable (h : Null g U σ z)
include h

public lemma lor : Lorentz (g.mat (σ z)) := (h.rg.good _ h.mem).toLorentz

lemma met : M.IsMetricAt 1 g.mat (σ z) :=
  (h.rg.isMetricAt h.mem).of_le (by decide)

lemma sym [VariationAPI] (u v : D) : hess g σ z u v = hess g σ z v u :=
  hess_comm h.rg.reg₂ h.cd h.met u v

variable [ConnectAPI]

lemma has (u v : D) : Has g σ z u (fun y => col σ y v) (hess g σ z u v) :=
  has_col g h.rg.reg₂ h.cd u v

lemma Dk_orth (u : D) : bil (g.mat (σ z)) (hess g σ z u e) (col σ z e) = 0 := by
  have d := (h.has u e).of_orth (h.has u e) h.met h.null
  rw [h.lor.bil_comm (col σ z e)] at d
  linarith only [d]

lemma second_e (u : D) : second g σ z e u = 0 := by
  rw [second, h.lor.bil_comm, h.Dk_orth]

variable [VariationAPI]

lemma pairing_d (u v : D) : HasDerivAt (fun t => pairing g σ (t, z.2) u v)
    (second g σ z v u + second g σ z u v) z.1 := by
  refine time_deriv (f := fun y => pairing g σ y u v) ?_
  unfold second
  rw [h.sym u, h.sym v, h.lor.bil_comm]
  exact (h.has e u).bil_deriv (h.has e v) h.met

public lemma pairing_e (u : D) (ha : hess g σ z e e = 0) :
    HasDerivAt (fun t => pairing g σ (t, z.2) e u) 0 z.1 := by
  have d := h.pairing_d e u
  rwa [h.second_e, second, ha, bil_zero_right, add_zero] at d

public lemma pairing_self (u : D) :
    HasDerivAt (fun t => pairing g σ (t, z.2) u u) (2 * second g σ z u u) z.1 :=
  by rw [two_mul]; exact h.pairing_d u u

end Null

namespace Tube

variable (h : Tube g U σ z)
include h

public lemma ne : ray σ z ≠ 0 := h.rad.self_of_nhds.1

public lemma orth (v : D) : bil (g.mat (σ z)) (col σ z e) (col σ z v) = 0 :=
  h.rad.self_of_nhds.2 v

public lemma eventually : ∀ᶠ y in 𝓝 z, Tube g U σ y := by
  filter_upwards [h.cd.eventually (reg_linear _) h.rg.reg₂ (by decide),
    h.cd.continuousAt.eventually (h.rg.isOpen.eventually_mem h.mem),
    h.null.eventually_nhds, h.rad.eventually_nhds] with y hy hm hn hr
  exact ⟨⟨h.rg, hm, hy, hn⟩, hr⟩

variable [ConnectAPI]

public lemma second_eq (u v : D) :
    second g σ z u v = -bil (g.mat (σ z)) (col σ z e) (hess g σ z v u) := by
  rw [second, h.lor.bil_comm, eq_neg_iff_add_eq_zero]
  have a := (h.has v e).of_orth (h.has v u) h.met (h.rad.mono (fun _ hy => hy.2 u))
  exact a

variable [VariationAPI]

lemma second_comm (u v : D) : second g σ z u v = second g σ z v u := by
  rw [h.second_eq, h.second_eq, h.sym]

lemma chi_sym : (chi g σ z).IsSymm :=
  Matrix.ext fun i j => h.second_comm (spatial j) (spatial i)

lemma accel_orth (u : D) : bil (g.mat (σ z)) (col σ z u) (hess g σ z e e) = 0 :=
  (h.second_comm u e).trans (h.second_e u)

end Tube

lemma matrix_d {f : ℝ → Mat 2 2} {t : ℝ} {Y : Mat 2 2}
    (h : ∀ i j, HasDerivAt (fun s => f s i j) (Y i j) t) :
    HasDerivAt f Y t := by
  have d : HasDerivAt (fun s i j => f s i j) (fun i j => Y i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  exact d

variable [ConnectAPI] [VariationAPI]

public lemma Tube.gram_d (h : Tube g U σ z) :
    HasDerivAt (fun t => gram g σ (t, z.2)) ((2 : ℝ) • chi g σ z) z.1 := by
  refine matrix_d (fun i j => ?_)
  change HasDerivAt (fun t => pairing g σ (t, z.2) (spatial i) (spatial j))
    (2 * second g σ z (spatial i) (spatial j)) z.1
  have d := h.pairing_d (spatial i) (spatial j)
  rwa [h.second_comm (spatial j), ← two_mul] at d

namespace Full

variable (h : Full g U σ z)
include h

omit [ConnectAPI] [VariationAPI] in
lemma frame : Frame (g.mat (σ z)) (col σ z e) (cols σ z) where
  lor := h.lor
  ne := h.ne
  null := h.orth e
  orth i := h.orth (spatial i)
  rank := by rw [← gram_eq]; exact h.rank.ne'

lemma accel : hess g σ z e e = kappa g σ z • col σ z e := by
  refine Classical.epsilon_spec (p := fun r : ℝ => hess g σ z e e = r • ray σ z) ?_
  refine h.frame.parallel (h.Dk_orth e) (fun i => ?_)
  rw [h.lor.bil_comm]
  exact h.accel_orth (spatial i)

public lemma kappa_eq_zero (ha : hess g σ z e e = 0) : kappa g σ z = 0 := by
  rw [h.accel] at ha
  exact (smul_eq_zero.mp ha).resolve_right h.ne

lemma comm (v : D) :
    ∃ r s, Has g σ z v (fun y => hess g σ y e e) r ∧
      Has g σ z e (fun y => hess g σ y v e) s ∧
      r - s = M.riemannOp g.mat (σ z) (col σ z e) (col σ z v) (col σ z e) := by
  apply Optical.comm h.rg.reg₂ h.smooth
  exact h.eventually.mono fun _ hy => hy.rg.isMetricAt hy.mem

lemma second_d (u v : D) : HasDerivAt (fun t => second g σ (t, z.2) u v)
    (bil (g.mat (σ z)) (hess g σ z u e) (hess g σ z v e) +
      kappa g σ z * second g σ z u v -
      bil (g.mat (σ z)) (col σ z u)
        (M.riemannOp g.mat (σ z) (col σ z e) (col σ z v) (col σ z e))) z.1 := by
  obtain ⟨r, s, hr, hs, he⟩ := h.comm v
  -- g(u, Dᵥ Dₜ k) = -g(Dᵥ u, Dₜ k) = κ χ(u, v).
  have eq : kappa g σ z * second g σ z u v = bil (g.mat (σ z)) (col σ z u) r := by
    have a := (h.has v u).of_orth hr h.met (h.eventually.mono (fun _ hy => hy.accel_orth u))
    rw [h.accel, bil_smul_right, h.lor.bil_comm (hess g σ z v u)] at a
    rw [h.second_eq, mul_neg]
    exact (neg_eq_of_add_eq_zero_right a)
  rw [eq, ← he, bil_sub_right, add_sub_assoc, sub_sub_cancel, h.sym u]
  refine time_deriv (f := fun y => second g σ y u v) ?_
  exact (h.has e u).bil_deriv hs h.met

lemma chi_d [CurvatureAPI] : ∃ R : Mat 2 2, ((gram g σ z)⁻¹ * R).trace = 0 ∧
    HasDerivAt (fun t => chi g σ (t, z.2))
      (chi g σ z * (gram g σ z)⁻¹ * chi g σ z + kappa g σ z • chi g σ z - R) z.1 := by
  let R : Mat 2 2 := .of fun i j => bil (g.mat (σ z)) (col σ z (spatial i))
    (M.riemannOp g.mat (σ z) (col σ z e) (col σ z (spatial j)) (col σ z e))
  refine ⟨R, ?_, ?_⟩
  · rw [gram_eq, h.frame.ricci (h.rg.isMetricAt h.mem) (R := R) (by intros; rfl),
        h.vac, zero_bil]
  · let C : Mat 4 2 := .of fun a i => hess g σ z (spatial i) e a
    have hc : ∀ i, bil (g.mat (σ z)) (C.col i) (col σ z e) = 0 :=
      fun i => h.Dk_orth (spatial i)
    rw [gram_eq, ← h.frame.gram_identity hc h.chi_sym (by intros; rfl)]
    refine matrix_d (fun i j => ?_)
    rw [Matrix.sub_apply, Matrix.add_apply, pull_apply]
    exact h.second_d (spatial i) (spatial j)

end Full

omit [ConnectAPI] [VariationAPI] in
lemma trace_d {f : ℝ → Mat 2 2} {t : ℝ} {Y : Mat 2 2} (h : HasDerivAt f Y t) :
    HasDerivAt (fun s => (f s).trace) Y.trace t :=
  by
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
    exact HasDerivAt.add (h.matrix_elem 0 0) (h.matrix_elem 1 1)

omit [ConnectAPI] [VariationAPI] in
lemma trace_alg (X B R : Mat 2 2) (r : ℝ) (hr : (X * R).trace = 0) :
    (-(X * ((2 : ℝ) • B) * X) * B + X * (B * X * B + r • B - R)).trace =
      r * (X * B).trace - (X * B * X * B).trace := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_assoc, hr]
  ring

namespace Full

variable (h : Full g U σ z)
include h

public lemma raychaudhuri [CurvatureAPI] : ∃ d, HasDerivAt (fun t => expansion g σ (t, z.2)) d z.1 ∧
    d ≤ kappa g σ z * expansion g σ z - expansion g σ z ^ 2 / 2 := by
  obtain ⟨R, hR, d⟩ := h.chi_d
  have d' := trace_d ((h.gram_d.matrix_inv h.rank.ne').matrix_mul d)
  rw [trace_alg _ _ _ _ hR] at d'
  have hp : (gram g σ z).PosSemidef := by rw [gram_eq]; exact h.frame.psd
  exact ⟨_, d', sub_le_sub_left (trace_bound hp h.chi_sym) _⟩

public lemma det_d :
    HasDerivAt (fun t => (gram g σ (t, z.2)).det)
      ((gram g σ z).det * (2 * expansion g σ z)) z.1 := by
  have d := (differentiable_det _).hasFDerivAt.comp_hasDerivAt _ h.gram_d
  change HasDerivAt _ ((fderiv ℝ Matrix.det (gram g σ z)) _) _ at d
  rw [fderiv_det_apply_of_ne_zero h.rank.ne', Matrix.mul_smul, Matrix.trace_smul] at d
  exact d

end Full

omit [ConnectAPI] [VariationAPI] in
lemma Has.coord_cont {X : D → V 4} {r : V 4} (hx : Has g σ z e X r) (i : Fin 4) :
    ContinuousAt (fun t =>
      (jac M (flat 4) (M.chart (σ z)) (σ (t, z.2)) *ᵥ X (t, z.2)) i) z.1 := by
  apply (continuous_apply i).continuousAt.comp
  unfold Has at hx
  have d := (hasDerivWithinAt_univ.mp hx.hasDeriv).continuousAt
  simp only [Function.comp_apply, step_zero] at d
  have t : Tendsto (fun t => t - z.1) (𝓝 z.1) (𝓝 0) := by
    simpa using! ((continuous_id.sub continuous_const).tendsto z.1 :
      Tendsto (fun t => t - z.1) _ _)
  simpa [ContinuousAt, Function.comp_def, step_e] using! d.tendsto.comp t

public lemma kappa_continuousOn {I : Set ℝ} {a : V 2}
    (hf : ∀ t ∈ I, Full g U σ (t, a)) :
    ContinuousOn (fun t => kappa g σ (t, a)) I := by
  intro t ht
  have h := hf t ht
  obtain ⟨i, hi⟩ : ∃ i, col σ (t, a) e i ≠ 0 := by
    by_contra! all
    exact h.ne (funext all)
  let L (s : ℝ) := jac M (flat 4) (M.chart (σ (t, a))) (σ (s, a))
  let K s := (L s *ᵥ col σ (s, a) e) i
  let B s := (L s *ᵥ hess g σ (s, a) e e) i
  have kc : ContinuousAt K t := (h.has e e).coord_cont i
  have kn : K t ≠ 0 := by simpa only [K, L, jac_chart, Matrix.one_mulVec]
  obtain ⟨r, s, hr, -⟩ := h.comm e
  have bc : ContinuousAt B t := hr.coord_cont i
  have eq (s) (hs : s ∈ I) (hn : K s ≠ 0) : kappa g σ (s, a) = B s / K s := by
    rw [eq_div_iff hn]
    unfold B
    rw [(hf s hs).accel, Matrix.mulVec_smul]
    rfl
  refine (bc.div kc kn).continuousWithinAt.congr_of_eventuallyEq ?_ (eq t ht kn)
  filter_upwards [self_mem_nhdsWithin, (kc.eventually_ne kn).filter_mono nhdsWithin_le_nhds]
    using eq

end

/-!
## Optical comparison

* Regular null tubes on a half line (affine parameter) have nonnegative expansion
  in vacuum. Thus section area element does not decrease.
* In an arbitrary parametrization, on a finite segment, growth of area element
  implies strict positivity of initial expansion.
-/

open _root_.Set _root_.Filter
open scoped _root_.Matrix Topology _root_.ContDiff Matrix.Norms.Elementwise
sb_fix_matrix

section Real

variable {f : ℝ → ℝ} {a b : ℝ}

public lemma decreasing (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ d ≤ 0) :
    f b ≤ f a := by
  have h : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_, h, _⟩ := hd t ht
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_, h, e⟩ := hd t ht
      rwa [h.deriv]
  exact h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

public lemma propagate (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ C, ∀ᶠ s in 𝓝[>] t, 0 < f s →
      ∃ d, HasDerivAt f d s ∧ d ≤ C * f s)
    (ha : f a ≤ 0) : f b ≤ 0 := by
  let K := Icc a b ∩ f ⁻¹' Iic 0
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t, ⟨⟨ht, hb⟩, ht0⟩, hm⟩ := hK.exists_isMaxOn
    ⟨a, left_mem_Icc.mpr hab, ha⟩ continuousOn_id
  change f t ≤ 0 at ht0
  obtain rfl | hb := hb.eq_or_lt
  · exact ht0
  obtain ⟨C, hC⟩ := hd t ⟨ht, hb⟩
  obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (inter_mem (Ioc_mem_nhdsGT hb) hC)
  change t < u at hu
  have hub := (h (right_mem_Ioc.mpr hu)).1.2
  have sub := Icc_subset_Icc ht hub
  have pos {s} (hs : s ∈ Ioc t u) : 0 < f s :=
    lt_of_not_ge fun hn => hs.1.not_ge (hm ⟨sub ⟨hs.1.le, hs.2⟩, hn⟩)
  have e : Real.exp (-C * u) * f u ≤ Real.exp (-C * t) * f t := by
    apply decreasing (f := fun s => Real.exp (-C * s) * f s) hu.le
    · exact (continuousOn_const.mul continuousOn_id).rexp.mul (hc.mono sub)
    intro s hs
    have hs' : s ∈ Ioc t u := ⟨hs.1, hs.2.le⟩
    obtain ⟨d, hd', he⟩ := (h hs').2 (pos hs')
    refine ⟨_, (((hasDerivAt_id' s).const_mul (-C)).exp).mul hd', ?_⟩
    linarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos (-C * s)).le]
  have up : 0 < Real.exp (-C * u) * f u :=
    mul_pos (Real.exp_pos _) (pos (right_mem_Ioc.mpr hu))
  exact (up.not_ge (e.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ht0))).elim

lemma focus
    (h : ∀ t, a ≤ t → ∃ d, HasDerivAt f d t ∧ d ≤ -(f t ^ 2 / 2)) :
    0 ≤ f a := by
  have cutoff (b : ℝ) (hb : a < b) : 0 ≤ 2 + (b - a) * f a := by
    let w t := (b - t) * (2 + (b - t) * f t)
    have d (t) (ht : a ≤ t) : ∃ r, HasDerivAt w r t ∧ r ≤ 0 := by
      obtain ⟨r, dr, hr⟩ := h t ht
      have db := (hasDerivAt_id' t).const_sub b
      refine ⟨_, db.mul ((db.mul dr).const_add 2), ?_⟩
      linarith only [sq_nonneg (2 + (b - t) * f t),
        mul_le_mul_of_nonneg_left hr (sq_nonneg (b - t))]
    have e : w b ≤ w a := by
      refine decreasing hb.le ?_ (fun t ht => d t ht.1.le)
      intro t ht
      obtain ⟨_, hd, _⟩ := d t ht.1
      exact hd.continuousAt.continuousWithinAt
    rw [show w b = 0 by simp [w]] at e
    exact nonneg_of_mul_nonneg_right e (sub_pos.mpr hb)
  by_contra! neg
  have z := cutoff (a - 3 / f a)
    (by linarith [div_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 3) neg])
  rw [sub_sub_cancel_left, neg_mul, div_mul_cancel₀ _ neg.ne] at z
  linarith

end Real

variable [ConnectAPI] [VariationAPI] [CurvatureAPI]
  {M : Mfd 4} {g : Lor M} {U : Set M} {σ : D → M} {a b : ℝ} {v : V 2}

/-- Affinely parametrized half tube. Degeneracy allowed at the initial time. -/
public lemma half (hab : a ≤ b) (ha : Tube g U σ (a, v))
    (h : ∀ t, a < t → Full g U σ (t, v) ∧ hess g σ (t, v) e e = 0) :
    (gram g σ (a, v)).det ≤ (gram g σ (b, v)).det := by
  rw [← neg_le_neg_iff]
  apply decreasing (f := fun t => -(gram g σ (t, v)).det) hab
  · intro t ht
    have tube : Tube g U σ (t, v) :=
      ht.1.eq_or_lt.elim (fun he => he ▸ ha) (fun he => (h t he).1.toTube)
    have c : Continuous (fun A : Mat 2 2 => A.det) := continuous_id.matrix_det
    exact (c.continuousAt.comp tube.gram_d.continuousAt).neg.continuousWithinAt
  intro t ht
  have ex : 0 ≤ expansion g σ (t, v) := by
    apply focus (f := fun s => expansion g σ (s, v))
    intro s hs
    obtain ⟨hs, he⟩ := h s (ht.1.trans_le hs)
    obtain ⟨r, dr, hr⟩ := hs.raychaudhuri
    rw [hs.kappa_eq_zero he, zero_mul, zero_sub] at hr
    exact ⟨r, dr, hr⟩
  have ft := (h t ht.1).1
  exact ⟨_, ft.det_d.neg,
    neg_nonpos.mpr (mul_nonneg ft.rank.le (mul_nonneg (by norm_num) ex))⟩

lemma finite_growth (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, Full g U σ (t, v))
    (hg : (gram g σ (a, v)).det < (gram g σ (b, v)).det) :
    0 < expansion g σ (a, v) := by
  by_contra! ha
  apply hg.not_ge
  apply decreasing (f := fun t => (gram g σ (t, v)).det) hab
  · exact fun t ht => (hf t ht).det_d.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (kappa_continuousOn hf)
  intro t ht
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2.le
  have ex : expansion g σ (t, v) ≤ 0 := by
    refine propagate (f := fun s => expansion g σ (s, v)) ht.1.le ?_ ?_ ha
    · intro s hs
      obtain ⟨_, d, _⟩ := (hf s (sub hs)).raychaudhuri
      exact d.continuousAt.continuousWithinAt
    intro s hs
    refine ⟨C, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hs.2] with u hu pos
    have mem := sub (show u ∈ Icc a t from ⟨hs.1.trans hu.1.le, hu.2⟩)
    obtain ⟨r, d, h⟩ := (hf u mem).raychaudhuri
    refine ⟨_, d, h.trans ((sub_le_self _ (by positivity)).trans ?_)⟩
    exact mul_le_mul_of_nonneg_right (hC ⟨u, mem, rfl⟩) pos.le
  have h := hf t (Ioo_subset_Icc_self ht)
  exact ⟨_, h.det_d, mul_nonpos_of_nonneg_of_nonpos h.rank.le
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ex)⟩

public theorem makeAPI : API where
  growth := by
    intro M g U σ a b hab hr hf ha hb
    have full (t) (ht : t ∈ Icc a b) : Full g U σ (t, 0) := by
      obtain ⟨m, v, c, r, d⟩ := hf t ht
      exact ⟨⟨⟨hr, m, c.of_le (by decide), r.mono (fun _ h => h.2 e)⟩, r⟩, c, d, v⟩
    have pos := finite_growth hab.le full (by rwa [ha, Matrix.det_one])
    rw [expansion, ha, inv_one, Matrix.one_mul] at pos
    rw [← neg_pos, ← Finset.sum_neg_distrib]
    refine pos.trans_eq (Finset.sum_congr rfl ?_)
    intro i _
    have f := full a (left_mem_Icc.mpr hab.le)
    change second g σ (a, 0) (spatial i) (spatial i) = _
    rw [f.second_eq, hess_self g hr.reg₂ f.cd]
    have eq : step (a, 0) (spatial i) = fun s => (a, (Pi.single i s : V 2)) := by
      ext <;> simp [step, spatial, Pi.single_apply]
    rw [eq]
    rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Optical

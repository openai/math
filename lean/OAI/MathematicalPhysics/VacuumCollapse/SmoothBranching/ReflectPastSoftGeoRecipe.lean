module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Algebra of the canonical lift

Local branches and the wall-adapted coframe for the canonical lift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ADS.Soft.Geo
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action

namespace Recipe
open SmoothBranching.Extensions
open scoped PolyFamily VRing

/-! ## Strain -/

local notation "MM" => Mat 4 4

lemma biasMat_zero (P : MM) : biasMat P 0 = 0 := by simp [biasMat]

lemma relax_zero (P : MM) : relax P 0 = ESU.eta := by simp [relax, biasMat_zero]

lemma cd_biasMat {k : ℕ∞ω} : ContDiff ℝ k (fun x : MM × MM => biasMat x.1 x.2) :=
  ((contDiff_snd.add (contDiff_snd.matrix_mul contDiff_fst)).sub
    (contDiff_fst.matrix_mul contDiff_snd)).const_smul _

lemma cd_relax {k : ℕ∞ω} : ContDiff ℝ k (fun x : MM × MM => relax x.1 x.2) :=
  (contDiff_const.add contDiff_snd).add
    ((cd_biasMat.matrix_transpose.matrix_mul contDiff_const).matrix_mul cd_biasMat)

set_option backward.isDefEq.respectTransparency.types false in
private lemma deriv_relax (P : MM) :
    HasFDerivAt (fun x : MM × MM => (x.1, relax x.1 x.2))
      (ContinuousLinearEquiv.refl ℝ _).toContinuousLinearMap (P, 0) := by
  let f (x : MM × MM) := ((biasMat x.1 x.2)ᵀ * ESU.eta, biasMat x.1 x.2)
  have hf : ContDiff ℝ 1 f :=
    (cd_biasMat.matrix_transpose.matrix_mul contDiff_const).prodMk cd_biasMat
  have hd : HasFDerivAt (fun x : MM × MM => x.1 * x.2) (0 : _ →L[ℝ] MM) (f (P, 0)) := by
    refine (isBoundedBilinearMap_matrix_mul.hasFDerivAt _).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun y => ?_
    simp [IsBoundedBilinearMap.deriv_apply, f, biasMat_zero]
  have h := hd.comp _ (hf.differentiable one_ne_zero _).hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at h
  have h₂ := (hasFDerivAt_snd.const_add ESU.eta).add h
  rw [add_zero] at h₂
  exact hasFDerivAt_fst.prodMk h₂

private lemma strain_eq {P h : MM}
    (hu : ∀ k, relax P k = relax P h → ‖k‖ ≤ ‖h‖ → k = h) :
    strain P (relax P h) = h := by
  have ex : ∃ h', relax P h' = relax P h ∧ ∀ k, relax P k = relax P h → ‖h'‖ ≤ ‖k‖ := by
    refine ⟨h, rfl, fun k hk => ?_⟩
    rcases le_total ‖h‖ ‖k‖ with l | l
    · exact l
    · exact (congrArg norm (hu k hk l).symm).le
  exact hu _ (Classical.epsilon_spec ex).1 ((Classical.epsilon_spec ex).2 h rfl)

private lemma strain_local (P : MM) :
    (∀ᶠ x : MM × MM in 𝓝 (P, 0), strain x.1 (relax x.1 x.2) = x.2) ∧
    ContDiffAt ℝ ω (Function.uncurry strain) (P, ESU.eta) ∧
    (∀ᶠ x : MM × MM in 𝓝 (P, ESU.eta), relax x.1 (strain x.1 x.2) = x.2) := by
  let F (x : MM × MM) := (x.1, relax x.1 x.2)
  let G (x : MM × MM) := (x.1, strain x.1 x.2)
  have h : ContDiffAt ℝ ω F (P, 0) := (contDiff_fst.prodMk cd_relax).contDiffAt
  have nk : (ω : ℕ∞ω) ≠ 0 := by decide
  have d := h.hasStrictFDerivAt' (deriv_relax P) nk
  have hl : ∀ᶠ x in 𝓝 (P, 0), G (F x) = x := by
    obtain ⟨r, rpos, H⟩ := Metric.eventually_nhds_iff.mp d.eventually_left_inverse
    refine Metric.eventually_nhds_iff.mpr ⟨r, rpos, fun x hx => Prod.ext rfl ?_⟩
    change strain x.1 (relax x.1 x.2) = x.2
    refine strain_eq fun k hk hkn => ?_
    have dk : dist (x.1, k) (P, 0) < r := by
      simp only [Prod.dist_eq, dist_zero_right] at hx ⊢
      exact (max_le_max_left _ hkn).trans_lt hx
    have hk' : F (x.1, k) = F x := Prod.ext rfl hk
    have := H dk
    rw [hk', H hx] at this
    exact congrArg Prod.snd this.symm
  have hg := d.localInverse_unique hl
  have e : F (P, 0) = (P, ESU.eta) := Prod.ext rfl (relax_zero P)
  rw [← e]
  refine ⟨hl.mono fun _ a => congrArg Prod.snd a,
    ((h.to_localInverse (deriv_relax P) nk).congr_of_eventuallyEq hg).snd, ?_⟩
  filter_upwards [hg, d.eventually_right_inverse] with x h₁ h₂
  exact congrArg Prod.snd ((congrArg F h₁).trans h₂)

lemma strain_eta (P : MM) : strain P ESU.eta = 0 :=
  relax_zero P ▸ (strain_local P).1.self_of_nhds

lemma coframe_eta (P : MM) : coframe P ESU.eta = 1 := by
  simp [coframe, strain_eta, biasMat_zero]

private lemma compact_ball (E : Type) [NormedAddCommGroup E] [ProperSpace E] (r : ℝ) :
    IsCompact {v : E | ‖v‖ ≤ r} := by
  simpa [Metric.closedBall] using isCompact_closedBall (0 : E) r

private lemma positive_near :
    ∀ᶠ h : MM in 𝓝 0, ∀ n : V 4, ‖n‖ ≤ 2 → -2 < n ⬝ᵥ (h *ᵥ n) := by
  have hc : Continuous (fun p : MM × V 4 => p.2 ⬝ᵥ (p.1 *ᵥ p.2)) :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  change ∀ᶠ h : MM in 𝓝 0, ∀ n ∈ {v : V 4 | ‖v‖ ≤ 2}, _
  apply (compact_ball _ _).eventually_forall_of_forall_eventually
  intro n _
  exact hc.continuousAt.eventually (lt_mem_nhds (by simp))

private lemma branch_near :
    ∀ᶠ h : MM in 𝓝 0, ∀ p ∈ {Q : MM | ‖Q‖ ≤ 2} ×ˢ {R : MM | ‖R‖ ≤ 10},
      let t := p.2ᵀ * h * p.2
      strain p.1 (relax p.1 t) = t := by
  let F (z : MM × MM × MM) := (z.2.1, z.2.2ᵀ * z.1 * z.2.2)
  have hc : Continuous F :=
    continuous_snd.fst.prodMk
      ((continuous_snd.snd.matrix_transpose.matrix_mul continuous_fst).matrix_mul
        continuous_snd.snd)
  apply ((compact_ball _ _).prod (compact_ball _ _)).eventually_forall_of_forall_eventually
  intro p _
  have ht : Tendsto F (𝓝 (0, p)) (𝓝 (p.1, 0)) := by simpa [F] using hc.tendsto (0, p)
  exact ht.eventually (strain_local p.1).1

lemma cd_coframe {k : ℕ∞ω} {P g : MM}
    (h : ContDiffAt ℝ k (Function.uncurry strain) (P, g)) :
    ContDiffAt ℝ k (Function.uncurry coframe) (P, g) :=
  contDiffAt_const.add (contDiffAt_const.matrix_mul
    (cd_biasMat.contDiffAt.comp _ (contDiffAt_fst.prodMk h)))

/-! ## Torsion and wedge maps -/

/-- Koszul solve at the identity coframe. -/
def koszul (T : Two (V 4)) : Frm LorAlg :=
  let t i j k := mdot (T.get i j) (ESU.leg k)
  let b i j k := (t i j k - t j k i + t k i j) / 2
  fun i => (tail (b i 0), row3 (b i 2 3) (b i 3 1) (b i 1 2))

lemma rotation_one (γ : Frm LorAlg) : koszul (rotation 1 γ) = γ := by vring

lemma koszul_one (T : Two (V 4)) : rotation 1 (koszul T) = T := by vring

/-- Trace adjustment to invert the wedge map. -/
def unPWedge (H : Tri HP) : Frm (V 4) :=
  let t i j := mdot (H i).2 (ESU.leg j)
  let tr := sum4 (fun i => t i i)
  fun j i => t i j / 2 - if i == j then tr / 6 else 0

lemma unPWedge_one (a : Frm (V 4)) :
    unPWedge (hWedge (1 : MM).col (pWedge 1 a)) = a := by vring

lemma pull_rotation (e : MM) (γ : Frm LorAlg) :
    pull₂ e (rotation 1 γ) = rotation e (pull₁ e γ) := by vring

lemma pull_pWedge (e : MM) (a : Frm (V 4)) :
    pull₂ e (pWedge 1 a) = pWedge e (pull₁ e a) := by vring

/-- Solve in a general frame by changing coframe. -/
def unrotate (e : MM) (x : Two (V 4)) : Frm LorAlg :=
  pull₁ e (koszul (pull₂ e⁻¹ x))

lemma rotate_unrotate {e : MM} (he : e.det ≠ 0) (x : Two (V 4)) :
    rotation e (unrotate e x) = x := by
  rw [unrotate, ← pull_rotation, koszul_one, ← pull₂_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he), pull₂_one]

lemma unrotate_rotate {e : MM} (he : e.det ≠ 0) (γ : Frm LorAlg) :
    unrotate e (rotation e γ) = γ := by
  have hu := isUnit_iff_ne_zero.mpr he
  have q : pull₁ e (pull₁ e⁻¹ γ) = γ := by
    rw [← pull₁_mul, Matrix.nonsing_inv_mul _ hu, pull₁_one]
  rw [unrotate]
  conv_lhs => rw [← q]
  rw [← pull_rotation, ← pull₂_mul, Matrix.mul_nonsing_inv _ hu,
    pull₂_one, rotation_one, q]

lemma rotation_bijective {e : MM} (he : e.det ≠ 0) : Function.Bijective (rotation e) :=
  ⟨Function.LeftInverse.injective (unrotate_rotate he), fun x => ⟨_, rotate_unrotate he x⟩⟩

lemma spin_eq {e : MM} (he : e.det ≠ 0) (de : Two (V 4)) (w : Frm ℝ) :
    spin e de w = unrotate e (-(de + traceWedge e w)) := by
  apply (rotation_bijective he).injective
  rw [rotate_unrotate he, spin, Function.rightInverse_invFun (rotation_bijective he).surjective]

lemma pWedge_inj {e : MM} (he : e.det ≠ 0) :
    Function.Injective (fun a => hWedge e.col (pWedge e a)) := by
  refine Function.LeftInverse.injective
    (g := fun H => pull₁ e (unPWedge (pull₃ e⁻¹ H))) ?_
  have hu := isUnit_iff_ne_zero.mpr he
  have hl : pull₁ e (1 : MM).col = e.col := by vring
  intro a
  have q : pull₁ e (pull₁ e⁻¹ a) = a := by
    rw [← pull₁_mul, Matrix.nonsing_inv_mul _ hu, pull₁_one]
  change pull₁ e (unPWedge (pull₃ e⁻¹ (hWedge e.col (pWedge e a)))) = a
  conv_lhs => rw [← q]
  rw [← pull_pWedge, ← hl, hWedge_pull, ← pull₃_mul, Matrix.mul_nonsing_inv _ hu,
    pull₃_one, unPWedge_one, q]

lemma safe_radius : Safe radius := by
  have ready (P : MM) : ∀ᶠ x in 𝓝 (P, ESU.eta), Ready x.1 x.2 := by
    obtain ⟨_, hs, hrel⟩ := strain_local P
    have ht : Tendsto (Function.uncurry strain) (𝓝 (P, ESU.eta)) (𝓝 0) := by
      simpa [Function.uncurry, strain_eta] using hs.continuousAt.tendsto
    have hc : Tendsto (Function.uncurry coframe) (𝓝 (P, ESU.eta)) (𝓝 1) := by
      simpa [Function.uncurry, coframe_eta] using (cd_coframe hs).continuousAt.tendsto
    have hd : ∀ᶠ e : MM in 𝓝 1, e.det ≠ 0 :=
      continuous_id.matrix_det.continuousAt.eventually_ne (by simp)
    filter_upwards [hs.eventually (by decide), hrel, ht.eventually positive_near,
      ht.eventually branch_near, hc.eventually hd]
      with x hx hxrel hxpos hxbr hxd
    exact ⟨hx.of_le le_top, hxrel, hxpos, fun Q R hq hr => hxbr (Q, R) ⟨hq, hr⟩, hxd,
      rotation_bijective hxd, pWedge_inj hxd⟩
  have e : ∀ᶠ g in 𝓝 ESU.eta, ∀ P ∈ {v : MM | ‖v‖ ≤ 2}, Ready P g :=
    (compact_ball _ _).eventually_forall_of_forall_eventually fun P _ =>
      (continuous_swap.tendsto (ESU.eta, P)).eventually (ready P)
  obtain ⟨r, rpos, h⟩ := Metric.eventually_nhds_iff.mp e
  exact Classical.epsilon_spec (p := Safe) ⟨r, rpos, fun P g hp hg => h (by rwa [dist_eq_norm]) P hp⟩

/-! ## The tapered coframe -/

open _root_.Matrix

lemma eta_eq : ESU.eta = eta 4 := by
  unfold ESU.eta eta
  congr 1
  funext i
  fin_cases i <;> rfl

lemma eta_eta : ESU.eta * ESU.eta = 1 := eta_eq.symm ▸ eta_mul_eta _

lemma eta_transpose : ESU.etaᵀ = ESU.eta := eta_eq.symm ▸ (isSymm_eta _).eq

lemma eta_normal (p : ESU) : ESU.eta *ᵥ normal p = normal p := by
  rw [eta_eq]
  funext i
  rw [eta_mulVec_apply]
  split
  · next h => rw [h]; exact neg_zero
  · rfl

lemma normal_dot (p : ESU) : normal p ⬝ᵥ normal p = 1 - ESU.z p ^ 2 := by
  have h := (rad_sq _).symm.trans (eq_sub_of_add_eq (S3.sq_xyz_add_sq_z p.2))
  refine Eq.trans ?_ h
  change vecT 0 (-S3.xyz p.2) ⬝ᵥ vecT 0 (-S3.xyz p.2) = _
  generalize S3.xyz p.2 = v
  vring

lemma normal_norm (p : ESU) : ‖normal p‖ ≤ 1 := by
  refine (norm_le_rad _).trans (le_of_sq_le_sq ?_ zero_le_one)
  rw [rad_sq, normal_dot, one_pow]
  exact sub_le_self _ (sq_nonneg _)

lemma taper_norm (p : ESU) : ‖taper (normal p)‖ ≤ 2 :=
  (norm_vecMulVec_le ..).trans
    (((mul_le_of_le_one_left (norm_nonneg _) (normal_norm _)).trans (normal_norm _)).trans (by norm_num))

lemma readyAt {p : ESU} {g : MM} (h : ‖g - ESU.eta‖ < radius) :
    Ready (taper (normal p)) g :=
  safe_radius.2 _ _ (taper_norm p) h

lemma taper_transpose (n : V 4) : (taper n)ᵀ = taper n :=
  transpose_vecMulVec ..

lemma taper_apply (n x : V 4) : taper n *ᵥ x = (n ⬝ᵥ x) • n := by
  rw [taper, vecMulVec_mulVec]
  exact op_smul_eq_smul ..

variable {g : MM} {p : ESU}

lemma Ready.symm {P : MM} (h : Ready P g) (hg : g.IsSymm) :
    (strain P g).IsSymm := by
  have e : _ = ESU.eta + strain P g + pull ESU.eta (biasMat P (strain P g)) := h.metric.symm
  have s : ESU.eta.IsSymm := eta_transpose
  exact (eq_sub_of_add_eq' (eq_sub_of_add_eq e.symm)).symm ▸ ((hg.sub (s.pull _)).sub s)

lemma biasMat_add_transpose {P k : MM} (hP : P.IsSymm) (hk : k.IsSymm) :
    biasMat P k + (biasMat P k)ᵀ = k := by
  simp only [biasMat, transpose_smul, transpose_add, transpose_sub, transpose_mul,
    hP.eq, hk.eq]
  module

lemma Ready.pull_eta {P : MM} (h : Ready P g) (hP : P.IsSymm) (hg : g.IsSymm) :
    pull ESU.eta (coframe P g) = g := by
  let K := biasMat P (strain P g)
  refine Eq.trans ?_ h.metric
  change (1 + ESU.eta * K)ᵀ * ESU.eta * (1 + ESU.eta * K) =
    ESU.eta + strain P g + Kᵀ * ESU.eta * K
  have e : K + Kᵀ = strain P g := biasMat_add_transpose hP (h.symm hg)
  rw [transpose_add, transpose_mul, transpose_one, eta_transpose, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_assoc, eta_eta, Matrix.mul_one, Matrix.mul_add, Matrix.mul_one,
    Matrix.add_mul, ← Matrix.mul_assoc, eta_eta, Matrix.one_mul, ← Matrix.mul_assoc,
    ← e]
  abel

lemma coframeAt_normal (p : ESU) (g : MM) :
    let n := normal p
    let k := strain (taper n) g
    (coframeAt p g)ᵀ *ᵥ n =
      (1 + (n ⬝ᵥ (k *ᵥ n)) / 2) • n + (ESU.z p ^ 2 / 2) • (kᵀ *ᵥ n) := by
  intro n k
  have e : n ⬝ᵥ (kᵀ *ᵥ n) = n ⬝ᵥ (k *ᵥ n) := by
    rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]
  change (1 + ESU.eta * biasMat (taper n) k)ᵀ *ᵥ n = _
  simp only [transpose_add, transpose_one, transpose_mul, eta_transpose, add_mulVec,
    one_mulVec, ← mulVec_mulVec, show ESU.eta *ᵥ n = n from eta_normal _]
  simp only [biasMat, transpose_smul, transpose_sub, transpose_add, transpose_mul,
    taper_transpose, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, taper_apply,
    e, show n ⬝ᵥ n = _ from normal_dot _, mulVec_smul]
  module

lemma scaleNum_eq (p : ESU) (e : MM) :
    scaleNum (normal p) e = eᵀ *ᵥ normal p - normal p := by
  change scaleNum (vecT 0 (-S3.xyz p.2)) e = eᵀ *ᵥ vecT 0 (-S3.xyz p.2) - vecT 0 (-S3.xyz p.2)
  generalize -S3.xyz p.2 = v
  vring

lemma scaleNum_wall (h : Ready (taper (normal p)) g) (hg : g.IsSymm)
    (hz : ESU.z p = 0) (hu : bil g⁻¹ (normal p) (normal p) = 1) :
    scaleNum (normal p) (coframeAt p g) = 0 := by
  let n := normal p
  let c := 1 + (n ⬝ᵥ (strain (taper n) g *ᵥ n)) / 2
  let e := coframeAt p g
  have hn : eᵀ *ᵥ n = c • n := by simpa [hz] using coframeAt_normal p g
  have hc : 0 < c := by
    dsimp only [c]
    linarith only [h.positive n ((normal_norm _).trans (by norm_num))]
  have hm : pull ESU.eta e = g := h.pull_eta (taper_transpose _) hg
  have hi : pull g⁻¹ eᵀ = ESU.eta := by
    calc
      _ = e * (pull ESU.eta e)⁻¹ * eᵀ := by rw [pull, transpose_transpose, hm]
      _ = _ := (push_inv_pull _ h.det).trans (eta_eq.symm ▸ inv_eta _)
  have s : c ^ 2 = 1 := calc
    _ = bil g⁻¹ (c • n) (c • n) := by
      unfold bil at hu ⊢
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one, sq]
    _ = bil ESU.eta n n := by rw [← hn, ← bil_pull, hi]
    _ = 1 := by simp [bil, n, eta_normal, normal_dot, hz]
  rw [show c = 1 from (sq_eq_sq₀ hc.le zero_le_one).mp (by rwa [one_pow]), one_smul] at hn
  exact (scaleNum_eq p e).trans (sub_eq_zero.mpr hn)

/-! ## Partial isometries

The strain section respects both rotations and the projection onto wall
tangent. The triangular form at the wall ensures that when we restrict
the coframe on inputs there are no lost output components there.
-/

private lemma biasMat_pull {P Q R : MM} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hint : R * Q = P * R) (k : MM) :
    biasMat Q (pull k R) = pull (biasMat P k) R := by
  have hi : Q * Rᵀ = Rᵀ * P := by
    simpa only [transpose_mul, hP.eq, hQ.eq] using congrArg transpose hint
  unfold biasMat pull
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc (Rᵀ * k) R Q, hint]
  simp only [← Matrix.mul_assoc, hi]

private lemma coframe_pull {P Q R : MM} (h : Ready P g)
    (hP : P.IsSymm) (hQ : Q.IsSymm) (hq : ‖Q‖ ≤ 2) (hr : ‖R‖ ≤ 10)
    (hint : R * Q = P * R) (hη : R * ESU.eta = ESU.eta * R)
    (hkeep : ∀ k, R * Rᵀ * biasMat P k * R = biasMat P k * R) :
    R * coframe Q (ESU.eta + pull (g - ESU.eta) R) = coframe P g * R := by
  let k := strain P g
  let K := biasMat P k
  let L := biasMat Q (pull k R)
  have hL : L = Rᵀ * K * R := biasMat_pull hP hQ hint k
  have hL' : R * L = K * R := by rw [hL, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; exact hkeep _

  have hquad : Lᵀ * ESU.eta * L = pull (Kᵀ * ESU.eta * K) R := calc
    _ = Rᵀ * Kᵀ * (R * ESU.eta) * L := by
      rw [hL]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = Rᵀ * Kᵀ * ESU.eta * (K * R) := by
      rw [hη, ← hL']
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [pull, Matrix.mul_assoc]
  have hm : g - ESU.eta = k + Kᵀ * ESU.eta * K := by
    rw [← h.metric]
    change _ + k + Kᵀ * ESU.eta * K - _ = _
    abel
  have hrel : ESU.eta + pull (g - ESU.eta) R = relax Q (pull k R) := by
    rw [hm, add_pull, ← hquad, ← add_assoc]
    rfl
  have he : strain Q (relax Q (pull k R)) = pull k R := h.branch Q R hq hr
  rw [hrel, coframe, he]
  change R * (1 + ESU.eta * L) = (1 + ESU.eta * K) * R
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    ← Matrix.mul_assoc, hη, Matrix.mul_assoc, hL', Matrix.mul_assoc]

lemma norm_orth {R : MM} (h : R * Rᵀ = 1) : ‖R‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j =>
    (norm_le_pi_norm (R i) j).trans ((norm_le_rad (R i)).trans (le_of_sq_le_sq ?_ zero_le_one))
  rw [rad_sq, one_pow]
  change (R * Rᵀ) i i ≤ _
  rw [h, one_apply_eq]

lemma coframeAt_pull {q : ESU} {R : MM} (h : Ready (taper (normal p)) g)
    (ho : R * Rᵀ = 1) (hη : R * ESU.eta = ESU.eta * R)
    (hn : Rᵀ *ᵥ normal p = normal q ∨ Rᵀ *ᵥ normal p = - normal q) :
    coframeAt q (pull g R) = pull (coframeAt p g) R := by
  have ho' := mul_eq_one_comm.mp ho
  have hi : R * taper (normal q) = taper (normal p) * R := by
    have hp : pull (taper (normal p)) R = taper (normal q) := by
      rw [taper, pull_vecMulVec, taper]
      rcases hn with e | e
      · rw [e]
      · rw [e, vecMulVec_neg, neg_vecMulVec, neg_neg]
    rw [← hp, pull, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ho, Matrix.one_mul]
  have e := coframe_pull h (taper_transpose _) (taper_transpose _) (taper_norm q)
    ((norm_orth ho).trans (by norm_num)) hi hη (by rw [ho]; exact fun _ => by rw [Matrix.one_mul])
  have he : pull ESU.eta R = ESU.eta := by
    rw [pull, Matrix.mul_assoc, ← hη, ← Matrix.mul_assoc, ho', Matrix.one_mul]
  rw [sub_pull, he, add_sub_cancel] at e

  unfold coframeAt
  conv_rhs => rw [pull]
  rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, ho', Matrix.one_mul]

lemma eta_taper (p : ESU) : ESU.eta * taper (normal p) = taper (normal p) := by
  rw [taper, mul_vecMulVec, eta_normal]

lemma taper_idem (hz : ESU.z p = 0) : taper (normal p) * taper (normal p) = taper (normal p) := by
  change taper (normal p) * vecMulVec (normal p) (normal p) = _
  rw [mul_vecMulVec, taper_apply, normal_dot, hz, zero_pow (by decide : 2 ≠ 0), sub_zero, one_smul]
  rfl

private lemma bias_keep {P : MM} (hP : P.IsSymm) (h : P * P = P) (k : MM) :
    (1-P) * (1-P)ᵀ * biasMat P k * (1-P) = biasMat P k * (1-P) := by
  have hp : P * (1-P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h, sub_self]
  have hp' : (1-P) * (1-P)ᵀ = 1-P := by
    rw [transpose_sub, transpose_one, hP.eq, Matrix.sub_mul, hp, Matrix.one_mul, sub_zero]
  have e : P * biasMat P k = ((1 : ℝ) / 2) • (P * k * P) := by
    rw [biasMat, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, add_sub_cancel_left]
  rw [hp', Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, e,
    Matrix.smul_mul, Matrix.mul_assoc, hp, Matrix.mul_zero, smul_zero, sub_zero]

lemma coframeAt_tangent {g' : MM} (h : Ready (taper (normal p)) g)
    (h' : Ready (taper (normal p)) g') (hz : ESU.z p = 0)
    (he : pull g (1 - taper (normal p)) = pull g' (1 - taper (normal p))) :
    coframeAt p g * (1 - taper (normal p)) = coframeAt p g' * (1 - taper (normal p)) := by
  let P := taper (normal p)
  have hs : P.IsSymm := taper_transpose _
  have hη : ESU.eta * P = P := eta_taper _
  have heη : (1-P) * ESU.eta = ESU.eta * (1-P) := by
    have e := congrArg transpose hη
    rw [transpose_mul, hs.eq, eta_transpose] at e
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hη, e]
  have hi : (1-P) * P = P * (1-P) := by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  have hr : ‖1-P‖ ≤ 10 :=
    (norm_sub_le ..).trans ((add_le_add (norm_orth (by simp)) (taper_norm _)).trans (by norm_num))
  have haux : ∀ {a}, Ready P a →
      (1-P) * coframe P (ESU.eta + pull (a - ESU.eta) (1-P)) = coframeAt p a * (1-P) :=
    fun {_} ha => coframe_pull ha hs hs (taper_norm _) hr hi heη (bias_keep hs (taper_idem hz))
  rw [← haux h, ← haux h', sub_pull, sub_pull, he]

/-! ## Spin and connection -/

poly_compile [taper, scaleNum, rotation, pWedge, traceWedge, koszul, spinNum, connection]

lemma cd_spin {k : ℕ∞ω} {e : MM} (he : e.det ≠ 0) (de : Two (V 4)) (w : Frm ℝ) :
    ContDiffAt ℝ k (fun x : MM × Two (V 4) × Frm ℝ => spin x.1 x.2.1 x.2.2) (e, de, w) := by
  refine (show ContDiffAt ℝ k
    (fun x => unrotate x.1 (-(x.2.1 + traceWedge x.1 x.2.2))) (e, de, w)
    from by poly_fam; exact he).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.matrix_det.continuousAt.eventually_ne he] with _ hu
  exact spin_eq hu ..

lemma linear_spin {e : MM} (he : e.det ≠ 0) :
    IsLinearMap ℝ (fun x : Two (V 4) × Frm ℝ => spin e x.1 x.2) := by
  simp only [spin_eq he]
  poly_fam

lemma spin_solve {e : MM} (he : e.det ≠ 0) (de : Two (V 4)) (w : Frm ℝ) :
    rotation e (spin e de w) = -(de + traceWedge e w) := by
  rw [spin_eq he, rotate_unrotate he]

lemma connection_fixes (e : MM) (γ : Frm LorAlg) (w : Frm ℝ) (u : Frm (V 4))
    {z : ℝ} (n : V 4) (hz : z ≠ 0) (hw : z • w = scaleNum n e)
    (hu : z • u = spinNum n γ) :
    tAct (connection e w γ u - ESU.A₀) (z, n, z/2) = 0 := by
  apply (smul_eq_zero_iff_right hz).mp
  vring_mod [n, z, e, γ, hw, hu]

/-- The Lorentz curvature splits as
`dγ + spinSquare γ - pWedge e (regularP e) + pWedge e u`. -/
def spinSquare (γ : Frm LorAlg) : Two LorAlg :=
  two fun i j => (γ i).br (γ j)

def regularP (e : MM) : Frm (V 4) :=
  fun i => (ESU.A₀ i).p - ((1 : ℝ) / 2) • (e.col i - ESU.leg i)

poly_compile [spinSquare, regularP]

lemma curv_spin (e : MM) (γ : Frm LorAlg) (w : Frm ℝ) (u : Frm (V 4)) (dA : Two TAlg) :
    map₂ TAlg.γ (curv (connection e w γ u) dA) =
      map₂ TAlg.γ dA + spinSquare γ - pWedge e (regularP e) + pWedge e u := by vring

lemma curv_e (e : MM) (γ : Frm LorAlg) (w : Frm ℝ) (u : Frm (V 4)) (dA : Two TAlg) :
    map₂ TAlg.e (curv (connection e w γ u) dA) =
      rotation e γ + (map₂ TAlg.e dA + traceWedge e w) := by vring

/-- The phase with c=0, as a linear function of connection drop and field. -/
def pack (I : Tcr) (a : Frm TAlg) (r : Two LorAlg) : Phase :=
  (a, map₂ (fun b => -insertJ I b.dual) r, 0, r)

poly_compile [pack]

lemma linear_pack (I : Tcr) : IsLinearMap ℝ (Function.uncurry (pack I)) := by
  poly_fam

lemma ofSplit_pack (I : Tcr) (A : Frm TAlg) (r : Two LorAlg) :
    ofSplit (I, A, r, 0) = pack I (A - ESU.A₀) r := by vring

lemma phase_pack (p : ESU) (A : Frm TAlg) (r : Two LorAlg) :
    phase p A r = pack (ESU.I₀ p) (A - ESU.A₀) r :=
  ofSplit_pack ..

lemma phase_split (p : ESU) (A : Frm TAlg) (r : Two LorAlg) :
    (phase p A r).split p = (ESU.I₀ p, A, r, 0) := by
  unfold Phase.split
  rw [show ESU.A₀ + (phase p A r).a = A from add_sub_cancel ..]
  rfl

lemma phase_good {p : ESU} {A : Frm TAlg} (h : tAct (A - ESU.A₀) (ESU.I₀ p) = 0) (r : Two LorAlg) :
    (phase p A r).Good p := by
  refine ⟨congrFun h, ?_⟩
  rw [phase_split]
  rfl

/-! ## Some definitional identities and off-wall laws -/

def correctionP (f : ESU → MM) : ESU → Frm (V 4) :=
  divide fun q => spinNum (normal q) (gamma f q)

def spinCurv (A : ESU → Frm TAlg) (p : ESU) : Two LorAlg :=
  map₂ TAlg.γ (curv (A p) (Ed₁ A p))

section
variable (f : ESU → MM)

lemma conn_eq (p : ESU) :
    conn f p = connection (frame f p) (scale f p) (gamma f p) (correctionP f p) := rfl

lemma field_eq : field f = divide (spinCurv (conn f)) := rfl

lemma conn_e : (fun q i => (conn f q i).e) = fun q => (frame f q).col := rfl

lemma conn_gamma : (fun q i => (conn f q i).γ) = gamma f := rfl

lemma lift_pack (p : ESU) :
    lift f p = pack (ESU.I₀ p) (conn f p - ESU.A₀) (field f p) :=
  phase_pack ..

lemma lift_a (p : ESU) : (lift f p).a = conn f p - ESU.A₀ := rfl

lemma lift_F (p : ESU) : (lift f p).F = field f p := rfl

lemma lift_solder (p : ESU) : (lift f p).solder = frame f p := by
  rw [Phase.solder, lift_a, add_sub_cancel]
  rfl

lemma split_lift : toSplit (lift f) = (fun q => (ESU.I₀ q, conn f q, field f q, 0)) :=
  funext fun _ => phase_split ..

lemma z_divide_off {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ESU → E) (hz : ESU.z p ≠ 0) : ESU.z p • divide g p = g p := by
  rw [divide, ite_eq_right hz, smul_smul, mul_inv_cancel₀ hz, one_smul]

lemma z_scale_off (hz : ESU.z p ≠ 0) :
    ESU.z p • scale f p = scaleNum (normal p) (frame f p) :=
  z_divide_off _ hz

lemma z_correctionP_off (hz : ESU.z p ≠ 0) :
    ESU.z p • correctionP f p = spinNum (normal p) (gamma f p) :=
  z_divide_off _ hz

lemma z_field_off (hz : ESU.z p ≠ 0) :
    ESU.z p • field f p = spinCurv (conn f) p :=
  z_divide_off _ hz

lemma fixes_off (hz : ESU.z p ≠ 0) :
    tAct (conn f p - ESU.A₀) (ESU.I₀ p) = 0 :=
  connection_fixes _ _ _ _ _ hz (z_scale_off f hz) (z_correctionP_off f hz)

end

end Recipe
end ADS.Soft.Geo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Stable.Stable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Smooth dependence of bounded orbits

If the individual maps in a `Problem` are uniformly smooth, then so is
the sequence-level fixed point operator on the interior of the ball.
The inverse function theorem gives smooth dependence of the orbit on its
boundary datum (which enters the fixed point operator linearly).

We also give a version `weighted_graph` with exponential weights, as in Ik1.2:
a smooth local stable graph at a reference orbit without requiring strict
expansion in the complementary directions.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Stable

set_option autoImplicit false

noncomputable section

open Filter Metric
open scoped BoundedContinuousFunction ContDiff Topology

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness from a smooth residual, by inverting identity minus a contraction. -/
lemma contDiffAt_of_residual [CompleteSpace F] {T : F → F} {j : E → F} {x : E}
    (hj : ContinuousAt j x) (hT : ContDiffAt ℝ ∞ T (j x))
    (hn : ‖fderiv ℝ T (j x)‖ < 1)
    (hr : ContDiffAt ℝ ∞ (fun u => j u - T (j u)) x) :
    ContDiffAt ℝ ∞ j x := by
  have pos : (∞ : ℕ∞ω) ≠ 0 := by decide
  let g : F → F := fun y => y - T y
  have hg : ContDiffAt ℝ ∞ g (j x) := contDiffAt_id.sub hT
  let g' := ContinuousLinearEquiv.ofUnit (Units.oneSub _ hn)
  have hd : HasFDerivAt g g'.toContinuousLinearMap (j x) :=
    (hasFDerivAt_id _).sub (hT.differentiableAt pos).hasFDerivAt
  change ContDiffAt ℝ ∞ (g ∘ j) x at hr
  refine ((hg.to_localInverse hd pos).comp x hr).congr_of_eventuallyEq ?_
  exact .symm (hj.eventually (hg.hasStrictFDerivAt' hd pos).eventually_left_inverse)

end

/-! ## A superposition lemma on bounded sequences

On an open ball of sequence space, apply `f i` to component `i`. Suppose these maps are
uniformly smooth on the corresponding ball in state space. Then this lift is smooth.

We induct on the desired differentiability order. At order 0 the uniform derivative
bound gives continuity of the lift. At higher orders we apply induction to the lift
of the derivatives. Reinterpreted via `pointwise`, this gives a candidate sequence-space
derivative with the desired differentiability order; and we verify it by testing through
the family of evaluations.
-/

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness with uniform bounds for each positive-order derivative. -/
structure Regular (f : ℕ → E → F) (R : ℝ) : Prop where
  smooth : ∀ i x, ‖x‖ < R → ContDiffAt ℝ ∞ (f i) x
  bound : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ i x, ‖x‖ < R → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C

namespace Regular

open BoundedContinuousFunction

/-- Bounded sequence of linear maps induces a linear map on sequences, continuously. -/
def pointwise : (ℕ →ᵇ E →L[ℝ] F) →L[ℝ] (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ F) :=
  let h (a : ℕ →ᵇ E →L[ℝ] F) (x : ℕ →ᵇ E) (i) : ‖a i (x i)‖ ≤ ‖a‖ * ‖x‖ :=
    ((a i).le_opNorm_of_le (x.norm_coe_le_norm i)).trans
      (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm i) (norm_nonneg x))
  let L : (ℕ →ᵇ E →L[ℝ] F) →ₗ[ℝ] (ℕ →ᵇ E) →ₗ[ℝ] (ℕ →ᵇ F) :=
    LinearMap.mk₂ ℝ
      (fun a x => ofNormedAddCommGroupDiscrete _ _ (h a x))
      (fun _ _ _ => ext fun _ => rfl)
      (fun _ _ _ => ext fun _ => rfl)
      (fun a x y => ext fun i => map_add (a i) (x i) (y i))
      (fun c a x => ext fun i => map_smul (a i) c (x i))
  L.mkContinuous₂
    (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
    (E := ℕ →ᵇ E →L[ℝ] F) (F := ℕ →ᵇ E) (G := ℕ →ᵇ F) 1
    (fun a x => by
      rw [one_mul]
      exact norm_le_of_nonempty.mpr (h a x))

variable {f : ℕ → E → F} {R : ℝ}

lemma diff (h : Regular f R) (i : ℕ) (x : E) (hx : x ∈ ball 0 R) :
    DifferentiableAt ℝ (f i) x :=
  (h.smooth i x (mem_ball_zero_iff.mp hx)).differentiableAt (by decide)

lemma regular_fderiv (h : Regular f R) : Regular (fun i => fderiv ℝ (f i)) R := by
  refine ⟨fun i x hx => (h.smooth i x hx).fderiv_right le_rfl, fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := h.bound (k + 1) (Nat.succ_pos _)
  exact ⟨C, fun i x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hC i x hx⟩

lemma bound_fderiv (h : Regular f R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ ball 0 R → ‖fderiv ℝ (f i) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.bound 1 le_rfl
  refine ⟨max 0 C, le_max_left _ _, fun i x hx => ?_⟩
  rw [← norm_iteratedFDeriv_one]
  exact le_max_of_le_right (hC i x (mem_ball_zero_iff.mp hx))

omit [NormedSpace ℝ E] in
lemma coord {y : ℕ →ᵇ E} (hy : y ∈ ball 0 R) (i : ℕ) : y i ∈ ball 0 R :=
  mem_ball_zero_iff.mpr ((y.norm_coe_le_norm i).trans_lt (mem_ball_zero_iff.mp hy))

/-- Agreement with the pointwise action on the ball. -/
def Lifts (f : ℕ → E → F) (R : ℝ) (g : (ℕ →ᵇ E) → (ℕ →ᵇ F)) : Prop :=
  ∀ y ∈ ball 0 R, ∀ i, g y i = f i (y i)

variable {g : (ℕ →ᵇ E) → (ℕ →ᵇ F)}

lemma continuousOn_lift (h : Regular f R) (hg : Lifts f R g) :
    ContinuousOn g (ball 0 R) := by
  obtain ⟨C, hC, hb⟩ := h.bound_fderiv
  apply LipschitzOnWith.continuousOn (K := ⟨C, hC⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  rw [dist_eq_norm, dist_eq_norm]
  apply norm_le_of_nonempty.mpr
  intro i
  change ‖g y i - g z i‖ ≤ C * ‖y - z‖
  rw [hg y hy, hg z hz]
  refine ((convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le (h.diff i) (hb i)
    (coord hz i) (coord hy i)).trans ?_
  exact mul_le_mul_of_nonneg_left ((y - z).norm_coe_le_norm i) hC

lemma exists_lift_fderiv (h : Regular f R) :
    ∃ d, Lifts (fun i => fderiv ℝ (f i)) R d := by
  classical
  obtain ⟨C, -, hb⟩ := h.bound_fderiv
  refine ⟨fun y => if hy : y ∈ ball 0 R then
    ofNormedAddCommGroupDiscrete _ C (fun i => hb i _ (coord hy i))
    else 0, ?_⟩
  intro y hy i
  dsimp only
  rw [dite_eq_left hy]
  rfl

lemma hasFDerivAt_lift (h : Regular f R) (hg : Lifts f R g)
    {d : (ℕ →ᵇ E) → (ℕ →ᵇ E →L[ℝ] F)} (hd : Lifts (fun i => fderiv ℝ (f i)) R d)
    {y} (hy : y ∈ ball 0 R) :
    HasFDerivAt g (pointwise (d y)) y := by
  have hc := (h.regular_fderiv.continuousOn_lift hd).continuousAt (isOpen_ball.mem_nhds hy)
  refine hasFDerivAt_of_norming (D := pointwise ∘ d) (evalCLM ℝ) ?_
    (fun _ _ _ => norm_le_of_nonempty.mpr)
    (pointwise.continuous.continuousAt.comp hc) ?_
  · intro i
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact v.norm_coe_le_norm i
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz i
  have e : evalCLM ℝ i ∘L (pointwise ∘ d) z =
      fderiv ℝ (f i) (z i) ∘L evalCLM ℝ i := by
    apply ContinuousLinearMap.ext
    intro v
    change d z i (v i) = _
    rw [hd z hz]
    rfl
  rw [e]
  refine ((h.diff i _ (coord hz i)).hasFDerivAt.comp z
    (evalCLM ℝ i).hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact hg w hw i

/-- Pointwise action of a uniformly smooth sequence on bounded sequences is smooth. -/
theorem smooth_lift (h : Regular f R) (hg : Lifts f R g) :
    ContDiffOn ℝ ∞ g (ball 0 R) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact h.continuousOn_lift hg
  | succ k ih =>
    obtain ⟨d, hd⟩ := h.exists_lift_fderiv
    rw [Nat.cast_succ,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn isOpen_ball.uniqueDiffOn]
    refine ⟨fun e => (WithTop.coe_ne_top e).elim, pointwise ∘ d, ?_,
      fun _ hy => (h.hasFDerivAt_lift hg hd hy).hasFDerivWithinAt⟩
    have hs := (pointwise (E := E) (F := F)).contDiff.comp_contDiffOn (ih h.regular_fderiv hd)
    exact hs

end Regular

/-! ## Smooth dependence -/

namespace Problem

variable (p : Problem E F)

lemma smooth_G (h : Regular p.f p.R) : ContDiffOn ℝ ∞ p.G (ball 0 p.R) := by
  -- Add back the diagonal linear part to apply the superposition lemma to f.
  let L := (p.A.prodMap p.B.toContinuousLinearMap).compLeftContinuousBounded ℕ
  have hg : Regular.Lifts p.f p.R (fun y => p.G y + L y) := by
    intro y hy i
    change p.G y i + p.A.prodMap p.B.toContinuousLinearMap (y i) = _
    rw [p.G_apply (mem_ball_zero_iff.mp hy).le, err, sub_add_cancel]
  refine ((h.smooth_lift hg).sub L.contDiff.contDiffOn).congr ?_
  exact fun y _ => (add_sub_cancel_right (p.G y) (L y)).symm

lemma smooth_T (h : Regular p.f p.R) (u : E) :
    ContDiffOn ℝ ∞ (p.T u) (ball 0 p.R) :=
  p.K.contDiff.comp_contDiffOn
    (contDiffOn_const.prodMk (contDiffOn_id.prodMk (p.smooth_G h)))

variable [CompleteSpace E] [CompleteSpace F]

lemma residual {u : E} (hu : ‖u‖ ≤ p.R) :
    p.sol u - p.T 0 (p.sol u) = p.K (u, 0, 0) := by
  rw [sub_eq_iff_eq_add, T, ← map_add]
  change p.sol u = p.K (u + 0, 0 + p.sol u, 0 + p.G (p.sol u))
  rw [add_zero, zero_add, zero_add]
  exact (p.sol_spec hu).2.1.symm

/-- Smooth dependence in sequence space. -/
theorem smooth_sol (h : Regular p.f p.R) : ContDiffOn ℝ ∞ p.sol (ball 0 p.R) := by
  intro u hu
  have hu' : closedBall 0 p.R ∈ 𝓝 u :=
    mem_of_superset (isOpen_ball.mem_nhds hu) ball_subset_closedBall
  have hy : ball 0 p.R ∈ 𝓝 (p.sol u) :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (p.norm_sol_lt (mem_ball_zero_iff.mp hu)))
  apply ContDiffAt.contDiffWithinAt
  refine contDiffAt_of_residual (p.continuousOn_sol.continuousAt hu')
    ((p.smooth_T h 0).contDiffAt hy) ?_ ?_
  · exact (norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset hy ball_subset_closedBall) (p.lipschitz_T 0)).trans_lt p.q_lt_one
  · have hr : ContDiff ℝ ∞ (fun v => p.K (v, 0, 0)) :=
      p.K.contDiff.comp (contDiff_id.prodMk contDiff_const)
    apply hr.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hu'] with v hv
    exact p.residual (mem_closedBall_zero_iff.mp hv)

/-- Smooth stable graph containing all small orbits. -/
theorem graph (h : Regular p.f p.R) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g (ball 0 p.R) ∧
      ∀ v : ℕ → E × F, (∀ n, ‖v n‖ ≤ p.R) → (∀ n, v (n + 1) = p.f n (v n)) →
        g (v 0).1 = (v 0).2 := by
  refine ⟨fun u => (p.sol u 0).2, ?_, ?_⟩
  · exact ((BoundedContinuousFunction.evalCLM ℝ 0).contDiff.comp_contDiffOn (p.smooth_sol h)).snd
  · intro v hv ho
    exact congrArg Prod.snd (congrFun (p.sol_eq v hv ho) 0)

end Problem

/-! ## Applying the stable theorem with exponential weights

Recenter at a reference orbit `y`, rescale displacements by a fixed rate `r ∈ (0, 1)`.
This allows a neutral direction in `F`. Moreover, the unscaled maps' higher derivatives
need only be bounded after multiplication by one power of the weight `r ^ n`.
-/

open scoped NNReal

lemma jets_smul (f : E → F) {a : ℝ} (ha : a ≠ 0) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (fun z => f (a • z)) x =
      a ^ k • iteratedFDeriv ℝ k f (a • x) := by
  let L := Units.mk0 a ha • ContinuousLinearEquiv.refl ℝ E
  have h := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (show L x ∈ Set.univ from Set.mem_univ _) k
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  refine h.trans ?_
  apply ContinuousMultilinearMap.ext
  intro v
  have h' := (iteratedFDeriv ℝ k f (a • x)).map_smul_univ (fun _ => a) v
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h'
  exact h'

lemma jets_affine {f : E → F} {a : ℝ} (ha : a ≠ 0) (b : ℝ) {x y : E} (z : F)
    {k : ℕ} (hf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) f (y + a • x)) :
    iteratedFDeriv ℝ (k + 1) (fun u => b • (f (y + a • u) - z)) x =
      b • a ^ (k + 1) • iteratedFDeriv ℝ (k + 1) f (y + a • x) := by
  let g : E → F := b • (f - fun _ => z)
  change iteratedFDeriv ℝ (k + 1) (fun u => (fun w => g (y + w)) (a • u)) x = _
  rw [jets_smul (fun w => g (y + w)) ha, iteratedFDeriv_comp_add_left]
  unfold g
  have hs : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (f - fun _ => z) (y + a • x) :=
    hf.sub contDiffAt_const
  rw [iteratedFDeriv_const_smul_apply (a := b) hs,
    iteratedFDeriv_sub_apply hf contDiffAt_const, iteratedFDeriv_succ_const, Pi.zero_apply,
    sub_zero, smul_comm]

/-- Maps after recentering and rescaling. -/
def zoom (f : ℕ → E → E) (y : ℕ → E) (r : ℝ) (n : ℕ) (x : E) : E :=
  (r ^ (n + 1))⁻¹ • (f n (y n + r ^ n • x) - y (n + 1))

section

variable {f : ℕ → E → E} {y : ℕ → E} {r R : ℝ}

lemma zoom_mem (hr : 0 < r) (hr' : r < 1) {x : E} (hx : ‖x‖ ≤ R) (z : E) (n : ℕ) :
    z + r ^ n • x ∈ closedBall z R := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hr.le _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr'.le)).trans hx

lemma zoom_approx (hr : 0 < r) (hr' : r < 1) {n : ℕ} {L : E →L[ℝ] E} {δ ε : ℝ≥0}
    (h : ApproximatesLinearOn (f n) L (closedBall (y n) R) δ) (hδ : (δ : ℝ) = ε * r) :
    ApproximatesLinearOn (zoom f y r n) (r⁻¹ • L) (closedBall 0 R) ε := by
  intro v hv w hw
  have b := h _ (zoom_mem hr hr' (mem_closedBall_zero_iff.mp hv) _ n)
    _ (zoom_mem hr hr' (mem_closedBall_zero_iff.mp hw) _ n)
  rw [add_sub_add_left_eq_sub, ← smul_sub, map_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hr.le _), hδ] at b
  apply le_of_mul_le_mul_left _ (pow_pos hr (n + 1))
  rw [← norm_smul_of_nonneg (pow_nonneg hr.le _), smul_sub, smul_sub, zoom, zoom,
    smul_inv_smul₀ (pow_pos hr _).ne', smul_inv_smul₀ (pow_pos hr _).ne']
  rw [sub_sub_sub_cancel_right, pow_succ, smul_apply,
    mul_smul, smul_inv_smul₀ hr.ne']
  exact b.trans_eq (by ac_rfl)

lemma zoom_bound_scalar (hr : 0 < r) (hr' : r < 1) {k : ℕ} (hk : 2 ≤ k)
    {n : ℕ} {v : E} {C : ℝ} (h : r ^ n * ‖v‖ ≤ C) :
    ‖(r ^ (n + 1))⁻¹ • (r ^ n) ^ k • v‖ ≤ r⁻¹ * C := by
  rw [norm_smul_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)),
    norm_smul_of_nonneg (pow_nonneg (pow_nonneg hr.le _) _)]
  set d := ‖v‖
  have hd := norm_nonneg v
  rw [inv_mul_le_iff₀ (pow_pos hr _), pow_succ, mul_assoc,
    mul_inv_cancel_left₀ hr.ne']
  have ha := pow_nonneg hr.le n
  calc
    _ ≤ (r ^ n) ^ 2 * d := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ha (pow_le_one₀ hr.le hr'.le) hk) hd
    _ = r ^ n * (r ^ n * d) := by rw [sq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left h ha

/-- Smoothness and weak control of higher derivatives near the reference sequence. -/
structure Higher (f : ℕ → E → E) (y : ℕ → E) (r R : ℝ) : Prop where
  smooth : ∀ n x, x ∈ closedBall (y n) R → ContDiffAt ℝ ∞ (f n) x
  bound : ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, ∀ n x, x ∈ closedBall (y n) R →
    r ^ n * ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C

lemma regular_zoom (hr : 0 < r) (hr' : r < 1) (h : Higher f y r R)
    {L : E →L[ℝ] E} {ε : ℝ≥0}
    (ha : ∀ n, ApproximatesLinearOn (zoom f y r n) L (closedBall 0 R) ε) :
    Regular (zoom f y r) R := by
  constructor
  · intro n x hx
    have haff : ContDiffAt ℝ ∞ (fun v => y n + r ^ n • v) x :=
      contDiffAt_const.add (contDiffAt_id.const_smul _)
    exact (((h.smooth n _ (zoom_mem hr hr' hx.le _ n)).comp x haff).sub
      contDiffAt_const).const_smul _
  intro k hk
  obtain rfl | h2 := eq_or_lt_of_le hk
  · refine ⟨↑(‖L‖₊ + ε), fun n x hx => ?_⟩
    rw [norm_iteratedFDeriv_one]
    refine norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)) ball_subset_closedBall)
      (fun v hv w hw => (ha n).lipschitz ⟨v, hv⟩ ⟨w, hw⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
  obtain ⟨C, hC⟩ := h.bound (j + 1) h2
  refine ⟨r⁻¹ * C, fun n x hx => ?_⟩
  have hz := zoom_mem hr hr' hx.le (y n) n
  have hs : ContDiffAt ℝ ((j + 1 : ℕ) : ℕ∞ω) (f n) (y n + r ^ n • x) :=
    (h.smooth n _ hz).of_le (WithTop.coe_le_coe.mpr le_top)
  unfold zoom
  rw [jets_affine (pow_pos hr _).ne' _ _ hs]
  exact zoom_bound_scalar hr hr' h2 (hC n _ hz)

lemma orbit_zoom (hr : 0 < r) (x : ℕ → E)
    (hx : ∀ n, ‖x n - y n‖ ≤ r ^ n * R) (ho : ∀ n, x (n + 1) = f n (x n)) :
    ∃ v : ℕ → E, v 0 = x 0 - y 0 ∧ (∀ n, ‖v n‖ ≤ R) ∧
      ∀ n, v (n + 1) = zoom f y r n (v n) := by
  refine ⟨fun n => (r ^ n)⁻¹ • (x n - y n), by simp, fun n => ?_, fun n => ?_⟩
  · rw [norm_smul_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)),
      inv_mul_le_iff₀ (pow_pos hr _)]
    exact hx n
  · rw [zoom, smul_inv_smul₀ (pow_pos hr _).ne', add_sub_cancel, ← ho n]

end

lemma scale_linear (A : E →L[ℝ] E) (B : F ≃L[ℝ] F)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hA : ‖A‖ < r) (hB : ‖B.symm.toContinuousLinearMap‖ ≤ 1) :
    ∃ A' : E →L[ℝ] E, ∃ B' : F ≃L[ℝ] F,
      ‖A'‖ < 1 ∧ ‖B'.symm.toContinuousLinearMap‖ < 1 ∧
      r⁻¹ • A.prodMap B.toContinuousLinearMap = A'.prodMap B'.toContinuousLinearMap := by
  refine ⟨r⁻¹ • A, (Units.mk0 r hr.ne')⁻¹ • B, ?_, ?_, ?_⟩
  · refine (norm_smul_of_nonneg (inv_nonneg.mpr hr.le) A).trans_lt ?_
    rw [inv_mul_lt_iff₀ hr, mul_one]
    exact hA
  · rw [ContinuousLinearEquiv.symm_smul, inv_inv]
    change ‖r • B.symm.toContinuousLinearMap‖ < 1
    refine (norm_smul_of_nonneg hr.le B.symm.toContinuousLinearMap).trans_lt ?_
    exact (mul_le_of_le_one_right hr.le hB).trans_lt hr'
  · exact ContinuousLinearMap.ext (fun _ => rfl)

variable [CompleteSpace E] [CompleteSpace F]

/-- Weighted stable theorem. The reference orbit is `y`. We obtain a smooth
stable graph containing the initial points of all orbits whose displacement
from `y` satisfies the indicated exponential bound. -/
theorem weighted_graph (A : E →L[ℝ] E) (B : F ≃L[ℝ] F)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hA : ‖A‖ < r) (hB : ‖B.symm.toContinuousLinearMap‖ ≤ 1) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (f : ℕ → E × F → E × F) (y : ℕ → E × F)
      (R : ℝ), 0 < R → (∀ n, y (n + 1) = f n (y n)) →
      (∀ n, ApproximatesLinearOn (f n) (A.prodMap B.toContinuousLinearMap)
        (closedBall (y n) R) δ) → Higher f y r R →
      ∃ g : E → F, ContDiffOn ℝ ∞ g (ball (y 0).1 R) ∧
        ∀ x : ℕ → E × F, (∀ n, ‖x n - y n‖ ≤ r ^ n * R) →
          (∀ n, x (n + 1) = f n (x n)) → g (x 0).1 = (x 0).2 := by
  obtain ⟨A', B', hA', hB', hL⟩ := scale_linear A B hr hr' hA hB
  obtain ⟨ε, hε, hm⟩ := exists_margin hA' hB'
  have hδ := mul_pos hε hr
  refine ⟨⟨ε * r, hδ.le⟩, hδ, ?_⟩
  intro f y R hR hy ha hd
  have hz (n) : zoom f y r n 0 = 0 := by
    rw [zoom, smul_zero, add_zero, ← hy, sub_self, smul_zero]
  have hb (n) : ApproximatesLinearOn (zoom f y r n) (A'.prodMap B'.toContinuousLinearMap)
      (closedBall 0 R) ⟨ε, hε.le⟩ := by
    rw [← hL]
    exact zoom_approx hr hr' (ha n) rfl
  let p : Problem E F := {
    A := A'
    B := B'
    R := R
    ε := ε
    f := zoom f y r
    R_pos := hR
    ε_pos := hε
    small := hm
    approx := fun n _ _ hx hw =>
      hb n _ (mem_closedBall_zero_iff.mpr hw) _ (mem_closedBall_zero_iff.mpr hx)
    norm_f_zero := fun n => by rw [hz, norm_zero]; exact (mul_pos hε hR).le
    tendsto_zero := by simp only [hz]; exact tendsto_const_nhds
  }
  obtain ⟨g, hg, hxg⟩ := p.graph (regular_zoom hr hr' hd hb)
  refine ⟨fun u => g (u - (y 0).1) + (y 0).2, ?_, ?_⟩
  · refine (hg.comp (contDiffOn_id.sub contDiffOn_const) ?_).add contDiffOn_const
    intro u hu
    exact mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp hu)
  · intro x hx ho
    obtain ⟨v, hv, hvR, hvo⟩ := orbit_zoom hr x hx ho
    have hg' := hxg v hvR hvo
    rw [hv, Prod.fst_sub, Prod.snd_sub] at hg'
    exact eq_sub_iff_add_eq.mp hg'

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Stable

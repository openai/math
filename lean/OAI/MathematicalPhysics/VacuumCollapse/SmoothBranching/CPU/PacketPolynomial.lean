module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketJets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbFocus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Calculus for box coordinates and test packets

Ch7. We check the coordinate maps exist globally and allow changes of
variables; they are quadratic locally. We check the cancellation for the
phase of a modulation in these coordinates: the principal symbol applied
to its gradient is stationary at the center.
We prove the basic estimates on test packets (`TestAPI`).
We establish that this coordinate change preserves detection of
**zero** frequency; by demodulation this is the basis for relating
the box tests to Fourier tests in chart coordinates.

We then apply these results for narrow versus planar detection (Ci, Ck).
Here we work with arbitrary bounded bends, not tied to a metric yet.

* The packet pairing criterion for narrow Fourier tests.
* Conversion between narrow tests and planar tests
  (at equal scale), with the precise additive frequency error.
* An estimate on the narrow frequency of a field with a carrier.
* Re-centering by an admissible phase difference.

See `NarrowAPI` and the `ThinAPI` in `WaveAPI` for the interfaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped _root_.ContDiff Topology

namespace Bend
open scoped Extensions.Matrix
open scoped FastInstances FastInstances.Normed NNReal

/-! ## Extending the centered chart -/

/-- A small multiple of a compactly supported additive perturbation gives a diffeo. -/
theorem perturb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {f : E → E}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ e : E ≃ E, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ x, e x = x + ε • f x := by
  obtain ⟨C, b⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  have b₀ := (norm_nonneg _).trans (b 0)
  let ε := (C + 1)⁻¹
  have hC : 0 < C + 1 := by positivity
  have hp : 0 < ε := inv_pos.mpr hC
  refine ⟨ε, hp, ?_⟩
  let g : E → E := ε • f
  have hg : ContDiff ℝ ∞ g := contDiff_const.smul hf
  let L : NNReal := ⟨ε * C, mul_nonneg hp.le b₀⟩
  have lt : (L : ℝ) < 1 := (inv_mul_lt_one₀ hC).2 (lt_add_one _)
  have bound (x) : ‖fderiv ℝ g x‖ ≤ (L : ℝ) := by
    rw [((hf.differentiable (by simp) x).hasFDerivAt.const_smul ε).fderiv,
      norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (b x) hp.le
  have dg := hg.differentiable (by simp)
  have approx : ApproximatesLinearOn (id + g)
      (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap Set.univ L := by
    apply LipschitzOnWith.approximatesLinearOn
    change LipschitzOnWith L (id + g - id) _
    rw [add_sub_cancel_left]
    exact (lipschitzWith_of_nnnorm_fderiv_le dg bound).lipschitzOnWith
  let e := approx.toHomeomorph _ (.inr (by
    change L < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id, inv_one]
    exact lt))
  have se : ContDiff ℝ ∞ e := contDiff_id.add hg
  have unit (x) : IsUnit (1 + fderiv ℝ g x) := by
    rw [← sub_neg_eq_add]
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_neg]
    exact (bound x).trans_lt lt
  refine ⟨e.toEquiv, se,
    e.contDiff_symm (f₀' := fun x => .ofUnit (unit x).unit) ?_ se, fun _ => rfl⟩
  exact fun x => (hasFDerivAt_id x).add (dg x).hasFDerivAt

theorem shrink (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ s : E → ℝ, ContDiff ℝ ∞ s ∧ (∀ x, 0 < s x) ∧ ∀ x, ‖s x • x‖ ≤ 1 := by
  let e := toEuclidean (E := E)
  let c := ‖e.symm.toContinuousLinearMap‖
  have pc : 0 ≤ c := norm_nonneg _
  have p (x) : 0 < c * (‖e x‖ ^ 2 + 1) + 1 := by positivity
  refine ⟨fun x => (c * (‖e x‖ ^ 2 + 1) + 1)⁻¹,
    ((contDiff_const.mul ((e.contDiff.norm_sq ℝ).add contDiff_const)).add
      contDiff_const).inv (fun x => (p x).ne'),
    fun x => inv_pos.mpr (p x), fun x => ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (p x))]
  apply (inv_mul_le_one₀ (p x)).2
  calc
    ‖x‖ = ‖e.symm (e x)‖ := by rw [e.symm_apply_apply]
    _ ≤ c * ‖e x‖ := e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ c * (‖e x‖ ^ 2 + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ pc
      linarith only [sq_nonneg (‖e x‖ - 1/2)]
    _ ≤ _ := (lt_add_one _).le

/-- The fiberwise version. -/
theorem perturbFiber {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    [CompleteSpace E] [CompleteSpace F]
    {f : E × F → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ e : E → F ≃ F,
      ContDiff ℝ ∞ (fun x : E × F => e x.1 x.2) ∧
      ContDiff ℝ ∞ (fun x : E × F => (e x.1).symm x.2) ∧
      ∀ w z, e w z = z + ε • f (w, z) := by
  have hc' : HasCompactSupport (fun x => ((0 : E), f x)) := by
    exact hc.comp_left (g := fun y => ((0 : E), y)) rfl
  obtain ⟨ε, hp, g, hg, hg', he⟩ := perturb (contDiff_const.prodMk hf) hc'
  have h (w z) : (g (w, z)).1 = w := by simp [he]
  have h' (x) : (g.symm x).1 = x.1 := by simpa using (h (g.symm x).1 (g.symm x).2).symm
  refine ⟨ε, hp, fun w => ⟨fun z => (g (w, z)).2, fun z => (g.symm (w, z)).2, ?_, ?_⟩,
    hg.snd, hg'.snd, fun w z => congrArg Prod.snd (he (w, z))⟩
  · intro z
    change (g.symm (w, _)).2 = z
    nth_rw 1 [← h w z]
    exact congrArg Prod.snd (g.symm_apply_apply (w, z))
  · intro z
    change (g (w, _)).2 = z
    nth_rw 1 [← show (g.symm (w, z)).1 = w from h' (w, z)]
    exact congrArg Prod.snd (g.apply_symm_apply (w, z))

theorem coord_smooth : ContDiff ℝ ∞ (fun p : Bend × V 4 => coord p.1 p.2) := by
  unfold coord
  fun_prop

theorem coord_scale (γ : Bend) (z : V 4) (s t : ℝ) :
    coord (s • γ) (t • z) - t • z = (s * t ^ 2) • (coord γ z - z) := by
  funext k
  simp only [Pi.sub_apply, coord, Pi.smul_apply, add_sub_cancel_left, smul_eq_mul]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem chart_ok : IsChart chart := by
  unfold chart
  apply Classical.epsilon_spec
  -- First do this for a small parameter ball by a perturbation.
  let χ : ContDiffBump (0 : Bend × V 4) := ⟨1, 2, one_pos, one_lt_two⟩
  have sf : ContDiff ℝ ∞ (fun p => χ p • (coord p.1 p.2 - p.2)) :=
    χ.contDiff.smul (coord_smooth.sub contDiff_snd)
  obtain ⟨ε, hε, e, se, se', he⟩ := perturbFiber sf χ.hasCompactSupport.smul_right
  -- Then rescale both arguments.
  obtain ⟨s, ss, ps, small⟩ := shrink Bend
  let r (γ) := ε * s γ
  have pr (γ) : r γ ≠ 0 := (mul_pos hε (ps γ)).ne'
  have sr : ContDiff ℝ ∞ (fun p : Bend × V 4 => r p.1) :=
    contDiff_const.mul (ss.comp contDiff_fst)
  let φ (p : Bend × V 4) := (s p.1 • p.1, (r p.1)⁻¹ • p.2)
  have sφ : ContDiff ℝ ∞ φ :=
    ((ss.comp contDiff_fst).smul contDiff_fst).prodMk
      ((sr.inv fun p => pr p.1).smul contDiff_snd)
  let E (γ) : V 4 ≃ V 4 :=
    { toFun := fun z => r γ • e (s γ • γ) ((r γ)⁻¹ • z)
      invFun := fun z => r γ • (e (s γ • γ)).symm ((r γ)⁻¹ • z)
      left_inv z := by
        dsimp only
        rw [inv_smul_smul₀ (pr γ), Equiv.symm_apply_apply, smul_inv_smul₀ (pr γ)]
      right_inv z := by
        dsimp only
        rw [inv_smul_smul₀ (pr γ), Equiv.apply_symm_apply, smul_inv_smul₀ (pr γ)] }
  have hE (γ z) : E γ z = z + χ (φ (γ, z)) • (coord γ z - z) := by
    change r γ • e _ _ = _
    rw [he]
    dsimp only
    rw [coord_scale, smul_add, smul_inv_smul₀ (pr γ)]
    simp only [smul_smul]
    congr 2
    dsimp [φ, r]
    have := ps γ
    field_simp
  refine ⟨E, sr.smul (se.comp sφ), sr.smul (se'.comp sφ), fun γ => ?_, fun z => ?_⟩
  · have lt : ∀ᶠ x in 𝓝 (γ, 0), ‖(φ x).2‖ < 1 :=
      sφ.continuous.snd.norm.continuousAt.eventually
        (gt_mem_nhds (by simp [φ] : ‖(φ (γ, 0)).2‖ < 1))
    filter_upwards [lt] with x hx
    have hχ : χ (φ x) = 1 := by
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (small x.1) hx.le
    rw [hE, Prod.mk.eta, hχ, one_smul, add_sub_cancel]
  · have : coord 0 z = z := by funext; simp [coord]
    rw [hE, this, sub_self, smul_zero, add_zero]

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## The quadratic phase -/

def shift (γ : Bend) (k z : V 4) : V 4 :=
  fun i => k ⬝ᵥ (fun p => symBil (.of (γ p)) z (Pi.single i 1))

section
variable (a : Mat 4 4) (u v w : V 4)

theorem symBil_diag : symBil a v v = bil a v v := by unfold symBil; ring
theorem symBil_comm : symBil a v w = symBil a w v := by unfold symBil; rw [add_comm]

theorem symBil_add : symBil a (u + v) w = symBil a u w + symBil a v w := by
  unfold symBil bil
  rw [add_dotProduct, Matrix.mulVec_add, dotProduct_add]
  ring

theorem symBil_smul (r : ℝ) : symBil a (r • v) w = r • symBil a v w := by
  unfold symBil bil
  rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul]
  simp only [smul_eq_mul]; ring

theorem symBil_add' : symBil a u (v + w) = symBil a u v + symBil a u w := by
  rw [symBil_comm, symBil_add, symBil_comm a v, symBil_comm a w]

theorem symBil_smul' (r : ℝ) : symBil a v (r • w) = r • symBil a v w := by
  rw [symBil_comm, symBil_smul, symBil_comm]

theorem symBil_add_left (b : Mat 4 4) : symBil (a + b) v w = symBil a v w + symBil b v w := by
  simp only [symBil, bil, Matrix.add_mulVec, dotProduct_add]
  ring

theorem symBil_smul_left (r : ℝ) : symBil (r • a) v w = r • symBil a v w := by
  simp only [symBil, bil, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring
end

section
variable (γ : Bend) (k z : V 4)

theorem shift_add (w : V 4) : shift γ k (z + w) = shift γ k z + shift γ k w := by
  funext i
  simp only [shift, symBil_add, Pi.add_apply]
  exact dotProduct_add k _ _

theorem shift_smul (r : ℝ) : shift γ k (r • z) = r • shift γ k z := by
  funext i
  simp only [shift, symBil_smul, Pi.smul_apply]
  exact dotProduct_smul r _ _

theorem shift_zero : shift γ k 0 = 0 := by
  simpa only [zero_smul] using shift_smul γ k 0 0

theorem shift_add_k (k' : V 4) : shift γ (k + k') z = shift γ k z + shift γ k' z :=
  funext fun _ => add_dotProduct ..

theorem shift_smul_k (r : ℝ) : shift γ (r • k) z = r • shift γ k z :=
  funext fun _ => smul_dotProduct ..

theorem shift_add_left (δ : Bend) : shift (γ + δ) k z = shift γ k z + shift δ k z := by
  funext i
  change k ⬝ᵥ (fun p => symBil (Matrix.of (γ p) + Matrix.of (δ p)) z _) = _
  simp only [symBil_add_left]
  exact dotProduct_add k _ _

theorem shift_smul_left (r : ℝ) : shift (r • γ) k z = r • shift γ k z := by
  funext i
  change k ⬝ᵥ (fun p => symBil (r • Matrix.of (γ p)) z _) = _
  simp only [symBil_smul_left]
  exact dotProduct_smul r _ _

theorem shift_zero_left : shift 0 k z = 0 := by
  simpa only [zero_smul] using shift_smul_left 0 k z 0

theorem coord_apply (p : Fin 4) :
    coord γ z p = z p + (1/2 : ℝ) * (z ⬝ᵥ Matrix.of (γ p) *ᵥ z) := by
  unfold coord
  rw [one_div_mul_eq_div]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem coord_cd : ContDiff ℝ ∞ (coord γ) :=
  coord_smooth.comp (contDiff_const.prodMk contDiff_id)

theorem pd_quad {a : V 4 → Mat 4 4} {g : V 4 → V 4}
    (i : Fin 4) (ha : DifferentiableAt ℝ a z) (hg : DifferentiableAt ℝ g z) :
    pd i (fun y => g y ⬝ᵥ a y *ᵥ g y) z =
      bil (pd i a z) (g z) (g z) + 2 * symBil (a z) (g z) (pd i g z) := by
  rw [pd_dotProduct hg (ha.matrix_mulVec hg), pd_matrix_mulVec ha hg,
    dotProduct_add]
  unfold symBil bil
  ring

theorem pd_coord (i : Fin 4) :
    pd i (coord γ) z =
      Pi.single i 1 + (fun p => symBil (.of (γ p)) z (Pi.single i 1)) := by
  funext p
  have d : DifferentiableAt ℝ id z := differentiableAt_id
  rw [← pd_apply ((coord_cd γ).differentiable (by simp) z), Pi.add_apply]
  simp only [coord_apply]
  change pd i (fun w => id w p + (1/2 : ℝ) * (id w ⬝ᵥ Matrix.of (γ p) *ᵥ id w)) z = _
  rw [pd_fun_add, pd_apply d, pd_const_mul,
    pd_quad z i (differentiableAt_const _) d, pd_const, pd_id]
  · simp [bil]
  · fun_prop
  · exact (d.dotProduct ((differentiableAt_const _).matrix_mulVec d)).const_mul _

theorem grad_phase (b : Beam) :
    grad (boxPhase γ b) z = b.k + shift γ b.k (z - b.x) := by
  let f (y : V 4) := id y - b.x
  have h : DifferentiableAt ℝ f z :=
    differentiableAt_id.sub_const _
  have d := (coord_cd γ).differentiable (by simp) (f z)
  funext i
  change pd i (fun y => b.k ⬝ᵥ coord γ (f y)) z = _
  have h' : DifferentiableAt ℝ (fun y => coord γ (f y)) z :=
    without_expected_type d.comp z h
  rw [pd_dotProduct (differentiableAt_const _) h', pd_const,
    zero_dotProduct, zero_add, pd_fun_comp d h]
  unfold f
  rw [pd_sub_const, pd_id]
  change b.k ⬝ᵥ pd i (coord γ) (z - b.x) = _
  rw [pd_coord, dotProduct_add, dotProduct_single_one]
  rfl

def shiftL : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := shift γ k
      map_add' := shift_add γ k
      map_smul' := fun r z => shift_smul γ k z r }

theorem pd_grad_phase (b : Beam) (i : Fin 4) :
    pd i (grad (boxPhase γ b)) z = shift γ b.k (Pi.single i 1) := by
  rw [show grad (boxPhase γ b) = fun y => b.k + shiftL γ b.k (id y - b.x)
    from funext (fun y => grad_phase γ y b)]
  rw [pd_const_add, pd_clm_comp _ (differentiableAt_id.sub_const _), pd_sub_const, pd_id]
  rfl
end

/-! ## Christoffel algebra -/

section
variable (a : Mat 4 4) (d : V 4 →L[ℝ] Mat 4 4) (k u v : V 4)

theorem connect_comm : connect a d k u v = connect a d k v u := by
  unfold connect
  rw [symBil_comm (d (a *ᵥ k)), add_comm]

theorem connect_null (h : a.det ≠ 0) :
    connect a d k u (a *ᵥ k) = -(bil (d u) k k) / 2 := by
  rw [connect, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec, symBil_comm (d (a *ᵥ k)), add_sub_cancel_right, symBil_diag]

theorem connect_add (w : V 4) :
    connect a d k u (v + w) = connect a d k u v + connect a d k u w := by
  simp only [connect, Matrix.mulVec_add, map_add, symBil_add', symBil_add_left]
  ring

theorem connect_add_k (k' : V 4) :
    connect a d (k + k') u v = connect a d k u v + connect a d k' u v := by
  simp only [connect, Matrix.mulVec_add, map_add, symBil_add, symBil_add_left]
  ring

theorem connect_smul (r : ℝ) : connect a d k u (r • v) = r • connect a d k u v := by
  simp only [connect, Matrix.mulVec_smul, map_smul, symBil_smul', symBil_smul_left, smul_eq_mul]
  ring

theorem connect_smul_k (r : ℝ) : connect a d (r • k) u v = r • connect a d k u v := by
  simp only [connect, Matrix.mulVec_smul, map_smul, symBil_smul, symBil_smul_left, smul_eq_mul]
  ring
end

theorem coords {f : V 4 → ℝ} (ha : ∀ u v, f (u + v) = f u + f v)
    (hs : ∀ (r : ℝ) u, f (r • u) = r • f u) (u : V 4) :
    u ⬝ᵥ (fun i => f (Pi.single i 1)) = f u := by
  let F : V 4 →ₗ[ℝ] ℝ := ⟨⟨f, ha⟩, hs⟩
  have h : (∑ i, u i • (Pi.single i 1 : V 4)) = u := by
    funext
    simp [Pi.single_apply]
  apply_fun F at h
  simp only [map_sum, map_smul] at h
  exact h

theorem ofMetric_single (a : Mat 4 4) (d : V 4 →L[ℝ] Mat 4 4) (p i j : Fin 4) :
    symBil (.of (ofMetric a d p)) (Pi.single i 1) (Pi.single j 1) =
      connect a d (Pi.single p 1) (Pi.single i 1) (Pi.single j 1) := by
  simp only [symBil, bil, Matrix.mulVec, ofMetric,
    single_one_dotProduct, dotProduct_single_one, Matrix.of_apply]
  rw [connect_comm a d _ (Pi.single j 1)]
  ring

theorem shift_ofMetric (a : Mat 4 4) (d : V 4 →L[ℝ] Mat 4 4) (k v : V 4) (i : Fin 4) :
    shift (ofMetric a d) k (Pi.single i 1) ⬝ᵥ v = connect a d k (Pi.single i 1) v := by
  rw [dotProduct_comm, ← coords (connect_add a d k _) (fun r u => connect_smul a d k _ u r) v]
  congr 1
  funext j
  simp only [shift, ofMetric_single]
  exact coords (f := fun b => connect a d b _ _)
    (fun _ _ => connect_add_k ..) (fun _ _ => connect_smul_k ..) k

theorem symBil_eq {a : Mat 4 4} (h : a.IsSymm) (u v : V 4) :
    symBil a u v = v ⬝ᵥ a *ᵥ u := by
  have : u ⬝ᵥ a *ᵥ v = v ⬝ᵥ a *ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.eq, dotProduct_comm]
  unfold symBil bil
  rw [this]
  ring

/-- In the gradient of the adapted phase, the quadratic
principal symbol is stationary at the center. -/
theorem stationary {a : V 4 → Mat 4 4} {b : Beam}
    (ha : DifferentiableAt ℝ a b.x) (hs : (a b.x).IsSymm) (hd : (a b.x).det ≠ 0) :
    let g := grad (boxPhase (ofMetric (a b.x) (fderiv ℝ a b.x)) b)
    fderiv ℝ (fun y => bil (a y) (g y) (g y)) b.x = 0 := by
  intro g
  let γ := ofMetric (a b.x) (fderiv ℝ a b.x)
  have eg : g = fun y => b.k + shiftL γ b.k (y - b.x) :=
    funext fun y => grad_phase _ _ _
  have dg : DifferentiableAt ℝ g b.x := by rw [eg]; fun_prop
  have center : g b.x = b.k := by simp only [eg, sub_self, map_zero, add_zero]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [fderiv_apply_eq_sum_pd]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold bil
  rw [pd_quad _ i ha dg, center, symBil_eq hs]
  dsimp only [g]
  rw [pd_grad_phase, shift_ofMetric, connect_null _ _ _ _ hd]
  unfold pd
  simp only [smul_eq_mul]
  ring

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {a : E → Mat 4 4} {u v : E → V 4}

theorem smooth_symBil
    (ha : ContDiffAt ℝ ∞ a x) (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => symBil (a y) (u y) (v y)) x :=
  ((hu.dotProduct (ha.matrix_mulVec hv)).add
    (hv.dotProduct (ha.matrix_mulVec hu))).div_const _

theorem smooth_connect {d : E → V 4 →L[ℝ] Mat 4 4}
    (ha : ContDiffAt ℝ ∞ a x) (hd : ContDiffAt ℝ ∞ d x)
    (hne : (a x).det ≠ 0) (p q r : V 4) :
    ContDiffAt ℝ ∞ (fun y => connect (a y) (d y) p q r) x := by
  have h := ha.matrix_inv hne
  exact (((smooth_symBil (hd.clm_apply contDiffAt_const) contDiffAt_const
    (h.matrix_mulVec contDiffAt_const)).add
    (smooth_symBil (hd.clm_apply contDiffAt_const) contDiffAt_const
      (h.matrix_mulVec contDiffAt_const))).sub
    (smooth_symBil (hd.clm_apply (ha.matrix_mulVec contDiffAt_const))
      (h.matrix_mulVec contDiffAt_const) (h.matrix_mulVec contDiffAt_const))).neg.div_const _
end

theorem smooth_ofMetric {x : Mat 4 4 × (V 4 →L[ℝ] Mat 4 4)} (h : x.1.det ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry ofMetric) x :=
  contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ =>
    smooth_connect contDiffAt_fst contDiffAt_snd h _ _ _

theorem shift_smooth :
    ContDiff ℝ ∞ (fun p : Bend × V 4 × V 4 => shift p.1 p.2.1 p.2.2) := by
  refine contDiff_pi.mpr fun i => contDiff_snd.fst.dotProduct
    (contDiff_pi.mpr fun q => contDiff_iff_contDiffAt.mpr fun _ =>
      smooth_symBil ?_ contDiffAt_snd.snd contDiffAt_const)
  change ContDiffAt ℝ ∞ (fun p : Bend × V 4 × V 4 => p.1 q) _
  exact contDiffAt_pi.mp contDiffAt_fst q

/-! ## Changes of variables -/

def jac (e : V 4 ≃ V 4) (z : V 4) : ℝ :=
  |(fderiv ℝ e z).det|

theorem det_ne {e : V 4 ≃ V 4}
    (h : Differentiable ℝ e) (h' : Differentiable ℝ e.symm) (z) :
    (fderiv ℝ e z).det ≠ 0 := by
  have hcomp : (fderiv ℝ e.symm (e z)).det * (fderiv ℝ e z).det = 1 := by
    unfold ContinuousLinearMap.det
    rw [← LinearMap.det_comp]
    change ((fderiv ℝ e.symm (e z)).comp _).det = _
    rw [← fderiv_comp z (h' _) (h z), e.symm_comp_self, fderiv_id]
    exact LinearMap.det_id
  exact right_ne_zero_of_mul_eq_one hcomp

theorem det_smooth : ContDiff ℝ ∞ (fun f : V 4 →L[ℝ] V 4 => f.det) := by
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  refine (contDiff_matrix.mpr fun i j => ?_).matrix_det
  simp only [LinearMap.toMatrix'_apply]
  exact contDiff_pi.mp (contDiff_id.clm_apply contDiff_const) i

theorem slice_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → V 4 ≃ V 4) (h : ContDiff ℝ ∞ (fun p : E × V 4 => g p.1 p.2)) (x : E) :
    ContDiff ℝ ∞ (g x) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem jac_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : E → V 4 ≃ V 4} (h : ContDiff ℝ ∞ (fun p : E × V 4 => e p.1 p.2))
    (h' : ContDiff ℝ ∞ (fun p : E × V 4 => (e p.1).symm p.2)) :
    ContDiff ℝ ∞ (fun p : E × V 4 => jac (e p.1) p.2) := by
  have h₀ : ContDiff ℝ ∞ (fun p : E × V 4 => fderiv ℝ (e p.1) p.2) := by
    refine ContDiff.fderiv (m := ∞) (f := fun p : E × V 4 => ⇑(e p.1)) ?_ contDiff_snd (by simp)
    exact h.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (det_smooth.comp h₀).norm ℝ fun p =>
    det_ne ((slice_cd e h p.1).differentiable (by simp))
      ((slice_cd (fun x => (e x).symm) h' p.1).differentiable (by simp)) p.2

theorem jac_chart_smooth :
    ContDiff ℝ ∞ (fun p : Bend × V 4 => jac (chart p.1) p.2) :=
  jac_smooth (e := chart) chart_ok.smooth chart_ok.symm_smooth

theorem jac_symm_smooth :
    ContDiff ℝ ∞ (fun p : Bend × V 4 => jac (chart p.1).symm p.2) :=
  jac_smooth (e := fun γ => (chart γ).symm) chart_ok.symm_smooth chart_ok.smooth

theorem chart_cd (γ : Bend) : ContDiff ℝ ∞ (chart γ) :=
  slice_cd _ chart_ok.smooth γ

theorem chart_symm_cd (γ : Bend) : ContDiff ℝ ∞ (chart γ).symm :=
  slice_cd (fun δ => (chart δ).symm) chart_ok.symm_smooth γ

open MeasureTheory

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_jac {e : V 4 ≃ V 4} (h : ContDiff ℝ ∞ e) (f : V 4 → F) :
    ∫ z, f z = ∫ z, jac e z • f (e z) := by
  have t := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => (h.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    e.injective.injOn f
  rwa [Set.image_univ, e.surjective.range_eq, setIntegral_univ, setIntegral_univ] at t

theorem integral_to_chart (γ : Bend) (x : V 4) (f : V 4 → F) :
    ∫ z, f z = ∫ y, jac (chart γ) (y - x) • f (chart γ (y - x)) :=
  (integral_jac (chart_cd γ) f).trans (integral_sub_right_eq_self _ x).symm

theorem integral_from_chart (γ : Bend) (x : V 4) (f : V 4 → F) :
    ∫ y, f y = ∫ z, jac (chart γ).symm z • f (x + (chart γ).symm z) :=
  (integral_add_left_eq_self f x).symm.trans (integral_jac (chart_symm_cd γ) _)

end Bend

open Param Ultra
open scoped FastInstances FastInstances.Normed

/-! ## Typed quadratic phases -/

namespace Bend

-- Specialization helps instance search on nested CLMs.

def toContinuous {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] F) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap f

def shiftLL (γ : Bend) : V 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  toContinuous
    { toFun := shiftL γ
      map_add' _ _ := ContinuousLinearMap.ext fun _ => shift_add_k ..
      map_smul' _ _ := ContinuousLinearMap.ext fun _ => shift_smul_k .. }

def shiftLLL : Bend →L[ℝ] V 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  toContinuous
    { toFun := shiftLL
      map_add' γ δ := ContinuousLinearMap.ext fun k =>
        ContinuousLinearMap.ext fun z => by exact shift_add_left γ k z δ
      map_smul' r γ := ContinuousLinearMap.ext fun k =>
        ContinuousLinearMap.ext fun z => by exact shift_smul_left γ k z r }

lemma phase_smooth (γ : Bend) (b : Beam) : ContDiff ℝ ∞ (boxPhase γ b) :=
  contDiff_const.dotProduct ((coord_cd γ).comp (contDiff_id.sub contDiff_const))

variable [Scale] [Fact Scale.Ok]
variable {x y : Hy (V 4)} {b : Hy Beam} {p r s t : Hy ℝ} {γ : Hy Bend}

omit [Fact Scale.Ok] in
lemma zero_cost {u : Hy ℝ} (h : Lim u) : u ≲[sub] hh ^ (0 : ℝ) := by
  simpa only [Real.rpow_zero] using h.mono level_le_sub

lemma typed_sub (h : Mic p x y) : Typed p p (fun z => z - x) y := by
  have h' : Typed p p (fun z => (z - y) + (y - x)) y :=
    Typed.id_sub.add (Typed.const h.bound)
  simpa only [sub_add_sub_cancel] using h'

/-- Uniformly slow smooth functions of the bend and displacement. -/
lemma typed_local {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Bend × V 4 → F}
    (hf : ContDiff ℝ ∞ f) (hg : Lim ‖γ‖) (hy : Mic 0 x y) :
    Typed 0 0 (fun z => f (γ, z - x)) y :=
  (((Warm.of_lim hg).prodMk (Warm.of_lim hy.tiny.bound)).typed (.const f)
    (.of_forall fun _ _ => hf.contDiffAt)).comp (f := fun z => (γ, z - x))
      ((Typed.const (zero_cost hg)).prodMk (typed_sub hy))

lemma phase_typed_bound (hg : Lim ‖γ‖) (hb : ‖b.k‖ ≲[sub] hh ^ r) (hy : Mic 0 b.x y) :
    Typed 0 r (boxPhase γ b) y :=
  ((Typed.const hb).bilinear dotProductB (typed_local coord_smooth hg hy)).congr_cost
    (.of_forall (add_zero _))

lemma phase_typed (hg : Lim ‖γ‖) (fr : Freq b.k r) (hy : Mic 0 b.x y) :
    Typed 0 (-r) (boxPhase γ b) y :=
  phase_typed_bound hg fr.bound hy

lemma shift_typed {g : Hy (V 4 → Bend)} {k z : Hy (V 4 → V 4)}
    (hg : Typed p r g y) (hk : Typed p s k y) (hz : Typed p t z y) :
    Typed p (r + s + t) (fun x => shift (g x) (k x) (z x)) y :=
  (hg.bilinear shiftLLL hk).clm_apply hz

lemma grad_typed (hg : Lim ‖γ‖) (fr : Freq b.k r) (hy : Mic p b.x y) :
    Typed p (p - r) (fun x => grad (boxPhase γ b) x - b.k) y := by
  simp only [grad_phase, add_sub_cancel_left]
  exact (shift_typed (Typed.const (zero_cost hg)) (Typed.const fr.bound) (typed_sub hy)).congr_cost
    (.of_forall (by intro; rw [zero_add, neg_add_eq_sub]))

end Bend

/-! ## Single test -/

lemma boxPhase_neg (γ : Bend) (b : Beam) (z : V 4) :
    boxPhase γ b.neg z = -boxPhase γ b z :=
  neg_dotProduct ..

namespace Bent

variable [Scale] {σ : Hy ℝ} {b : Hy Beam} {γ : Hy Bend} {X : Hy CFld}

lemma smooth (h : Bent γ σ b X) : Ev (ContDiff ℝ ∞ X) := by
  obtain ⟨a, ha, e⟩ := h
  filter_upwards [ha.smooth, e] with i c e
  rw [funext e]
  exact (Micro.contDiff_cis.comp (Bend.phase_smooth γ b)).smul c

lemma supp (h : Bent γ σ b X) : MicSupp σ b.x X := by
  obtain ⟨a, ha, e⟩ := h
  intro y hy
  apply ha.supp
  filter_upwards [e, hy] with i e nt eq
  exact nt (by rw [e, eq, smul_zero])

lemma value (h : Bent γ σ b X) (y : Hy (V 4)) : ‖X y‖ ≲[sub] 1 := by
  obtain ⟨a, ha, e⟩ := h
  have v := (ha.small y).val
  simp only [Real.rpow_zero] at v
  exact .trans (.of_ev_eq (e.mono fun he => by
    dsimp only at he
    rw [he y, norm_smul, Micro.norm_cis, one_mul])) v

variable [Fact Scale.Ok]

lemma conj (h : Bent γ σ b X) : Bent γ σ b.neg (star X) := by
  obtain ⟨a, ha, e⟩ := h
  refine ⟨fun y => star (a y), ⟨ha.smooth.mono (fun c => (starL' ℝ).contDiff.comp c),
    fun y => (ha.small y).star, ?_⟩, ?_⟩
  · exact fun y hy => ha.supp _ (hy.mono fun e => mt (fun h => by simp only [h, star_zero]) e)
  · filter_upwards [e] with i e y
    rw [Pi.star_apply, e, star_smul, Complex.star_def, Micro.conj_cis, boxPhase_neg]

lemma typed (h : Bent γ σ b X) {r : Hy ℝ} (hg : Lim ‖γ‖)
    (hp : Ev (0 ≤ σ)) (fr : Freq b.k r) (y : Hy (V 4)) :
    Typed (max σ r) 0 X y := by
  by_cases hy : Mic σ b.x y
  · have m := (Bend.phase_typed hg fr hy.zero).cis_finer
      (q := max σ r) (hp.mono le_max_of_le_left)
      (.of_forall (by intro; rw [sub_zero, neg_add_eq_sub]; exact sub_nonneg.mpr (le_max_right ..)))
    obtain ⟨a, ha, e⟩ := h
    exact ((m.csmul ((ha.small y).mono_p (.of_forall (le_max_left ..)))).congr_cost
      (.of_forall (zero_add _))).congr (e.mono fun h => Filter.Eventually.of_forall h)
  · exact Typed.zero.congr (h.supp.zero_nhds hy)

end Bent

/-! ## Pair estimates -/

namespace Packet

open MeasureTheory EAlg

def dotC : Ten ℂ →L[ℂ] Ten ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℂ ℂ))

lemma dot_bound {x y : Hy (Ten ℂ)} {b : Budget} :
    ‖star x ⬝ᵥ y‖ ≲[b] ‖x‖ * ‖y‖ :=
  b.of_bound (.of_at ‖dotC‖ (.of_forall (by
    intro
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity), ← mul_assoc,
      ← norm_star (x := x)]
    exact dotC.le_opNorm₂ _ _)))

variable [Scale]

lemma continuous_of_supp {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Hy (E → F)} {x : Hy E} {p : Hy ℝ}
    (hs : MicSupp p x f) (hc : MicCont p f x) :
    Ev (Continuous f) := by
  simp only [continuous_iff_continuousAt]
  refine ev_forall.mpr fun y => ?_
  by_cases h : Mic p x y
  · exact hc y h
  · exact (hs.zero_nhds h).mono fun e => continuousAt_const.congr e.symm

lemma rough_integral_witness {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Hy ℝ} {x : Hy (V n)} {f : Hy (V n → E)} (ok : Scale.Ok) (hs : MicSupp p x f) :
    ∃ y : Hy (V n), Mic p x y ∧ ‖∫ z, f z‖ ≲[sub] ‖f y‖ := by
  have h : MicSupp 0 x f := fun _ hy => (hs _ hy).zero
  obtain ⟨y, _, h⟩ := h.integral_witness ok
  simp only [mul_zero, Real.rpow_zero, mul_one] at h
  by_cases e : Ev (f y = 0)
  · refine ⟨x, Mic.refl x, h.trans ?_⟩
    exact .trans (.of_ev_eq (e.mono fun e => norm_eq_zero.mpr e)) .zero
  · exact ⟨y, hs y (ev_not.mpr e), h⟩

variable {σ : Hy ℝ} {x : Hy (V 4)} {X f g : Hy CFld}

lemma pair_eq_of_eq (hs : MicSupp σ x X)
    (he : ∀ y : Hy (V 4), Mic σ x y → Ev (f y = g y)) :
    Ev (pair X f = pair X g) := by
  have h : Ev (∀ y, star (X y) ⬝ᵥ f y = star (X y) ⬝ᵥ g y) := by
    refine ev_forall.mpr fun y => ?_
    by_cases e : Ev (X y = 0)
    · exact e.mono fun e => by rw [e, star_zero, zero_dotProduct, zero_dotProduct]
    · exact (he y (hs y (ev_not.mpr e))).mono fun e => by rw [e]
  exact h.mono fun e => by rw [pair_def, pair_def, funext e]

lemma pair_supp (hs : MicSupp σ x X) :
    MicSupp σ x (fun y => star (X y) ⬝ᵥ f y) := by
  intro y hy
  apply hs
  filter_upwards [hy] with i h e
  exact h (by rw [e, star_zero, zero_dotProduct])

lemma pair_integrable (hs : MicSupp σ x X) (hc : MicCont σ X x) (hf : MicCont σ f x) :
    Ev (Integrable (fun y => star (X y) ⬝ᵥ f y)) := by
  have h := pair_supp (f := @f) hs
  have h' := continuous_of_supp h fun y hy =>
    ((hc y hy).and (hf y hy)).mono fun ⟨u, v⟩ =>
      (dotC.continuous.continuousAt.comp u.star).clm_apply v
  exact (h'.and h.hasCompactSupport).mono fun ⟨u, v⟩ =>
    u.integrable_of_hasCompactSupport v

lemma pair_witness (ok : Scale.Ok) (hs : MicSupp σ x X)
    (hc : MicCont σ X x) (hf : MicCont σ f x) :
    ∃ y : Hy (V 4), Mic σ x y ∧ ‖pair X f‖ ≲[sub] ‖X y‖ * ‖f y‖ := by
  obtain ⟨y, hy, h⟩ := rough_integral_witness ok (pair_supp (f := @f) hs)
  exact ⟨y, hy, .trans (.of_ev_eq
    ((pair_integrable hs hc hf).mono fun e => congrArg norm (pair_eq e))) (h.trans dot_bound)⟩

end Packet

lemma BoxTest.micSupp [Scale] {σ : Hy ℝ} {b : Hy Beam} {X : Hy CFld}
    (h : BoxTest σ b X) : MicSupp σ b.x X := by
  obtain ⟨_, _, h⟩ := h
  exact h.supp

lemma BoxTest.micCont [Scale] {σ : Hy ℝ} {b : Hy Beam} {X : Hy CFld}
    (h : BoxTest σ b X) : MicCont σ X b.x := by
  obtain ⟨_, _, h⟩ := h
  exact fun _ _ => h.smooth.mono fun c => c.continuous.continuousAt

theorem makeTestAPI : TestAPI where
  boxPhase_typed := Bend.phase_typed
  grad_boxPhase hg fr hy := (Bend.grad_typed hg fr hy).val
  smooth := by rintro _ _ _ _ ⟨_, _, h⟩; exact h.smooth
  supp h := h.micSupp _
  tsupp h := h.micSupp.tsupport _
  hasCompactSupport h := h.micSupp.hasCompactSupport
  conj := by rintro _ _ _ _ _ ⟨_, hg, h⟩; exact ⟨_, hg, h.conj⟩
  value h := by obtain ⟨_, _, h⟩ := h; exact h.value
  typed h _ hp fr := by obtain ⟨_, hg, h⟩ := h; exact h.typed hg hp fr
  pair_congr h := Packet.pair_eq_of_eq h.micSupp
  pair_integrable h := Packet.pair_integrable h.micSupp h.micCont
  pair_bound h hf v := by
    obtain ⟨y, hy, k⟩ := Packet.pair_witness scaleOk h.micSupp h.micCont hf
    obtain ⟨_, _, h⟩ := h
    exact k.trans (by simpa only [one_mul] using (h.value y).mul (v y hy))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.makeTestAPI

/-! ## Estimates on the centered chart

`home γ x` is the map from chart coordinates to physical coordinates,
sending zero to `x`. It and its inverse are "slow" in our sense:
good maps for pulling back tests (at the center).
-/

namespace Packet

def home (γ : Bend) (x : V 4) : V 4 ≃ V 4 where
  toFun z := x + (Bend.chart γ).symm z
  invFun y := Bend.chart γ (y - x)
  left_inv z := by simp
  right_inv y := by simp

def pull {E : Type} (γ : Bend) (x : V 4) (f : V 4 → E) : V 4 → E :=
  fun z => f (home γ x z)

open Bend

theorem chart_center (γ : Bend) : chart γ 0 = 0 := by
  refine ((chart_ok.eq γ).self_of_nhds).trans ?_
  change coord γ 0 = 0
  funext; simp [coord]

theorem symm_chart_center (γ : Bend) : (chart γ).symm 0 = 0 :=
  (chart γ).symm_apply_eq.mpr (chart_center γ).symm

theorem home_zero (γ : Bend) (x : V 4) : home γ x 0 = x := by
  change x + (chart γ).symm 0 = x
  rw [symm_chart_center, add_zero]

theorem home_smooth (γ : Bend) (x : V 4) : ContDiff ℝ ∞ (home γ x) :=
  contDiff_const.add (chart_symm_cd γ)

variable [Scale]

structure Slow (x y : Hy (V 4)) (e : Hy (V 4 ≃ V 4)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ e)
  mic {p : Hy ℝ} {z : Hy (V 4)} : Mic p x z → Mic p y (e z)
  typed {z : Hy (V 4)} : Mic 0 x z → Typed 0 0 (fun w => e w - y) z
  volume : ∃ q : Hy (V 4 → ℝ),
    Ev (∀ f : V 4 → ℂ, ∫ z, f z = ∫ z, q z • f (e z)) ∧
    ∀ z : Hy (V 4), Mic 0 x z → Typed 0 0 q z

variable {x y z : Hy (V 4)} {p a : Hy ℝ} {γ : Hy Bend}

lemma home_mic_aux {f : Bend × V 4 → V 4} (hf : ContDiff ℝ ∞ f)
    (h₀ : ∀ g : Bend, f (g, 0) = 0) (hg : Lim ‖γ‖) (hz : Mic p 0 z) :
    Mic p 0 (f (γ, z)) := by
  have h := (Mic.refl γ).prodMk hz
  have h' := (Warm.of_lim hg).prodMk (Warm.of_std (P := fun _ => True)
    (.const (0 : V 4)) (.of_forall trivial))
  suffices Mic p (f (γ, 0)) (f (γ, z)) by simpa only [h₀] using this
  refine h.smooth fun u hu =>
    ⟨.of_forall (hf.differentiable (by simp) _),
      (h'.perturb hu.tiny).limited (.const _)
        (.of_forall fun _ _ => (hf.continuous_fderiv (by simp)).continuousAt)⟩

lemma home_mic (hg : Lim ‖γ‖) (hz : Mic p 0 z) :
    Mic p x (home γ x z) :=
  (home_mic_aux chart_ok.symm_smooth symm_chart_center hg hz).of_closer
    (.of_forall (by intro; change ‖x + (chart γ).symm z - x‖ ≤ _; simp))

lemma symm_home_mic (hg : Lim ‖γ‖) (hy : Mic p x y) :
    Mic p 0 ((home γ x).symm y) :=
  without_expected_type home_mic_aux (z := y - x) chart_ok.smooth chart_center hg
    (hy.of_closer (.of_forall (by simp)))

lemma chart_eq (hg : Lim ‖γ‖) (hz : Mic p 0 z) :
    Ev (chart γ z = coord γ z) := by
  have m := (Warm.of_lim hg).prodMk
    ((Warm.of_std (P := (· = 0)) (.const (0 : V 4)) (.of_forall rfl)).perturb hz.tiny)
  refine m.ev (Q := fun w => chart w.1 w.2 = coord w.1 w.2) (.const _) (.of_forall ?_)
  rintro _ ⟨δ, w⟩ ⟨-, hw⟩
  change w = 0 at hw
  subst w
  exact chart_ok.eq δ

lemma phase_home {b : Hy Beam} (hg : Lim ‖γ‖) (hz : Mic p 0 z) :
    Ev (boxPhase γ b (home γ b.x z) = b.k ⬝ᵥ z) := by
  have h := chart_eq hg (home_mic_aux chart_ok.symm_smooth symm_chart_center hg hz)
  filter_upwards [h] with i e
  change b.k ⬝ᵥ coord γ (b.x + _ - _) = _
  rw [add_sub_cancel_left, ← e, Equiv.apply_symm_apply]

lemma typed_local_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact Scale.Ok] {f : Bend × V 4 → F}
    (hf : ContDiff ℝ ∞ f) (hg : Lim ‖γ‖) (hz : Mic 0 0 z) :
    Typed 0 0 (fun w => f (γ, w)) z := by
  simpa only [sub_zero] using typed_local hf hg hz

lemma home_slow [Fact Scale.Ok] (hg : Lim ‖γ‖) :
    Slow 0 x (home γ x) where
  smooth := .of_forall (home_smooth ..)
  mic := home_mic hg
  typed {z} hz := by
    change Typed _ _ (fun w => x + (chart γ).symm w - x) _
    simp only [add_sub_cancel_left]
    exact without_expected_type typed_local_zero chart_ok.symm_smooth hg hz
  volume := ⟨Bend.jac (chart γ).symm, .of_forall (integral_from_chart γ x),
    fun _ hz => without_expected_type typed_local_zero jac_symm_smooth hg hz⟩

lemma symm_home_slow [Fact Scale.Ok] (hg : Lim ‖γ‖) :
    Slow x 0 (home γ x).symm where
  smooth := .of_forall (without_expected_type (chart_cd γ).comp
    (contDiff_id.sub (contDiff_const (c := x))))
  mic := symm_home_mic hg
  typed hz := by
    simp only [sub_zero]
    exact without_expected_type typed_local chart_ok.smooth hg hz
  volume := ⟨fun y => Bend.jac (chart γ) (y - x), .of_forall (integral_to_chart γ x),
    fun _ hy => without_expected_type typed_local jac_chart_smooth hg hy⟩

namespace Slow
variable {e : Hy (V 4 ≃ V 4)}
variable {E : Type} [NormedAddCommGroup E] {f : Hy (V 4 → E)}

lemma mic_back (he : Slow y x e.symm) (hz : Mic p y (e z)) :
    Mic p x z := by
  simpa only [Equiv.symm_apply_apply] using he.mic hz

lemma cont (he : Slow x y e) (hf : MicCont p f y) :
    MicCont p (fun z => f (e z)) x := by
  intro z hz
  filter_upwards [he.smooth, hf _ (he.mic hz)] with i u v
  exact v.comp u.continuous.continuousAt

lemma micMod (he : Slow x y e) (hf : MicMod p f y) :
    MicMod p (fun z => f (e z)) x :=
  ⟨he.cont hf.1, fun _ hz => hf.2 _ (he.mic hz)⟩

variable [Fact Scale.Ok]

lemma center (he : Slow x y e) (hz : Mic 0 x z) :
    Typed 0 0 (fun w => e w - e z) z := by
  simpa only [sub_sub_sub_cancel_right] using (he.typed hz).center

lemma compose [NormedSpace ℝ E] (he : Slow x y e)
    (hz : Mic 0 x z) (hp : Ev (0 ≤ p)) (hf : Typed p a f (e z)) :
    Typed p a (fun w => f (e w)) z :=
  hf.precomp_zero hp (he.center hz)

lemma typed_iff [NormedSpace ℝ E] (he : Slow x y e) (he' : Slow y x e.symm)
    (hz : Mic 0 x z) (hp : Ev (0 ≤ p)) :
    Typed p a (fun w => f (e w)) z ↔ Typed p a f (e z) := by
  refine ⟨fun h => ?_, he.compose hz hp⟩
  simpa only [Equiv.apply_symm_apply] using he'.compose (he.mic hz) hp
    (h.congr_point (.of_forall (e.symm_apply_apply z).symm))

end Slow

variable [Fact Scale.Ok]

lemma typed_off {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {q : Hy ℝ} (hs : MicSupp p x f) (hy : ¬ Mic p x y) :
    Typed q a f y :=
  Typed.zero.congr (hs.zero_nhds hy)

lemma typed_all {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {q : Hy ℝ} (hs : MicSupp p x f)
    (hf : ∀ y : Hy (V 4), Mic p x y → Typed q a f y) (y : Hy (V 4)) :
    Typed q a f y :=
  (em _).elim (hf y) (typed_off hs)

variable {χ : Hy (V 4 → ℂ)}

lemma mask_of_supp (hs : MicSupp p x χ)
    (h : ∀ y : Hy (V 4), Mic p x y → Typed p 0 χ y) :
    WFMask p x χ :=
  ⟨typed_all hs h, hs⟩

lemma mask_smul {r : Hy (V 4 → ℝ)} (h : WFMask p x χ)
    (hr : ∀ y : Hy (V 4), Mic p x y → Typed p 0 r y) :
    WFMask p x (fun y => r y • χ y) := by
  apply mask_of_supp
  · intro y hy
    apply h.2
    filter_upwards [hy] with i h e
    exact h (by rw [e, smul_zero])
  · exact fun y hy => ((hr y hy).smul (h.1 y)).congr_cost (.of_forall (zero_add _))

omit [Fact Scale.Ok] in
lemma probe_zero_eq_integral {f : Hy (V 4 → ℂ)} (h : WFMask p x χ)
    (hf : MicCont p f x) :
    Ev (probe χ 0 f = ∫ z, χ z * f z) := by
  simpa using h.probe_eq_integral hf 0

namespace Slow
variable {e : Hy (V 4 ≃ V 4)}

lemma mask (he : Slow x y e) (he' : Slow y x e.symm) (hp : Ev (0 ≤ p))
    (h : WFMask p y χ) :
    WFMask p x (fun z => χ (e z)) :=
  mask_of_supp (fun _ hz => mic_back he' (h.2 _ hz))
    (fun _ hz => he.compose hz.zero hp (h.1 _))

lemma found_scalar (he : Slow x y e) (he' : Slow y x e.symm) (hp : Ev (0 ≤ p))
    {f : Hy (V 4 → ℂ)} (hf : MicCont p f y) (h : Found p f y 0 a) :
    Found p (fun z => f (e z)) x 0 a := by
  obtain ⟨χ, hχ, h⟩ := found_iff.mp h
  obtain ⟨q, v, t⟩ := he.volume
  have m := mask_smul (he.mask he' hp hχ) (fun z hz => (t z hz.zero).mono_p hp)
  refine found_iff.mpr ⟨_, m, h.trans (.of_ev_eq ?_)⟩
  filter_upwards [probe_zero_eq_integral hχ hf,
    probe_zero_eq_integral m (he.cont hf), v] with i u w hv
  rw [u, w, hv (fun z => χ z * f z)]
  simp only [smul_mul_assoc]

variable {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : Hy (V 4 → E)}

lemma found (he : Slow x y e) (he' : Slow y x e.symm) (hp : Ev (0 ≤ p))
    (hf : MicCont p f y) (h : FoundK 𝕜 p f y 0 a) :
    FoundK 𝕜 p (fun z => f (e z)) x 0 a := by
  obtain ⟨m, b, h⟩ := foundK_iff.mp h
  exact foundK_iff.mpr ⟨m, b, without_expected_type he.found_scalar he' hp (hf.clm_comp m) h⟩

lemma foundK_iff (he : Slow x y e) (he' : Slow y x e.symm) (hp : Ev (0 ≤ p))
    (hf : MicCont p f y) :
    FoundK 𝕜 p (fun z => f (e z)) x 0 a ↔ FoundK 𝕜 p f y 0 a := by
  refine ⟨fun h => ?_, he.found he' hp hf⟩
  simpa only [Equiv.apply_symm_apply] using he'.found he hp (he.cont hf) h

end Slow

/-! ## Demodulation -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Strip the quadratic oscillation. -/
def strip (γ : Bend) (b : Beam) (f : V 4 → E) (y : V 4) : E :=
  Micro.cis (-boxPhase γ b y) • f y

variable {f g : Hy (V 4 → E)} {b : Hy Beam}

section
omit [Fact Scale.Ok]

lemma strip_cont (hf : MicCont p f x) : MicCont p (strip γ b f) x := by
  intro y hy
  filter_upwards [hf y hy] with i h
  exact (Micro.contDiff_cis.comp (phase_smooth γ b).neg).continuous.continuousAt.smul h

lemma strip_micMod (hf : MicMod p f x) : MicMod p (strip γ b f) x :=
  ⟨strip_cont hf.1, fun y hy => by simpa [strip, norm_smul] using hf.2 y hy⟩

variable {k : Hy (V 4)}

lemma found_congr_iff (h : ∀ y : Hy (V 4), Mic p x y → Ev (f y = g y)) :
    Found p f x k a ↔ Found p g x k a :=
  ⟨fun t => t.congr h, fun t => t.congr fun y hy => (h y hy).mono Eq.symm⟩

lemma demodulate :
    Found p f x k a ↔ Found p (fun y => Micro.cis (-(k ⬝ᵥ y)) • f y) x 0 a := by
  simpa only [neg_dotProduct, zero_sub, neg_neg] using
    (found_cis_smul_iff (p := @p) (a := @a) (k := 0) (x := @x) (f := @f) (-k)).symm

end

/-- Box detection amounts to ordinary DC detection on the stripped field. -/
lemma found_pull_iff (hg : Lim ‖γ‖) (hp : Ev (0 ≤ p)) (hf : MicCont p f b.x) :
    Found p (pull γ b.x f) 0 b.k a ↔ Found p (strip γ b f) b.x 0 a := by
  rw [demodulate]
  refine Iff.trans (found_congr_iff ?_)
    ((home_slow hg).foundK_iff (symm_home_slow hg) hp (strip_cont hf))
  intro z hz
  filter_upwards [phase_home (b := @b) hg hz] with i h
  rw [strip, h, pull]

end

/-! ## Differentiation in one chart tested in another -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Scale] [Fact Scale.Ok] in
lemma pd_change {e : V 4 ≃ V 4} {f : V 4 → E} (i : Fin 4) (z : V 4)
    (he' : DifferentiableAt ℝ e.symm (e z)) (hf : DifferentiableAt ℝ (f ∘ e) z) :
    pd i f (e z) = ∑ j, pd i e.symm (e z) j • pd j (f ∘ e) z := by
  have hf' : DifferentiableAt ℝ (f ∘ e) (e.symm (e z)) := by
    rwa [Equiv.symm_apply_apply]
  conv_lhs =>
    rw [show f = fun u => (f ∘ e) (e.symm u) from funext fun u =>
      (congrArg f (e.apply_symm_apply u)).symm]
  rw [pd_fun_comp hf' he', Equiv.symm_apply_apply, fderiv_apply_eq_sum_pd]

variable {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 E]

omit [Scale] [Fact Scale.Ok] in
lemma probe_rsmul (χ : V 4 → ℂ) (k : V 4) (m : E →L[𝕜] ℂ) (r : V 4 → ℝ) (f : V 4 → E) :
    probe χ k (fun z => m (r z • f z)) =
      probe (fun z => r z • χ z) k (fun z => m (f z)) := by
  simp only [m.map_smul_of_tower, Complex.real_smul]
  rw [probe_mul]
  simp only [mul_comm (χ _)]

variable {f : Hy (V 4 → E)} {k : Hy (V 4)}

lemma found_of_rsmul {r : Hy (V 4 → ℝ)} (h : FoundK 𝕜 p (fun z => r z • f z) x k a)
    (hr : ∀ z : Hy (V 4), Mic p x z → Typed p 0 r z) :
    FoundK 𝕜 p f x k a := by
  obtain ⟨m, b, h⟩ := foundK_iff.mp h
  obtain ⟨χ, mχ, v⟩ := found_iff.mp h
  simp only [probe_rsmul] at v
  exact foundK_iff.mpr ⟨m, b, found_iff.mpr ⟨_, mask_smul mχ hr, v⟩⟩

namespace Slow
variable {e : Hy (V 4 ≃ V 4)}

omit [Fact Scale.Ok] in
lemma pd_typed (he : Slow x y e) (hz : Mic 0 x z) (i : Hy (Fin 4)) :
    Typed 0 0 (pd i e) z := by
  refine (((he.typed hz).pd i).congr_cost (.of_forall (sub_zero _))).congr ?_
  exact .of_forall (Filter.Eventually.of_forall fun _ => (pd_sub_const ..).symm)

lemma of_pd [FocusTheory] {i : Hy (Fin 4)} {w : Hy ℝ}
    (he : Slow x y e) (he' : Slow y x e.symm)
    (sp : Std YY p) (hp : Ev (0 ≤ p))
    (h : FoundK 𝕜 p (fun z => pd i f (e z)) x k a)
    (hw : Ev (p ≤ w)) (hk : ‖k‖ ≲[sub] hh ^ (-w))
    (hf : ∀ z : Hy (V 4), Mic p y z → Ev (ContDiffAt ℝ 1 f z)) :
    FoundK 𝕜 p (fun z => f (e z)) x k (a + w) := by
  have c (z : Hy (V 4)) (hz : Mic p x z) : Ev (ContDiffAt ℝ 1 (f ∘ e) z) := by
    filter_upwards [hf _ (he.mic hz), he.smooth] with j u v
    exact u.comp _ (v.contDiffAt.of_le (by simp))
  let r : Hy (Fin 4 → V 4 → ℝ) := fun j z => pd i e.symm (e z) j
  have h' : FoundK 𝕜 p (fun z => ∑ j, r j z • pd j (f ∘ e) z) x k a := by
    refine h.congr fun z hz => ?_
    filter_upwards [he'.smooth, c z hz] with j v u
    exact pd_change i z (v.differentiable (by simp) _) (u.differentiableAt (by simp))
  obtain ⟨j, h⟩ := h'.of_fintype_sum scaleOk
  exact (found_of_rsmul h (fun z hz =>
    he.compose hz.zero hp (((he'.pd_typed (he.mic hz.zero) i).apply j).mono_p hp))).of_pd
      scaleOk sp hp c hw hk

end Slow

end Packet

/-! ## Operations on box amplitudes -/

namespace BoxAmp

variable [Scale] {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {p : Hy ℝ} {x y : Hy (V 4)} {f : Hy (V 4 → E)}

lemma micSupp (h : BoxAmp p x f) : MicSupp p x f := h.supp

lemma recenter (h : BoxAmp p x f) (e : Mic p x y) : BoxAmp p y f :=
  ⟨h.smooth, h.small, fun _ hz => e.symm.trans (h.supp _ hz)⟩

lemma wfMask {χ : Hy (V 4 → ℂ)} (h : BoxAmp p x χ) : WFMask p x χ :=
  ⟨h.small, h.supp⟩

variable [Fact Scale.Ok]

lemma of_supp (hs : MicSupp p x f)
    (hc : ∀ y : Hy (V 4), Mic p x y → Ev (ContDiffAt ℝ ∞ f y))
    (ht : ∀ y : Hy (V 4), Mic p x y → Typed p 0 f y) :
    BoxAmp p x f := by
  refine ⟨?_, Packet.typed_all hs ht, hs⟩
  simp only [contDiff_iff_contDiffAt]
  refine ev_forall.mpr fun y => ?_
  by_cases h : Mic p x y
  · exact hc y h
  · exact (hs.zero_nhds h).mono fun e => contDiffAt_const.congr_of_eventuallyEq e

lemma map (h : BoxAmp p x f) (m : E →L[ℝ] F) :
    BoxAmp p x (fun y => m (f y)) :=
  ⟨h.smooth.mono (fun c => m.contDiff.comp c), fun y => (h.small y).map m,
    fun y hy => h.supp y (hy.mono fun e v => e (by rw [v, map_zero]))⟩

protected lemma star [StarAddMonoid E] [StarModule ℝ E] [ContinuousStar E]
    (h : BoxAmp p x f) :
    BoxAmp p x (fun y => star (f y)) :=
  h.map (starL' ℝ).toContinuousLinearMap

lemma csmul [NormedSpace ℂ E] {g : Hy (V 4 → ℂ)} (h : BoxAmp p x f)
    (gc : ∀ y : Hy (V 4), Mic p x y → Ev (ContDiffAt ℝ ∞ g y))
    (gt : ∀ y : Hy (V 4), Mic p x y → Typed p 0 g y) :
    BoxAmp p x (fun y => g y • f y) := by
  apply of_supp
  · exact fun y hy => h.supp y (hy.mono fun e v => e (by simp only [v, smul_zero]))
  · exact fun y hy => ((gc y hy).and h.smooth).mono fun ⟨c, d⟩ => c.smul d.contDiffAt
  · exact fun y hy => ((gt y hy).csmul (h.small y)).congr_cost (.of_forall (zero_add _))

end BoxAmp

namespace Packet
open scoped Ultra.ShowStd
open EAlg

/-! ## Amplitudes and tests for zero frequency -/

lemma probe_zero (χ f : V 4 → ℂ) :
    probe χ 0 f = Micro.hintegral MeasureTheory.volume (fun z => χ z * f z) := by
  simp [probe_def]

lemma pair_sum (X f : CFld) :
    pair X f = ∑ i, probe (fun z => star (X z i)) 0 (fun z => f z i) := by
  rw [pair_def]
  simp only [probe_zero, ← map_sum]
  apply congrArg
  funext z
  simp only [Finset.sum_apply, dotProduct, Pi.star_apply]

lemma pair_single (i : SymIx) (χ : V 4 → ℂ) (f : CFld) :
    pair (fun z => Pi.single i (star (χ z))) f = probe χ 0 (fun z => f z i) := by
  rw [pair_def, probe_zero]
  apply congrArg
  funext z
  simp

def crest (γ : Bend) (b : Beam) (f : CFld) : CFld :=
  fun z => Micro.cis (boxPhase γ b z) • f z

lemma pair_crest (γ : Bend) (b : Beam) (X f : CFld) :
    pair (crest γ b X) f = pair X (strip γ b f) := by
  rw [pair_def, pair_def]
  apply congrArg
  funext z
  rw [crest, star_smul, smul_dotProduct, Complex.star_def, Micro.conj_cis, strip, dotProduct_smul]

variable [Scale]
variable {x y : Hy (V 4)} {p a : Hy ℝ}

lemma cost_sum_witness [Fact Scale.Ok] {E I : Type} [NormedAddCommGroup E] [Fintype I]
    {u : Hy (I → E)} (h : hh ^ a ≲[sub] ‖∑ i, u i‖) :
    ∃ i : I, hh ^ a ≲[sub] ‖u i‖ := by
  obtain ⟨i, _, h⟩ := exists_mem_of_sum_cost (b := 0) scaleOk h (by
    simp only [neg_zero, Real.rpow_zero]; exact .const _)
  simp only [add_zero] at h
  have hi : Std 0 i := Std.of_mem_finite (.const Set.univ)
    (.of_forall Set.finite_univ) (.of_forall (Set.mem_univ _))
  obtain ⟨j, e⟩ := std_zero_iff.mp hi
  exact ⟨j, h.trans (.of_ev_eq (e.mono fun e => by rw [e]))⟩

lemma micMod_clm {𝕜 E F : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : Hy (V 4 → E)} {m : Hy (E →L[𝕜] F)}
    (hf : MicMod p f x) (b : ‖m‖ ≲[sub] 1) :
    MicMod p (fun y => m (f y)) x :=
  ⟨hf.1.clm_comp m, fun y hy =>
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (m.le_opNorm _)))
      (by simpa only [mul_one] using (b.mono sub_le_powb).mul (hf.2 y hy))⟩

variable [Fact Scale.Ok]
variable {γ : Hy Bend} {b : Hy Beam}

section
variable {X f : Hy CFld}

lemma found_amp (hx : BoxAmp p x X) (h : hh ^ a ≲[sub] ‖pair X f‖) :
    Found p f x 0 a := by
  simp only [pair_sum] at h
  obtain ⟨i, v⟩ := cost_sum_witness h
  have amp : BoxAmp p x (fun z => star (X z i)) :=
    (hx.map (ContinuousLinearMap.proj i)).star
  exact (foundK_pi_iff scaleOk).mpr ⟨i, found_iff.mpr ⟨_, amp.wfMask, v⟩⟩

lemma found_bent (hx : Bent γ p b X) (h : hh ^ a ≲[sub] ‖pair X f‖) :
    Found p (strip γ b f) b.x 0 a := by
  obtain ⟨Y, hy, e⟩ := hx
  apply found_amp hy (h.trans (.of_ev_eq _))
  filter_upwards [e] with i e
  rw [show X = crest γ b Y from funext e, pair_crest]

variable [FocusTheory]

lemma amp_found (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (hf : MicMod p f x) (h : Found p f x 0 a) :
    ∃ X : Hy CFld, BoxAmp p x X ∧ hh ^ a ≲[sub] ‖pair X f‖ := by
  obtain ⟨i, h⟩ := (foundK_pi_iff scaleOk).mp h
  have hm : MicMod p (fun z => f z i) x :=
    ⟨fun y hy => (hf.1 y hy).mono fun c => (continuous_apply i).continuousAt.comp c,
     fun y hy => .trans (.of_le (.of_forall (norm_nonneg _))
       (.of_forall (norm_le_pi_norm (f y) i))) (hf.2 y hy)⟩
  obtain ⟨χ, m, c, v⟩ := h.smooth_scalar_witness scaleOk sp hp sa hm
  have amp : BoxAmp p x χ := ⟨c, m.1, m.2⟩
  exact ⟨fun z => Pi.single i (star (χ z)),
    without_expected_type amp.star.map (ContinuousLinearMap.single ℝ (fun _ => ℂ) i),
    by simpa only [pair_single]⟩

lemma found_bent_iff (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (hf : MicMod p f b.x) :
    Found p (strip γ b f) b.x 0 a ↔
      ∃ X : Hy CFld, Bent γ p b X ∧ hh ^ a ≲[sub] ‖pair X f‖ := by
  refine ⟨fun h => ?_, fun ⟨_, hx, h⟩ => found_bent hx h⟩
  obtain ⟨Y, hy, v⟩ := amp_found sp hp sa (strip_micMod hf) h
  exact ⟨crest γ b Y, ⟨Y, hy, .of_forall fun _ => rfl⟩, by simpa only [pair_crest]⟩

end

/-! ## Putting a box test in planar form (and vice versa) -/

section
omit [Fact Scale.Ok]

/-- Difference of box and planar phases. -/
def shear (γ : Bend) (b : Beam) (y : V 4) : ℝ :=
  boxPhase γ b y - b.k ⬝ᵥ y

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {f : Hy (V 4 → E)}

lemma found_of_strip (h : Found p (strip γ b f) b.x 0 a) :
    Found p (fun y => Micro.cis (-shear γ b y) • f y) b.x b.k a := by
  rw [demodulate]
  refine h.congr fun y _ => .of_forall ?_
  intro
  rw [smul_smul, ← Micro.cis_add, shear, neg_sub, ← add_sub_assoc, neg_add_cancel, zero_sub]
  rfl

lemma strip_of_found (h : Found p f b.x b.k a) :
    Found p (strip γ b (fun y => Micro.cis (shear γ b y) • f y)) b.x 0 a := by
  rw [demodulate] at h
  refine h.congr fun y _ => .of_forall ?_
  intro
  rw [strip, smul_smul, ← Micro.cis_add, shear, ← add_sub_assoc, neg_add_cancel, zero_sub]

omit [Scale] in
lemma shear_zero (b : Beam) (y : V 4) : shear 0 b y = -(b.k ⬝ᵥ b.x) := by
  have e (z : V 4) : Bend.coord 0 z = z := by funext; simp [Bend.coord]
  rw [shear, boxPhase, e, dotProduct_sub]
  abel

lemma strip_zero_iff :
    Found p (strip 0 b f) b.x 0 a ↔ Found p f b.x b.k a := by
  constructor
  · intro h
    have t := found_of_strip h
    simp only [shear_zero] at t
    exact t.of_smul (by simp; rfl)
  · intro h
    let z : Hy ℂ := Micro.cis (-(b.k ⬝ᵥ b.x))
    have t : Found p (fun y => z • strip 0 b f y) b.x 0 a := by
      refine (strip_of_found (γ := 0) h).congr fun y _ => .of_forall ?_
      intro
      rw [strip, strip, smul_comm, shear_zero]
    exact t.of_smul (by simp [z]; rfl)

end

section
omit [Scale] [Fact Scale.Ok]

def dot (k : V 4) : V 4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ k)

lemma shear_smooth (γ : Bend) (b : Beam) : ContDiff ℝ ∞ (shear γ b) :=
  (Bend.phase_smooth γ b).sub (dot b.k).contDiff

lemma shear_grad (γ : Bend) (b : Beam) (y : V 4) :
    grad (shear γ b) y = grad (boxPhase γ b) y - b.k := by
  funext i
  change pd i (fun z => boxPhase γ b z - dot b.k z) y = pd i _ _ - b.k i
  rw [pd_fun_sub ((Bend.phase_smooth γ b).differentiable (by simp) _)
    (dot b.k).differentiableAt, pd_clm]
  exact congrArg (_ - ·) (dotProduct_single_one b.k i)

end

variable {u : Hy ℝ}

lemma cis_of_grad {φ : Hy (V 4 → ℝ)}
    (hc : Ev (ContDiffAt ℝ ∞ φ x)) (ht : Typed p (-p) (grad φ) x) :
    Typed p 0 (fun y => Micro.cis (φ y)) x :=
  .cis_of_pd (fun _ _ => hc.mono (fun c => c.of_le (WithTop.coe_le_coe.mpr le_top))) (fun i => ht.apply i)

lemma cis_negative {φ : Hy (V 4 → ℝ)} (h : Typed p 0 (fun y => Micro.cis (φ y)) x) :
    Typed p 0 (fun y => Micro.cis (-φ y)) x := by
  simpa only [Complex.star_def, Micro.conj_cis] using h.star

lemma shear_wave (hg : Lim ‖γ‖) (fr : Freq b.k u) (hy : Mic p b.x y) :
    Typed (max p (u - p)) 0 (fun z => Micro.cis (shear γ b z)) y := by
  refine cis_of_grad (.of_forall (shear_smooth γ b).contDiffAt) ?_
  refine ((Bend.grad_typed hg fr hy).mono (.of_forall (le_max_left ..))
    (.of_forall (by intro; rw [neg_le, neg_sub]; exact le_max_right ..))).congr ?_
  exact .of_forall (Filter.Eventually.of_forall fun z => shear_grad γ b z)

section
variable [FocusTheory]

lemma chirped {k : Hy (V 4)} {f g : Hy (V 4 → ℂ)}
    (h : Found p (fun y => g y * f y) x k a)
    (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a) (su : Std YY u) (hu : Ev (u ≤ 1))
    (hg : ∀ y : Hy (V 4), Mic p x y → Typed (max p (u - p)) 0 g y)
    (hf : MicMod p f x) :
    ∃ l : Hy (V 4), ‖l - k‖ ≲[sub] hh ^ (-max p (u - p)) ∧ Found p f x l (a + 4) := by
  have gt : MicTyped p (max p (u - p)) g x := ⟨_, .const _, hg⟩
  have sq : Std YY (max p (u - p)) := by show_std [sp, su]
  obtain ⟨m, c, sc, gm, fl⟩ := h.of_mul scaleOk sp hp sa sq gt hf
  have freq := gm.freq scaleOk sp hp sc sq gt
  have price := gm.price scaleOk sp sc (.const 0) gt.cont (fun y hy => (hg y hy).val)
  refine ⟨_, ?_, fl.mono scaleOk ?_⟩
  · simpa using freq
  · filter_upwards [hp, hu, price] with i ep eu le
    have lt : max p (u - p) ≤ p + 1 :=
      max_le (by linarith only) (by linarith only [ep, eu])
    norm_num at le ⊢
    linarith only [le, lt]

variable {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : Hy (V 4 → E)}

lemma plane (hg : Lim ‖γ‖) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (fr : Freq b.k u) (hu : Ev (u ≤ 1)) (hf : MicMod p f b.x)
    (h : FoundK 𝕜 p (pull γ b.x f) 0 b.k a) :
    ∃ l : Hy (V 4), ‖l - b.k‖ ≲[sub] hh ^ (-max p (u - p)) ∧
      FoundK 𝕜 p f b.x l (a + 4) := by
  obtain ⟨m, hm, e⟩ := foundK_iff.mp h
  have mf := micMod_clm hf hm
  have es := (found_pull_iff (b := @b) hg hp mf.1).mp e
  obtain ⟨l, er, el⟩ := chirped (g := fun y => Micro.cis (-shear γ b y))
    (found_of_strip es) sp hp sa fr.std hu
    (fun _ hy => cis_negative (shear_wave hg fr hy)) mf
  exact ⟨l, er, foundK_iff.mpr ⟨m, hm, el⟩⟩

lemma box (hg : Lim ‖γ‖) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (fr : Freq b.k u) (hu : Ev (u ≤ 1)) (hf : MicMod p f b.x)
    (h : FoundK 𝕜 p f b.x b.k a) :
    ∃ l : Hy (V 4), ‖l - b.k‖ ≲[sub] hh ^ (-max p (u - p)) ∧
      FoundK 𝕜 p (pull γ b.x f) 0 l (a + 4) := by
  obtain ⟨m, hm, e⟩ := foundK_iff.mp h
  have mf := micMod_clm hf hm
  let g : Hy (V 4 → ℂ) := fun y => Micro.cis (shear γ b y)
  have hc : MicCont p (fun y => g y * m (f y)) b.x := by
    intro y hy
    exact (mf.1 y hy).mono fun c =>
      (Micro.contDiff_cis.comp (shear_smooth γ b)).continuous.continuousAt.mul c
  have es := (found_pull_iff (b := @b) hg hp hc).mpr (strip_of_found e)
  have hs : Slow 0 b.x (home γ b.x) := home_slow hg
  have hq : Ev (0 ≤ max p (u - p)) := hp.mono le_max_of_le_left
  obtain ⟨l, er, el⟩ := chirped (g := pull γ b.x g)
    (f := fun z => m (pull γ b.x f z)) es sp hp sa fr.std hu
    (fun _ hz => hs.compose hz.zero hq (shear_wave hg fr (hs.mic hz))) (hs.micMod mf)
  exact ⟨l, er, foundK_iff.mpr ⟨m, hm, el⟩⟩

end

/-! ## Oscillations within a box -/

/-- Gain two box widths on the variation of a stationary symbol,
given the sharp estimate up to order two. -/
lemma stationary_gain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} (hy : Mic p x y)
    (hf : ∀ z : Hy (V 4), Mic p x z → Typed u a f z ∧ Jet 2 0 a f z)
    (e : Ev (u ≤ p ∧ 3*u ≤ p))
    (hs : Ev (fderiv ℝ f x = 0)) :
    Typed p (a + 2*p) (fun z => f z - f x) y := by
  have dd (z : Hy (V 4)) (hz : Mic p x z) : Typed p a (fderiv ℝ (fderiv ℝ f)) z := by
    refine (hf z hz).1.fderiv.fderiv.finer e.left
      (e.right.mono fun le => by linarith only [le]) ?_
    simpa only [sub_zero] using (Jet.fderiv (k := 0) (Jet.fderiv (k := 1) (hf z hz).2)).val
  have d (z : Hy (V 4)) (hz : Mic p x z) :
      Typed p (a + 2*p - p) (fderiv ℝ f) z := by
    refine hz.typed_of_fderiv (fun w hw => (hf w hw).1.fderiv)
      (fun w hw => (dd w hw).congr_cost (.of_forall (by intro; ring))) ?_
    exact .trans (.of_ev_eq (hs.mono fun h => norm_eq_zero.mpr h)) .zero
  exact hy.typed_of_fderiv
    (fun z hz => (hf z hz).1.sub (.const (hf x (.refl x)).1.val))
    (fun z hz => (d z hz).congr (.of_forall (Filter.Eventually.of_forall fun _ =>
      fderiv_sub_const _)))
    (by simp only [sub_self, norm_zero]; exact .zero)

section
open scoped Ultra.Grow
variable {φ : Hy (V 4 → ℝ)}

lemma cis_stationary {q : Hy ℝ} (hy : Mic p x y)
    (hf : ∀ z : Hy (V 4), Mic p x z → Typed u a φ z ∧ Jet 2 0 a φ z)
    (e : Ev (u ≤ p ∧ 3*u ≤ p))
    (hs : Ev (fderiv ℝ φ x = 0))
    (hq : Ev (p ≤ q)) (eq : Ev (0 ≤ a + p + q)) :
    Typed q 0 (fun z => Micro.cis (φ z)) y := by
  apply Typed.cis
  simpa only [sub_sub_sub_cancel_right] using
    (stationary_gain hy hf e hs).center_finer (d := 0) hq
      (eq.mono fun le => by linarith only [le])

/-- Subtract the chart plane wave with the right tangent. -/
def flatten (γ : Bend) (x : V 4) (φ : V 4 → ℝ) (y : V 4) : ℝ :=
  φ y - boxPhase γ ⟨x, grad φ x⟩ y

omit [Scale] [Fact Scale.Ok] in
lemma flatten_stationary (γ : Bend) (x : V 4) (φ : V 4 → ℝ)
    (d : DifferentiableAt ℝ φ x) :
    fderiv ℝ (flatten γ x φ) x = 0 := by
  let b : Beam := ⟨x, grad φ x⟩
  have e : grad (boxPhase γ b) x = grad φ x := by
    rw [Bend.grad_phase]
    simp only [b, sub_self, Bend.shift_zero, add_zero]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [fderiv_apply_eq_sum_pd]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold flatten
  rw [pd_fun_sub d ((Bend.phase_smooth γ b).differentiable (by simp) _)]
  change v i • (grad φ x i - grad (boxPhase γ b) x i) = _
  rw [e, sub_self, smul_zero]

lemma cis_flatten {q : Hy ℝ} (hg : Lim ‖γ‖) (hy : Mic p x y)
    (hf : ∀ z : Hy (V 4), Mic p x z → Typed u a φ z ∧ Jet 2 0 a φ z)
    (e : Ev (0 ≤ u ∧ 3*u ≤ p))
    (hq : Ev (p ≤ q)) (eq : Ev (0 ≤ a + p + q)) :
    Typed q 0 (fun z => Micro.cis (flatten γ x φ z)) y := by
  have j := (hf x (.refl x)).2
  have jg : Jet 1 0 a (grad φ) x :=
    .pi fun i => (Jet.pd i j (.const 1)).congr_cost (.of_forall (sub_zero _))
  refine cis_stationary hy ?_
    (e.mono fun ⟨l, r⟩ => ⟨by linarith only [l, r], r⟩)
    (j.cd.mono fun c => flatten_stationary _ _ _ (c.differentiableAt (by simp))) hq eq
  intro z hz
  have t := Bend.phase_typed_bound (b := ⟨x, grad φ x⟩) hg jg.val hz.zero
  exact ⟨(hf z hz).1.sub (t.mono_p e.left), (hf z hz).2.sub (t.jet (.const _))⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {f : Hy (V 4 → E)} {k : Hy (V 4)}

omit [Fact Scale.Ok] in
lemma found_flatten (hg : Lim ‖γ‖)
    (h : Found p (pull γ x (fun y => Micro.cis (φ y) • f y)) 0 k a) :
    Found p (pull γ x (fun y => Micro.cis (flatten γ x φ y) • f y))
      0 (k - grad φ x) a := by
  refine (found_cis_smul_iff _).mp (h.congr fun z hz => ?_)
  filter_upwards [phase_home (b := ⟨x, grad φ x⟩) hg hz] with i e
  simp only [pull, flatten, smul_smul, ← Micro.cis_add, e, add_sub_cancel]

variable [FocusTheory] [NormedSpace ℝ E] {q c d : Hy ℝ}

/-- General narrow carrier estimate. `q` bounds the bandwidth after
subtracting the tangent in chart coordinates. -/
lemma carrier_raw (hg : Lim ‖γ‖)
    (h : Found p (pull γ x (fun y => Micro.cis (φ y) • f y)) 0 k a)
    (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a) (sq : Std YY q) (sc : Std YY c)
    (hφ : ∀ y : Hy (V 4), Mic p x y → Typed u d φ y ∧ Jet 2 0 d φ y)
    (hf : ∀ y : Hy (V 4), Mic p x y → Typed q c f y)
    (e : Ev (0 ≤ u ∧ 3*u ≤ p))
    (hq : Ev (p ≤ q)) (eq : Ev (0 ≤ d + p + q)) :
    ‖k - grad φ x‖ ≲[sub] hh ^ (-q) := by
  have pos : Ev (0 ≤ q) := (hp.and hq).mono fun ⟨l, r⟩ => l.trans r
  refine ((found_flatten hg h).freq scaleOk sp hp sa sq ⟨c, sc, ?_⟩).trans
    (.of_ev_eq (hq.mono fun le => by rw [max_eq_right le]))
  intro z hz
  have hs : Slow 0 x (home γ x) := home_slow hg
  exact hs.compose hz.zero pos (((cis_flatten hg (hs.mic hz) hφ e hq eq).csmul
    (hf _ (hs.mic hz))).congr_cost (.of_forall (zero_add _)))

lemma carrier (hg : Lim ‖γ‖) {r : Hy ℝ}
    (h : Found (1/3) (pull γ x (fun y => Micro.cis (φ y / r) • f y)) 0 k a)
    (sa : Std YY a) (su : Std YY u) (sc : Std YY c) (hr : r ≐[sub] hh)
    (ht : ∀ y : Hy (V 4), Mic (1/3) x y →
      Typed 0.01 0 φ y ∧ Jet 2 0 0 φ y ∧ Typed u c f y) :
    ‖r • k - grad φ x‖ ≲[sub] hh ^ (1 - max (2/3) u) := by
  have nz : Ev (r ≠ 0) := by ugrow [hr, scaleOk.pos]
  have rc : r⁻¹ ≲[sub] hh ^ (-(1:ℝ)) := by ugrow [hr, scaleOk.pos]
  have hs (z : Hy (V 4)) (hz : Mic (1/3) x z) :
      Typed 0.01 (-1) (fun y => r⁻¹ * φ y) z ∧ Jet 2 0 (-1) (fun y => r⁻¹ * φ y) z :=
    ⟨((ht z hz).1.const_smul_cost rc).congr_cost (.of_forall (add_zero _)),
      ((ht z hz).2.1.const_smul_cost rc).congr_cost (.of_forall (add_zero _))⟩
  have h' : Found (1/3) (pull γ x (fun y => Micro.cis (r⁻¹ * φ y) • f y)) 0 k a := by
    simpa only [div_eq_inv_mul] using h
  have v := carrier_raw (q := max (2/3) u) hg h' (.const _) (.of_forall (by intro; norm_num))
    sa (by show_std [su]) sc hs (fun z hz => (ht z hz).2.2.mono_p (.of_forall (le_max_right ..)))
    (.of_forall (by intro; norm_num)) (.of_forall (le_max_of_le_left (by norm_num)))
    (.of_forall (by intro; linarith only [le_max_left (2/3) u]))
  have e : Ev (‖r • k - grad φ x‖ =
      |r| * ‖k - grad (fun y => r⁻¹ * φ y) x‖) := by
    filter_upwards [nz] with i nz
    have g : grad (fun y => r⁻¹ * φ y) x = r⁻¹ • grad φ x :=
      funext fun _ => pd_const_mul _
    rw [g, ← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_inv_smul₀ nz]
  refine .trans (.of_ev_eq e) ?_
  ugrow [v, hr, scaleOk.pos]

end

/-! ## Moving boxes -/

/-- Two box phases aligned to packet precision.
Their gradients agree to the base frequency uncertainty
throughout the box, with derivative bounds at box scale. -/
structure Aligned (p : Hy ℝ) (γ : Hy Bend) (b : Hy Beam) (δ : Hy Bend) (c : Hy Beam) :
    Prop where
  mic : Mic p b.x c.x
  grad_diff (y : Hy (V 4)) : Mic p b.x y →
    Typed p (-p) (fun z => grad (boxPhase γ b) z - grad (boxPhase δ c) z) y

omit [Scale] [Fact Scale.Ok] in
lemma grad_base (γ : Bend) (b : Beam) : grad (boxPhase γ b) b.x = b.k := by
  rw [Bend.grad_phase, sub_self, Bend.shift_zero, add_zero]

namespace Aligned
variable {δ ε : Hy Bend} {c d : Hy Beam}

lemma symm (h : Aligned p γ b δ c) : Aligned p δ c γ b :=
  ⟨h.mic.symm, fun y hy => by
    simpa only [neg_sub] using (h.grad_diff y (h.mic.trans hy)).neg⟩

lemma trans (h : Aligned p γ b δ c) (k : Aligned p δ c ε d) : Aligned p γ b ε d :=
  ⟨h.mic.trans k.mic, fun y hy => by
    simpa only [sub_add_sub_cancel] using
      (h.grad_diff y hy).add (k.grad_diff y (h.mic.symm.trans hy))⟩

lemma close (h : Aligned p γ b δ c) :
    ‖c.k - grad (boxPhase γ b) c.x‖ ≲[sub] hh ^ (-p) := by
  simpa only [grad_base] using (h.symm.grad_diff c.x (.refl _)).val

omit [Scale] [Fact Scale.Ok] in
lemma grad_eq (γ δ : Bend) (b c : Beam) (z : V 4) :
    grad (boxPhase γ b) z - grad (boxPhase δ c) z =
      -(c.k - grad (boxPhase γ b) c.x) +
      Bend.shift (γ - δ) b.k (z - c.x) +
      Bend.shift δ (b.k - c.k) (z - c.x) := by
  have t : Bend.shift γ b.k (z - b.x) =
      Bend.shift γ b.k (z - c.x) + Bend.shift γ b.k (c.x - b.x) := by
    rw [← Bend.shift_add, sub_add_sub_cancel]
  have t' : Bend.shift (γ - δ) b.k (z - c.x) =
      Bend.shift γ b.k (z - c.x) - Bend.shift δ b.k (z - c.x) := by
    rw [eq_sub_iff_add_eq, ← Bend.shift_add_left, sub_add_cancel]
  have t'' : Bend.shift δ (b.k - c.k) (z - c.x) =
      Bend.shift δ b.k (z - c.x) - Bend.shift δ c.k (z - c.x) := by
    rw [eq_sub_iff_add_eq, ← Bend.shift_add_k, sub_add_cancel]
  simp only [Bend.grad_phase, t, t', t'']
  abel

lemma of_close (hp : Ev (0 ≤ p)) (hg : Lim ‖γ‖) (hd : Lim ‖δ‖)
    (hm : Mic p b.x c.x)
    (hdiff : ‖γ - δ‖ ≲[sub] hh ^ p) (hb : ‖b.k‖ ≲[sub] hh ^ (-(3 * p)))
    (hc : ‖c.k - grad (boxPhase γ b) c.x‖ ≲[sub] hh ^ (-p)) :
    Aligned p γ b δ c := by
  have g : ‖grad (boxPhase γ b) c.x - b.k‖ ≲[sub] hh ^ (-(2 * p)) := by
    simp only [Bend.grad_phase, add_sub_cancel_left]
    exact ((Bend.shift_typed (.const (Bend.zero_cost hg)) (.const hb)
      (Bend.typed_sub hm)).congr_cost (.of_forall (by intro; ring))).val
  have k : ‖b.k - c.k‖ ≲[sub] hh ^ (-(2 * p)) :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
      intro
      rw [norm_sub_rev, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_triangle ..))) ((hc.trans (scaleOk.rpow_le
        (hp.mono fun le => by linarith only [le]))).add g)
  refine ⟨hm, fun y hy => ?_⟩
  have t := Bend.typed_sub (hm.symm.trans hy)
  simp only [grad_eq]
  exact ((Typed.const hc).neg.add
    ((Bend.shift_typed (.const hdiff) (.const hb) t).congr_cost (.of_forall (by intro; ring)))).add
    ((Bend.shift_typed (.const (Bend.zero_cost hd)) (.const k) t).congr_cost
      (.of_forall (by intro; ring)))

lemma plane (hm : Mic p b.x c.x) (hk : ‖b.k - c.k‖ ≲[sub] hh ^ (-p)) :
    Aligned p 0 b 0 c := by
  refine ⟨hm, fun _ _ => ?_⟩
  simp only [Bend.grad_phase, Bend.shift_zero_left, add_zero]
  exact .const hk

lemma wave (h : Aligned p γ b δ c) (hy : Mic p b.x y) :
    Typed p 0 (fun z => Micro.cis (boxPhase γ b z - boxPhase δ c z)) y := by
  refine cis_of_grad (.of_forall
    ((Bend.phase_smooth γ b).sub (Bend.phase_smooth δ c)).contDiffAt)
    ((h.grad_diff y hy).congr (.of_forall (Filter.Eventually.of_forall fun z => ?_)))
  exact funext fun _ => pd_fun_sub ((Bend.phase_smooth γ b).differentiable (by simp) _)
    ((Bend.phase_smooth δ c).differentiable (by simp) _)

lemma bent (h : Aligned p γ b δ c) {X : Hy CFld} (hx : Bent γ p b X) :
    Bent δ p c X := by
  obtain ⟨Y, hy, e⟩ := hx
  let g : Hy (V 4 → ℂ) := fun z => Micro.cis (boxPhase γ b z - boxPhase δ c z)
  have w := hy.csmul (g := @g) (fun _ _ => .of_forall
    (Micro.contDiff_cis.comp ((Bend.phase_smooth γ b).sub
      (Bend.phase_smooth δ c))).contDiffAt) (fun _ hz => h.wave hz)
  refine ⟨_, w.recenter h.mic, ?_⟩
  filter_upwards [e] with i e z
  simp only [e, g, smul_smul, ← Micro.cis_add, add_sub_cancel]

end Aligned

lemma mask_mul {χ g : Hy (V 4 → ℂ)} (m : WFMask p x χ)
    (hg : ∀ y : Hy (V 4), Mic p x y → Typed p 0 g y) :
    WFMask p x (fun y => χ y * g y) :=
  mask_of_supp (fun y hy => m.2 y (hy.mono left_ne_zero_of_mul))
    (fun y hy => ((m.1 y).mul (hg y hy)).congr_cost (.of_forall (zero_add _)))

lemma of_mul {f g : Hy (V 4 → ℂ)} {k : Hy (V 4)}
    (h : Found p (fun y => g y * f y) x k a)
    (hg : ∀ y : Hy (V 4), Mic p x y → Typed p 0 g y) :
    Found p f x k a := by
  obtain ⟨χ, m, v⟩ := found_iff.mp h
  simp only [probe_mul] at v
  exact found_iff.mpr ⟨_, mask_mul m hg, v⟩

namespace Aligned
variable {δ : Hy Bend} {c : Hy Beam}

variable [FocusTheory]

lemma found_strip (h : Aligned p γ b δ c) {f : Hy (V 4 → ℂ)}
    (v : Found p (strip γ b f) b.x 0 a) :
    Found p (strip δ c f) c.x 0 a := by
  refine of_mul ?_ (fun _ hy => h.symm.wave hy)
  refine (v.recenter h.mic).congr fun y _ => .of_forall ?_
  intro
  simp only [strip, smul_eq_mul, ← mul_assoc, ← Micro.cis_add]
  rw [← sub_eq_add_neg, sub_right_comm, sub_self, zero_sub]

variable {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : Hy (V 4 → E)}

lemma move (h : Aligned p γ b δ c) (hg : Lim ‖γ‖) (hd : Lim ‖δ‖)
    (hp : Ev (0 ≤ p)) (hf : MicCont p f b.x)
    (v : FoundK 𝕜 p (pull γ b.x f) 0 b.k a) :
    FoundK 𝕜 p (pull δ c.x f) 0 c.k a := by
  obtain ⟨m, hm, v⟩ := foundK_iff.mp v
  have mf := hf.clm_comp m
  have w := h.found_strip ((found_pull_iff hg hp mf).mp v)
  exact foundK_iff.mpr ⟨m, hm, (found_pull_iff (b := @c) hd hp
    (fun _ hy => mf _ (h.mic.trans hy))).mpr w⟩

end Aligned

/-! ## Packet on packet -/

variable {X : Hy CFld}

lemma bent_pull {k : Hy (V 4)} (hg : Lim ‖γ‖) (hp : Ev (0 ≤ p))
    (hx : Bent γ p b X)
    (v : Found p (pull γ b.x X) 0 k a) :
    ∃ Y : Hy CFld, Found p Y 0 (k - b.k) a ∧ MicTyped p p Y 0 := by
  obtain ⟨Y, hy, e⟩ := hx
  have hs : Slow 0 b.x (home γ b.x) := home_slow hg
  refine ⟨pull γ b.x Y, (found_cis_smul_iff _).mp (v.congr ?_),
    0, .const _, fun _ hz => hs.compose hz.zero hp (hy.small _)⟩
  intro z hz
  filter_upwards [phase_home (b := @b) hg hz, e] with i eq e
  simp only [pull, e, eq]

lemma bent_freq [FocusTheory] {k : Hy (V 4)} (hg : Lim ‖γ‖)
    (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (hx : Bent γ p b X)
    (v : Found p (pull γ b.x X) 0 k a) :
    ‖k - b.k‖ ≲[sub] hh ^ (-p) := by
  obtain ⟨_, h, t⟩ := bent_pull hg hp hx v
  simpa only [max_self] using h.freq scaleOk sp hp sa sp t
lemma bent_mic {k : Hy (V 4)} {δ : Hy Bend}
    (hg : Lim ‖γ‖) (hx : Bent δ p b X)
    (v : Found p (pull γ x X) 0 k a) :
    Mic p x b.x := by
  by_contra hc
  refine not_foundK_zero scaleOk (v.congr fun z hz => ?_)
  by_contra hn
  have h : Mic p x (home γ x z) := home_mic hg hz
  exact hc (h.trans (hx.supp _ (ev_not.mpr hn)).symm)

lemma pair_found {f : Hy CFld}
    (hg : Lim ‖γ‖) (hp : Ev (0 ≤ p)) (hx : Bent γ p b X)
    (hf : MicCont p f b.x) (h : hh ^ a ≲[sub] ‖pair X f‖) :
    Found p (pull γ b.x f) 0 b.k a :=
  (found_pull_iff hg hp hf).mpr (found_bent hx h)

lemma pair_bent [FocusTheory] {c : Hy Beam} {δ : Hy Bend} {Y : Hy CFld}
    (hg : Lim ‖γ‖) (hd : Lim ‖δ‖)
    (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (hx : Bent γ p b X) (hy : Bent δ p c Y)
    (h : hh ^ a ≲[sub] ‖pair X Y‖) :
    Mic p b.x c.x ∧
    (∀ k : Hy (V 4), Aligned p γ b δ ⟨c.x, k⟩ → ‖k - c.k‖ ≲[sub] hh ^ (-p)) := by
  have yc : MicCont p Y b.x := fun _ _ => hy.smooth.mono fun u => u.continuous.continuousAt
  have v := pair_found hg hp hx yc h
  exact ⟨bent_mic hg hy v, fun k m => bent_freq hd sp hp sa hy (m.move hg hd hp yc v)⟩

end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

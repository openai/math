module

public import OAI.Analysis.HeatKernel.KernelOperators.Anisotropic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Trial.Propagation


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.HeatKernel OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Filter Metric Set
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Passive
open scoped FastVector

namespace Trial

variable (p : Trial)
local notation "q" => p.q
local notation "M" => p.M
local notation "VF" => R3 → C3
local notation "I" => Icc p.a p.b
local notation "L" => p.L
local notation "K" => p.K

/-! ## Divergence-form flux of the frozen generator

If two bases of solenoidal fields differ by a small *relative*
matrix perturbation, then their sums of squares differ by a form-small
operator. This simple deterministic identity is what enables sharp
calibration uniformly in input gradients.
-/
section

/-- Frozen directional derivative; `D` is its variable counterpart. -/
abbrev d (x t i) (f : VF) := advect (fun _ => p.Y t i x) f

def changeMat (x t y) :=
  (noise p.V p.F t y).inverse * noise p.V p.F t x - 1

/-- Rows of the correction: express frozen direction `i` in the true
frame by coefficients `δᵢⱼ + Rᵢⱼ`. -/
def R (x t) (i j : Fin 3) (y) :=
  p.changeMat x t y (unitVec i) j

def frozenFlux (x t) (f : VF) (j y) :=
  p.d x t j f y + ∑ i, p.R x t i j y • p.d x t i f y

variable (x : R3) (t : ℝ)

theorem per_changeMat : IsPer p.L (p.changeMat x t) :=
  (isPer_noise p.V _ p.setup.periodic t).comp (fun m => m.inverse * noise p.V p.F t x - 1)

theorem per_R (i j) : SpatiallyPeriodic 1 p.L (p.R x t i j) := by
  constructor
  · have hD : ContDiff ℝ 1 (p.F.D t) :=
      (p.F.smooth_D.comp (contDiff_const.prodMk contDiff_id)).of_le
        (nat_le_infty 1)
    have h : ContDiff ℝ 1 (fun y => p.changeMat x t y (unitVec i)) := by
      simp only [changeMat, inverse_noise_mul (by pay : p.V ≠ 0), sub_apply, mul_apply_eq_comp]
      exact (hD.clm_apply contDiff_const).sub contDiff_const
    exact (PiLp.proj 2 (fun _ => ℝ) j (𝕜 := ℝ)).contDiff.comp h
  · exact (p.per_changeMat x t).comp (fun m => m (unitVec i) j)

theorem diff_R (i j y) : DifferentiableAt ℝ (p.R x t i j) y :=
  (p.per_R x t i j).smooth.differentiable one_ne_zero y

theorem norm_R (i j y) : ‖p.R x t i j y‖ ≤ ‖p.changeMat x t y‖ := by
  unfold R
  refine (PiLp.norm_apply_le _ _).trans ?_
  pay [norm_unitVec (𝕜 := ℝ) i]

variable {f : VF}

theorem per_d (hf : SpatiallyPeriodic 2 p.L f) (i) : SpatiallyPeriodic 1 p.L (p.d x t i f) :=
  (SpatiallyPeriodic.const _).bil hf p.setup.L_pos (IsTrAdv.bucBil advect_op) le_rfl le_rfl

theorem per_frozenFlux (hf : SpatiallyPeriodic 2 p.L f) (j) :
    SpatiallyPeriodic 1 p.L (p.frozenFlux x t f j) := by
  have hd := p.per_d x t hf
  have hr := p.per_R x t
  refine (hd j).add ⟨?_, ?_⟩
  · exact ContDiff.sum fun i _ => (hr i j).smooth.smul (hd i).smooth
  · exact IsPer.sum fun i _ => (hr i j).per.smul (hd i).per

theorem frozen_Y (i y) :
    ∑ j, p.R x t i j y • p.Y t j y = p.Y t i x - p.Y t i y := by
  unfold Y R
  simp only [← (noise p.V p.F t y).map_smul, ← map_sum, sum_unitVec]
  rw [changeMat, sub_apply, map_sub, mul_apply_eq_comp,
    ← mul_apply_eq_comp, noise_mul_inverse (by pay : p.V ≠ 0)]
  rfl

theorem d_eq (i) (f : VF) (y) :
    p.d x t i f y = p.D t i f y + ∑ j, p.R x t i j y • p.D t j f y := by
  simp only [d, D, advect_eq_fderiv]
  conv_lhs =>
    rw [← sub_add_cancel (p.Y t i x) (p.Y t i y), ← p.frozen_Y, map_add, map_sum]
  simp only [map_smul]
  rw [add_comm]

/-- Crucial cancellation: applying the original derivatives to one row
of corrections and contracting gives zero, by taking divergence. -/
theorem row_cancel (i y) : ∑ j, p.D t j (p.R x t i j) y = 0 := by
  have h := congrArg (fun g : R3 → R3 => coordDivergence g y) (funext (p.frozen_Y x t i))
  have dr (j) := p.diff_R x t i j y
  have dy (j) :=
    (p.per_Y 1 (nat_le_infty 1) t j).smooth.differentiable one_ne_zero y
  have ds (j) : DifferentiableAt ℝ (fun z => p.R x t i j z • p.Y t j z) y :=
    (dr j).smul (dy j)
  simp only [coordDivergence_op.sum (fun j _ => ds j),
    coordDivergence_smul (dr _) (dy _), coordDivergence_op.sub (differentiableAt_const _) (dy i),
    coordDivergence_op.const, sol_Y, Pi.zero_apply, mul_zero, add_zero, sub_zero] at h
  exact h

theorem row_apply (i y) (hf : DifferentiableAt ℝ f y) :
    p.D t i f y + ∑ j, p.D t j (fun z => p.R x t i j z • f z) y = p.d x t i f y := by
  rw [d_eq]
  simp only [D, advect_smul _ (p.diff_R x t i _ y) hf, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, p.row_cancel, zero_smul, zero_add]

def frozenOp (x t) (f : VF) (y) :=
  ∑ i, p.d x t i (p.d x t i f) y

theorem frozen_div (hf : SpatiallyPeriodic 2 p.L f) (y) :
    ∑ j, p.D t j (p.frozenFlux x t f j) y = p.frozenOp x t f y := by
  have hd (i) := (p.per_d x t hf i).smooth.differentiable one_ne_zero y
  have ds (i j) :
      DifferentiableAt ℝ (fun z => p.R x t i j z • p.d x t i f z) y :=
    (p.diff_R x t i j y).smul (hd i)
  have step (j) :
      p.D t j (p.frozenFlux x t f j) y =
        p.D t j (p.d x t j f) y +
          ∑ i, p.D t j (fun z => p.R x t i j z • p.d x t i f z) y := by
    unfold D frozenFlux
    rw [advect_add_right _ (hd j),
      advect_op.sum_right _ (fun i _ => ds i j)]
    exact DifferentiableAt.fun_sum fun i _ => ds i j
  simp only [step, frozenOp]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun j i =>
    p.D t j (fun z => p.R x t i j z • p.d x t i f z) y), ← Finset.sum_add_distrib]
  simp only [p.row_apply x t _ y (hd _)]

theorem flux_frozen {s : Set R3} {floor : R3 → ℝ} {z δ : ℝ}
    (hz : 1 ≤ z) (hδ : δ ∈ Ioc 0 1)
    (fr : ∀ y ∈ s, ‖p.changeMat x t y‖ ≤ q ^ 4 * δ)
    (hf : SpatiallyPeriodic 2 p.L f) :
    Flux p.L (p.Y t) (q ^ (3.875 : ℝ) * δ) z floor s f (p.frozenOp x t f) := by
  refine ⟨_, p.per_frozenFlux x t hf, ?_⟩
  intro y hy A _ _ hd
  change ∀ i, ‖p.D t i f y‖ ≤ A at hd
  constructor
  · have hr (i j) := (p.norm_R x t i j y).trans (fr y hy)
    have first (i) :
        ‖p.d x t i f y - p.D t i f y‖ ≤ 4 * (q ^ 4 * δ * A) := by
      rw [d_eq, add_sub_cancel_left]
      exact three_sum fun j => by pay [hr i j, hδ.1, hδ.2, hd j]
    intro j
    have second :
        ‖∑ i, p.R x t i j y • p.d x t i f y‖ ≤ 16 * (q ^ 4 * δ * A) :=
      three_sum fun i => by pay [hd i, hr i j, first i,
        norm_le_norm_sub_add (p.d x t i f y) (p.D t i f y), hδ.1, hδ.2]
    change ‖p.frozenFlux x t f j y - p.D t j f y‖ ≤ _
    rw [frozenFlux, add_sub_right_comm]
    pay [second, first j, hd j, hδ.1, hδ.2]
  · rw [p.frozen_div x t hf, sub_self, norm_zero]
    pay [hδ.1, hd 0, hz]

end

/-! ## Local comparison with a frozen model

On a heat patch of precision `δ`, compare to the frozen heat. Rather than
stacking estimates on the two fields, apply the no-spike lemma to their
stack (first field, and `8/δ` times the difference); this avoids needing
small input gradients. The spatial cutoff charges the exteriors only an
exponentially small tail cost.
-/
section

abbrev Patch :=
  HeatPatch L p.V p.F p.v p.c p.a p.b q K

/-- Compare the true path `f` to a frozen journey `g` that matches
enough of the input, with some crude bounds. -/
structure Comparison (x : R3) (r m δ A B : ℝ) (f g : ℝ → VF) : Prop
    extends Patch p x r m δ where
  path : p.TruePath f
  initial : ∀ y, ‖f p.a y‖ ≤ B
  model : p.Journey g (fun t => p.frozenOp x t (g t))
  bound : ∀ t ∈ I, ∀ y, ‖g t y‖ ≤ A
  agree : ∀ y, perDist L x y ≤ 7 * r / 8 → f p.a y = g p.a y
  gradient : ∀ y, ‖fderiv ℝ (g p.b) y‖ ≤ M ^ 4 * A

variable {p} {x y : R3} {r m δ A B : ℝ} {f g : ℝ → VF}
  {z : ℝ → ℝ} {μ : R3 → ℝ}

theorem Patch.window (h : p.Patch x r m δ) :
    ∃ z, p.Window x r r m z := by
  have hr := h.radius
  have hm := h.tail_rate
  refine p.window hr.1 le_rfl hr.2 ⟨by pay [hm.1], hm.2⟩ (.inr ⟨?_, ?_⟩)
  · pay [hr.1, hm.1, h.cov_upper]
  · intro t ht y hy
    pay [h.frozen t ht y hy, h.tolerance.1, h.tolerance.2]

private theorem end_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : R3 → E} (wt : p.Weight μ z) (hδ : 1 / K ≤ δ)
    (du : DifferentiableAt ℝ u y) (dv : DifferentiableAt ℝ v y)
    (hu : ‖fderiv ℝ (fun x => μ x • u x) y‖ ≤ M ^ 512)
    (hA : μ y * A ≤ 1 / 2) (hv : ‖v y‖ ≤ A) (hd : ‖fderiv ℝ v y‖ ≤ M ^ 4 * A) :
    ‖fderiv ℝ (fun x => μ x • stack δ (u x) (v x)) y‖ ≤ M ^ 2048 := by
  have dm := wt.reg.smooth.differentiable (by decide) y
  have hv' : ‖fderiv ℝ (fun x => μ x • v x) y‖ ≤ M ^ 18 := by
    rw [fderiv_fun_smul dm dv]
    pay [wt.pos y, hA, (wt.crude y).fderiv_le one_pos (by decide),
      ContinuousLinearMap.norm_smulRight_apply (fderiv ℝ μ y) (v y), hd, hv]
  simp only [← Stack.smul]
  refine ContinuousLinearMap.opNorm_le_bound _ (by pay) fun e => ?_
  rw [Stack.derivative δ (dm.fun_smul du) (dm.fun_smul dv)]
  pay [hu, hv', hδ]

namespace Comparison
variable (h : p.Comparison x r m δ A B f g)
include h

theorem nonneg : 0 ≤ A ∧ 0 ≤ B :=
  ⟨(norm_nonneg _).trans (h.bound _ (left_mem_Icc.mpr p.ab) x),
    (norm_nonneg _).trans (h.initial x)⟩

theorem flux (wt : p.Weight μ z) {s : Set R3} (hs : ∀ y ∈ s, perDist L x y ≤ r)
    (t) (ht : t ∈ Ioo p.a p.b) :
    Flux L (p.Y t) (q ^ (3.75 : ℝ)) (z t) (fun y => z t / μ y) s
      (fun y => stack δ (f t y) (g t y))
      (fun y => stack δ (p.op t (f t) y) (p.frozenOp x t (g t) y)) := by
  have ht' := Ioo_subset_Icc_self ht
  have hδ : δ ∈ Ioc 0 1 := ⟨by pay [h.tolerance.1, h.tolerance.2], h.tolerance.2⟩
  have hf := h.path.journey.reg.slice t ht'
  have hg := h.model.reg.slice t ht'
  have hz := (p.transient_one ht).trans (wt.transient_le t ht)
  refine Flux.pair ?_ ?_ hδ hz (hf.smooth.differentiable (by decide))
    (hg.smooth.differentiable (by decide))
  · refine p.flux ht (wt.transient_le t ht) wt.pos hδ.1.le ?_
      (h.viscosity t) h.drift hf (residual_op hδ.1.le ht _)
    intro y hy
    exact p.lift_periodic (isPer_noise _ _ p.setup.periodic t).fderiv (h.dy t ht') (hs y hy)
  · refine p.flux_frozen x t hz hδ ?_ hg
    intro y hy
    exact p.lift_periodic (p.per_changeMat x t) (h.frozen t ht') (hs y hy)

section Screened

-- Given weights that can afford A everywhere and B outside 3r/4.
variable (wt : p.Weight μ z)
  (hA : ∀ y, μ y * A ≤ 1 / 2)
  (hB : ∀ y, 3 * r / 4 ≤ perDist p.L x y → μ y * (A + B) ≤ (p.M ^ 2)⁻¹)
include wt hA hB

theorem weighted_start (y) :
    (1 + q) * (μ y * ‖f p.a y‖) ≤ 1 := by
  rcases le_total (perDist L x y) (3 * r / 4) with hy | hy
  · rw [h.agree y (by linarith only [hy, show 0 < r by pay [h.radius.1]])]
    pay [wt.pos y, hA y, h.bound _ (left_mem_Icc.mpr p.ab) y]
  · pay [wt.pos y, hB y hy, h.initial y, h.nonneg]

/-- Crude polynomial gradient control at departure, so the weighted stack
is eligible for no-spike. -/
theorem weighted_end (hs : p.ShortOrSmooth) (y) :
    ‖fderiv ℝ (fun u => μ u • stack δ (f p.b u) (g p.b u)) y‖ ≤ M ^ 2048 := by
  have ht := right_mem_Icc.mpr p.ab
  have df := (h.path.journey.reg.slice _ ht).smooth.differentiable (by decide) y
  have dg := (h.model.reg.slice _ ht).smooth.differentiable (by decide) y
  have hf := hs.finish wt h.path (h.weighted_start wt hA hB) h.duration y
  exact end_bound wt h.tolerance.1 df dg hf (hA y) (h.bound _ ht y) (h.gradient y)

/-- Screen no-spike to where we have the comparison flux, with the transition
where both fields already stay small in weighted norm. -/
theorem weighted (hs : p.ShortOrSmooth) (w : p.Window x r r m z)
    (hy : perDist L x y ≤ r / 2) :
    ‖μ y • stack δ (f p.b y) (g p.b y)‖ < 1 := by
  have hr := w.rpos
  obtain ⟨χ, prof, -, near, far⟩ := w.screen (s := 3 * r / 4) (t := 7 * r / 8)
    (by positivity) (by linarith only [hr]) (by linarith only [hr])
  have supp (u) (hu : χ u ≠ 0) : perDist L x u ≤ 7 * r / 8 :=
    (lt_of_not_ge (fun ho => hu (far u ho))).le
  have hq : (1 : ℝ) / 2 ≤ 1 - q / 4 := by
    linarith only [show q ≤ 1 by pay]
  refine p.no_spike (p.per_Y 1 (nat_le_infty 1)) p.sol_Y
    wt.budget wt.reg wt.pos wt.calm (h.path.journey.pair h.model δ)
    (prof.reg.of_le (nat_le_infty 1)) prof.value
    (h.flux wt (fun u hu => (supp u hu).trans (by linarith only [hr])))
    ?_ ?_ (right_mem_Icc.mpr p.ab) (fun y _ => h.weighted_end wt hA hB hs y) ?_
  · intro t ht u
    rcases le_total (perDist L x u) (3 * r / 4) with hu | hu
    · left
      intro i
      change advect _ χ u = _
      rw [advect_eq_fderiv, edge prof.value (.inr (near u hu))]
      rfl
    · right
      constructor
      · intro i
        pay [prof.calm t ht i u, w.penalty.1,
          (p.transient_one ht).trans (w.transient_le t ht)]
      · have ht' := Ioo_subset_Icc_self ht
        pay [hq, wt.pos u, hB u hu, h.tolerance.1, h.bound t ht' u, h.nonneg,
          hs.sup_all h.path h.initial t ht' u]
  · intro u hu
    rw [h.agree u (supp u hu)]
    have hn : ‖stack δ (g p.a u) (g p.a u)‖ = ‖g p.a u‖ := by
      simp [stack]
    rw [norm_smul, hn]
    pay [hq, wt.pos u, hA u, h.bound _ (left_mem_Icc.mpr p.ab) u]
  · intro u hu
    apply near
    have hsmall : perDist L y u ≤ r / 4 := calc
      _ ≤ dist u y := (perDist_le ..).trans_eq (dist_comm ..)
      _ ≤ _ := (mem_closedBall.mp hu).trans (by pay [w.width])
    linarith only [hsmall, hy, perDist_triangle L x y u]

end Screened

/-- **Local frozen comparison**, using an appropriately scaled wall. -/
theorem compare (hs : p.ShortOrSmooth) (hy : perDist L x y ≤ r / 2) :
    ‖f p.b y - g p.b y‖ ≤ δ * (A + Real.exp (-(2 * m)) * B) / 4 := by
  obtain ⟨z, w⟩ := Patch.window h.toHeatPatch
  have hr := w.rpos
  obtain ⟨φ, -, prof, near, far⟩ := w.screen (s := r / 2) (t := 3 * r / 4)
    (by positivity) (by linarith only [hr]) (by linarith only [hr])
  -- Penalize by a wall with transition strictly inside the transition
  -- of the no-spike screen.
  let W := wall m (fun u => 1 - φ u)
  have wt : p.Weight W z := w.wall_weight prof
  have hd : 0 < δ := by pay [h.tolerance.1]
  rw [mul_comm δ, mul_div_assoc, ← div_le_iff₀ (by positivity : 0 < δ / 4)]
  -- Normalize the weighted stack by C just above the size on the RHS,
  -- disregarding the δ/4 factor. C is positive even with zero data.
  refine le_of_forall_gt_imp_ge_of_dense fun C hC => ?_
  have hc : 0 < C := by pay [h.nonneg, hC]
  have hs' := wt.scale (show 0 < (2 * C)⁻¹ by positivity)
  have hA (u) : (2 * C)⁻¹ * W u * A ≤ 1 / 2 := by
    pay [wt.pos u, show W u ≤ 1 from prof.wall_le w.penalty.1 u, h.nonneg, hC, hc]
  have hB (u) (hu : 3 * r / 4 ≤ perDist L x u) :
      (2 * C)⁻¹ * W u * (A + B) ≤ (M ^ 2)⁻¹ := by
    have drop : W u = Real.exp (-(4 * m)) :=
      wall_drop m (show 1 - φ u = 1 by rw [far u hu, sub_zero])
    have hm : M ^ 20000 ≤ Real.exp m :=
      p.slow.trans (Real.exp_le_exp.mpr (by pay [h.tail_rate.1]))
    pay [drop, hm, hC, hc, h.nonneg]
  have center : W y = 1 :=
    wall_one m (show 1 - φ y = 0 by rw [near y hy, sub_self])
  pay [h.weighted hs' hA hB hs w hy, center, hc, hd]

end Comparison

end

/-! ## Heat calibration on a patch

The frozen journey is Gaussian with covariance `2S`. Apply comparison,
then (for calibrated heat) the Gaussian stability and tail estimates.
-/
section

/-- `q` small enough to afford heat constants. -/
structure Cool : Prop where
  gradient : ∀ {g : VF}, Continuous g → ∀ {A}, (∀ y, ‖g y‖ ≤ A) →
    ∀ {σ : ℝ}, 0 < σ → ∀ {S : Mat 3 3}, (σ / 2) ^ 2 • (1 : Mat 3 3) ≤ S →
    ∀ y, ‖fderiv ℝ (anisoHeat S g) y‖ ≤ A / (q * σ)
  stability : ∀ {g : VF}, Continuous g → ∀ {A}, (∀ y, ‖g y‖ ≤ A) →
    ∀ {δ t : ℝ}, δ ∈ Icc 0 1 → 0 < t → ∀ {S : Mat 3 3}, 0 ≤ S →
      ‖S - t • (1 : Mat 3 3)‖ ≤ q * δ * t →
      ∀ y, ‖anisoHeat S g y - heat t g y‖ ≤ δ * A / 4
  tail : ∀ {g : VF} {A}, (∀ y, ‖g y‖ ≤ A) →
    ∀ {t r : ℝ}, 0 < t → q⁻¹ ≤ r / Real.sqrt t →
      ∀ {x}, (∀ y ∈ ball x r, g y = 0) →
        ‖heat t g x‖ ≤ Real.exp (-(r / Real.sqrt t)) * A

theorem cool_small :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Trial, P.q ≤ ε → P.Cool := by
  obtain ⟨C, c, hc⟩ := iteratedFDeriv_anisoHeat_le (d := 3) (E := C3) 1
  obtain ⟨D, d, hd⟩ := norm_anisoHeat_sub_heat_le (d := 3) (E := C3)
  obtain ⟨T, t, ht⟩ := heat_tail (d := 3) (E := C3)
  refine ⟨(4 * (C + D + T))⁻¹, by positivity, fun P h => ⟨?_, ?_, ?_⟩⟩
  · intro g hg A hA σ hσ S hS y
    rw [← norm_iteratedFDeriv_one]
    pay [hc hg hA (by positivity) hS y, hσ, hA y, c, d, t, h]
  · intro g hg A hA δ s hδ hs S hS e y
    have small : P.q * δ ≤ 1 / 2 := by pay [hδ.1, hδ.2]
    pay [hd hg hA hS hs small e y, hA y, hδ.1, c, d, t, h]
  · intro g A hA s r hs hr x hx
    exact ht hA hs ((by pay [c, d, t, h] : T ≤ P.q⁻¹).trans hr) hx

abbrev cov (x t) := covariance p.V p.F p.a t x

def model (x) (g : VF) (t) := anisoHeat (p.cov x t) g

variable (x : R3)

theorem cov_nonneg (t) (ht : t ∈ I) : 0 ≤ p.cov x t :=
  psd_integral ht.1 (fun _ _ => psd_mul_transp _)

theorem model_initial (g) : p.model x g p.a = g := by
  rw [model, cov, covariance_self]
  exact anisoHeat_zero g

variable {g : VF}

theorem model_per (hg : IsPer L g) (t) : IsPer L (p.model x g t) :=
  fun i => anisoHeat_periodic (hg i) _

theorem model_reg (hg : SpatiallyPeriodic 2 L g) : CxPer 2 L (p.model x g) I :=
  ⟨cx_anisoHeat (hg.bc (k := 2) p.setup.L_pos)
      (fun t _ => (covariance_hasDerivAt p.V p.F p.a t x).continuousAt.continuousWithinAt)
      (p.cov_nonneg x), fun _ _ => p.model_per x hg.per _⟩

theorem frozen_reg {f} (hf : CxPer 2 L f I) :
    CxRPer 0 L (fun t => p.frozenOp x t (f t)) I := by
  have hL := p.setup.L_pos
  have h (i) : CxPer 0 L (fun t => p.d x t i (p.d x t i (f t))) I := by
    have hy : CxPer 2 L (fun t (_ : R3) => p.Y t i x) I :=
      CxPer.of_time
        ((continuous_noise p.V p.F x).clm_apply (continuous_const (y := unitVec i))).continuousOn
    have hd : CxPer 1 L (fun t => p.d x t i (f t)) I :=
      hy.bil hf hL (IsTrAdv.bucBil advect_op) le_rfl le_rfl
    exact hy.bil hd hL (IsTrAdv.bucBil advect_op) (by decide) (by decide)
  refine CxPer.cxRPer ?_ hL isCompact_Icc
  unfold frozenOp
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem model_journey (hg : SpatiallyPeriodic 2 L g) :
    p.Journey (p.model x g) (fun t => p.frozenOp x t (p.model x g t)) := by
  have reg := p.model_reg x hg
  refine ⟨reg, p.frozen_reg x reg, fun y => ⟨reg.continuousOn_apply y, ?_⟩⟩
  intro t ht
  unfold frozenOp d Y
  rw [← matrixLap_factor _ (reg.slice t ht).smooth]
  exact (hasDeriv_anisoHeat (hg.bc (k := 2) p.setup.L_pos)
    ht (covariance_hasDerivAt p.V p.F p.a t x).hasDerivWithinAt (p.cov_nonneg x) y).mono
      inter_subset_left

variable {p x} {r m δ σ A B : ℝ}

def Elliptic (p : Trial) (x : R3) (σ : ℝ) :=
  ∀ z, σ ^ 2 * ‖z‖ ^ 2 / 2 ≤ inner ℝ z (p.cov x p.b z)

theorem Elliptic.lower (he : p.Elliptic x σ) (hs : 0 < σ) :
    (σ / 2) ^ 2 • (1 : Mat 3 3) ≤ p.cov x p.b := by
  refine scalar_le_psd (p.cov_nonneg x _ (right_mem_Icc.mpr p.ab)) ?_
  intro z
  rw [real_inner_comm]
  pay [he z, hs]

def Isotropic (p : Trial) (x : R3) (σ δ : ℝ) :=
  ‖p.cov x p.b - σ ^ 2 • (1 : Mat 3 3)‖ ≤ p.q * δ * σ ^ 2

theorem Isotropic.elliptic (hi : p.Isotropic x σ δ) (hd : δ ∈ Icc 0 1) :
    p.Elliptic x σ := by
  intro z
  have e : |inner ℝ z ((p.cov x p.b - σ ^ 2 • (1 : Mat 3 3)) z)| ≤
      σ ^ 2 * ‖z‖ ^ 2 / 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    unfold Isotropic at hi
    pay [hi, hd.1, hd.2, sq_nonneg σ]
  rw [sub_apply, smul_apply, inner_sub_right, show (1 : Mat 3 3) z = z by rfl,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at e
  linarith only [(abs_le.mp e).1]

theorem Elliptic.radius (he : p.Elliptic x σ) (hs : 0 < σ)
    (h : p.Patch x r m δ) :
    2 * m ≤ (r / 2) / Real.sqrt (σ ^ 2) := by
  let z : R3 := unitVec 0
  have b := (he z).trans (real_inner_le_norm ..)
  have u : ‖p.cov x p.b‖ ≤ _ := h.cov_upper
  pay [b, u, hs, h.radius.1, h.tail_rate.1,
    show ‖z‖ = 1 from norm_unitVec _]

variable {f : ℝ → VF}

theorem model_gradient (cool : p.Cool) (he : p.Elliptic x σ) (hs : 0 < σ)
    (hg : SpatiallyPeriodic 2 L g) (bound : ∀ y, ‖g y‖ ≤ A) :
    ∀ y, ‖fderiv ℝ (p.model x g p.b) y‖ ≤ A / (q * σ) :=
  cool.gradient hg.smooth.continuous bound hs (he.lower hs)

theorem comparison (cool : p.Cool)
    (h : p.Patch x r m δ) (he : p.Elliptic x σ) (hs : 1 / K ≤ σ)
    (hf : p.TruePath f) (init : ∀ y, ‖f p.a y‖ ≤ B)
    (hg : SpatiallyPeriodic 2 L g) (bound : ∀ y, ‖g y‖ ≤ A)
    (agree : ∀ y, perDist L x y ≤ 7 * r / 8 → f p.a y = g y) :
    p.Comparison x r m δ A B f (p.model x g) where
  toHeatPatch := h
  path := hf
  initial := init
  model := p.model_journey x hg
  bound _ _ := norm_anisoHeat_le bound _
  agree := by rw [model_initial]; exact agree
  gradient y := by
    pay [model_gradient cool he (by pay [hs]) hg bound y, hs, bound y]

theorem model_sol (hg : SpatiallyPeriodic 2 L g) (sol : coordDivergence g = 0) :
    coordDivergence (p.model x g p.b) = 0 := by
  rw [model, coordDivergence_anisoHeat ((hg.of_le (by decide)).bc (k := 1) p.setup.L_pos), sol]
  ext y : 1
  simp [anisoHeat]

theorem ShortOrSmooth.proxy
    (hs : p.ShortOrSmooth) (cool : p.Cool) (hf : p.TruePath f)
    (h : p.Patch x r m δ) (hσ : σ ∈ Icc (1 / K) K)
    (lower : ∀ z, σ ^ 2 * ‖z‖ ^ 2 ≤ inner ℝ z (p.cov x p.b z))
    (sol : coordDivergence (f p.a) = 0) (init : ∀ y, ‖f p.a y‖ ≤ A) :
    ∃ g : VF, SpatiallyPeriodic ∞ L g ∧ coordDivergence g = 0 ∧
      (∀ y, ‖g y‖ ≤ A / q) ∧
      (∀ y, ‖fderiv ℝ g y‖ ≤ A / (q * σ)) ∧
      (∀ y ∈ closedBall x (r / 2), ‖f p.b y - g y‖ ≤ δ * A) := by
  have pos : 0 < σ := by pay [hσ.1]
  have he : p.Elliptic x σ := fun z => by pay [pos, lower z]
  have reg := hf.journey.reg.slice _ (left_mem_Icc.mpr p.ab)
  have cmp := comparison cool h he hσ.1 hf init reg init fun _ _ => rfl
  refine ⟨_, ⟨?_, p.model_per x reg.per p.b⟩, model_sol reg sol, ?_,
    model_gradient cool he pos reg init, ?_⟩
  · exact contDiff_anisoHeat ((reg.of_le (by decide)).bc p.setup.L_pos)
      (by positivity) (he.lower pos)
  · intro y
    pay [cmp.bound _ (right_mem_Icc.mpr p.ab) y]
  · intro y hy
    have d : perDist L x y ≤ r / 2 :=
      (perDist_le ..).trans ((dist_comm x y).trans_le hy)
    have small : Real.exp (-(2 * m)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by pay [h.tail_rate.1]))
    pay [cmp.compare hs d, init y, h.tolerance.1, small]

/-- In isotropic calibration we only know the input size near `x`.
Cut to that size before freezing. -/
theorem cut_input (h : p.Patch x r m δ) (hg : SpatiallyPeriodic 2 L g)
    (near : ∀ y ∈ closedBall x r, ‖g y‖ ≤ A) (bound : ∀ y, ‖g y‖ ≤ B) :
    ∃ g₀, SpatiallyPeriodic 2 L g₀ ∧ (∀ y, ‖g₀ y‖ ≤ A) ∧ (∀ y, ‖g₀ y‖ ≤ B) ∧
      ∀ y, perDist L x y ≤ 7 * r / 8 → g y = g₀ y := by
  obtain ⟨z, w⟩ := h.window
  have hr := w.rpos
  obtain ⟨φ, prof, -, core, far⟩ := w.screen (s := 7 * r / 8)
    (by positivity) (by linarith only [hr]) le_rfl
  refine ⟨fun y => φ y • g y,
    ⟨(prof.reg.smooth.of_le (nat_le_infty 2)).smul hg.smooth,
      prof.reg.per.smul hg.per⟩, ?_, ?_, ?_⟩
  · intro y
    rcases le_total (perDist L x y) r with hy | hy
    · have h' := p.lift_periodic hg.per near hy
      pay [h', (prof.value y).1, (prof.value y).2]
    · simp only [far y hy, zero_smul, norm_zero]
      pay [near x (mem_closedBall_self hr.le)]
  · intro y
    pay [bound y, (prof.value y).1, (prof.value y).2]
  · intro y hy
    simp only [core y hy, one_smul]

theorem Elliptic.tail (he : p.Elliptic x σ) (hs : 0 < σ)
    (h : p.Patch x r m δ) (cool : p.Cool) {f : VF}
    (hf : Continuous f) (hg : Continuous g)
    (bf : ∀ y, ‖f y‖ ≤ B) (bg : ∀ y, ‖g y‖ ≤ B)
    (agree : ∀ y, perDist L x y ≤ 7 * r / 8 → f y = g y) :
    ‖heat (σ ^ 2) g x - heat (σ ^ 2) f x‖ ≤
      Real.exp (-(2 * m)) * (2 * B) := by
  have hr : 0 < r := by pay [h.radius.1]
  have ht : 0 < σ ^ 2 := by pay [hs]
  have dist := he.radius hs h
  rw [← Pi.sub_apply, ← heat_sub_of_bound ht hg bg hf bf]
  refine (cool.tail (g := g - f) (A := 2 * B) ?_ ht
    ((by pay [h.tail_rate.1] : q⁻¹ ≤ 2 * m).trans dist) ?_).trans ?_
  · intro y
    rw [Pi.sub_apply]
    pay [bf y, bg y]
  · intro y hy
    have near : perDist L x y ≤ r / 2 :=
      (perDist_le ..).trans ((dist_comm x y).trans_le (mem_ball.mp hy).le)
    rw [Pi.sub_apply, agree y (by linarith only [near, hr]), sub_self]
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg dist))
      (by pay [bf x])

theorem ShortOrSmooth.calibrated
    (hs : p.ShortOrSmooth) (cool : p.Cool) (hf : p.TruePath f)
    (h : p.Patch x r m δ) (hσ : σ ∈ Icc (1 / K) K)
    (iso : p.Isotropic x σ δ)
    (near : ∀ y ∈ closedBall x r, ‖f p.a y‖ ≤ A)
    (init : ∀ y, ‖f p.a y‖ ≤ B) :
    ‖f p.b x - heat (σ ^ 2) (f p.a) x‖ ≤ δ * A + Real.exp (-m) * B := by
  have pos : 0 < σ := by pay [hσ.1]
  have hd : δ ∈ Icc 0 1 := ⟨by pay [h.tolerance.1], h.tolerance.2⟩
  have he := iso.elliptic hd
  have reg := hf.journey.reg.slice _ (left_mem_Icc.mpr p.ab)
  obtain ⟨g, hg, ha, hb, eq⟩ := cut_input h reg near init
  have cg := hg.smooth.continuous
  have cmp := comparison cool h he hσ.1 hf init hg ha eq
  have d : perDist L x x ≤ r / 2 := by
    rw [perDist_self]
    pay [h.radius.1]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (cmp.compare hs d)
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (cool.stability cg ha hd (by positivity)
            (p.cov_nonneg x _ (right_mem_Icc.mpr p.ab)) iso x)
          (he.tail pos h cool reg.smooth.continuous cg init hb eq)))).trans ?_)
  have big : 4 ≤ Real.exp m :=
    (show 4 ≤ m + 1 by pay [h.tail_rate.1]).trans (Real.add_one_le_exp m)
  have tail : δ * (Real.exp (-(2 * m)) * B) / 4 + Real.exp (-(2 * m)) * (2 * B) ≤
      Real.exp (-m) * B := by pay [big, cmp.nonneg, hd.1, hd.2]
  linarith only [tail, mul_nonneg hd.1 cmp.nonneg.1]

end
end Trial

/-! ## Passive theory

Entry point for the estimates. It remains to transfer eventual
small losses / polynomial bounds into the numerical regime (`Room`)
and assemble.
-/

open Analysis.AsymptoticField

theorem Trial.estimates (p : Trial) (hs : p.ShortOrSmooth) (cool : p.Cool)
    {f} (hf : p.TruePath f) :
    Estimates p.L p.V p.F p.v p.c p.a p.b p.q p.K f where
  sup hi := hs.sup_all hf hi _ (right_mem_Icc.mpr p.ab)
  center := hs.center hf
  outside := hs.outside hf
  approx := hs.approx hf
  proxy := hs.proxy cool hf
  calibrated := hs.calibrated cool hf
  stationary {x r m A B C σ ε g} hr hm hg hj hi hb hn hsml hd he := by
    have s : p.Stationary x r m C σ ε g := by
      refine ⟨hr, hm, hg, fun y hy =>
        ⟨(hg.of_le (nat_le_infty 2)).contDiffAt, hj y hy⟩,
        hsml, ?_, ?_, he⟩
      · exact fun t ht y hy =>
          ⟨((smooth_noise_at ..).of_le (nat_le_infty 2)).contDiffAt, hn t ht y hy⟩
      · intro t ht y hy
        have u := p.reg_U.slice t (Ioo_subset_Icc_self ht)
        exact ⟨(u.smooth.of_le (nat_le_infty 1)).contDiffAt, hd t ht y hy⟩
    exact s.compare hs hf hi hb

theorem law_small [Chamber.SmoothCore] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : Room, R.q ≤ ε → ∀ K, K ≤ R.M → Law R.q K := by
  obtain ⟨s, hs, ss⟩ := Trial.shortOrSmooth
  obtain ⟨t, ht, st⟩ := Trial.cool_small
  refine ⟨min s t, lt_min hs ht, ?_⟩
  intro R h K hk L V F v c a b setup f hf
  let p : Trial := ⟨R, K, L, V, F, v, c, a, b, hk, setup⟩
  exact p.estimates (ss p (le_min_iff.mp h).1) (st p (le_min_iff.mp h).2) (p.truePath hf)

theorem theory [Chamber.SmoothCore] : Theory where
  eventual q K pos small poly := by
    obtain ⟨ε, hε, h⟩ := law_small
    filter_upwards [ready pos small poly hε] with i hi
    obtain ⟨R, e, hr, hk⟩ := hi
    rw [e]
    exact h R hr _ hk

end VorticityPreparation.LocalizedVorticity.Passive

end

end OAI.MathematicalPhysics.NavierStokes

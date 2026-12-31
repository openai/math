module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SobolevFlow
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceTheory
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Dependence
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Dense range of linearized strong evolution

Paper V, Lemma 7.1, last part. Use the dissipative gain for a short
step, then chain steps and run discrete backward uniqueness on the
adjoint.

## Discrete backward uniqueness

We will apply this to a path of adjoint
values in a real Hilbert space. To prove that nonzero stays nonzero we
use a discrete form of the Dirichlet quotient argument. So we need no
differentiable path, just an estimate on the increment minus the heat
increment. The mesh size can depend on the path.
-/

open OAI.Analysis
open Fourier.WeightedSobolev VectorCalculus
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Backward

open Set Filter
open scoped RealInnerProductSpace Topology Analysis.NormEstimates.FastNormed

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A discrete frequency inequality. -/
private theorem step {B : X →L[ℝ] X} (ps : ∀ x, 0 ≤ ⟪B x, x⟫)
    (symm : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    {a a' d : ℝ} (ha : 0 ≤ a) (ha' : a' ≤ 1 / 2) (hd : 0 ≤ d)
    (growth : (2 * d + 1) * a ≤ a')
    {v w : X} (h : ‖v‖ ^ 2 - ⟪B v, v⟫ < a * ‖v‖ ^ 2)
    (err : ‖w - B v‖ ^ 2 ≤ d * (‖v‖ ^ 2 - ⟪B v, v⟫)) :
    ‖w‖ ^ 2 - ⟪B w, w⟫ < a' * ‖w‖ ^ 2 := by
  let b := 1 - a'
  have hb : 1 / 2 ≤ b := by unfold b; linarith only [ha']
  have pos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have margin : 2 * d * a * ‖v‖ ^ 2 < ⟪B v, v⟫ - b * ‖v‖ ^ 2 := by
    unfold b
    linarith only [h, mul_le_mul_of_nonneg_right growth (sq_nonneg ‖v‖)]
  have pay : ‖w - B v‖ ^ 2 < b * (⟪B v, v⟫ - b * ‖v‖ ^ 2) := calc
    _ ≤ d * (a * ‖v‖ ^ 2) := err.trans (mul_le_mul_of_nonneg_left h.le hd)
    _ = 1 / 2 * (2 * d * a * ‖v‖ ^ 2) := by ring
    _ ≤ b * (2 * d * a * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ < _ := mul_lt_mul_of_pos_left margin pos

  -- Complete squares.
  have square :
      ⟪B w, w⟫ - b * ‖w‖ ^ 2 =
        ⟪B (w - b • v), w - b • v⟫ + b * ‖B v - b • v‖ ^ 2 +
        b * (b * (⟪B v, v⟫ - b * ‖v‖ ^ 2) - ‖w - B v‖ ^ 2) := by
    simp only [map_sub, map_smul, norm_sub_sq_real, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg pos.le]
    rw [symm w v, real_inner_comm w (B v)]
    ring
  have hp : 0 < ⟪B w, w⟫ - b * ‖w‖ ^ 2 := by
    rw [square]
    exact add_pos_of_nonneg_of_pos (add_nonneg (ps _) (by positivity))
      (mul_pos pos (sub_pos.mpr pay))
  unfold b at hp
  linarith only [hp]

/-- Discrete Dirichlet quotient backward uniqueness. Estimate the error in
a short increment in terms of the heat dissipation that step. -/
public theorem unique {B : ℝ → X →L[ℝ] X}
    (ps : ∀ h, 0 < h → ∀ x, 0 ≤ ⟪B h x, x⟫)
    (symm : ∀ h, 0 < h → ∀ x y, ⟪B h x, y⟫ = ⟪x, B h y⟫)
    (conv : ∀ x, Tendsto (fun h => ‖x‖ ^ 2 - ⟪B h x, x⟫) (𝓝[>] 0) (𝓝 0))
    {v : ℝ → X} {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (inc : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t, 0 ≤ t → t + h ≤ T →
      ‖v (t + h) - B h (v t)‖ ^ 2 ≤ C * h * (‖v t‖ ^ 2 - ⟪B h (v t), v t⟫)) :
    v 0 ≠ 0 → v T ≠ 0 := by
  intro h₀
  let a t := Real.exp (2 * C * (t - T)) / 2
  have apos (t) : 0 < a t := by unfold a; positivity
  have init : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖v 0‖ ^ 2 - ⟪B h (v 0), v 0⟫ < a 0 * ‖v 0‖ ^ 2 :=
    (conv (v 0)).eventually (gt_mem_nhds (mul_pos (apos 0) (by positivity)))
  have lim : Tendsto (fun n : ℕ => T / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.const_div_atTop T,
      (eventually_gt_atTop 0).mono fun n hn => div_pos hT (by positivity)⟩
  obtain ⟨n, hn, good⟩ :=
    ((eventually_gt_atTop 0).and (lim.eventually (init.and inc))).exists
  let h := T / n
  have hp : 0 < h := div_pos hT (by positivity)
  have hnh : n * h = T := mul_div_cancel₀ T (by positivity)

  have mesh (k : ℕ) (hk : k * h ≤ T) :
      ‖v (k * h)‖ ^ 2 - ⟪B h (v (k * h)), v (k * h)⟫ < a (k * h) * ‖v (k * h)‖ ^ 2 := by
    induction k with
    | zero => simpa using good.1
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hk ⊢
      have hk' : k * h ≤ T := (le_add_of_nonneg_right hp.le).trans hk
      have bound : a (k * h + h) ≤ 1 / 2 := by
        unfold a
        gcongr
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
          (by positivity) (sub_nonpos.mpr hk))
      have eqn : a (k * h + h) = Real.exp (2 * (C * h)) * a (k * h) := by
        unfold a
        rw [← mul_div_assoc (Real.exp _), ← Real.exp_add]
        congr 2
        ring
      refine step (ps h hp) (symm h hp) (apos _).le bound (by positivity) ?_
        (ih hk') (good.2 _ (by positivity) hk)
      rw [eqn]
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (apos _).le
  intro hz
  simpa [hnh, hz] using mesh n hnh.le

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Backward

/-!
## Stokes pairing the heat dissipation

When testing one short evolution step by an adjoint vector, we must
gain if the adjoint vector lies mostly at low frequencies.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.FastInner

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

variable {w : Weight}
fast_instances R3 [InnerProductSpace ℝ, Inner ℝ]
fast_instances (HartleySpace w R3) [InnerProductSpace ℝ, Inner ℝ]
fast_instances H [InnerProductSpace ℝ, Inner ℝ]

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.FastInner

open scoped OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.FastInner

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Density.Heat
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob RealInnerProductSpace
open _root_.MeasureTheory

variable {w : Weight} {s t : ℝ}

private theorem heat_symm (ht : 0 ≤ t) (f g : HartleySpace w R3) :
    ⟪HartleySpace.heat t f, g⟫ = ⟪f, HartleySpace.heat t g⟫ := by
  rw [(f.hasHart.heat ht).inner g.hasHart, f.hasHart.inner (g.hasHart.heat ht)]
  simp only [real_inner_smul_left, real_inner_smul_right]

private theorem heat_posSemidef (ht : 0 ≤ t) (f : HartleySpace w R3) : 0 ≤ ⟪HartleySpace.heat t f, f⟫ := by
  rw [(f.hasHart.heat ht).inner f.hasHart]
  refine integral_nonneg fun ξ => ?_
  rw [real_inner_smul_left]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (HartleySpace.Diffusion.nonneg ..) real_inner_self_nonneg)

private theorem gain (hs : 0 < s) (hst : s ≤ t) (ξ : R3) :
    √s * (heatSymbol s ξ * HartleySpace.angularFrequency ξ) ≤ √(1 - heatSymbol t ξ) := by
  apply Real.le_sqrt_of_sq_le
  calc
    _ = heatSymbol s ξ * (s * HartleySpace.angularFrequency ξ ^ 2 * heatSymbol s ξ) := by
      rw [mul_pow, Real.sq_sqrt hs.le]; ring
    _ ≤ s * HartleySpace.angularFrequency ξ ^ 2 * heatSymbol s ξ :=
      mul_le_of_le_one_left (mul_nonneg (by positivity) (HartleySpace.Diffusion.nonneg ..))
        (HartleySpace.Diffusion.contract hs.le ξ)
    _ ≤ 1 - heatSymbol s ξ := by
      rw [le_sub_iff_add_le, ← add_one_mul]
      rw [HartleySpace.Diffusion.symbol, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
        one_mul]
      exact Real.add_one_le_exp _
    _ ≤ _ := sub_le_sub_left (HartleySpace.Diffusion.mono hst ξ) _

/-- Pairing the Stokes operator at lag s against an adjoint vector
costs s^(-1/2) *square root of the heat dissipation* (not the norm). -/
private theorem stokes_diss (hs : 0 < s) (hst : s ≤ t) (v : HartleySpace w R3)
    (M : HartleySpace w (Mat 3 3 ℝ)) :
    |⟪v, HartleySpace.stokes s M⟫| ≤ (√s)⁻¹ * (√(‖v‖ ^ 2 - ⟪HartleySpace.heat t v, v⟫) * ‖M‖) := by
  have ht := hs.le.trans hst
  let m ξ := √(1 - heatSymbol t ξ)
  have hm : AEStronglyMeasurable m volume :=
    Continuous.aestronglyMeasurable (by unfold m heatSymbol; fun_prop)
  let f ξ := m ξ * ‖v.coeff ξ‖
  have hf : MemLp f 2 volume := by
    have h := (Lp.memLp v.coeff).norm
    refine h.mono' (hm.mul h.aestronglyMeasurable) (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp [f, m]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.sqrt_le_one.mpr (sub_le_self _ (HartleySpace.Diffusion.nonneg ..)))
  have diss : ‖v‖ ^ 2 - ⟪HartleySpace.heat t v, v⟫ = ∫ ξ, f ξ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_left,
      (v.hasHart.sub (v.hasHart.heat ht)).inner v.hasHart]
    refine integral_congr_ae (v.hasHart.norm_coeff.mono fun ξ e => ?_)
    dsimp [f, m]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, e, mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr (HartleySpace.Diffusion.contract ht ξ))]
    ring

  have bound (ξ A) : ‖√s • stokesSymbol ℝ s ξ A‖ ≤ m ξ * ‖A‖ := by
    rw [HartleySpace.Stokes.eq, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (HartleySpace.Diffusion.nonneg ..)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((HartleySpace.Leray.le_apply ..).trans (HartleySpace.Vector.norm_mat ..)) (HartleySpace.Diffusion.nonneg ..))
        (Real.sqrt_nonneg _)).trans ?_
    rw [← mul_assoc (heatSymbol ..), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (gain hs hst ξ) (norm_nonneg _)

  -- Cauchy-Schwarz against reflected tensor coefficients.
  have hg := (Lp.memLp (HartleySpace.reflect M).coeff).norm
  rw [diss, ← HartleySpace.norm_reflect M, ← HartleySpace.norm_coeff (HartleySpace.reflect M), HartleySpace.norm_L2,
    le_inv_mul_iff₀ (Real.sqrt_pos.mpr hs), ← abs_of_nonneg (Real.sqrt_nonneg s),
    ← abs_mul, ← real_inner_smul_right, v.hasHart.inner ((M.hasHart.stokes hs).smul _)]
  refine le_trans ?_ (integral_mul_le_sqrt_mul_sqrt hf hg)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hf.integrable_mul hg) ?_
  filter_upwards [v.hasHart.norm_coeff, M.hasHart.reflect.norm_coeff] with ξ hv hM
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), hM]
  dsimp [f]
  rw [hv]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (bound _ _) (norm_nonneg _))) (sq_nonneg _)) ?_
  exact le_of_eq (by ring)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Density.Heat

/-! ## Adjoints of strong flow -/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace RealInnerProductSpace
open Set Filter Topology SobolevSolution

namespace Density

variable {s t T R C : ℝ} {f g : H}

/-- Heat step (compressed, to avoid any need for invariance here). -/
private def B (t : ℝ) : H →L[ℝ] H :=
  Hsub.orthogonalProjectionOnto ∘L HartleySpace.heat t ∘L Hsub.subtypeL

private def diss (t : ℝ) (v : H) : ℝ := ‖v‖ ^ 2 - ⟪B t v, v⟫

private theorem B_pair (t) (x y : H) : ⟪B t x, y⟫ = ⟪HartleySpace.heat t x.val, y.val⟫ :=
  Hsub.inner_orthogonalProjectionOnto_eq_of_mem_right _ _

private theorem B_pair' (t) (x y : H) : ⟪x, B t y⟫ = ⟪x.val, HartleySpace.heat t y.val⟫ :=
  Hsub.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

private theorem B_symm (t) (ht : 0 < t) (x y : H) : ⟪B t x, y⟫ = ⟪x, B t y⟫ := by
  rw [B_pair, B_pair', Heat.heat_symm ht.le]

private theorem B_ps (t) (ht : 0 < t) (x : H) : 0 ≤ ⟪B t x, x⟫ := by
  rw [B_pair]
  exact Heat.heat_posSemidef ht.le _

private theorem diss_nonneg (ht : 0 < t) (v : H) : 0 ≤ diss t v := by
  rw [diss, sub_nonneg, B_pair, sq]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (HartleySpace.norm_heat_le ht.le v.val) (norm_nonneg _))

private theorem diss_conv (x : H) : Tendsto (fun t => diss t x) (𝓝[>] 0) (𝓝 0) := by
  have h := ((HartleySpace.heat_limit x.val).inner (𝕜 := ℝ) (tendsto_const_nhds (x := x.val))).const_sub
    (‖x.val‖ ^ 2)
  rw [real_inner_self_eq_norm_sq, sub_self] at h
  simp only [diss, B_pair]
  exact h

private theorem hw : 2 ≤ (Weight.polynomial 3).order := by decide

private def Q (f : H) (s : ℝ) :=
  HartleySpace.outer (solution 1 1 f.val s) (solution 1 1 f.val s)

/-- Uniform short-time flux bound from the baseline stability theorem. -/
private theorem short (hR : 0 < R) :
    ∃ T > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ f : H, ‖f‖ < R →
      ∀ᶠ g in 𝓝 f, (T : EReal) < lifeH 1 g ∧
        ∀ s ∈ Icc 0 T, ‖Q g s - Q f s‖ ≤ C * ‖g - f‖ := by
  obtain ⟨r, hr, _, _, h⟩ := short_bound ℝ _ Density.hw one_pos
  let T := (r / R) ^ 2
  have hT : 0 < T := by unfold T; positivity
  let M := 1 + 2 * R
  have hM : 0 ≤ M := by unfold M; positivity
  have hb (f : H) (hf : ‖f‖ < R) :
      (T : EReal) < lifeH 1 f ∧ Volterra.Bound 0 T M (solution 1 1 f.val) := by
    have sm {s} (hs : s ≤ T) : √s * |(1 : ℝ)| * ‖f‖ ≤ r := calc
      _ ≤ √T * 1 * R := by gcongr; simp
      _ = r := by rw [mul_one, Real.sqrt_sq (by positivity), div_mul_cancel₀ _ hR.ne']
    refine ⟨(h le_rfl f.val hT.le (sm le_rfl)).1, fun s hs => ?_⟩
    refine (h le_rfl f.val hs.1 (sm hs.2)).2.1.trans ?_
    change 2 * ‖f‖ ≤ 1 + 2 * R
    linarith only [hf]
  obtain ⟨L, hL, stab⟩ := stability ℝ Density.hw one_pos M hT.le
  have hc : |(1 : ℝ)| ≤ M := by simpa [M] using hR.le
  have hd : Volterra.Bound 0 T M (liftDrift (.polynomial 3) (𝕜 := ℝ) 0) := by
    rw [liftDrift_zero]
    intro t _
    rw [Pi.zero_apply, norm_zero]
    exact hM
  have q := Volterra.quadraticBall 0 T (HartleySpace.outer (w := .polynomial 3) (𝕜 := ℝ)) hM
  refine ⟨T, hT, _, mul_nonneg q.nonneg hL.le, fun f hf => ?_⟩
  have sm : ∀ᶠ g in 𝓝 f, L * ‖g - f‖ ≤ 1 :=
    ((tendsto_id.sub_const f).norm.const_mul L).eventually (ge_mem_nhds (by simp))
  filter_upwards [tendsto_id.norm.eventually (gt_mem_nhds hf), sm] with g hg hs
  have e0 : |(1 : ℝ) - 1| ≤ ‖g - f‖ := by simp
  refine ⟨(hb g hg).1, fun t ht => ?_⟩
  rw [mul_assoc]
  exact (q.lip ht ((hb g hg).2 ht) ((hb f hf).2 ht)).trans <|
    mul_le_mul_of_nonneg_left
      ((stab le_rfl le_rfl hc hc (isDrift_zero _ _) hd (hb g hg).1 (hb g hg).2
        (f' := f.val) hs e0 e0 le_rfl).2 ht) q.nonneg

/-- Pair the mild remainder with v. -/
private theorem paired (ht : 0 < t) (hl : (t : EReal) < lifeH 1 f) (v : H) :
    let G s := ⟪v.val, -HartleySpace.stokes (t - s) (Q f s)⟫
    IntervalIntegrable G MeasureTheory.volume 0 t ∧
      ⟪v, SH 1 t f - B t f⟫ = ∫ s in (0 : ℝ)..t, G s := by
  have form := ((lwp ℝ Density.hw one_pos 1).formula hl).map (innerSL ℝ v.val)
  simp only [innerSL_apply_apply, kernel_flux_zero, one_smul, one_mul, free] at form
  have h := right_mem_Icc.mpr ht.le
  refine ⟨form.integrable h, ?_⟩
  rw [inner_sub_right, sub_eq_iff_eq_add', B_pair', Hsub.coe_inner, coe_SH one_pos ht.le hl]
  exact form.eqn h

private theorem paired_lip (ht : 0 < t)
    (hf : (t : EReal) < lifeH 1 f) (hg : (t : EReal) < lifeH 1 g)
    (hb : ∀ s ∈ Icc 0 t, ‖Q g s - Q f s‖ ≤ C * ‖g - f‖) (v : H) :
    ‖⟪v, SH 1 t g - B t g⟫ - ⟪v, SH 1 t f - B t f⟫‖ ≤
      (2 * C * √t * √(diss t v)) * ‖g - f‖ := by
  obtain ⟨i, e⟩ := paired ht hg v
  obtain ⟨i', e'⟩ := paired ht hf v
  rw [e, e', ← intervalIntegral.integral_sub i i']
  refine (Volterra.norm_integral_le_cost (p := -(1 / 2)) (M := 1)
    (B := √(diss t v) * (C * ‖g - f‖)) (by norm_num) ht.le ?_).trans_eq ?_
  · intro s hs
    have h : 0 < t - s := sub_pos.mpr hs.2
    rw [← inner_sub_right, ← neg_sub', ← map_sub, inner_neg_right, norm_neg,
      one_mul, Real.rpow_neg h.le, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, diss, B_pair]
    exact (Heat.stokes_diss h (sub_le_self _ hs.1.le) _ _).trans <|
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hb s ⟨hs.1.le, hs.2.le⟩) (Real.sqrt_nonneg _))
        (by positivity)
  · rw [Volterra.cost_neg_half, sub_zero]
    ring

/-- One step of adjoint evolution. -/
private def A (t : ℝ) (f : H) : H →L[ℝ] H := (fderiv ℝ (SH 1 t) f).adjoint

private theorem step (hR : 0 < R) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ f : H, ‖f‖ < R →
      ∀ v, ‖A h f v - B h v‖ ^ 2 ≤ K * h * diss h v := by
  obtain ⟨T, hT, C, hC, lip⟩ := short hR
  refine ⟨(2 * C) ^ 2, sq_nonneg _, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hT] with h hh
  intro f hf v
  have hl := (EReal.coe_le_coe hh.2).trans_lt (lip f hf).self_of_nhds.1

  -- The paired remainder has derivative represented by this adjoint error vector.
  have d : HasFDerivAt (fun x => ⟪v, SH 1 h x - B h x⟫) (innerSL ℝ (A h f v - B h v)) f := by
    have ds := (analyticAt_SH one_pos hh.1.le hl).differentiableAt.hasFDerivAt
    have e : innerSL ℝ (A h f v - B h v) =
        innerSL ℝ v ∘L (fderiv ℝ (SH 1 h) f - B h) := by
      ext x
      simp only [innerSL_apply_apply, A, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
        B_symm h hh.1, ContinuousLinearMap.comp_apply, sub_apply, inner_sub_right]
    rw [e]
    exact (innerSL ℝ v).hasFDerivAt.comp f (ds.sub (B h).hasFDerivAt)
  have le : ‖A h f v - B h v‖ ≤ 2 * C * √h * √(diss h v) := by
    rw [← innerSL_apply_norm ℝ]
    apply d.le_of_lip' (by positivity)
    filter_upwards [lip f hf] with g hg
    exact paired_lip hh.1 hl ((EReal.coe_le_coe hh.2).trans_lt hg.1)
      (fun s hs => hg.2 s ⟨hs.1, hs.2.trans hh.2⟩) v
  refine (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hh.1.le, Real.sq_sqrt (diss_nonneg hh.1 v)]

private theorem A_add (hs : 0 ≤ s) (ht : 0 ≤ t) (hl : ((s + t : ℝ) : EReal) < lifeH 1 f)
    (z : H) : A (s + t) f z = A s f (A t (SH 1 s f) z) := by
  have hs' := (EReal.coe_le_coe (le_add_of_nonneg_right ht)).trans_lt hl
  have ht' := (lifeH_restart one_pos hs ht hs').mp hl
  have eq : SH 1 (s + t) =ᶠ[𝓝 f] (SH 1 t) ∘ SH 1 s :=
    (eventually_lifeH one_pos hl).mono fun _ hg => SH_restart one_pos hs ht hg
  unfold A
  rw [eq.fderiv_eq, fderiv_comp _ (analyticAt_SH one_pos ht ht').differentiableAt
    (analyticAt_SH one_pos hs hs').differentiableAt, ContinuousLinearMap.adjoint_comp]
  rfl

private theorem A_zero (f z : H) : A 0 f z = z := by
  rw [A, show SH 1 0 = id from funext (SH_zero one_pos), fderiv_id]
  erw [ContinuousLinearMap.adjoint_id]
  rfl

/-- Backward uniqueness for the adjoint path. -/
private theorem ne_zero (hT : 0 < T) (hl : (T : EReal) < lifeH 1 f) {z : H} (hz : z ≠ 0) :
    A T f z ≠ 0 := by
  let u t := SH 1 (T - t) f
  let v t := A t (u t) z
  suffices v T ≠ 0 by simpa [v, u, SH_zero one_pos] using this
  obtain ⟨R, hR, hb⟩ := ((lwp ℝ Density.hw one_pos 1).solves hl).toTraj.bdd_nonneg
  obtain ⟨K, hK, hs⟩ := step (show 0 < R + 1 by positivity)
  refine Backward.unique B_ps B_symm diss_conv hT hK ?_ (by simpa [v, A_zero])
  filter_upwards [self_mem_nhdsWithin, hs] with h hp hh
  change 0 < h at hp
  intro t ht hth
  have hr : T - (t + h) ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr hth, sub_le_self _ (by positivity)⟩
  have hr' := (EReal.coe_le_coe hr.2).trans_lt hl
  have vb : ‖u (t + h)‖ < R + 1 := by
    change ‖(SH _ _ _).val‖ < _
    rw [coe_SH one_pos hr.1 hr']
    exact (hb hr).trans_lt (lt_add_one _)
  have life' : ((h + t : ℝ) : EReal) < lifeH 1 (u (t + h)) := by
    apply (lifeH_restart one_pos hr.1 (by positivity) hr').mp
    rwa [add_comm h t, sub_add_cancel]
  have res : SH 1 h (u (t + h)) = u t := by
    have hsum : T - (t + h) + h = T - t := by ring
    have hle : T - (t + h) + h ≤ T := hsum.trans_le (sub_le_self _ ht)
    rw [← SH_restart one_pos hr.1 hp.le ((EReal.coe_le_coe hle).trans_lt hl), hsum]
  have eq := A_add hp.le ht life' z
  rw [res, add_comm h t] at eq
  rw [show v (t + h) = _ from eq]
  exact hh _ vb (v t)

end Density

/-- Dense derivative range on H (hence also after inclusion in E). -/
public theorem dense_fderiv_SH {t : ℝ} {f : H} (ht : 0 < t) (hl : (t : EReal) < lifeH 1 f) :
    DenseRange (fderiv ℝ (SH 1 t) f) := by
  change Dense ((fderiv ℝ (SH 1 t) f).range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    ContinuousLinearMap.orthogonal_range, LinearMap.ker_eq_bot']
  exact fun _ h => by_contra fun hz => Density.ne_zero ht hl hz h

/-! ## Conclusion for the regular evolution of Lemma 7.1 -/

public theorem proveDenseTheory [SpaceTheory] [FlowTheory] : DenseTheory where
  dense_fderiv {f t} ht hl := by
    rw [FlowTheory.life_incl] at hl
    have d := incl.hasFDerivAt.comp f
      (analyticAt_SH one_pos ht.le hl).differentiableAt.hasFDerivAt
    rw [(d.congr_of_eventuallyEq (f₁ := fun x => S t (incl x))
      ((eventually_lifeH one_pos hl).mono fun _ hg => (incl_SH ht.le hg).symm)).fderiv]
    exact SpaceTheory.denseRange_incl.comp (dense_fderiv_SH ht hl) incl.continuous

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

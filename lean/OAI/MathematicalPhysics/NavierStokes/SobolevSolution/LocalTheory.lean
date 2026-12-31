module

public import OAI.Analysis.Fourier.WeightedSobolev.LebesgueEmbedding
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation
public import OAI.Analysis.Fourier.WeightedSobolev.Product
public import OAI.Analysis.Fourier.WeightedSobolev.Density
public import OAI.Analysis.Volterra.Continuation

/-! # The strong mild equation: operators and local theory

Free evolution, Duhamel kernel bounds, nonlinearity estimates; the
Volterra theory applies directly. See `LWP` below. Also the associated
Lebesgue embeddings, to read this evolution on other scales.

See `Dependence` for persistence, joint continuity and holomorphy,
and `Smoothing` for regularization.
-/

open OAI.Analysis OAI.Analysis.Fourier.WeightedSobolev HeatKernel
open NormEstimates VectorCalculus Volterra
open OAI.MeasureTheory.Integral

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set _root_.MeasureTheory Filter

namespace SobolevSolution
open scoped FastNormed FastVector FastLp FastSob

section Evolution

variable {𝕜 : Type} [RCLike 𝕜] {w : Weight}
local notation "X" => HartleySpace w (V 3 𝕜)
local notation "D" => HartleySpace (w.up 1) (V 3 𝕜)
local notation "Y" => HartleySpace w (Mat 3 3 𝕜)

/-! ## The drift terms -/

section

theorem isDrift_of_lift {h : ℝ → R3 → V 3 𝕜} (d : ℝ → D) (hc : Continuous d)
    (he : ∀ t x, d t x = h t x) :
    IsDrift w h ∧ liftDrift w h = d := by
  have he' : liftDrift w h = d := by
    funext t
    have hdt : (d t : R3 → _) =ᵐ[volume] h t := Eventually.of_forall (he t)
    exact HartleySpace.ext_ae ((HartleySpace.ofFn_ae ⟨_, hdt⟩).trans hdt.symm)
  exact ⟨⟨he'.symm ▸ hc, he'.symm ▸ he⟩, he'⟩

private theorem zero_drift : IsDrift w (𝕜 := 𝕜) 0 ∧ liftDrift w (𝕜 := 𝕜) 0 = 0 := by
  have h : HartleySpace.HasRepresentative (0 : D)
    (fun _ => 0) := .of_toL2 (by rw [map_zero]; exact Lp.coeFn_zero ..)
  exact isDrift_of_lift _ continuous_const fun _ => congrFun (h.coe_eq continuous_const)

theorem isDrift_zero (w : Weight) (𝕜 : Type) [RCLike 𝕜] : IsDrift w (𝕜 := 𝕜) 0 :=
  zero_drift.1

theorem liftDrift_zero (w : Weight) (𝕜 : Type) [RCLike 𝕜] :
    liftDrift w (𝕜 := 𝕜) 0 = 0 :=
  zero_drift.2

theorem isDrift_map (hw : 2 ≤ w.order)
    {𝕜' : Type} [RCLike 𝕜'] {h : ℝ → R3 → V 3 𝕜} (hd : IsDrift w h)
    (L : V 3 𝕜 →L[ℝ] V 3 𝕜') :
    IsDrift w (fun t x => L (h t x)) :=
  have hw' : 2 ≤ (w.up 1).order := hw.trans (Nat.le_add_right ..)
  (isDrift_of_lift _ ((HartleySpace.map L).continuous.comp hd.cont)
    (by simp [HartleySpace.map_apply hw', hd.eq])).1

theorem isDrift_extend (𝕜 : Type) [RCLike 𝕜] (hw : 2 ≤ w.order)
    {h : ℝ → R3 → R3} (hd : IsDrift w h) :
    IsDrift w (extendDrift 𝕜 h) :=
  isDrift_map hw hd (ofRealVec 𝕜)

theorem isDrift_toWeight {v : Weight} (hle : v ≤ w) {h : ℝ → R3 → V 3 𝕜} (hd : IsDrift w h) :
    IsDrift v h :=
  (isDrift_of_lift _ ((HartleySpace.toWeight (v.up 1)).continuous.comp hd.cont)
    (by simp [HartleySpace.coe_toWeight (Weight.up_mono le_rfl hle), hd.eq])).1

/-! ### The nonlinearity, pointwise -/

theorem contDiffD (hw : 2 ≤ w.order) (d : D) : ContDiff ℝ 1 d := by
  simpa using HartleySpace.contDiff (k := 1) (by rw [Weight.order_up]; omega) d

private def dotted (i : Fin 3) : V 3 𝕜 →L[ℝ] V 3 𝕜 →L[ℝ] V 3 𝕜 :=
  let L := (ContinuousLinearMap.id 𝕜 𝕜).smulRight (unitVec i : V 3 𝕜)
  (L.postcomp (V 3 𝕜) |>.comp (dotCLM 𝕜)).bilinearRestrictScalars ℝ

theorem jacobian_coord (d : R3 → V 3 𝕜) (x : R3) (v) (i : Fin 3) :
    transp (jacobian d x) v i = dot (partialDeriv i d x) v := by
  rw [mat_apply]
  simp [jacobian, dot]

theorem stretch_apply (hw : 2 ≤ w.order) :
    ∀ (d : D) (u : X) (x), stretch d u x = transp (jacobian d x) (u x) := by
  refine HartleySpace.realizeFrom (stretch (𝕜 := 𝕜) (w := w)) rfl
    (∑ i, (HartleySpace.bilinear (dotted i)).comp (HartleySpace.partialDeriv w i)) ?_
  intro d u x
  rw [_root_.sum_apply, _root_.sum_apply, HartleySpace.sum_apply hw]
  refine Eq.trans ?_ (sum_unitVec _)
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.comp_apply, HartleySpace.bilinear_apply hw,
    HartleySpace.partialDeriv_apply le_rfl _ (contDiffD hw d), jacobian_coord]
  rfl

theorem stretch_smul (hw : 2 ≤ w.order) (d : D) (c : 𝕜) (u : X) :
    stretch d (c • u) = c • stretch d u := by
  apply HartleySpace.ext
  intro x
  simp only [stretch_apply hw, HartleySpace.smul_apply hw, map_smul]

theorem kernel_apply (ν t s : ℝ) (z : Y × X) :
    kernel ν t s z =
      -(HartleySpace.stokes (ν * (t - s)) z.1 + HartleySpace.heat
        (ν * (t - s)) (HartleySpace.leray z.2)) :=
  rfl

theorem flux_zero (c t : ℝ) (u : X) :
    flux c 0 t u = (c • HartleySpace.outer u u, 0) := by
  simp [flux, zero_drift.2]

theorem kernel_flux_zero (ν c t s : ℝ) (u : X) :
    kernel ν t s (flux c 0 s u) = c •
      (-HartleySpace.stokes (ν * (t - s)) (HartleySpace.outer u u)) := by
  rw [kernel_apply, flux_zero]
  simp only [map_zero, map_smul, add_zero, smul_neg]

variable {h : ℝ → R3 → V 3 𝕜}

theorem flux_fst (hw : 2 ≤ w.order) (hd : IsDrift w h) (c t : ℝ) (u : X) (x) :
    (flux c h t u).1 x = outer (u x) (c • u x + h t x) := by
  simp only [flux, HartleySpace.outer_apply hw, HartleySpace.add_apply hw, HartleySpace.smul_apply hw,
    HartleySpace.coe_toWeight (Weight.le_up w 1), hd.eq]

theorem flux_snd (hw : 2 ≤ w.order) (hd : IsDrift w h) (c t : ℝ) (u : X) (x) :
    (flux c h t u).2 x = transp (jacobian (h t) x) (u x) := by
  simp [flux, stretch_apply hw, funext (hd.eq t)]

end

/-! ## Kernel bounds; heat semigroup -/

section

variable {ν a t s : ℝ}
local notation "p" => (-1 / 2 : ℝ)

theorem free_zero (ν : ℝ) (f : X) : free ν f 0 = f := by
  simp only [free, mul_zero, HartleySpace.heat_zero]

theorem free_cont (hν : 0 < ν) (f : X) :
    ContinuousOn (free ν f) (Ici 0) :=
  (HartleySpace.continuousOn_heat_const f).comp
    (continuousOn_const.mul continuousOn_id) (fun _ ht => mul_nonneg hν.le ht)

theorem free_bound (hν : 0 < ν) (f : X) (T) :
    Volterra.Bound 0 T ‖f‖ (free ν f) :=
  fun _ ht => HartleySpace.norm_heat_le (mul_nonneg hν.le ht.1) f

private theorem rpow_half (ht : 0 ≤ t) : t ^ p = (Real.sqrt t)⁻¹ := by
  rw [neg_div, Real.rpow_neg ht, Real.sqrt_eq_rpow]

theorem stokes_bound (ha : 0 < a) (hν : a ≤ ν) (ht : 0 < t) (y : Y) :
    ‖HartleySpace.stokes (ν * t) y‖ ≤ (Real.sqrt a)⁻¹ * t ^ p * ‖y‖ := by
  have h := ha.trans_le hν
  refine (HartleySpace.norm_stokes_le (by positivity) y).trans ?_
  rw [rpow_half ht.le, ← mul_inv, ← Real.sqrt_mul ha.le]
  gcongr

def kernelCost (a T : ℝ) := (Real.sqrt a)⁻¹ + Real.sqrt T

theorem kernelOn (ha : 0 < a) (hν : a ≤ ν) (T) :
    Volterra.KernelOn 0 T (kernelCost a T) p (kernel (w := w) (𝕜 := 𝕜) ν) := by
  have h := ha.trans_le hν
  have hcost : 0 ≤ kernelCost a T := by unfold kernelCost; positivity
  refine ⟨hcost, by norm_num, ?_, ?_⟩
  · intro t s hs hst ht
    have hd := sub_pos.mpr hst
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    rw [kernel_apply, norm_neg, kernelCost, add_mul, add_mul]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · exact (stokes_bound ha hν hd z.1).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    · refine (HartleySpace.norm_heat_le
        (by positivity) _).trans ((HartleySpace.norm_leray_le _).trans ?_)
      refine (show ‖z.2‖ ≤ ‖z‖ from le_max_right _ _).trans (le_mul_of_one_le_left
        (norm_nonneg _) ?_)
      rw [rpow_half hd.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.sqrt_le_sqrt ((sub_le_self _ hs).trans ht)
  · intro z
    let S := {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T}
    have hc : ContinuousOn (fun q => ν * (q.1 - q.2)) S := by fun_prop
    have hm : MapsTo (fun q => ν * (q.1 - q.2)) S (Ioi 0) :=
      fun _ hq => mul_pos h (sub_pos.mpr hq.2.1)
    simp only [kernel_apply, HartleySpace.stokes, HartleySpace.heat]
    apply ContinuousOn.neg
    apply ContinuousOn.add
    · exact ((HartleySpace.continuousOn_stokesTo 𝕜 w w).comp' hc hm).clm_apply continuousOn_const
    · exact ((HartleySpace.continuousOn_heatTo
        (E := V 3 𝕜) w w).comp' hc hm).clm_apply continuousOn_const

theorem heat_kernel {ν' t' r} (h : ν' * (t' - s) = r + ν * (t - s))
    (hr : 0 ≤ r) (hτ : 0 < ν * (t - s)) (z : Y × X) :
    HartleySpace.heat r (kernel ν t s z) = kernel ν' t' s z := by
  rw [kernel_apply, kernel_apply, h, HartleySpace.stokes_add hr hτ,
    HartleySpace.heat_add hr hτ.le, map_neg, map_add]

private theorem leray_kernel (hν : 0 < ν) (hst : s < t) (z : Y × X) :
    HartleySpace.leray (kernel ν t s z) = kernel ν t s z := by
  have h := mul_pos hν (sub_pos.mpr hst)
  rw [kernel_apply, map_neg, map_add, HartleySpace.heat,
    HartleySpace.leray_heatTo h.le (fun _ => le_rfl), HartleySpace.stokes,
    HartleySpace.stokesTo_eq, HartleySpace.leray_leray, HartleySpace.leray_leray]

theorem kernel_smul (hν : 0 < ν) (hst : s < t) (c : 𝕜) (z : Y × X) :
    kernel ν t s (c • z) = c • kernel ν t s z := by
  have h := mul_pos hν (sub_pos.mpr hst)
  simp only [kernel_apply, HartleySpace.stokes, HartleySpace.heat, Prod.smul_fst, Prod.smul_snd,
    HartleySpace.leray_smul, HartleySpace.heatTo_smul h.le (fun _ => le_rfl),
    HartleySpace.stokesTo_smul h.le (fun e => (h.ne' e).elim), smul_neg, smul_add]

end

variable {ν c : ℝ} {h : ℝ → R3 → V 3 𝕜}

/-! ## Local well-posedness -/

open Volterra (Bound bilinear_sub_le)

/-- Hypotheses for the local theory. `c` is a phantom index, allowing us
to instantiate the theory once with a fixed nonlinearity strength.
Use `lwp` if there's no prescribed drift. -/
structure LWP (w : Weight) (ν c : ℝ) (h : ℝ → R3 → V 3 𝕜) : Prop where
  order : 2 ≤ w.order
  pos : 0 < ν
  drift : IsDrift w h

theorem lwpD (hw : 2 ≤ w.order) (hν : 0 < ν) (c : ℝ) (hd : IsDrift w h) : LWP w ν c h :=
  ⟨hw, hν, hd⟩

theorem lwp (𝕜 : Type) [RCLike 𝕜] (hw : 2 ≤ w.order) (hν : 0 < ν) (c : ℝ) :
    LWP w ν c (𝕜 := 𝕜) 0 :=
  lwpD hw hν c (isDrift_zero ..)

/-! ### Nonlinearity bounds -/

private theorem flux_at_zero (t : ℝ) : flux c h t (0 : X) = 0 := by
  rw [flux, map_zero, map_zero]
  rfl

-- Isolate the bilinear operator norms; in particular, the growth
-- and small-data estimates will reuse them.
section

variable (𝕜 w)
def outerCost := ‖HartleySpace.outer (𝕜 := 𝕜) (w := w)‖
def stretchCost := ‖stretch (𝕜 := 𝕜) (w := w)‖

theorem outerCost_nonneg : 0 ≤ outerCost 𝕜 w := norm_nonneg _
theorem stretchCost_nonneg : 0 ≤ stretchCost 𝕜 w := norm_nonneg _

end

theorem outer_le (u v : X) : ‖HartleySpace.outer u v‖ ≤ outerCost 𝕜 w * ‖u‖ * ‖v‖ :=
  HartleySpace.outer.le_opNorm₂ ..

theorem stretch_le (d : D) (u : X) : ‖stretch d u‖ ≤ stretchCost 𝕜 w * ‖d‖ * ‖u‖ :=
  stretch.le_opNorm₂ ..

def fluxCost (𝕜 : Type) [RCLike 𝕜] (w : Weight) (B : ℝ) :=
  max (outerCost 𝕜 w * (3 * B ^ 2 + B)) (stretchCost 𝕜 w * B)

theorem flux_lip {c' t B ε : ℝ} {u u' : X} (hc : |c| ≤ B) (hc' : |c'| ≤ B)
    (hd : ‖liftDrift w h t‖ ≤ B) (hu : ‖u‖ ≤ B) (hu' : ‖u'‖ ≤ B)
    (hcc : |c - c'| ≤ ε) (huu : ‖u - u'‖ ≤ ε) :
    ‖flux c h t u - flux c' h t u'‖ ≤ fluxCost 𝕜 w B * ε := by
  let d := HartleySpace.toWeight w (liftDrift w h t)
  have hε := (norm_nonneg _).trans huu
  have hB := (norm_nonneg _).trans hu
  apply max_le
  · have hv : ‖(c • u + d) - (c' • u' + d)‖ ≤ B * ε + ε * B := by
      rw [add_sub_add_right_eq_sub]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (c • u') _).trans ?_
      rw [← smul_sub, ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
    have hv' : ‖c' • u' + d‖ ≤ B * B + B := by
      refine (norm_add_le ..).trans (add_le_add ?_
        ((HartleySpace.norm_toWeight_le (w.le_up 1) _).trans hd))
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) hε)
    let L := outerCost 𝕜 w
    have hL : 0 ≤ L := outerCost_nonneg ..
    calc
      _ ≤ L * ‖u‖ * ‖(c • u + d) - (c' • u' + d)‖ + L * ‖u - u'‖ * ‖c' • u' + d‖ :=
        bilinear_sub_le HartleySpace.outer u u' _ _
      _ ≤ L * B * (B * ε + ε * B) + L * ε * (B * B + B) := by gcongr
      _ = L * (3 * B ^ 2 + B) * ε := by ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hε)
    change ‖stretch (liftDrift w h t) u - stretch (liftDrift w h t) u'‖ ≤ _
    rw [← map_sub]
    have hL := stretchCost_nonneg 𝕜 w
    exact (stretch_le ..).trans (by gcongr)

theorem flux_bound {t B : ℝ} (hc : |c| ≤ B) (hd : ‖liftDrift w h t‖ ≤ B)
    {u : X} (hu : ‖u‖ ≤ B) :
    ‖flux c h t u‖ ≤ fluxCost 𝕜 w B * B := by
  have hB := (norm_nonneg _).trans hu
  simpa only [flux_at_zero, sub_zero] using flux_lip (ε := B) hc hc hd hu
    (show ‖(0 : X)‖ ≤ B by simpa) (by simpa) (by simpa)

namespace LWP

variable (H : LWP w ν c h)
include H

theorem continuous_flux : Continuous (Function.uncurry (flux (w := w) c h)) := by
  have := H.drift.cont
  unfold Function.uncurry flux
  fun_prop

theorem ball {T B C : ℝ} (hB : B ≤ C)
    (hc : |c| ≤ C) (hd : Bound 0 T C (liftDrift w h)) :
    Volterra.NonlinBall 0 T B (fluxCost 𝕜 w C) (flux (w := w) c h) := by
  have hC := (abs_nonneg _).trans hc
  have hL : 0 ≤ fluxCost 𝕜 w C := (mul_nonneg (stretchCost_nonneg ..) hC).trans (le_max_right ..)
  refine ⟨hL, fun _ => (H.continuous_flux.comp
    (continuous_id.prodMk continuous_const)).aestronglyMeasurable, ?_, ?_⟩
  · intro t _; simpa [flux_at_zero]
  · intro t ht u v hu hv
    exact flux_lip hc hc (hd ht) (hu.trans hB) (hv.trans hB) (by simp) le_rfl

theorem nonlinOn (T : ℝ) : Volterra.NonlinOn 0 T (flux (w := w) c h) := by
  obtain ⟨C, hC⟩ := (Traj.of_continuousOn
    (H.drift.cont.continuousOn (s := Icc 0 T))).bdd
  intro _ _
  exact ⟨_, H.ball (le_max_left ..) (le_max_of_le_right (le_max_left ..))
    (hC.weaken (le_max_of_le_right (le_max_right ..)))⟩

/-! ### Existence and elementary properties -/

theorem data (f : X) : Volterra.Local 0 (kernel ν) (flux c h) (free ν f) where
  kernel T := ⟨_, _, kernelOn H.pos le_rfl T⟩
  nonlin := H.nonlinOn
  traj _ := .of_continuousOn ((free_cont H.pos f).mono Icc_subset_Ici_self)

theorem integrable {T} {u : ℝ → X} (hu : Volterra.Traj 0 T u) {t} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => kernel ν t s (flux c h s (u s))) volume 0 t :=
  (kernelOn H.pos le_rfl T).integrable_nonlin (H.nonlinOn T) hu ht

theorem lifespan_pos (f : X) : 0 < lifespanWithDrift ν c h f := (H.data f).start_lt_lifespan

theorem solution_zero (f : X) : solutionWithDrift ν c h f 0 = f :=
  (H.data f).initial.trans (free_zero ..)

variable {f : HartleySpace w (V 3 𝕜)} {T : ℝ}

theorem solves (hT : T < lifespanWithDrift ν c h f) :
    SolvesWithDrift ν c h f T (solutionWithDrift ν c h f) :=
  (H.data f).solves hT

theorem formula (hT : T < lifespanWithDrift ν c h f) :
    Volterra.Formula T (solutionWithDrift ν c h f) (free ν f)
      (fun t s => kernel ν t s (flux c h s (solutionWithDrift ν c h f s))) :=
  (H.solves hT).formula (kernelOn H.pos le_rfl T) (H.nonlinOn T)

theorem continuous (hT : T < lifespanWithDrift ν c h f) :
    ContinuousOn (solutionWithDrift ν c h f) (Icc 0 T) :=
  (H.solves hT).continuousOn (kernelOn H.pos le_rfl T) (H.nonlinOn T)
    ((free_cont H.pos f).mono Icc_subset_Ici_self)

theorem maximal {u} (hu : SolvesWithDrift ν c h f T u) :
    T < lifespanWithDrift ν c h f ∧ EqOn u (solutionWithDrift ν c h f) (Icc 0 T) :=
  (H.data f).maximal hu

theorem continue_of_bound (B : ℝ)
    (hB : ∀ t ∈ Icc 0 T, t < lifespanWithDrift ν c h f → ‖solutionWithDrift ν c h f t‖ ≤ B) :
    T < lifespanWithDrift ν c h f :=
  (H.data f).continue_of_bound B (fun t ht => hB t (Ico_subset_Icc_self ht))

theorem solenoidal (hf : Solenoidal f) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t < lifespanWithDrift ν c h f) : Solenoidal (solutionWithDrift ν c h f t) := by
  have hν := H.pos
  let htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hu := H.solves ht'
  rw [HartleySpace.solenoidal_iff] at hf ⊢
  rw [hu.eqn htt, Volterra.pic, map_add, free, HartleySpace.heat,
    HartleySpace.leray_heatTo (by positivity) (fun _ => le_rfl), hf]
  apply congrArg ((HartleySpace.heatTo w (ν * t)) f + ·)
  exact Volterra.map_integral ht HartleySpace.leray (H.integrable hu.toTraj htt)
    (fun _ hs => leray_kernel hν hs.2 _)

/-- Restart at `s`; the new drift must agree on the time interval traversed. -/
theorem restartD {s t : ℝ} (hs : 0 ≤ s) (hs' : s < lifespanWithDrift ν c h f)
    (ht : 0 ≤ t) {d} (hd : IsDrift w d) (he : EqOn (fun r => h (s + r)) d (Icc 0 t)) :
    (↑(s + t : ℝ) < lifespanWithDrift ν c h f ↔ t <
      lifespanWithDrift ν c d (solutionWithDrift ν c h f s)) ∧
    (↑(s + t : ℝ) < lifespanWithDrift ν c h f →
      solutionWithDrift ν c h f (s + t) = solutionWithDrift ν c d
        (solutionWithDrift ν c h f s) t) := by
  have hν := H.pos
  have hR : Volterra.CanRestart s t (kernel ν) (free ν f) (flux c h) (flux c d)
      (fun r => HartleySpace.heat (ν * r)) := by
    constructor
    · intro r hr
      unfold free
      rw [add_comm s, mul_add, HartleySpace.heat_add (by positivity) (by positivity)]
    · intro r q hr hq y
      exact heat_kernel (by ring) (by positivity) (mul_pos hν (sub_pos.mpr hq)) y
    · intro r q _
      simp [kernel]
    · intro r hr
      funext u
      have : h (s + r) = d r := he (Ioo_subset_Icc_self hr)
      rw [flux, flux, liftDrift, liftDrift, this]
  have hsplit := (H.data f).restart (S := fun r => HartleySpace.heat (ν * r))
    ((lwpD H.order H.pos c hd).data (solutionWithDrift ν c h f s)) hs hs' hR
  exact ⟨hsplit.1, hsplit.2 ht⟩

end LWP

theorem restart_lifespan (hw : 2 ≤ w.order) (hν : 0 < ν)
    {f : HartleySpace w (V 3 𝕜)} {s t : ℝ} (hs : 0 ≤ s) (hs' : s < lifespan ν c f)
    (ht : 0 ≤ t) :
    ↑(s + t : ℝ) < lifespan ν c f ↔ t < lifespan ν c (solution ν c f s) :=
  ((lwp 𝕜 hw hν c).restartD hs hs' ht (isDrift_zero ..) (fun _ _ => rfl)).1

theorem restart (hw : 2 ≤ w.order) (hν : 0 < ν)
    {f : HartleySpace w (V 3 𝕜)} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : ↑(s + t : ℝ) < lifespan ν c f) :
    solution ν c f (s + t) = solution ν c (solution ν c f s) t :=
  let hs' : s < lifespan ν c f :=
    lt_of_le_of_lt (EReal.coe_le_coe (le_add_of_nonneg_right ht)) hst
  ((lwp 𝕜 hw hν c).restartD hs hs' ht (isDrift_zero ..) (fun _ _ => rfl)).2 hst

end Evolution

/-! ## Reading strong data/solutions in Lebesgue spaces -/

open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Weight}

theorem maxL2L8Norm_add_le (u v : HartleySpace w E) :
    maxL2L8Norm (u + v) ≤ maxL2L8Norm u + maxL2L8Norm v := by
  unfold maxL2L8Norm
  simp only [map_add]
  exact max_le
    ((norm_add_le _ _).trans (add_le_add (le_max_left ..) (le_max_left ..)))
    ((norm_add_le _ _).trans (add_le_add (le_max_right ..) (le_max_right ..)))

theorem continuous_maxL2L8Norm : Continuous (maxL2L8Norm : HartleySpace w E → ℝ) :=
  HartleySpace.toL2.continuous.norm.max (HartleySpace.toLp 8).continuous.norm

variable [FiniteDimensional ℝ E]

theorem maxL2L8Norm_eq (hw : 2 ≤ w.order) (u : HartleySpace w E) : maxL2L8Norm u = maxLpNorm 8 u := by
  rw [maxL2L8Norm, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae u.toL2_ae,
    eLpNorm_congr_ae (HartleySpace.toLp_ae hw (by norm_num : 2 ≤ (8 : ℝ≥0∞)) u),
    maxLpNorm_eq _ (HartleySpace.memLp u).aestronglyMeasurable]

theorem maxL2L8Norm_bound (hw : 2 ≤ w.order) (u : HartleySpace w E) {B : ℝ}
    (h2 : ‖u.toL2‖ ≤ B) (ht : eLpNorm u ⊤ volume ≤ ENNReal.ofReal B) :
    maxL2L8Norm u ≤ B := by
  refine max_le h2 ?_
  have hp : 2 ≤ (8 : ℝ≥0∞) := by norm_num
  rw [← ENNReal.ofReal_le_ofReal_iff ((norm_nonneg _).trans h2), ofReal_norm, Lp.enorm_def,
    eLpNorm_congr_ae (HartleySpace.toLp_ae hw hp u)]
  exact HartleySpace.eLpNorm_le_of_two_top hp u h2 ht

end SobolevSolution

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.DuhamelBalance
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Velocity
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.Analysis.Calculus.JetBounds.Integral
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # Duhamel and classical PDE for bounded mild solutions

* `slab` puts `vel` in the `Slab` framework;
  `balance` is the heat/Stokes Duhamel formula, pointwise,
  on any time sub-interval in the solution's life (also starting at zero).
* `Balance.stokes_pds` allows spatial differentiation whenever
  the stress has uniform jet bounds through the order of interest.
* `kernel_iff`: one can equivalently use boundedness and the
  pointwise-kernel integral equation (no norm continuity assumption).
* `coordDivergence_velocity` shows solenoidal data give a divergence-free solution.
* `curl_pde` proves the vorticity equation in the classical sense.
  `smoothFlowAt` provides a smooth pressure; we integrate
  the curl-free deficit on rays here, no growth condition needed.
-/

open OAI.Analysis
open VectorCalculus
open SmoothIntegrand

open OAI.Analysis Calculus.JetBounds Calculus.JointSpatial
open DifferentialForms.SolenoidalCutoff HeatKernel
open VectorCalculus
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ContDiff Real

namespace BoundedMild

open KernelOperators
open scoped FastVector FastLp

local notation "X" => Leb ⊤ R3

@[expose] public section

/-! ## Duhamel formulas -/

/-- A Duhamel identity, with possibly decoupled path in the tensor load.
This will apply both to ordinary mild solutions and to piecewise evolution
(Paper IV). -/
structure Slab (ν s t : ℝ) (f : X) (p : ℝ → X) (u : R3 → R3) : Prop where
  pos : 0 < ν
  lt : s < t
  cont : Continuous u
  integ : IntegrableOn (duhamelIntegrand ν p t) (Ioo s t)
  eqn : u =ᵐ[volume] (heatLp ⊤ ⊤ (ν * (t - s)) f - ∫ r in Ioo s t, duhamelIntegrand ν p t r : X)

variable {ν : ℝ} {f : X} {s t r : ℝ}

theorem tensor_ae {v : R3 → R3} (h : v =ᵐ[volume] f) (r : ℝ) :
    flux r f =ᵐ[volume] tensor v := by
  refine (outerLp_ae holder _ _).trans ?_
  filter_upwards [h] with x hx
  rw [tensor, hx]

theorem tensor_lp {v : R3 → R3} (h : v =ᵐ[volume] f) : MemLp (tensor v) ⊤ volume :=
  (Lp.memLp _).ae_eq (tensor_ae h 0)

theorem tensor_jetNorm {v : R3 → R3} {C : ℝ} {k : ℕ} (h : JetBoundOn k 1 1 v univ C) :
    JetBoundOn k 1 1 (tensor v) univ (C * C) :=
  h.outer h

private theorem eval_duhamelIntegrand {p : ℝ → X} {x : R3} {L : X →L[ℝ] R3}
    (hL : ∀ {g : X} {w : R3 → R3}, Continuous w → g =ᵐ[volume] w → L g = w x)
    (hp : 0 < ν * (t - r)) {v : ℝ → R3 → R3} (hv : v r =ᵐ[volume] p r) :
    L (duhamelIntegrand ν p t r) = source ν v t r x := by
  have hz : 0 < RCLike.re (ν * (t - r)) := hp
  rw [source, ← stokes_congr hz (tensor_ae hv r)]
  exact hL ((contDiff_stokes hz le_top (Lp.memLp _)).continuous) (stokesLp_ae le_rfl hz _)

namespace Slab
variable {p : ℝ → X} {u : R3 → R3} (H : Slab ν s t f p u)
include H

theorem pointwise {g : R3 → R3} (hg : g =ᵐ[volume] f)
    {v : ℝ → R3 → R3} (hv : ∀ r ∈ Ioo s t, v r =ᵐ[volume] p r) (x : R3) :
    Balance s t (u x) (heat (ν * (t - s)) g x) (fun r => source ν v t r x) := by
  obtain ⟨L, -, e⟩ := evaluator volume ℝ R3 x
  have he : (fun r => L (duhamelIntegrand ν p t r)) =ᵐ[volume.restrict (Ioo s t)]
      fun r => source ν v t r x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hr =>
      eval_duhamelIntegrand e (mul_pos H.pos (sub_pos.mpr hr.2)) (hv _ hr)
  refine ⟨(L.integrable_comp H.integ).congr he, ?_⟩
  have hp := mul_pos H.pos (sub_pos.mpr H.lt)
  rw [HeatKernel.heat_congr (z := ν * (t - s)) hp hg, ← e H.cont H.eqn.symm, map_sub,
    ← L.integral_comp_comm H.integ, integral_congr_ae he,
    e ((HeatKernel.contDiff_heat (z := ν * (t - s)) hp le_top (Lp.memLp f)).continuous)
      (HeatKernel.heatLp_ae le_rfl hp _)]

theorem solenoidal (hf : Solenoidal f) : Solenoidal u := by
  have hi := HeatKernel.solenoidal_heatLp (hf := hf) le_rfl (z := ν * (t - s)) (mul_pos H.pos (sub_pos.mpr H.lt))
  refine ((hi.sub ?_).congr (Lp.coeFn_sub ..).symm).congr H.eqn.symm
  exact HeatKernel.solenoidal_integral H.integ ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
    HeatKernel.solenoidal_stokesLp le_rfl (z := ν * (t - r)) (mul_pos H.pos (sub_pos.mpr hr.2)) _)

end Slab

/-! ## Ordinary mild solutions -/

theorem inside {r} (hr : 0 < r) (hle : r ≤ t) (ht : t ∈ positiveTimes ν f) :
    r ∈ positiveTimes ν f := ⟨hr, (EReal.coe_le_coe hle).trans_lt ht.2⟩

theorem slab (hν : 0 < ν) (hs : 0 ≤ s) (hst : s < t) (ht : t ∈ positiveTimes ν f) :
    Slab ν s t (solution ν f s) (solution ν f) (velocity ν f t) where
  pos := hν
  lt := hst
  cont := continuous_velocity _ _ _
  integ := duhamelIntegrand_integrable hν hs ht
  eqn := (velocity_ae hν ht).trans (by rw [evolve hν hs hst ht.2])

theorem balance (hν : 0 < ν) (hs : 0 ≤ s) (hst : s < t) (ht : t ∈ positiveTimes ν f)
    {g : R3 → R3} (hg : g =ᵐ[volume] solution ν f s) (x : R3) :
    Balance s t (velocity ν f t x) (HeatKernel.heat (ν * (t - s)) g x) (fun r => source ν (velocity ν f) t r x) :=
  (slab hν hs hst ht).pointwise hg
    (fun _ hr => velocity_ae hν (inside (hs.trans_lt hr.1) hr.2.le ht)) x

theorem solenoidal_vel (hν : 0 < ν) (hf : Solenoidal f) (ht : t ∈ positiveTimes ν f) :
    Solenoidal (velocity ν f t) :=
  (slab hν le_rfl ht.1 ht).solenoidal (by rwa [solution_zero hν])

theorem coordDivergence_velocity (hν : 0 < ν) (hf : Solenoidal f)
    (ht : t ∈ positiveTimes ν f) (x : R3) :
    coordDivergence (velocity ν f t) x = 0 :=
  congrFun ((solenoidal_iff_coordDivergence ((slice hν ht).of_le (by simp))).mp
    (solenoidal_vel hν hf ht)) x

theorem solenoidal_solution (hν : 0 < ν) (hf : Solenoidal f)
    (ht : 0 ≤ t) (ht' : t < lifespan ν f) :
    Solenoidal (solution ν f t) := by
  rcases ht.eq_or_lt with rfl | ht
  · rwa [solution_zero hν]
  have hm : t ∈ positiveTimes ν f := ⟨ht, ht'⟩
  exact (solenoidal_vel hν hf hm).congr (velocity_ae hν hm)

end

section

/-!
## Bounded mild convention

Supplement for interpreting the statement (`eq:loc-mild`, Paper IV):
the `BoundedMild` solution has the same maximal lifespan using just the kernel equation
(with time integral pointwise for a.e. spatial point) and boundedness. In particular we don't
have to impose time continuity in L∞ on comparison solutions.

Uniqueness: estimate pointwise differences by the same scalar Volterra bound
as for the L∞ mild equation. Smoothing lets us use that operator norm estimate
inside the pointwise integral despite possible time-dependent null sets. Then
continuation via the existing mild theory.
-/

@[expose] public section

/-- Pointwise integrand. Spatial convolutions at positive lag are independent
of the representatives (`stokes_congr`; similarly for `heat`). -/
def integrand (ν : ℝ) (u : ℝ → X) (t : ℝ) (x : R3) (s : ℝ) : R3 :=
  source ν (fun r => u r) t s x

/-- Kernel equation. Spatial slices are L∞ classes. No extra regularity of the
path is required. The value at zero just records the datum. -/
structure KernelSolution (ν : ℝ) (f : X) (T : ℝ) (u : ℝ → X) : Prop where
  init : 0 ≤ T → u 0 = f
  bounded : ∃ B, Volterra.Bound 0 T B u
  equation : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂volume,
    Balance 0 t (u t x) (heat (ν * t) f x) (integrand ν u t x)

end

variable {ν : ℝ} {f : X} {T : ℝ} {u v : ℝ → X}

private theorem KernelSolution.restrict (hu : KernelSolution ν f T u) {t : ℝ} (ht : t ≤ T) :
    KernelSolution ν f t u :=
  ⟨fun h => hu.init (h.trans ht), hu.bounded.imp fun _ h => h.mono le_rfl ht,
    fun _ hs => hu.equation _ ⟨hs.1, hs.2.trans ht⟩⟩

private theorem of_solves (hν : 0 < ν) (h : Solves ν f T u) :
    KernelSolution ν f T u := by
  obtain ⟨hT, e⟩ := maximal hν h
  refine ⟨fun hp => (e ⟨le_rfl, hp⟩).trans (solution_zero hν f), h.bdd, ?_⟩
  intro t ht
  have hp : t ∈ positiveTimes ν f := ⟨ht.1, (EReal.coe_le_coe ht.2).trans_lt hT⟩
  have hs := slab hν le_rfl ht.1 hp
  rw [solution_zero hν] at hs
  rw [e ⟨ht.1.le, ht.2⟩]
  filter_upwards [velocity_ae hν hp] with x hx
  rw [← hx]
  have hpt := hs.pointwise EventuallyEq.rfl (v := fun r => u r)
    (fun _ hr => by rw [e ⟨hr.1.le, hr.2.le.trans ht.2⟩]) x
  rw [sub_zero] at hpt
  exact hpt

/-- Use spatial continuity after convolution to avoid exceptional sets depending on s. -/
private lemma integrand_sub (hν : 0 < ν) (u v : ℝ → X)
    {s t : ℝ} (hst : s < t) (x : R3) :
    ‖integrand ν u t x s - integrand ν v t x s‖ ≤
      ‖kernel ν t s (flux s (u s) - flux s (v s))‖ := by
  obtain ⟨L, hL, e⟩ := evaluator volume ℝ R3 x
  have eq (p : ℝ → X) : L (duhamelIntegrand ν p t s) = integrand ν p t x s :=
    eval_duhamelIntegrand e (mul_pos hν (sub_pos.mpr hst)) (v := fun r => p r) EventuallyEq.rfl
  rw [← eq, ← eq, kernel, neg_apply, norm_neg, map_sub, ← map_sub L]
  exact (L.le_of_opNorm_le hL _).trans (one_mul _).le

private theorem unique (hν : 0 < ν) (hu : KernelSolution ν f T u)
    (hv : KernelSolution ν f T v) : EqOn u v (Icc 0 T) := by
  obtain ⟨_, hk⟩ := kernelOn hν
  apply (hk T).eq_of_dominated (nonlinOn T) hu.bounded hv.bounded
  intro r hr m hi hm
  have pos := (norm_nonneg _).trans (Volterra.norm_integral_le_Ioo hr.1 hi hm)
  rcases hr.1.eq_or_lt with eq | lt
  · subst r
    rw [hu.init hr.2, hv.init hr.2, sub_self, norm_zero]
    exact pos
  -- Estimate the difference inside each pointwise
  -- Duhamel integral; the L∞ norm then has the same bound.
  have hr' : r ∈ Ioc 0 T := ⟨lt, hr.2⟩
  apply norm_lpTop_le pos
  filter_upwards [Lp.coeFn_sub (u r) (v r), hu.equation r hr', hv.equation r hr']
    with x sub ⟨ui, ue⟩ ⟨vi, ve⟩
  rw [sub, Pi.sub_apply, ue, ve, sub_sub_sub_cancel_left, norm_sub_rev,
    ← integral_sub ui vi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1]
  exact Volterra.norm_integral_le_Ioo hr.1 hi fun s hs =>
    (integrand_sub hν u v hs.2 x).trans (hm s hs)

/-- Reading the equation pointwise for a.e. x gives the same bounded mild
solutions (and thus the same lifespan; cf. `solves`, `maximal`). -/
public theorem kernel_iff (hν : 0 < ν) :
    KernelSolution ν f T u ↔ Solves ν f T u := by
  obtain ⟨_, hk⟩ := kernelOn hν
  refine ⟨fun h => (hk T).upgrade (nonlinOn T) (free_traj hν f T) h.bounded ?_, of_solves hν⟩
  exact fun _ ht _ hw => unique hν (h.restrict ht) (of_solves hν hw)

end

variable {ν : ℝ} {f : X} {s t r : ℝ}

/-! ## Stokes terms with uniform stress jets

For spatial differentiation under the time integral (also in the
physical envelope estimates). We only need measurability in time
for values, not separately for derivatives.
-/

section

variable {k : ℕ} {l A B : ℝ}

public theorem stokes_sub {G H : R3 → Mat 3 3} (ht : 0 < t)
    (hG : MemLp G ⊤ volume) (hH : MemLp H ⊤ volume) :
    HeatKernel.stokes t (G - H) = HeatKernel.stokes t G - HeatKernel.stokes t H := by
  ext1 x
  simp only [HeatKernel.stokes, Pi.sub_apply, map_sub]
  exact integral_sub (HeatKernel.integrable_stokes ht le_top hG [] x)
    (HeatKernel.integrable_stokes ht le_top hH [] x)

public theorem tensor_gap {g h : R3 → R3} {x : R3}
    (hg : JetBoundAt k 1 l g x A) (hh : JetBoundAt k 1 l h x A)
    (hd : JetBoundAt k 1 l (g - h) x B) :
    JetBoundAt k 1 l (BoundedMild.tensor g - BoundedMild.tensor h) x (2 * A * B) := by
  rw [show BoundedMild.tensor g - BoundedMild.tensor h =
      fun y => outer (g y) ((g - h) y) + outer ((g - h) y) (h y) from funext fun y => by
    simp only [Pi.sub_apply, BoundedMild.tensor, ← outerCLM_apply, map_sub, sub_apply, sub_add_sub_cancel]]
  exact ((hg.outer hd).add (hd.outer hh)).weaken (le_of_eq (by ring))

public theorem stokes_jet {F : R3 → Mat 3 3} (ht : 0 < t) (h : HeatKernel.OseenBound [] t A)
    (hl : 0 < l) (hf : JetBoundOn k 1 l F univ B) :
    JetBoundOn k 1 l (HeatKernel.stokes t F) univ (A * B) := by
  have hm := bc_memLp (hf.bcOn hl)
  refine (jetOn_integral isOpen_univ hl (f := fun y x => HeatKernel.oseen t y (F (x - y)))
    (h.1.mul_const B) (.of_forall fun y => ?_)
    (fun x _ => (HeatKernel.integrable_stokes ht le_top hm [] x).aestronglyMeasurable)).weaken ?_
  · simpa only [sub_eq_add_neg, add_comm _ (-y)] using! (hf.shift (-y)).map (HeatKernel.oseen t y)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right h.2 (hf.nonneg univ_nonempty)

theorem smoothIntegrand_stokes {F : ℝ → R3 → Mat 3 3} (hν : 0 < ν) (hst : s ≤ t)
    (hl : 0 < l) (hf : ∀ r ∈ Ioo s t, JetBoundOn k 1 l (F r) univ B)
    (hm : ∀ x, AEStronglyMeasurable (fun r => HeatKernel.stokes (ν * (t - r)) (F r) x)
      (volume.restrict (Ioo s t))) :
    Calculus.JointSpatial.SmoothIntegrand k (fun r => HeatKernel.stokes (ν * (t - r)) (F r)) (volume.restrict (Ioo s t)) univ := by
  obtain ⟨C, _, h⟩ := HeatKernel.oseen_estimate₀ hν
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mp
    ((Volterra.majorant_integrable (by norm_num : -1 < (-(1 / 2) : ℝ)) C s t t).mul_const B)
  refine smoothIntegrand_of_jetNorm_fd isOpen_univ hl hi
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
      stokes_jet (mul_pos hν (sub_pos.mpr hr.2)) (h (sub_pos.mpr hr.2)) hl (hf _ hr))
    (fun x _ => hm x)

/-- Differentiate Duhamel formulas whose stress has uniform jet bounds.
Put the integral on the left; only need differentiability of `u`, not `g`. -/
public theorem Balance.stokes_pds {F : ℝ → R3 → Mat 3 3} {u g : R3 → R3}
    (b : ∀ x, Balance s t (u x) (g x) (fun r => HeatKernel.stokes (ν * (t - r)) (F r) x))
    (hν : 0 < ν) (hst : s ≤ t) (hu : ContDiff ℝ k u)
    (hl : 0 < l) (hf : ∀ r ∈ Ioo s t, JetBoundOn k 1 l (F r) univ B)
    (is : List (Fin 3)) (hle : is.length ≤ k) (x : R3) :
    Balance s t (iteratedPartialDeriv is u x) (iteratedPartialDeriv is g x)
      (fun r => iteratedPartialDeriv is (HeatKernel.stokes (ν * (t - r)) (F r)) x) := by
  have hi := smoothIntegrand_stokes hν hst hl hf
    (fun y => (b y).integrable.aestronglyMeasurable)
  have hle' := Nat.cast_le (α := ℕ∞ω) |>.mpr hle
  refine ⟨(dom_iteratedPartialDeriv hi is hle').integrable (mem_univ x), ?_⟩
  rw [← (iteratedPartialDeriv_integral hi) (mem_univ x) is hle', eq_sub_iff_add_eq,
    ← iteratedPartialDeriv_add is (hu.contDiffAt.of_le hle') ((hi.contDiffAt (mem_univ x)).of_le hle')]
  congr 2
  exact funext fun y => eq_sub_iff_add_eq.mp (b y).eq

end

/-! ## Curl equation

After curling the formula, the projected flux becomes an ordinary heat
evolution of the curl of the tensor divergence. Use positive starting time,
to have bounded derivatives at both ends.
-/

def convection (u : ℝ → R3 → R3) (t : ℝ) : R3 → R3 :=
  matrixDivergence (tensor (u t))

def curl_convection (ν : ℝ) (f : X) (t : ℝ) : R3 → R3 :=
  curl (convection (velocity ν f) t)

open Function

theorem smooth_convection (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) (x : R3) :
    ContDiffAt ℝ ∞ (uncurry (convection (velocity ν f))) (t, x) := by
  have h : ContDiffAt ℝ ∞ (uncurry (fun r => tensor (velocity ν f r))) (t, x) :=
    contDiffAt_bil_apply (hf := (joint hν ht x)) (outerCLM ℝ) (joint hν ht x)
  exact matrixDivergence_op.uncurry h (by simp)

theorem smooth_curl_convection (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) (x : R3) :
    ContDiffAt ℝ ∞ (uncurry (curl_convection ν f)) (t, x) :=
  curl_op.uncurry (smooth_convection hν ht x) (by simp)

theorem bounded_curl_convection (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) :
    ∃ M : ℝ, ∀ᶠ r in 𝓝 t, Continuous (curl_convection ν f r) ∧
      ∀ x, ‖curl_convection ν f r x‖ ≤ M := by
  obtain ⟨a, b, -, hi, hs⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((isOpen_positiveTimes _ _).mem_nhds ht)
  obtain ⟨B, hB⟩ := bc_velocity hν f 2 hs
  have h := fun r hr =>
    ((tensor_jetNorm (hB r hr)).diffOp (k := 1) matrixDivergence_op zero_lt_one).diffOp
      (k := 0) curl_op zero_lt_one
  refine ⟨_, eventually_of_mem hi fun r hr => ⟨continuous_iff_continuousAt.mpr fun x =>
    (h r hr x (mem_univ _)).smooth.continuousAt, fun x => (h r hr x (mem_univ _)).norm_le⟩⟩

theorem source_curl (hν : 0 < ν) (hr : r ∈ positiveTimes ν f) (hrt : r < t) :
    curl (source ν (velocity ν f) t r) = heat (ν * (t - r)) (curl_convection ν f r) := by
  have bc k : BoundedContDiff k (tensor (velocity ν f r)) :=
    (bc_slice hν hr k).outer (bc_slice hν hr k)
  have hp : 0 < RCLike.re (ν * (t - r)) := mul_pos hν (sub_pos.mpr hrt)
  rw [source, curl_stokes hp le_top (tensor_lp (velocity_ae hν hr)),
    IsDiffOp.heat_comm matrixDivergence_op hp (bc 1)]
  exact curl_heat_comm hp ((bc 2).diffOp matrixDivergence_op)

theorem curl_mild (hν : 0 < ν) (hs : 0 < s) (hst : s < t) (ht : t ∈ positiveTimes ν f) (x : R3) :
    Balance s t (curl (velocity ν f t) x) (HeatKernel.heat (ν * (t - s)) (curl (velocity ν f s)) x)
      (fun r => heat (ν * (t - r)) (curl_convection ν f r) x) := by
  have hsm := inside hs hst.le ht
  have sub : Icc s t ⊆ positiveTimes ν f := fun _ hr => inside (hs.trans_le hr.1) hr.2 ht
  have b := balance hν hs.le hst ht (velocity_ae hν hsm)
  obtain ⟨_, j⟩ := bc_velocity hν f 1 sub
  have bi := Balance.stokes_pds b hν hst.le ((slice hν ht).of_le (nat_le_infty 1)) one_pos
    (fun _ hr => tensor_jetNorm (j _ (Ioo_subset_Icc_self hr)))
  have bc : Balance s t (curl (velocity ν f t) x) (curl (HeatKernel.heat (ν * (t - s)) (velocity ν f s)) x)
      (fun r => curl (source ν (velocity ν f) t r) x) := by
    simp_rw [curl_op.apply]
    exact Balance.sum fun i => (bi [i] le_rfl x).map _
  refine bc.congr ?_ ?_
  · exact congrFun (HeatKernel.curl_heat_comm (mul_pos hν (sub_pos.mpr hst)) (bc_slice hν hsm 1)) x
  · exact fun _ hr => congrFun (source_curl hν (sub (Ioo_subset_Icc_self hr)) hr.2) x

section
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem heat_limit {α : Type} {l : Filter α} {z r : α → ℝ}
    (hz : Tendsto z l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < z i) (hr : Tendsto r l (𝓝 s))
    {f : ℝ → V d → E} {M : ℝ}
    (hb : ∀ᶠ t in 𝓝 s, Continuous (f t) ∧ ∀ x, ‖f t x‖ ≤ M) (x : V d)
    (hf : ContinuousAt (uncurry f) (s, x)) :
    Tendsto (fun i => heat (z i) (f (r i)) x) l (𝓝 (f s x)) := by
  refine (approx (F := fun i y => f (r i) (x - y)) hz (A := 1)
    (hp.mono fun i hi => ⟨hi, by simp [heatSector, hi.le, abs_of_pos hi]⟩)
    ((hr.eventually hb).mono fun i hi =>
      ⟨hi.1.comp (continuous_const.sub continuous_id'), fun _ => hi.2 _⟩) ?_).congr' ?_
  · refine hf.tendsto.comp ((hr.comp tendsto_fst).prodMk_nhds ?_)
    simpa using (tendsto_snd (f := l) (g := 𝓝 (0 : V d))).const_sub x
  · exact hp.mono fun i hi => (heat_eq hi _ _).symm

public theorem pds_heat_limit_right {f : V d → E} (is : List (Fin d))
    (hf : BoundedContDiff is.length f) (x : V d) :
    Tendsto (fun t => iteratedPartialDeriv is (HeatKernel.heat t f) x) (𝓝[>] (0 : ℝ)) (𝓝 (iteratedPartialDeriv is f x)) := by
  obtain ⟨M, hM⟩ := bound_iteratedPartialDeriv is hf
  have hc := continuous_iteratedPartialDeriv_of_contDiff hf.contDiff
  refine (heat_limit (f := fun _ => iteratedPartialDeriv is f) (r := fun _ => 0)
    (tendsto_id.mono_left nhdsWithin_le_nhds) eventually_mem_nhdsWithin tendsto_const_nhds
    (Eventually.of_forall fun _ => ⟨hc, hM⟩)
    x (hc.comp continuous_snd).continuousAt).congr' ?_
  exact eventually_mem_nhdsWithin.mono fun t ht =>
    congrFun (HeatKernel.iteratedPartialDeriv_heat_comm (z := t) ht is hf).symm x

theorem heat_limit_right {f : V d → E} {k : ℕ} (hf : BoundedContDiff k f) (x : V d) :
    Tendsto (fun t => heat t f x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) :=
  pds_heat_limit_right [] (hf.order (Nat.zero_le _)) x

theorem heat_right {f : V d → E} (hf : BoundedContDiff 2 f) (x : V d) :
    HasDerivWithinAt (fun t : ℝ => heat t f x) (coordLaplacian f x) (Ici 0) 0 := by
  have hd {t : ℝ} (ht : 0 < t) : HasDerivAt (fun z => heat z f x)
    (heat t (coordLaplacian f) x) t := by
    rw [← evolutionOperator_heat.coordLaplacian_comm (z := t) ht hf]
    exact evolutionOperator_heat.deriv ht le_top (bc_memLp hf) x
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    (fun _ ht => (hd ht).differentiableAt.differentiableWithinAt) ?_ self_mem_nhdsWithin ?_
  · simpa [ContinuousWithinAt] using heat_limit_right hf x
  have hl : BoundedContDiff 0 (coordLaplacian f) := hf.coordLaplacian
  exact (heat_limit_right hl x).congr' (eventually_mem_nhdsWithin.mono fun t ht => (hd ht).deriv.symm)

end

/-- Right derivative at the initial time of a Duhamel integral. -/
theorem derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℝ → ℝ → E) (hi : ∀ᶠ t in 𝓝[>] s, IntegrableOn (g t) (Ioo s t))
    {v : E} (hg : Tendsto (uncurry g) (𝓝[{p | p.2 < p.1}] (s, s)) (𝓝 v)) :
    HasDerivWithinAt (fun t => ∫ r in Ioo s t, g t r) v (Ioi s) s := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg ε hε
  filter_upwards [hi, Ioo_mem_nhdsGT (show s < δ + s by simpa)] with t hi ht
  have hp := sub_nonneg.mpr ht.1.le
  have hd := fun r (hr : r ∈ Icc s t) =>
    (Real.dist_le_of_mem_Icc hr ⟨le_rfl, ht.1.le⟩).trans_lt (sub_lt_iff_lt_add.mpr ht.2)
  have hb : ∀ r ∈ Ioo s t, ‖g t r - v‖ ≤ ε := by
    intro r hr
    rw [← dist_eq_norm]
    refine (hh (x := (t, r)) hr.2 ?_).le
    exact max_lt (hd t ⟨ht.1.le, le_rfl⟩) (hd r ⟨hr.1.le, hr.2.le⟩)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioo_lt_top hb
  rw [integral_sub hi (integrableOn_const measure_Ioo_lt_top.ne), setIntegral_const,
    Real.volume_real_Ioo, max_eq_left hp] at h
  rwa [Ioo_self, setIntegral_empty, sub_zero, Real.norm_of_nonneg hp]

def rate (u : ℝ → R3 → R3) (t : ℝ) (x : R3) : R3 :=
  fderiv ℝ (uncurry u) (t, x) (1, 0)

theorem smooth_rate (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) (x : R3) :
    ContDiffAt ℝ ∞ (uncurry (rate (velocity ν f))) (t, x) :=
  ((joint hν ht x).fderiv_right (by simp)).clm_apply contDiffAt_const

theorem rate_deriv (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) (x : R3) :
    HasDerivAt (fun s => velocity ν f s x) (rate (velocity ν f) t x) t :=
  ((joint hν ht x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (f := fun s => (s, x)) ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ x))

theorem curl_deriv (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) (x : R3) :
    HasDerivAt (fun s => curl (velocity ν f s) x) (curl (rate (velocity ν f) t) x) t := by
  simp_rw [curl_op.apply]
  refine HasDerivAt.fun_sum fun i _ => ContinuousLinearMap.hasFDerivAt _
    |>.comp_hasDerivAt t (hasDerivAt_partialDeriv ((joint hν ht x).of_le (by exact nat_le_infty 2))
      (Eventually.of_forall (rate_deriv hν ht)) i)

theorem evolution (hν : 0 < ν) (hs : s ∈ positiveTimes ν f) (x : R3) :
    curl (rate (velocity ν f) s) x = ν • coordLaplacian
      (curl (velocity ν f s)) x - curl_convection ν f s x := by
  let g (t r : ℝ) := heat (ν * (t - r)) (curl_convection ν f r) x
  have he : ∀ᶠ t in 𝓝[>] s, Balance s t (curl (velocity ν f t) x)
      (heat (ν * (t - s)) (curl (velocity ν f s)) x) (g t) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_positiveTimes _ _).mem_nhds hs),
      self_mem_nhdsWithin] with t ht hst
    exact curl_mild hν hs.1 hst ht x
  have hd : HasDerivWithinAt (fun t => ∫ r in Ioo s t, g t r)
    (curl_convection ν f s x) (Ioi s) s := by
    obtain ⟨M, hM⟩ := bounded_curl_convection hν hs
    refine derivative _ (he.mono fun _ h => h.1)
      (heat_limit (z := fun p : ℝ × ℝ => ν * (p.1 - p.2)) ?_
        (eventually_mem_nhdsWithin.mono fun _ h => mul_pos hν (sub_pos.mpr h))
        continuousAt_snd.continuousWithinAt hM x (smooth_curl_convection hν hs x).continuousAt)
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using ((continuousAt_fst (p := (s, s))).sub continuousAt_snd).tendsto.const_mul ν
  have hf : HasDerivWithinAt (fun t => heat (ν * (t - s)) (curl (velocity ν f s)) x)
      (ν • coordLaplacian (curl (velocity ν f s)) x) (Ioi s) s := by
    have h : HasDerivAt (fun t => ν * (t - s)) ν s := by
      simpa using ((hasDerivAt_id' s).sub_const s).const_mul ν
    exact (heat_right ((bc_slice hν hs 3).curl) x).scomp_of_eq s h.hasDerivWithinAt
      (fun _ ht => mul_nonneg hν.le (sub_pos.mpr ht).le) (by simp)
  refine (uniqueDiffWithinAt_Ioi s).eq_deriv _ (curl_deriv hν hs x).hasDerivWithinAt ?_
  exact (hf.sub hd).congr_of_eventuallyEq (he.mono fun _ h => h.2) (by simp)

theorem convection_eq (hν : 0 < ν) (hf : Solenoidal f) (ht : t ∈ positiveTimes ν f) :
    convection (velocity ν f) t = advect (velocity ν f t) (velocity ν f t) := by
  funext x
  have hd := (slice hν ht).differentiable (by simp) x
  exact matrixDivergence_outer_zero hd hd (coordDivergence_velocity hν hf ht x)

public theorem curl_pde (hν : 0 < ν) (hf : Solenoidal f) (ht : t ∈ positiveTimes ν f) (x : R3) :
    HasDerivAt (fun s => curl (velocity ν f s) x)
      (ν • coordLaplacian (curl (velocity ν f t)) x +
        advect (curl (velocity ν f t)) (velocity ν f t) x - advect
          (velocity ν f t) (curl (velocity ν f t)) x) t := by
  have h := curl_deriv hν ht x
  rw [evolution hν ht x, curl_convection, convection_eq hν hf ht, curl_advect_self,
    coordDivergence_velocity hν hf ht x, zero_smul, add_zero, sub_sub_eq_add_sub] at h
  · exact h
  · exact (slice hν ht).contDiffAt.of_le (by exact nat_le_infty 2)

/-! ## Pressure reconstruction -/

def viscous (ν : ℝ) (u : ℝ → R3 → R3) (t : ℝ) : R3 → R3 :=
  ν • coordLaplacian (u t)

def deficit (ν : ℝ) (u : ℝ → R3 → R3) (t : ℝ) : R3 → R3 :=
  viscous ν u t - convection u t - rate u t

theorem fiber {n : ℕ∞ω} {x : R3} {g : ℝ → R3 → R3}
    (h : ContDiffAt ℝ n (uncurry g) (t, x)) :
    ContDiffAt ℝ n (g t) x :=
  h.comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem smooth_viscous (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) (x : R3) :
    ContDiffAt ℝ ∞ (uncurry (viscous ν (velocity ν f))) (t, x) := by
  have h : ContDiffAt ℝ ∞ (uncurry (fun r => coordLaplacian (velocity ν f r))) (t, x) :=
    ContDiffAt.sum (s := Finset.univ) fun i _ =>
      contDiffAt_uncurry_iteratedPartialDeriv (joint hν ht x) [i, i] (WithTop.coe_le_coe.mpr le_top)
  exact h.const_smul ν

theorem smooth_deficit (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) (x : R3) :
    ContDiffAt ℝ ∞ (uncurry (deficit ν (velocity ν f))) (t, x) :=
  ((smooth_viscous hν ht x).sub (smooth_convection hν ht x)).sub (smooth_rate hν ht x)

theorem deficit_closed (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) :
    curl (deficit ν (velocity ν f) t) = 0 := by
  funext x
  have hv := (fiber (smooth_viscous hν ht x)).differentiableAt (by simp)
  have hc := (fiber (smooth_convection hν ht x)).differentiableAt (by simp)
  have hr := (fiber (smooth_rate hν ht x)).differentiableAt (by simp)
  rw [deficit, curl_op.sub_pi (hv.sub hc) hr, curl_op.sub_pi hv hc, evolution hν ht,
    curl_convection, viscous, curl_op.const_smul_pi, Pi.smul_apply,
    curl_op.coordLaplacian_comm ((slice hν ht).contDiffAt.of_le
      (by exact nat_le_infty 3)), sub_self, Pi.zero_apply]

/-- Pressure recovery by radial integration of the momentum deficit. -/
public def recoveredPressure (ν : ℝ) (u : ℝ → R3 → R3) (t : ℝ) : R3 → ℝ :=
  starGrad 0 (deficit ν u t)

/-- Smooth solution of the PDE at `t`, including the recovered pressure. -/
public structure SmoothFlowAt (ν : ℝ) (u : ℝ → R3 → R3) (t : ℝ) : Prop where
  smooth (x : R3) : ContDiffAt ℝ ∞ (uncurry u) (t, x)
  pressure (x : R3) : ContDiffAt ℝ ∞ (uncurry (recoveredPressure ν u)) (t, x)
  free (x) : coordDivergence (u t) x = 0
  pde (x) : HasDerivAt (fun s => u s x)
    (ν • coordLaplacian (u t) x - advect (u t) (u t) x - grad (recoveredPressure ν u t) x) t

public theorem smoothFlowAt (hν : 0 < ν) (hf : Solenoidal f) (ht : t ∈ positiveTimes ν f) :
    SmoothFlowAt ν (velocity ν f) t where
  smooth := joint hν ht
  free := coordDivergence_velocity hν hf ht
  pressure x :=
    have h := Bog.starGrad_est ℝ 0 (by positivity : 0 < ‖x‖ + 1)
    have hc : Bog.C ∞ (uncurry (deficit ν (velocity ν f)))
        (positiveTimes ν f ×ˢ Metric.closedBall 0 (‖x‖ + 1)) :=
      fun _ hp => smooth_deficit hν hp.1 _
    h.smooth_param le_rfl hc (t, x) ⟨ht, by simp⟩
  pde x := by
    have he : grad (recoveredPressure ν (velocity ν f) t) x = deficit ν (velocity ν f) t x := by
      rw [recoveredPressure, Bog.grad_starGrad, deficit_closed hν ht]
      · simp [Bog.starCurl_zero]
      · exact fun y _ => (fiber (smooth_deficit hν ht y)).of_le (by exact nat_le_infty 1)
    rw [he, deficit, convection_eq hν hf ht, viscous, Pi.sub_apply, Pi.sub_apply,
      Pi.smul_apply, sub_sub_cancel]
    exact rate_deriv hν ht x

theorem translate_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → R3 → E} {x : R3} (h : ContDiffAt ℝ ∞ (uncurry v) (t - s, x))
    (e : u =ᶠ[𝓝 t] fun r => v (r - s)) : ContDiffAt ℝ ∞ (uncurry u) (t, x) := by
  refine (h.comp (t, x) (f := fun p => (p.1 - s, p.2)) (by fun_prop)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually e] with p he using congrFun he _

variable {u v : ℝ → R3 → R3}

theorem translate_pressure (e : u =ᶠ[𝓝 t] fun r => v (r - s)) :
    recoveredPressure ν u t = recoveredPressure ν v (t - s) := by
  have he : rate u t = rate v (t - s) := by
    funext x
    have eq : uncurry u =ᶠ[𝓝 (t, x)] fun p => uncurry v (p - (s, 0)) := by
      filter_upwards [continuousAt_fst.eventually e] with p hp
      simpa [uncurry] using congrFun hp p.2
    rw [rate, eq.fderiv_eq, fderiv_comp_sub]
    simp [rate]
  unfold recoveredPressure deficit viscous convection
  rw [he, e.self_of_nhds]

public theorem SmoothFlowAt.translate (h : SmoothFlowAt ν v (t - s))
    (e : u =ᶠ[𝓝 t] fun r => v (r - s)) : SmoothFlowAt ν u t where
  smooth x := translate_smooth (h.smooth x) e
  pressure x := translate_smooth (h.pressure x)
    (e.eventually_nhds.mono fun _ he => translate_pressure he)
  free x := by rw [e.self_of_nhds]; exact h.free x
  pde x := by
    rw [e.self_of_nhds, translate_pressure e]
    exact ((h.pde x).comp_sub_const t s).congr_of_eventuallyEq (e.mono fun _ he => congrFun he x)

end BoundedMild

end

end OAI.MathematicalPhysics.NavierStokes

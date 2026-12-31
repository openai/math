module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation.PropagateGeometry
public import Mathlib.LinearAlgebra.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.HasDerivWithinAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Vanishing from a divergence obstruction

* `trace_integral`, `trace_zero`: the volume obstruction.
* `Divergence.current_zero_of_clock`: vanishing with a divergence
  bound and a clock, by exponential weighting.
* `Divergence.symmetric`: uniqueness for symmetric systems by
  applying this to the energy current.

On compact regions, without regularity hypotheses on the region.
Used e.g. for dependence geometry (see `Proofs`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped FastInstances FastInstances.Normed

/-!
## A divergence obstruction on a compact set

A C¹ vector field pointing inwards on a compact set has a forward
flow preserving it (compare distance against inward steps; Gronwall).
Volume comparison to first order gives integral divergence ≤ 0.
If divergence ≥ 0, this forces zero divergence on the interior.

Used instead of integrating a causal energy over possibly irregular
boundaries.
-/

section Trace

open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {x : E} {F : E → E} {u : ℝ → E}

/-- A convenient sufficient condition for forward tangency:
being in the closure of directions actually followed by short segments. -/
@[expose] public def Inward (K : Set E) (x v : E) : Prop :=
  v ∈ closure {w | ∀ᶠ h in 𝓝[>] (0 : ℝ), x + h • w ∈ K}

public lemma Inward.zero (hx : x ∈ K) : Inward K x 0 := by
  apply subset_closure
  rw [mem_ofPred_eq]
  exact Eventually.of_forall fun _ => by rwa [smul_zero, add_zero]

open Metric in
/-- Estimate upper right derivative of distance using a nearest point. -/
private lemma Inward.slope_infDist {t : ℝ} {v u' : E}
    (h : Inward K x v) (hx : infDist (u t) K = dist (u t) x)
    (hu : HasDerivAt u u' t) {r : ℝ} (hr : dist u' v < r) :
    ∀ᶠ s in 𝓝[>] t, (s - t)⁻¹ * (infDist (u s) K - infDist (u t) K) < r := by
  obtain ⟨w, hw, hseg⟩ := mem_closure_iff.mp h {w | dist u' w < r}
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const) hr
  have hslope : ∀ᶠ s in 𝓝[>] t, dist (slope u t s) w < r :=
    ((hu.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).dist tendsto_const_nhds).eventually
      (gt_mem_nhds hw)
  have hpos : ∀ᶠ s in 𝓝[>] t, 0 < s - t :=
    eventually_mem_nhdsWithin.mono fun _ hs => sub_pos.mpr hs
  have hsub : Tendsto (· - t) (𝓝[>] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have ht : Tendsto (fun s => s) (𝓝[>] t) (𝓝 t) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_self] using ht.sub_const t, hpos⟩
  filter_upwards [hpos, hslope, hsub.eventually hseg] with s hs hw hxw
  have hu : u s = u t + (s - t) • slope u t s := by
    rw [sub_smul_slope, vsub_eq_sub, add_sub_cancel]
  rw [inv_mul_lt_iff₀ hs, sub_lt_iff_lt_add', hx, hu]
  refine (infDist_le_dist_of_mem hxw).trans_lt <| (dist_add_add_le ..).trans_lt ?_
  rw [dist_smul₀, Real.norm_of_nonneg hs.le]
  exact add_lt_add_right (mul_lt_mul_of_pos_left hw hs) _

open Metric in
/-- Viability: a Lipschitz field pointwise inward on a compact set
has all its integral curves preserving the set for positive time. -/
private lemma inward_invariant {L : ℝ≥0} {a b : ℝ}
    (hk : IsCompact K) (h : ∀ x ∈ K, Inward K x (F x))
    (hL : LipschitzOnWith L F (K ∪ u '' Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (F (u t)) t)
    (ha : u a ∈ K) :
    MapsTo u (Icc a b) K := by
  have hne : K.Nonempty := ⟨_, ha⟩
  have hd : ContinuousOn (fun t => infDist (u t) K) (Icc a b) :=
    (continuous_infDist_pt K).comp_continuousOn fun t ht =>
      (hu t ht).continuousAt.continuousWithinAt
  intro t ht
  refine (hk.isClosed.mem_iff_infDist_zero hne).mpr (le_antisymm ?_ infDist_nonneg)
  rw [← gronwallBound_ε0_δ0 L (t - a)]
  refine le_gronwallBound_of_liminf_deriv_right_le
    (f' := fun t => L * infDist (u t) K) hd ?_ (infDist_zero_of_mem ha).le
    (fun _ _ => (add_zero _).symm.le) t ht
  intro s hs r hr
  have hs' := Ico_subset_Icc_self hs
  obtain ⟨x, hx, he⟩ := hk.exists_infDist_eq_dist hne (u s)
  refine ((h x hx).slope_infDist he (hu s hs') ?_).frequently
  rw [he] at hr
  exact (hL.dist_le_mul _ (.inr ⟨s, hs', rfl⟩) _ (.inl hx)).trans_lt hr

variable [FiniteDimensional ℝ E]

private lemma one_le_of_deriv {T : ℝ} {f c : ℝ → ℝ}
    (h : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f t * c t) (Icc 0 T) t)
    (hc : ∀ t ∈ Icc 0 T, 0 ≤ c t) (ha : f 0 = 1) :
    ∀ t ∈ Icc 0 T, 1 ≤ f t := by
  have hf : ContinuousOn f (Icc 0 T) := fun t ht => (h t ht).continuousWithinAt
  have hm : MonotoneOn (fun t => f t * f t) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 2 * f t ^ 2 * c t)
      (convex_Icc ..) (hf.mul hf) ?_ ?_
    · intro t ht
      have hd := (h t (interior_subset ht)).mono interior_subset
      exact (hd.mul hd).congr_deriv (by ring)
    · exact fun t ht =>
        mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (hc t (interior_subset ht))
  have hb (t) (ht : t ∈ Icc 0 T) : 1 ≤ f t ^ 2 := by
    simpa only [sq, ha, mul_one] using hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  intro t ht
  suffices 0 ≤ f t from (one_le_sq_iff₀ this).mp (hb t ht)
  by_contra! hn
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' ht.1 (hf.mono hsub)
    (show 0 ∈ Icc (f t) (f 0) from ⟨hn.le, ha.symm ▸ zero_le_one⟩)
  simpa [he, not_le.mpr zero_lt_one] using hb s (hsub hs)

private lemma lower_of_deriv {T a : ℝ} {f c : ℝ → ℝ}
    (h : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f t * c t) (Icc 0 T) t)
    (hc : ∀ t ∈ Icc 0 T, a ≤ c t) (ha : f 0 = 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    t * a + 1 ≤ f t := by
  apply (Real.add_one_le_exp _).trans
  rw [← one_le_div (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  refine one_le_of_deriv (f := fun t => f t * Real.exp (-(t * a)))
    (c := fun t => c t - a) ?_ (fun s hs => sub_nonneg.mpr (hc s hs)) (by simp [ha]) t ht
  intro s hs
  exact ((h s hs).mul ((hasDerivAt_id' s).hasDerivWithinAt.mul_const a).neg.exp).congr_deriv
    (by dsimp; ring)

open MeasureTheory

private lemma trace_continuous (h : ContDiffAt ℝ 1 F x) :
    ContinuousAt (fun y => LinearMap.trace ℝ E (fderiv ℝ F y)) x :=
  ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
    |>.continuousAt |>.comp (h.continuousAt_fderiv one_ne_zero)

section
open VacuumCollapse.Extensions

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

private lemma volume_comparison {g : E → E} {T : ℝ} {d : E → ℝ}
    (hk : IsCompact K) (hm : MapsTo g K K) (hi : InjOn g K) (hT : 0 < T)
    (hc : ∀ x ∈ K, ContDiffAt ℝ 1 g x) (hd : ContinuousOn d K)
    (hj : ∀ x ∈ K, T * d x + 1 ≤ (fderiv ℝ g x).det) :
    ∫ x in K, d x ∂μ ≤ 0 := by
  have hdi : IntegrableOn (fun x => T * d x) K μ :=
    (continuousOn_const.mul hd).integrableOn_compact hk
  have ho : IntegrableOn (fun _ => (1 : ℝ)) K μ := continuousOn_const.integrableOn_compact hk
  have hji : IntegrableOn (fun x => |(fderiv ℝ g x).det|) K μ :=
    ContinuousOn.integrableOn_compact hk <|
      (ContinuousLinearMap.continuous_det.comp_continuousOn fun y hy =>
        ((hc y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt).abs
  rw [← mul_le_mul_iff_right₀ hT, mul_zero, ← integral_const_mul,
    ← add_le_iff_nonpos_left (b := ∫ _ in K, (1 : ℝ) ∂μ), ← integral_add hdi ho]
  refine (setIntegral_mono_on (hdi.add ho) hji hk.measurableSet
    (fun x hx => (hj x hx).trans (le_abs_self _))).trans ?_
  have he := integral_image_eq_integral_abs_det_fderiv_smul μ hk.measurableSet
    (fun x hx => ((hc x hx).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    hi (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at he
  rw [← he, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact measureReal_mono hm.image_subset hk.measure_lt_top.ne

/-- Core argument with the local flow as parameter. -/
private theorem trace_core {d : E → ℝ}
    (hk : IsCompact K) (h : ∀ x ∈ K, Inward K x (F x))
    {φ : ℝ → E → E} {T : ℝ} (hT : 0 < T) (h0 : φ 0 = id)
    (hF : ∀ y ∈ K, ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F (φ t y))
    (hs : ∀ y ∈ K, ∀ t ∈ Icc 0 T, HasDerivAt (φ · y) (F (φ t y)) t)
    (hi : ∀ t ∈ Icc 0 T, InjOn (φ t) K)
    (hc : ∀ t ∈ Icc 0 T, ∀ y ∈ K, ContDiffAt ℝ 1 (φ t) y)
    (hv : ∀ y ∈ K, ∀ t ∈ Icc 0 T, HasDerivAt (fun s => fderiv ℝ (φ s) y)
      ((fderiv ℝ F (φ t y)).comp (fderiv ℝ (φ t) y)) t)
    (hd : ContinuousOn d K)
    (hlo : ∀ y ∈ K, ∀ t ∈ Icc 0 T, d y ≤ LinearMap.trace ℝ E (fderiv ℝ F (φ t y))) :
    ∫ y in K, d y ∂μ ≤ 0 := by
  have hz : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hm : ∀ t ∈ Icc 0 T, MapsTo (φ t) K K := by
    intro t ht y hy
    let u := fun t => φ t y
    have hu : ContinuousOn u (Icc 0 T) :=
      fun t ht => (hs y hy t ht).continuousAt.continuousWithinAt
    have hFu : ∀ z ∈ K ∪ u '' Icc 0 T, ContDiffAt ℝ 1 F z := by
      rintro z (hk | ⟨s, hs, rfl⟩)
      · simpa only [h0, id] using hF z hk 0 hz
      · exact hF y hy s hs
    obtain ⟨_, hL⟩ := lipschitz_of_c1 (hk.union (isCompact_Icc.image_of_continuousOn hu)) hFu
    have hy0 : u 0 ∈ K := by simpa only [u, h0, id]
    exact inward_invariant hk h hL (hs y hy) hy0 ht
  let j (y : E) (t : ℝ) := (fderiv ℝ (φ t) y).det
  have hj (y) : j y 0 = 1 := by simp [j, h0, ContinuousLinearMap.det]
  have hder (y) (hy : y ∈ K) (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (j y) (j y t * LinearMap.trace ℝ E (fderiv ℝ F (φ t y)))
        (Icc 0 T) t :=
    (hv y hy t ht).hasDerivWithinAt.det_of_comp
  have he : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  exact volume_comparison μ hk (hm T he) (hi T he) hT (hc T he) hd
    fun y hy => lower_of_deriv (hder y hy) (hlo y hy) (hj y) he

/-- Integral divergence obstruction. -/
public theorem trace_integral
    (hk : IsCompact K) (h : ∀ x ∈ K, Inward K x (F x))
    (hF : ∀ x ∈ K, ContDiffAt ℝ 1 F x) :
    ∫ x in K, LinearMap.trace ℝ E (fderiv ℝ F x) ∂μ ≤ 0 := by
  let D := {z : ℝ × E | ContDiffAt ℝ 1 F z.2}
  have ho : IsOpen D :=
    (isOpen_iff_mem_nhds.mpr (fun _ hz => ContDiffAt.eventually hz (by simp)) :
      IsOpen {y | ContDiffAt ℝ 1 F y}).preimage continuous_snd
  let v (z : ℝ × E) := F z.2
  have hv : ContDiffOn ℝ 1 v D := fun z hz =>
    (ContDiffAt.comp z (show ContDiffAt ℝ 1 F z.2 from hz) contDiffAt_snd).contDiffWithinAt
  let P := ode D v
  have hg : P.Good := ode_good_of_contDiffOn ho hv
  let d (y : E) := LinearMap.trace ℝ E (fderiv ℝ F y)
  have hd (y) (hy : y ∈ K) : ContinuousAt d y := trace_continuous (hF y hy)
  have hdc : ContinuousOn d K := fun y hy => (hd y hy).continuousWithinAt
  rw [← mul_zero (μ.real K)]
  have heps : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto (heps.const_mul (μ.real K))
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  change (∫ x in K, d x ∂μ) ≤ μ.real K * ε
  rw [← sub_nonpos, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub (hdc.integrableOn_compact hk)
      (continuousOn_const.integrableOn_compact hk)]
  let W := {q : E × ℝ | P.Lives 0 q.1 q.2 ∧ d q.1 - ε < d (P.flow 0 q.1 q.2)}
  have h0 : K ×ˢ {(0 : ℝ)} ⊆ interior W := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    change t = 0 at ht
    subst t
    have hl : P.Lives 0 y 0 := hg.lives_refl (hF y hy)
    have ht : Tendsto (fun q : E × ℝ => ((0 : ℝ), q)) (𝓝 (y, 0)) (𝓝 (0, y, 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hy' : Tendsto (fun q : E × ℝ => P.flow 0 q.1 q.2) (𝓝 (y, 0)) (𝓝 y) := by
      simpa only [Function.comp_def, Evolution.flowMap, Evolution.flow_self] using
        (hg.continuousAt_flowMap (p := (0, y, 0)) hl).tendsto.comp ht
    apply mem_interior_iff_mem_nhds.mpr
    exact (ht.eventually (hg.isOpen_flowSet.mem_nhds hl)).and
      (Tendsto.eventually_lt
        (((hd y hy).tendsto.comp (continuous_fst.tendsto (y, (0 : ℝ)))).sub_const ε)
        ((hd y hy).tendsto.comp hy') (sub_lt_self _ hε))
  obtain ⟨U, I, -, hoI, hU, hI, hsub⟩ :=
    generalized_tube_lemma hk isCompact_singleton isOpen_interior h0
  obtain ⟨a, b, hab, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hoI.mem_nhds (hI rfl))
  obtain ⟨T, hT, hT'⟩ := (eventually_mem_nhdsWithin.and (heps.eventually hn)).exists
  have ht : Icc 0 T ⊆ I := (Icc_subset_Icc hab.1 hT'.2).trans hs
  have hW (y) (hy : y ∈ K) (t) (ht' : t ∈ Icc 0 T) : (y, t) ∈ W :=
    interior_subset (hsub ⟨hU hy, ht ht'⟩)
  have hl (y) (hy : y ∈ K) (t) (ht : t ∈ Icc 0 T) : P.Lives 0 y t :=
    (hW y hy t ht).1
  have hreg {y t} (hl : P.Lives 0 y t) (u) (hu : u ∈ uIcc 0 t) :
      ContDiffAt ℝ 1 v (u, P.flow 0 y u) :=
    hv.contDiffAt (ho.mem_nhds (hg.finish (hg.uIcc_life hl hu)))
  exact trace_core μ hk h (φ := fun t y => P.flow 0 y t) hT
    (funext (P.flow_self 0))
    (fun y hy t ht => hg.finish (hl y hy t ht))
    (fun y hy t ht => hg.hasDerivAt (hl y hy t ht))
    (fun t ht _ hy _ hz => hg.inj_flow (hl _ hy t ht) (hl _ hz t ht))
    (fun t ht y hy => hg.contDiffAt_states (hl y hy t ht) le_rfl (by simp)
      (hreg (hl y hy t ht)))
    (fun y hy t ht => hg.hasDerivAt_stateDeriv (hl y hy t ht) (hreg (hl y hy t ht)))
    (hdc.sub continuousOn_const) (fun y hy t ht => (hW y hy t ht).2.le)

end

/-- Pointwise divergence obstruction on the interior. -/
public theorem trace_zero
    (hk : IsCompact K) (h : ∀ x ∈ K, Inward K x (F x))
    (hF : ∀ x ∈ K, ContDiffAt ℝ 1 F x)
    (hd : ∀ x ∈ K, 0 ≤ LinearMap.trace ℝ E (fderiv ℝ F x))
    (hx : x ∈ interior K) :
    LinearMap.trace ℝ E (fderiv ℝ F x) = 0 := by
  borelize E
  let d (y : E) := LinearMap.trace ℝ E (fderiv ℝ F y)
  let μ : Measure E := Measure.addHaar
  have hc : ContinuousOn d K :=
    fun y hy => (trace_continuous (hF y hy)).continuousWithinAt
  have hn : 0 ≤ᵐ[μ.restrict K] d := ae_restrict_of_forall_mem hk.measurableSet hd
  have hae : d =ᵐ[μ.restrict K] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn (hc.integrableOn_compact hk)).mp
      ((trace_integral μ hk h hF).antisymm (integral_nonneg_of_ae hn))
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset hae)
    isOpen_interior (hc.mono interior_subset) continuousOn_const hx

end Trace

/-!
## Vanishing currents with a clock
-/

namespace Divergence

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {x : X} {F J : X → X} {τ : X → ℝ} {s : ℝ}

private lemma tendsto_ray {w : X} :
    Tendsto (fun t : ℝ => x + t • w) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [zero_smul, add_zero] using! (ht.smul_const w).const_add x

/-- Inwardness from finitely many local barriers. At active barriers,
`v` enters at least weakly, and an auxiliary direction enters strictly. -/
public lemma barriers {v w : X} {b : Set (X → ℝ)} (fin : b.Finite)
    (loc : ∀ᶠ y in 𝓝 x, (∀ φ ∈ b, φ y ≤ 0) → y ∈ K)
    (h : ∀ φ ∈ b, DifferentiableAt ℝ φ x ∧ φ x ≤ 0 ∧
      (φ x = 0 → fderiv ℝ φ x w < 0 ∧ fderiv ℝ φ x v ≤ 0)) :
    x ∈ closure (interior K) ∧ Inward K x v := by
  -- Perturb by ε w to enter strictly on a whole cone.
  let l (d : X) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 d
  have step (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • (v + ε • w) ∈ interior K := by
    let d := v + ε • w
    have ht : ∀ᶠ z in l d, 0 < z.1 := tendsto_fst.eventually eventually_mem_nhdsWithin
    have td : Tendsto (fun z => z.1 • z.2) (l d) (𝓝 0) := by
      simpa only [zero_smul] using
        ((tendsto_fst (g := 𝓝 d)).mono_right (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).smul
          tendsto_snd
    have tx : Tendsto (fun z => x + z.1 • z.2) (l d) (𝓝 x) := by simpa using td.const_add x
    have m : ∀ᶠ z in l d, x + z.1 • z.2 ∈ K := by
      refine ((eventually_all_finite fin).mpr fun φ hφ => ?_).mp (tx.eventually loc)
      obtain ⟨df, hh, hk⟩ := h φ hφ
      rcases hh.lt_or_eq with hh | hh
      · exact tx.eventually (df.continuousAt.eventually (ge_mem_nhds hh))
      have neg : fderiv ℝ φ x d < 0 := by
        rw [map_add, map_smul, smul_eq_mul]
        exact add_neg_of_nonpos_of_neg (hk hh).2 (mul_neg_of_pos_of_neg he (hk hh).1)
      have q : Tendsto (fun z => z.1⁻¹ • (z.1 • z.2)) (l d) (𝓝 d) :=
        tendsto_snd.congr' (ht.mono fun _ ht => (inv_smul_smul₀ ht.ne' _).symm)
      have lim := (df.hasFDerivAt.hasFDerivWithinAt (s := univ)).lim td (.of_forall fun _ => trivial) q
      filter_upwards [ht, lim.eventually (ge_mem_nhds neg)] with z ht hz
      rwa [hh, sub_zero, smul_eq_mul, inv_mul_le_iff₀ ht, mul_zero] at hz
    filter_upwards [m.curry, eventually_mem_nhdsWithin] with t hm ht
    change 0 < t at ht
    exact mem_interior_iff_mem_nhds.mpr
      ((((isOpenMap_add_left x).comp (isOpenMap_smul₀ ht.ne')).nhds_le d) hm)
  refine ⟨mem_closure_of_tendsto tendsto_ray (step _ zero_lt_one),
    mem_closure_of_tendsto (tendsto_ray (w := w)) ?_⟩
  exact eventually_mem_nhdsWithin.mono fun ε he => (step ε he).mono fun _ h => interior_subset h

private lemma inward_mono {v : X} (h : Inward K x v) {S : Set X}
    (hs : ∀ᶠ y in 𝓝 x, y ∈ K → y ∈ S) : Inward S x v := by
  refine closure_mono ?_ h
  intro w hw
  rw [mem_ofPred_eq] at hw ⊢
  exact hw.mp (tendsto_ray.eventually hs)

private lemma inward_smul {v : X} (h : Inward K x v) {c : ℝ} (hc : 0 < c) :
    Inward K x (c • v) := by
  refine MapsTo.closure ?_ (continuous_id.const_smul c) h
  intro w hw
  rw [mem_ofPred_eq] at hw ⊢
  simpa only [mul_comm c, mul_smul] using! eventually_nhdsGT_zero_mul_left hc hw

@[expose] public def divg (F : X → X) (x : X) : ℝ := LinearMap.trace ℝ X (fderiv ℝ F x)

private def trace := (LinearMap.trace ℝ X).comp (ContinuousLinearMap.coeLM ℝ)

private lemma divg_sum {ι : Type*} [Fintype ι] {G : ι → X → X}
    (h : ∀ i, DifferentiableAt ℝ (G i) x) :
    divg (fun y => ∑ i, G i y) x = ∑ i, divg (G i) x := by
  change trace (fderiv ℝ _ x) = _
  rw [fderiv_fun_sum (fun i _ => h i), map_sum]
  rfl

variable [FiniteDimensional ℝ X]

private lemma divg_smul {a : X → ℝ} (da : DifferentiableAt ℝ a x)
    (dF : DifferentiableAt ℝ F x) :
    divg (fun y => a y • F y) x = a x * divg F x + fderiv ℝ a x (F x) := by
  change trace (fderiv ℝ _ x) = _
  rw [fderiv_fun_smul da dF, map_add, map_smul, smul_eq_mul]
  exact congrArg (Add.add _) (LinearMap.trace_smulRight (fderiv ℝ a x).toLinearMap (F x))

-- Work on closure(interior K) to allow divergence estimates just on
-- the interior. Still have inwardness to this smaller set: trivially
-- when F vanishes; near points with nonzero F the sets agree.

private lemma obstr (hk : IsCompact K)
    (hc : ∀ x ∈ K, ContDiffAt ℝ 1 F x)
    (hb : ∀ x ∈ K, F x ≠ 0 → x ∈ closure (interior K) ∧ Inward K x (F x))
    (hd : ∀ x ∈ interior K, 0 < divg F x ∨ (0 ≤ divg F x ∧ F x = 0)) :
    ∀ x ∈ K, F x = 0 := by
  have sub : closure (interior K) ⊆ K := closure_minimal interior_subset hk.isClosed
  have zero (x) (hx : x ∈ interior K) : divg F x = 0 := by
    refine trace_zero (hk.of_isClosed_subset isClosed_closure sub) ?_
      (fun y hy => hc y (sub hy)) ?_ (interior_mono subset_closure (by rwa [interior_interior]))
    · intro y hy
      rcases eq_or_ne (F y) 0 with z | nz
      · rw [z]; exact .zero hy
      · exact inward_mono (hb y (sub hy) nz).2
          (((hc y (sub hy)).continuousAt.eventually_ne nz).mono fun z ne hz => (hb z hz ne).1)
    · intro y hy
      exact ge_of_tendsto_of_frequently (trace_continuous (hc y (sub hy)))
        ((mem_closure_iff_frequently.mp hy).mono fun z hz => (hd z hz).elim le_of_lt And.left)
  intro x hx
  by_contra nz
  obtain ⟨y, hy, ny⟩ := ((mem_closure_iff_frequently.mp (hb x hx nz).1).and_eventually
    ((hc x hx).continuousAt.eventually_ne nz)).exists
  exact ny ((hd y hy).resolve_left (zero y hy).le.not_gt).2

private lemma div_weighted {L : ℝ} (hs : s ≠ 0)
    (dτ : DifferentiableAt ℝ τ x) (dj : DifferentiableAt ℝ J x) :
    divg (fun y => (Real.exp (L / s * τ y) * s) • J y) x =
      Real.exp (L / s * τ x) * (s * divg J x + L * fderiv ℝ τ x (J x)) := by
  have d := (((dτ.hasFDerivAt.const_mul (L / s)).exp).mul_const s)
  rw [divg_smul d.differentiableAt dj, d.fderiv]
  simp only [smul_apply, smul_eq_mul]
  field_simp

/-- Discharge a current on a compact region with no inflow. Nonzero currents
must occur in the closure of the interior; up to a fixed multiplier `s`
they must point inward. The clock must increase along nonzero currents;
we only need local control of the divergence, on the interior. -/
public theorem current_zero_of_clock
    (hs : s ≠ 0) (hk : IsCompact K)
    (ht : ∀ x ∈ K, ContDiffAt ℝ 1 τ x)
    (hj : ∀ x ∈ K, ContDiffAt ℝ 1 J x)
    (hp : ∀ x ∈ K, J x ≠ 0 → 0 < fderiv ℝ τ x (J x))
    (hd : ∀ x ∈ K, ∃ C, ∀ᶠ y in 𝓝 x, y ∈ interior K →
      -(s * divg J y) ≤ C * fderiv ℝ τ y (J y))
    (hb : ∀ x ∈ K, J x ≠ 0 → x ∈ closure (interior K) ∧ Inward K x (s • J x)) :
    ∀ x ∈ K, J x = 0 := by
  have nonneg (x) (hx : x ∈ K) : 0 ≤ fderiv ℝ τ x (J x) :=
    (eq_or_ne (J x) 0).elim (by intro h; simp [h]) (fun h => (hp x hx h).le)
  -- Choose a uniform C.
  have e : ∀ᶠ z in atTop ×ˢ 𝓝ˢ K, z.2 ∈ interior K →
      -(s * divg J z.2) ≤ z.1 * fderiv ℝ τ z.2 (J z.2) := by
    refine hk.mem_prod_nhdsSet_of_forall fun x hx => ?_
    obtain ⟨C, hC⟩ := hd x hx
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop C), tendsto_snd.eventually hC]
      with z hz hC hy
    exact (hC hy).trans (mul_le_mul_of_nonneg_right hz (nonneg _ (interior_subset hy)))
  obtain ⟨C, hc⟩ := e.curry.exists
  -- Point inward and make divergence favorable.
  let w x := Real.exp ((C + 1) / s * τ x)
  let F x := (w x * s) • J x
  have z (x) : F x = 0 ↔ J x = 0 :=
    smul_eq_zero_iff_right (mul_ne_zero (Real.exp_pos _).ne' hs)
  suffices ∀ x ∈ K, F x = 0 from fun x hx => (z x).mp (this x hx)
  refine obstr hk (fun x hx => ?_) (fun x hx ne => ?_) (fun x hx => ?_)
  · exact ((contDiffAt_const.mul (ht x hx)).exp.mul contDiffAt_const).smul (hj x hx)
  · have h := hb x hx (mt (z x).mpr ne)
    unfold F; rw [mul_smul]
    exact ⟨h.1, inward_smul h.2 (Real.exp_pos _)⟩
  · have hx' := interior_subset hx
    have low : w x * fderiv ℝ τ x (J x) ≤ divg F x := by
      unfold F w
      rw [div_weighted hs ((ht x hx').differentiableAt one_ne_zero)
        ((hj x hx').differentiableAt one_ne_zero)]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [hc.self_of_nhdsSet x hx' hx]) (Real.exp_pos _).le
    rcases eq_or_ne (J x) 0 with h | h
    · exact .inr ⟨(mul_nonneg (Real.exp_pos _).le (nonneg x hx')).trans low, (z x).mpr h⟩
    · exact .inl ((mul_pos (Real.exp_pos _) (hp x hx' h)).trans_le low)

end

/-!
## Symmetric systems

We work with a finite list of directions (C¹ vector fields)
and bilinear-form coefficients. A solution may include lower-order
terms; only control of a scalar test of the PDE is needed. Symmetry
is used in the divergence identity `div_current`. Positive definiteness
is used via finite-dimensional coercivity to control this divergence.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
public abbrev Form := E →L[ℝ] E →L[ℝ] ℝ

open Metric in
/-- Local coercivity around a positive form. -/
private lemma local_coercive [FiniteDimensional ℝ E] {H : Form E}
    (pos : ∀ v, v ≠ 0 → 0 < H v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A in 𝓝 H, ∀ v, c * ‖v‖ ^ 2 ≤ A v v := by
  have e : ∀ᶠ z in (𝓝 (0 : ℝ) ×ˢ 𝓝 H) ×ˢ 𝓝ˢ (sphere (0 : E) 1), z.1.1 < z.1.2 z.2 z.2 := by
    refine (isCompact_sphere ..).mem_prod_nhdsSet_of_forall fun v hv => ?_
    rw [← nhds_prod_eq, ← nhds_prod_eq]
    exact continuousAt_fst.fst.eventually_lt
      ((continuousAt_fst.snd.clm_apply continuousAt_snd).clm_apply continuousAt_snd)
      (pos v (by rintro rfl; simp at hv))
  obtain ⟨c, hc, h⟩ := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0) |>.and
    (e.curry.curry.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨c, hc, h.mono fun A hA v => ?_⟩
  rcases eq_or_ne v 0 with rfl | ne
  · simp
  · have hv := norm_pos_iff.mpr ne
    rw [← le_div_iff₀ (sq_pos_of_pos hv)]
    have k : c < A (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
      hA.self_of_nhdsSet _ (by simp [norm_smul, hv.ne'])
    simpa [div_eq_inv_mul, sq, mul_assoc] using k.le

public lemma eventually_positive [FiniteDimensional ℝ E] {α : Type*} {l : Filter α}
    {A : α → Form E} {H : Form E} (t : Tendsto A l (𝓝 H))
    (pos : ∀ v, v ≠ 0 → 0 < H v v) :
    ∀ᶠ x in l, ∀ v, v ≠ 0 → 0 < A x v v := by
  obtain ⟨c, hc, h⟩ := local_coercive pos
  exact (t.eventually h).mono fun _ hy v hv =>
    (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hy v)

variable {ι : Type*} [Fintype ι] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {τ : X → ℝ} {x : X}

section

variable (L : ι → X → X) (A : ι → X → E)

/-- Combination on the differential of the clock. -/
@[expose] public def kinetic (τ : X → ℝ) (x : X) : E :=
  ∑ i, fderiv ℝ τ x (L i x) • A i x

private def drift (x : X) : E :=
  ∑ i, (divg (L i) x • A i x + fderiv ℝ (A i) x (L i x))

variable {L A}

variable (cl : ∀ i, ContDiffAt ℝ 1 (L i) x) (ca : ∀ i, ContDiffAt ℝ 1 (A i) x)
include cl ca

public lemma cont_kinetic (ht : ContDiffAt ℝ 1 τ x) :
    ContinuousAt (kinetic L A τ) x :=
  tendsto_finsetSum _ fun i _ =>
    ((ht.continuousAt_fderiv one_ne_zero).clm_apply (cl i).continuousAt).smul
      (ca i).continuousAt

private lemma cont_norm_drift [FiniteDimensional ℝ X] :
    ContinuousAt (fun y => ‖drift L A y‖) x :=
  ContinuousAt.norm <| tendsto_finsetSum _ fun i _ =>
    ((trace_continuous (cl i)).smul (ca i).continuousAt).add
      (((ca i).continuousAt_fderiv one_ne_zero).clm_apply (cl i).continuousAt)

end

variable (L : ι → X → X) (A : ι → X → Form E) (u : X → E)

/-- Energy current of the symmetric system. -/
@[expose] public def current (x : X) := ∑ i, A i x (u x) (u x) • L i x

/-- Solution tested against the principal part. -/
@[expose] public def test (x : X) : ℝ :=
  ∑ i, A i x (fderiv ℝ u x (L i x)) (u x)

variable {L A u}

public lemma fd_current :
    fderiv ℝ τ x (current L A u x) = kinetic L A τ x (u x) (u x) := by
  rw [current, kinetic, map_sum, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

section

variable (cl : ∀ i, ContDiffAt ℝ 1 (L i) x) (ca : ∀ i, ContDiffAt ℝ 1 (A i) x)
  (cu : ContDiffAt ℝ 1 u x)
include cl ca cu

omit [Fintype ι] in
private lemma cd_term (i) : ContDiffAt ℝ 1 (fun y => A i y (u y) (u y) • L i y) x :=
  (((ca i).clm_apply cu).clm_apply cu).smul (cl i)

private lemma div_current [FiniteDimensional ℝ X]
    (hs : ∀ i v w, A i x v w = A i x w v) :
    divg (current L A u) x = drift L A x (u x) (u x) + 2 * test L A u x := by
  unfold current
  rw [divg_sum (fun i => (cd_term cl ca cu i).differentiableAt one_ne_zero),
    drift, sum_apply, sum_apply, test, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have da := (ca i).differentiableAt one_ne_zero
  have du := cu.differentiableAt one_ne_zero
  rw [divg_smul ((da.clm_apply du).clm_apply du) ((cl i).differentiableAt one_ne_zero),
    fderiv_clm_apply (da.clm_apply du) du, fderiv_clm_apply da du]
  simp
  rw [hs i (u x) (fderiv ℝ u x (L i x))]
  ring

end

-- Algebra of the divergence bound from local estimates on the
-- drift term R, test t and kinetic energy p.

private lemma charge {R : Form E} {v : E} {s d p t c C D : ℝ}
    (hd : d = R v v + 2 * t)
    (hr : ‖R‖ ≤ D) (ht : |t| ≤ C * ‖v‖ ^ 2)
    (hc : 0 < c) (hp : c * ‖v‖ ^ 2 ≤ p) :
    -(s * d) ≤ (|s| * |D + 2 * C| / c) * p := by
  have hd' : |d| ≤ (D + 2 * C) * ‖v‖ ^ 2 := by
    rw [hd, add_mul, mul_assoc 2 C]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · refine (R.le_opNorm₂ v v).trans ?_
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
    · rw [abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul_of_nonneg_left ht zero_le_two
  refine (neg_le_abs _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity)))
  rw [abs_mul, ← mul_assoc _ c, div_mul_cancel₀ _ hc.ne', mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd'.trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))) (abs_nonneg _)

/-- A symmetric first-order system in directions `L i`, tested against
the solution. The equation only enters as a bound on the contraction,
taken on the interior locally uniformly up to the boundary. Clock differential is a strict
time direction throughout the compact set. Boundary: wherever the
solution does not vanish, the point is in the closure of the interior
and the signed energy current points inward. -/
public theorem symmetric [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] {s : ℝ} {K : Set X}
    (hs : s ≠ 0) (hk : IsCompact K)
    (ht : ∀ x ∈ K, ContDiffAt ℝ 1 τ x)
    (cl : ∀ x ∈ K, ∀ i, ContDiffAt ℝ 1 (L i) x)
    (ca : ∀ x ∈ K, ∀ i, ContDiffAt ℝ 1 (A i) x)
    (cu : ∀ x ∈ K, ContDiffAt ℝ 1 u x)
    (sym : ∀ x ∈ K, ∀ i v w, A i x v w = A i x w v)
    (pos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < kinetic L A τ x v v)
    (bd : ∀ x ∈ K, ∃ C, ∀ᶠ y in 𝓝 x, y ∈ interior K →
      |test L A u y| ≤ C * ‖u y‖ ^ 2)
    (hb : ∀ x ∈ K, u x ≠ 0 → x ∈ closure (interior K) ∧ Inward K x (s • current L A u x)) :
    ∀ x ∈ K, u x = 0 := by
  have ne (x) (h : current L A u x ≠ 0) : u x ≠ 0 := by
    intro z; simp [current, z] at h
  have p (x) (hx : x ∈ K) (h : u x ≠ 0) : 0 < fderiv ℝ τ x (current L A u x) := by
    rw [fd_current]; exact pos x hx _ h
  suffices ∀ x ∈ K, current L A u x = 0 by
    intro x hx; by_contra h
    simpa [this x hx] using p x hx h
  refine current_zero_of_clock hs hk ht ?_ (fun x hx h => p x hx (ne x h)) ?_
    (fun x hx h => hb x hx (ne x h))
  · exact fun x hx => .sum fun i _ => cd_term (cl x hx) (ca x hx) (cu x hx) i
  · intro x hx
    obtain ⟨c, hc, h⟩ := local_coercive (pos x hx)
    obtain ⟨C, hC⟩ := bd x hx
    obtain ⟨D, hD⟩ := exists_gt ‖drift L A x‖
    have cn := cont_norm_drift (cl x hx) (ca x hx)
    refine ⟨|s| * |D + 2 * C| / c, ?_⟩
    filter_upwards [hC, (cont_kinetic (cl x hx) (ca x hx) (ht x hx)).eventually h,
      cn.eventually (ge_mem_nhds hD)] with y t k d hy
    have hy' := interior_subset hy
    rw [fd_current]
    exact charge (div_current (cl y hy') (ca y hy') (cu y hy') (sym y hy')) d (t hy) hc (k _)

end Divergence

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation

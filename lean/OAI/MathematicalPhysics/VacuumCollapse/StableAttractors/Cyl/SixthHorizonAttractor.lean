module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDynamics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor.SixthHorizonHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Bunched horizon dynamics and asymptotic labels (V B3)

Here `IsAttractor k` can use any k, e.g. k=0. "Forward" is the attracting
direction (negative times in the interior cylinder). Key results:

* `IsAttractor.diff_growth`: growth on rays in both directions.
* `IsAttractor.label_reg`, `IsAttractor.label_submersion`:
  a C² submersion, including surjectivity on contact;
* `IsAttractor.asymptote`: exponential shadowing;
* `IsAttractor.fast_decay`: fast kernel contracts exponentially;
* `IsAttractor.omega_fast`: isotropic fast contact kernel.

We prove isotropy before submersivity; the latter then follows by linear
algebra at each point directly.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Ray Set

open Filter Topology

-- begin internal

open Hor
open Real (exp)

-- end internal

variable {k : ℕ} {s : Side} {g : GField} {h : Horizon}
    {L a b μ r : ℝ} {z : Phase 3} {θ : X 3}

/-- Both time directions; only requires periodic horizon and tangent
growth, not attraction. -/
theorem HorGrowth.log_factor (hw : HorGrowth s g h μ) (hm : 0 < μ)
    (hh : IsHorizon 2 s g univ h) (hg : GoodSide 2 s g)
    (hp : 0 < L) (pg : Periodic g L) (ph : Periodic h L) :
    ∃ C > (0 : ℝ), ∀ (a b : ℝ), ∀ θ ∈ shell 3,
      ‖fderiv ℝ (fun x => Real.log (factor g a b (horLift s h a x))) θ‖ ≤
        C * Real.exp (μ * |b-a|) := /-impl-/
  Base.log_growth ⟨hg, hh, L, hp, pg, ph⟩ hw hm

namespace IsAttractor

variable (ha : IsAttractor k s g h)
include ha

/-! ### Growth on rays -/

/-- Forward exponent μ, backwards same after allowing the reciprocal
frequency factor. -/
theorem diff_growth (hw : HorGrowth s g h μ) (hm : 0 < μ)
    {α : ℝ} (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∀ (a b : ℝ) (z : Phase 3), freq z ∈ Icc α α⁻¹ →
      Segment g a b z (tube 1) →
      let w := if 0 ≤ s.sign * (b-a) then 1 else (factor g a b z)⁻¹
      ‖fderiv ℝ (dflow g a b) z‖ +
        ‖fderiv ℝ (fun x => Real.log (factor g a b x)) z‖ +
        ‖fderiv ℝ (fun p => dflow g p.1 p.2.1 p.2.2) (a, b, z)‖ +
        ‖fderiv ℝ (fun p => Real.log (factor g p.1 p.2.1 p.2.2)) (a, b, z)‖ ≤
        C * Real.exp (μ * |b-a|) * w := /-impl-/ by
  obtain ⟨C, hC, r⟩ := first_growth ha hw hm hα
  exact ⟨C, hC, fun a b z hz => r a b z hz.1⟩

/-- All derivative orders up to n, forward direction, for direction flow
(including endpoint-time derivatives). -/
theorem higher_growth (hw : HorGrowth s g h μ) (hm : 0 < μ)
    {α : ℝ} (hα : 0 < α) (n : ℕ) (hg : GoodSide (n+1) s g) :
    ∃ C > (0 : ℝ), ∀ (a b : ℝ) (z : Phase 3), freq z ∈ Icc α α⁻¹ →
      Segment g a b z (tube 1) → 0 ≤ s.sign * (b-a) →
      ∀ j ∈ Icc 1 n,
        ‖iteratedFDeriv ℝ j (fun p => dflow g p.1 p.2.1 p.2.2) (a, b, z)‖ ≤
          C * Real.exp (j * μ * |b-a|) := /-impl-/ by
  obtain ⟨B, hB, r⟩ := df_high ha hw hm hα hg
  refine ⟨B, by positivity, fun a b z hz hs ht j hj => ?_⟩
  rw [abs_dur ht, mul_assoc, Real.exp_nat_mul]
  exact r a b ht z ⟨hs.start, hz⟩ j hj

/-! ### Label -/

/-- The actual limit property behind `label`. -/
theorem label_limit (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    Tendsto (fun τ : ℝ => horFlow s g h (s.sign * τ) 0 (dflow g a (s.sign * τ) z).1)
      atTop (𝓝 (label s g h a z)) := /-impl-/
  (ready ha a ⟨hx, hz⟩).cv

theorem label_reg (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    CAt 2 (fun p => label s g h p.1 p.2) (a, z) := /-impl-/
  (relative_reg ha a ⟨hx, hz⟩).1

lemma label_fixed_reg (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    CAt 2 (label s g h a) z := /-impl-/
  (ha.label_reg a hx hz).right

lemma label_mem (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    label s g h a z ∈ shell 3 := /-impl-/
  (ready ha a ⟨hx, hz⟩).mem

lemma label_dir (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    label s g h a (dir z) = label s g h a z := /-impl-/
  (invariant_dir ha a ⟨hx, hz⟩).self_of_nhds

lemma label_dil (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0)
    {c : ℝ} (hc : 0 < c) : label s g h a (dil c z) = label s g h a z := /-impl-/ by
  rw [← ha.label_dir (z := dil c z) a hx (smul_ne_zero hc.ne' hz), dir_dil hc,
    ha.label_dir a hx hz]

lemma label_flow (hs : Segment g a b z (tube 1)) :
    label s g h b (flow g 0 a b z) = label s g h a z := /-impl-/ by
  rw [← ha.label_dir b hs.mem hs.flows.ne_flow]
  exact (invariant ha hs).self_of_nhds

lemma label_dflow (hs : Segment g a b z (tube 1)) :
    label s g h b (dflow g a b z) = label s g h a z := /-impl-/
  (invariant ha hs).self_of_nhds

lemma label_lift (a : ℝ) (hn : θ ≠ 0) :
    label s g h a (horLift s h a θ) = horFlow s g h a 0 θ := /-impl-/
  Hor.label_lift ha a hn

lemma label_period (pg : Periodic g L)
    (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    label s g h (a+L) z = horFlow s g h L 0 (label s g h a z) := /-impl-/
  (ready ha a ⟨hx, hz⟩).period ha.hbase pg
    (ha.attracts.periodic ha.hbase.hor ha.hbase.good pg)

theorem asymptote_weighted (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ C > (0 : ℝ), ∀ (a b : ℝ) (z : Phase 3), z.1 ∈ ball 1 → z.2 ≠ 0 →
      0 ≤ s.sign * (b-a) →
      factor g a b z *
        dist (dflow g a b z) (horLift s h b (horFlow s g h 0 b (label s g h a z))) ≤
        C * Real.exp (μ * |b-a|) := /-impl-/ by
  obtain ⟨C, hC, r⟩ := (retract_shadow ha).point_decay ha hw hm
  refine ⟨C, hC, fun a b z hx hz ht => ?_⟩
  have had : Admits z := ⟨hx, hz⟩
  rw [abs_dur ht, ← ha.label_dflow (had.seg ha.hbase ht), dist_eq_norm]
  exact r a z hx hz b ht

/-- Attracting shadow: take `r` a frequency gain and `μ` a growth rate,
obtaining shadowing with rate `r-μ` along every ray. (By bunching,
we can in particular choose the pair with `r` much larger than `μ`.) -/
theorem asymptote (hw : HorGrowth s g h μ) (hm : 0 < μ) (hr : HorGain s g h r) :
    ∃ C > (0 : ℝ), ∀ (a b : ℝ) (z : Phase 3), z.1 ∈ ball 1 → z.2 ≠ 0 →
      0 ≤ s.sign * (b-a) →
      dist (dflow g a b z) (horLift s h b (horFlow s g h 0 b (label s g h a z))) ≤
        C * Real.exp (-(r-μ) * |b-a|) := /-impl-/ by
  obtain ⟨B, hB, w⟩ := ha.asymptote_weighted hw hm
  obtain ⟨C, hC, d⟩ := gain_bound ha hr
  refine ⟨C*B, by positivity, fun a b z hx hz ht => ?_⟩
  have p := d a b z ht (Admits.seg ⟨hx, hz⟩ ha.hbase ht)
  rw [← abs_dur ht] at p
  exact unweight' dist_nonneg hC.le p (w a b z hx hz ht)

/-- Conversely, if two rays approach spatially at the specified rate,
their labels agree, by slower inverse-generator-flow growth.
Together with `asymptote` this gives uniqueness of exponentially
asymptotic generator (for suitable rates). -/
theorem label_eq_of_dist (hw : HorGrowth s g h μ) (hm : 0 < μ)
    (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0)
    {z' : Phase 3} (hx' : z'.1 ∈ ball 1) (hz' : z'.2 ≠ 0)
    (hsep : ∃ C T : ℝ, ∀ b, T ≤ s.sign * b →
      dist (dflow g a b z).1 (dflow g a b z').1 ≤ C * Real.exp (-μ * |b|)) :
    label s g h a z = label s g h a z' := /-impl-/ by
  obtain ⟨C, T, sep⟩ := hsep
  have H := ha.hbase
  obtain ⟨u, hu, hwu⟩ := lower_rate hw hm
  obtain ⟨B, hB, lip⟩ := hwu.lip H.hor H.good
  obtain ⟨R, hR, rad⟩ := late_len ha
  let S : Set (X 3) := ball 1 ∩ {x | 0.2 ≤ len x}
  have cmp : IsCompact S := (isCompact_len_le ..).inter_right
    (isClosed_le continuous_const continuous_len)
  have ne {x} (hx : x ∈ S) : x ≠ 0 := len_pos.mp (lt_of_lt_of_le (by norm_num) hx.2)
  have loc : LocallyLipschitzOn S ang := by
    intro x hx
    obtain ⟨K, U, hU, k⟩ := (contDiffAt_ang (ne hx)).exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, k⟩
  obtain ⟨K, k⟩ := loc.exists_lipschitzOnWith_of_compact cmp
  have decay : Tendsto (fun t => B * K * C * exp ((u-μ)*t)) atTop (𝓝 0) := by
    simpa using (exp_decay (sub_neg.mpr hu.2)).const_mul (B * K * C)
  apply dist_le_zero.mp
  apply le_of_tendsto_of_tendsto ((ha.label_limit a hx hz).dist (ha.label_limit a hx' hz')) decay
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 0,
    (future s a).eventually (eventually_ge_atTop R)] with t ht ht₀ hab
  let b := s.sign * t
  have bt : |b| = t := by rw [abs_mul, s.sign_abs, abs_of_nonneg ht₀, one_mul]
  have mem {y} (hy : Admits y) : (dflow g a b y).1 ∈ S := by
    have hs := hy.seg H (hR.le.trans hab)
    exact ⟨hs.mem, (rad _ _ _ hs hab).le⟩
  have m := mem (y := z) ⟨hx, hz⟩
  have m' := mem (y := z') ⟨hx', hz'⟩
  rw [← H.hor.flow_ang b 0 (dflow g a b z).1, ← H.hor.flow_ang b 0 (dflow g a b z').1]
  apply (lip b 0 _ (ang_mem (ne m)) _ (ang_mem (ne m'))).trans
  rw [zero_sub, abs_neg, bt]
  have q := sep b ((s.sign_cancel _).ge.trans' ht)
  rw [bt] at q
  apply (mul_le_mul_of_nonneg_left ((k.dist_le_mul _ m _ m').trans
    (mul_le_mul_of_nonneg_left q (by positivity))) (by positivity)).trans
  rw [sub_mul, sub_eq_add_neg, Real.exp_add, neg_mul]
  exact le_of_eq (by ring)

/-! ### Label derivative and kernel -/

lemma label_tangent (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) (v : Phase 3) :
    label s g h a z ⬝ᵥ fderiv ℝ (label s g h a) z v = 0 := /-impl-/
  shell_fderiv_tan (label_diff ha a ⟨hx, hz⟩)
    ((near_ready ha a ⟨hx, hz⟩).mono fun _ r => r.mem) v

lemma label_diff_dflow (hs : Segment g a b z (tube 1)) (v : Phase 3) :
    fderiv ℝ (label s g h b) (dflow g a b z) (fderiv ℝ (dflow g a b) z v) =
      fderiv ℝ (label s g h a) z v := /-impl-/
  linear ha hs v

lemma label_diff_flow (hs : Segment g a b z (tube 1)) (v : Phase 3) :
    fderiv ℝ (label s g h b) (flow g 0 a b z) (fderiv ℝ (flow g 0 a b) z v) =
      fderiv ℝ (label s g h a) z v := /-impl-/ by
  rw [← linear_dir ha b ⟨hs.mem, hs.flows.ne_flow⟩, ← hs.flows.ddflow]
  exact linear ha hs v

lemma fast_dflow (hs : Segment g a b z (tube 1)) (v : Phase 3) :
    fderiv ℝ (dflow g a b) z v ∈ fast s g h b (dflow g a b z) ↔
      v ∈ fast s g h a z := /-impl-/
  transports ha hs v

lemma fast_flow (hs : Segment g a b z (tube 1)) (v : Phase 3) :
    fderiv ℝ (flow g 0 a b) z v ∈ fast s g h b (flow g 0 a b z) ↔
      v ∈ fast s g h a z := /-impl-/ by
  rw [fast_iff, fast_iff, ha.label_diff_flow hs]

lemma fast_dir (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) (v : Phase 3) :
    fderiv ℝ dir z v ∈ fast s g h a (dir z) ↔ v ∈ fast s g h a z := /-impl-/ by
  rw [fast_iff, fast_iff, linear_dir ha a ⟨hx, hz⟩]

lemma fast_radial (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    (0, z.2) ∈ fast s g h a z := /-impl-/ by
  have hs := trivial_seg ha a ⟨hx, hz⟩
  rw [← ha.fast_dflow hs, hs.flows.dradial]
  exact Submodule.zero_mem _

lemma fast_lift (a : ℝ) (hn : θ ≠ 0) (v : X 3) :
    fderiv ℝ (horLift s h a) θ v ∈ fast s g h a (horLift s h a θ) ↔
      fderiv ℝ ang θ v = 0 := /-impl-/ by
  rw [lab_kernel ha a (ha.hbase.point a hn).admits, dlab_lift ha a hn]

lemma fast_period (pg : Periodic g L)
    (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    fast s g h (a+L) z = fast s g h a z := /-impl-/ by
  have H := ha.hbase
  have he : lab s g h (a+L) =ᶠ[𝓝 z] lab s g h a :=
    (near_ready ha a ⟨hx, hz⟩).mono fun _ r =>
      r.period_lab H pg (ha.attracts.periodic H.hor H.good pg)
  ext1 v
  rw [lab_kernel ha _ ⟨hx, hz⟩, lab_kernel ha _ ⟨hx, hz⟩, he.fderiv_eq]

/-- Fast decay on the label kernel, with actual frequency factor. -/
theorem fast_decay_weighted (hw : HorGrowth s g h μ) (hm : 0 < μ) :
    ∃ C > (0 : ℝ), ∀ (a b : ℝ) (z : Phase 3), z.1 ∈ ball 1 → z.2 ≠ 0 →
      0 ≤ s.sign * (b-a) → ∀ v ∈ fast s g h a z,
      factor g a b z * ‖fderiv ℝ (dflow g a b) z v‖ ≤
        C * Real.exp (μ * |b-a|) * ‖fderiv ℝ dir z v‖ := /-impl-/ by
  obtain ⟨C, hC, r⟩ := (retract_shadow ha).decay ha hw hm
  refine ⟨C, hC, fun a b z hx hz ht v hv => ?_⟩
  have had : Admits z := ⟨hx, hz⟩
  have f := (had.seg ha.hbase ht).flows
  have bound := r a z hx hz v _ le_rfl (fun _ hs =>
    residue_fast ha (admits_end hs) ((ha.fast_dflow hs v).mpr hv)) b ht
  rw [abs_dur ht, mul_right_comm C]
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))) f.factor_pos.le) bound

theorem fast_decay (hw : HorGrowth s g h μ) (hm : 0 < μ) (hr : HorGain s g h r) :
    ∃ C > (0 : ℝ), ∀ (a b : ℝ) (z : Phase 3), z.1 ∈ ball 1 → z.2 ≠ 0 →
      0 ≤ s.sign * (b-a) → ∀ v ∈ fast s g h a z,
      ‖fderiv ℝ (dflow g a b) z v‖ ≤
        C * Real.exp (-(r-μ) * |b-a|) * ‖fderiv ℝ dir z v‖ := /-impl-/ by
  obtain ⟨B, hB, w⟩ := ha.fast_decay_weighted hw hm
  obtain ⟨C, hC, d⟩ := gain_bound ha hr
  refine ⟨C*B, by positivity, fun a b z hx hz ht v hv => ?_⟩
  have p := d a b z ht (Admits.seg ⟨hx, hz⟩ ha.hbase ht)
  rw [← abs_dur ht] at p
  exact unweight (norm_nonneg _) hC.le p (w a b z hx hz ht v hv)

/-- Isotropy by decay. The frequency factor is absorbed by the
fast estimate on one vector; the other vector gives net decay. -/
theorem omega_fast (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0)
    {v w : Phase 3} (hv : v ∈ fast s g h a z) (hw : w ∈ fast s g h a z)
    (tv : taut z v = 0) (tw : taut z w = 0) :
    omega v w = 0 := /-impl-/ by
  obtain ⟨u, hu, gu, ru⟩ := bunch_pair ha
  obtain ⟨C, hC, c⟩ := ha.fast_decay_weighted gu hu
  obtain ⟨D, hD, d⟩ := ha.fast_decay gu hu ru
  obtain ⟨M₀, hM, bound⟩ := (omegaDual 3).toContinuousLinearMap.bound
  let K := freq z * M₀ * C * D * ‖fderiv ℝ dir z v‖ * ‖fderiv ℝ dir z w‖
  have hf := freq_pos.mpr hz
  have decay : Tendsto (fun t => K * exp (-98*u*t)) atTop (𝓝 0) := by
    have neg : -98*u < 0 := mul_neg_of_neg_of_pos (by norm_num) hu
    simpa only [mul_zero] using (exp_decay neg).const_mul K
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto decay
  filter_upwards [eventually_ge_atTop 0] with t ht
  let b := fwd s a t
  have ab : dur s a b = t := dur_fwd ..
  have hab := ht.trans ab.ge
  have f := (Admits.seg ⟨hx, hz⟩ ha.hbase hab).flows
  rw [← f.domega tv tw, norm_mul, Real.norm_of_nonneg f.freq_pos.le,
    f.freq_flow, ← omegaDual_apply]
  let M := fderiv ℝ (dflow g a b) z
  calc
    _ ≤ factor g a b z * freq z * (M₀ * ‖M w‖ * ‖M v‖) :=
      mul_le_mul_of_nonneg_left (clm_bound (bound _) le_rfl)
        (mul_nonneg f.factor_pos.le hf.le)
    _ = freq z * M₀ * (factor g a b z * ‖M v‖ * ‖M w‖) := by ac_rfl
    _ ≤ _ := by
      have nz := mul_nonneg f.factor_pos.le (norm_nonneg (M v))
      have ev := c a b z hx hz hab v hv
      have ew := d a b z hx hz hab w hw
      refine (mul_le_mul_of_nonneg_left (mul_le_mul ev ew (norm_nonneg _) (nz.trans ev))
        (mul_nonneg hf.le hM.le)).trans ?_
      rw [abs_dur hab, ab, show -98*u*t = u*t + -(100*u-u)*t by ring, Real.exp_add]
      unfold K
      exact le_of_eq (by ac_rfl)

set_option linter.unusedVariables false in -- retain hm, as in other growth estimates
/-- Lower growth for non-fast vectors. -/
theorem not_fast_bound (hw : HorGrowth s g h μ) (hm : 0 < μ)
    (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) {v : Phase 3} (hv : v ∉ fast s g h a z) :
    ∃ c > (0 : ℝ), ∀ b, 0 ≤ s.sign * (b-a) →
      c * Real.exp (-μ * |b-a|) ≤ ‖fderiv ℝ (dflow g a b) z v‖ := /-impl-/ by
  obtain ⟨C, hC, lo⟩ := lower_growth ha hw
  let x := fderiv ℝ (lab s g h a) z v
  have had : Admits z := ⟨hx, hz⟩
  have nx : 0 < ‖x‖ := norm_pos_iff.mpr (mt (lab_kernel ha a had v).mpr hv)
  exact ⟨‖x‖ / C, div_pos nx hC, fun _ ht => lo _ _ _ (had.seg ha.hbase ht) _ _ le_rfl⟩

/-! ### Submersivity -/

-- begin internal

open Module

omit ha in
private lemma onto_of_isotropic (L : Phase 3 →ₗ[ℝ] X 3)
    (h : ∀ v w, L v = 0 → L w = 0 → omega v w = 0) : Function.Surjective L := by
  let J : Phase 3 ≃ₗ[ℝ] Dual ℝ (Phase 3) :=
    (omegaDual 3).toLinearEquiv.trans LinearMap.toContinuousLinearMap.symm
  have iso : L.ker.map (J : Phase 3 →ₗ[ℝ] Dual ℝ (Phase 3)) ≤ L.ker.dualAnnihilator := by
    rintro _ ⟨w, hw, rfl⟩
    refine (Submodule.mem_dualAnnihilator _).mpr fun v hv => ?_
    exact (omegaDual_apply w v).trans (h v w hv hw)
  have half := Submodule.finrank_mono iso
  rw [J.finrank_map_eq] at half
  refine LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)
  have := L.range.finrank_le
  have := L.finrank_range_add_finrank_ker
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq L.ker
  have : finrank ℝ (Phase 3) = finrank ℝ (X 3) + finrank ℝ (X 3) := finrank_prod
  omega

-- end internal

/-- Surjectivity on contact. Adjoin to D-label the rank-one map from
`taut` into the radial direction at the label: a combined map from
six-dimensional phase space into three-space. Since its kernel is
isotropic, it is surjective for dimension reasons. -/
theorem label_submersion (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0)
    {w : X 3} (ht : label s g h a z ⬝ᵥ w = 0) :
    ∃ v, taut z v = 0 ∧ fderiv ℝ (label s g h a) z v = w := /-impl-/ by
  let θ := label s g h a z
  let D := fderiv ℝ (label s g h a) z
  let L : Phase 3 →ₗ[ℝ] X 3 :=
    D.toLinearMap + ((dotCLM _ z.2).toLinearMap.comp (LinearMap.fst ℝ _ _)).smulRight θ
  have separate (v y) (e : L v = y) (hy : θ ⬝ᵥ y = 0) :
      taut z v = 0 ∧ D v = y := by
    have tan : θ ⬝ᵥ D v = 0 := ha.label_tangent a hx hz v
    have ht : θ ⬝ᵥ θ = 1 := dot_of_mem_shell (ha.label_mem a hx hz)
    change D v + taut z v • θ = y at e
    rw [← e, dotProduct_add, tan, zero_add, dotProduct_smul, ht, smul_eq_mul, mul_one] at hy
    rw [hy, zero_smul, add_zero] at e
    exact ⟨hy, e⟩
  have iso (v u) (hv : L v = 0) (hu : L u = 0) : omega v u = 0 := by
    obtain ⟨tv, dv⟩ := separate v _ hv (dotProduct_zero _)
    obtain ⟨tu, du⟩ := separate u _ hu (dotProduct_zero _)
    exact ha.omega_fast hx hz (a := a) dv du tv tu
  obtain ⟨v, hv⟩ := onto_of_isotropic L iso w
  exact ⟨v, separate v w hv ht⟩

end IsAttractor

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

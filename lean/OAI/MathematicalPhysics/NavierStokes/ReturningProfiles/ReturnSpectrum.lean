module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectrumTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4FlowTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceTheory
import OAI.Analysis.Harmonic.SolidHarmonic.FiniteTests
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Transport
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Sequences
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Orbit recovery and completion of spectrum theory

Package the results on return spectra and orbit sequences. This is Lemma
7.3 and the orbit smoothness step of Lemma 7.4.
-/

open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
open scoped Analysis.NormEstimates.FastNormed
namespace Spectral
open scoped Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp
  Analysis.Fourier.WeightedSobolev.FastSob FastSpace Topology
open BoundedContinuousFunction

local notation "Mat" => (R3 →L[ℝ] R3)

/-!
## Orbit recovery by finite observations

Assume an analytic observation has derivative the identity on the
nondecaying space `Z`. A small two-sided orbit is determined by these
observations and in fact depends analytically on them. Solve for the
orbit by the implicit function theorem in bounded sequences:

* impose the recurrence on contracting components;
* impose the observations (projected onto `Z`) on high components.

The linearization is invertible since shifted contraction powers decay;
the observation derivative fixes high components, so its possible mixing
of low into high does not affect invertibility.
-/

section
open Sequences

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {y : X} {M : X →L[ℝ] X}

local notation "S" => (ℤ →ᵇ X)

theorem left_inverse {f : X → X} (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hu : IsUnit (fderiv ℝ f 0)) :
    ∃ g, AnalyticAt ℝ g 0 ∧ ∀ᶠ x in 𝓝 0, g (f x) = x := by
  have hd : HasStrictFDerivAt f (ContinuousLinearEquiv.ofUnit hu.unit : X →L[ℝ] X) 0 :=
    hf.hasStrictFDerivAt
  have ha := (hf.contDiffAt.to_localInverse hd.hasFDerivAt (by simp)).analyticAt
  rw [hz] at ha
  exact ⟨_, ha, hd.eventually_left_inverse⟩

def prev (i : ℤ) : Option ℤ := some (i - 1)

theorem linear (d : Split M .all) (J : X →L[ℝ] X) (hj : ∀ x ∈ d.Z, J x = x) :
    IsUnit (1 - (pull prev * post (d.Q * M) + post (d.P * (1 - J)))) := by
  rw [← d.MQ.eq]
  let T := d.P * (1 - J)
  have hpt : d.P * T = T := by unfold T; rw [← mul_assoc, d.PP]
  have htp : T * d.P = 0 := by
    have hjp : J * d.P = d.P := ContinuousLinearMap.ext fun x => hj _ (d.P_mem x)
    rw [show T = d.P * (1 - J) from rfl, mul_assoc, sub_mul, one_mul, hjp, sub_self, mul_zero]
  change IsUnit (1 - (pull prev * post (M * d.Q) + post T))
  apply unit_sum
  · have hz : M * d.Q * T = 0 := by
      rw [← hpt, mul_assoc, ← mul_assoc d.Q, d.QP, zero_mul, mul_zero]
    rw [mul_assoc, post_mul, hz, post_zero, mul_zero]
  · obtain ⟨r, hr, hr', hb⟩ := d.forth
    simpa only [one_smul] using unit_weighted M d.Q d.QQ d.MQ zero_le_one hr.le
      (by rwa [one_mul]) hb prev
  · have hz : T * T = 0 := by
      calc
        T * T = T * (d.P * T) := by rw [hpt]
        _ = 0 := by rw [← mul_assoc, htp, zero_mul]
    apply unit_step (n := 2)
    rw [sq, post_mul, hz, post_zero, norm_zero]
    exact zero_lt_one

/-- Reconstruct small two-sided orbits analytically from observations. -/
theorem recovery (d : Split M .all)
    {G J : X → X} (hg : AnalyticAt ℝ G y) (hd : HasFDerivAt G M y) (hy : G y = y)
    (hj : AnalyticAt ℝ J y) (hn : ∀ x ∈ d.Z, fderiv ℝ J y x = x) :
    ∃ a : S → S, AnalyticAt ℝ a 0 ∧
      ∀ᶠ x : S in 𝓝 0, (∀ i, G (y + x i) = y + x (i+1)) →
        ∀ w : S, (∀ i, w i = J (y + x i) - J y) → a w = x := by
  obtain ⟨u, hu, du, eu⟩ := substitution ℤ ((d.Q.analyticAt _).comp hg)
    (d.Q.hasFDerivAt.comp _ hd)
  obtain ⟨v, hv, dv, ev⟩ := substitution ℤ ((d.P.analyticAt _).comp (analyticAt_id.sub hj))
    (d.P.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub hj.differentiableAt.hasFDerivAt))
  let F := id - (pull prev ∘ u + v)
  have ha : AnalyticAt ℝ F 0 :=
    analyticAt_id.sub ((((pull prev).analyticAt _).comp hu).add hv)
  have df : IsUnit (fderiv ℝ F 0) := by
    have he := ((hasFDerivAt_id _).sub (((pull prev).hasFDerivAt.comp _ du).add dv)).fderiv
    rw [he]
    exact linear d _ hn
  have hz : F 0 = 0 := by
    have hu0 : u 0 = 0 := by ext i; simp [eu.self_of_nhds i]
    have hv0 : v 0 = 0 := by ext i; simp [ev.self_of_nhds i]
    simp [F, hu0, hv0]
  obtain ⟨b, hb, he⟩ := left_inverse ha hz df
  refine ⟨_, hb.comp_of_eq ((post d.P).analyticAt _) (map_zero _), ?_⟩
  filter_upwards [he, eu, ev] with x hx xu xv horb w hw
  suffices post d.P w = F x by simpa only [Function.comp_apply, this]
  ext i
  have h₁ : pull prev (u x) i = d.Q (x i) := by
    rw [pull_some (show prev i = some (i-1) from rfl), xu]
    simp only [Function.comp_apply, horb, hy, sub_add_cancel, map_add, add_sub_cancel_left]
  have h₂ : v x i = d.P (x i) - d.P (w i) := by
    rw [xv, hw]
    simp only [Function.comp_apply, Pi.sub_apply, id_eq, map_sub, map_add]
    abel
  show d.P (w i) = x i - (pull prev (u x) i + v x i)
  rw [h₁, h₂, ← add_sub_assoc, d.Q_add_P, sub_sub_cancel]

end

/-!
## Observing nondecaying components

As observations, take finitely many point samples *after* positive
physical evolution for the duration corresponding to a return period.
These are analytic in the datum; their derivatives can be chosen to
detect the entire high subspace. On a returning orbit, samples are
also analytic in the pose parameters by the joint time/space analyticity
of positive-time solutions.
-/

section

open FlowTheory
open Real (exp)
variable {y : E} {D : ℝ} {g : O3}

def probe (y : E) (D : ℝ) (i : R3) (p : Mat × ℝ) : R3 :=
  p.1 (exp (-p.2) •
    (S (elapsed (p.2 + D)) y).bcf (exp (-p.2) • Ring.inverse p.1 i))

theorem inv_op (Q : O3) : Ring.inverse (O3.op Q) = O3.op Q⁻¹ :=
  Ring.inverse_unit (O3.op.toHomUnits Q)

variable [SpaceTheory] [FlowTheory]

theorem analytic_probe (hy : IsReturning y) (hD : 0 < D) (i : R3) :
    AnalyticAt ℝ (probe y D i) (1, 0) := by
  let r (p : Mat × ℝ) := exp (-p.2)
  let c (p : Mat × ℝ) := (elapsed (p.2+D), y, r p • Ring.inverse p.1 i)
  have hr : ContDiffAt ℝ ⊤ r (1, 0) := by unfold r; fun_prop
  have ha : AnalyticAt ℝ (fun p : Mat × ℝ => Ring.inverse p.1) (1, 0) :=
    (analyticAt_inverse (1 : Matˣ)).comp_of_eq analyticAt_fst rfl
  have hc : ContDiffAt ℝ ⊤ c (1, 0) :=
    ContDiffAt.prodMk (by unfold elapsed; fun_prop)
      (contDiffAt_const.prodMk (hr.smul (ha.contDiffAt.clm_apply contDiffAt_const)))
  have he : c (1, 0) = (elapsed D, y, i) := by simp [c, r]
  have hl := (analytic_point (elapsed_pos.mpr hD) (hy.regular _ hD.le).2 i).comp_of_eq
    hc.analyticAt he
  exact (contDiffAt_id.fst.clm_apply (hr.smul hl.contDiffAt)).analyticAt

theorem read_probe (hy : IsReturning y) (hD : 0 < D) (Q : O3) {s : ℝ}
    (hs : 0 ≤ s + D) (i : R3) :
    probe y D i (O3.op Q, s) = (S (elapsed D) (rotate Q (F s y))).bcf i := by
  have he : S (elapsed D) (F s y) = dilate (exp (-s)) (S (elapsed (s+D)) y) := by
    apply (dilate_bijective (Real.exp_pos (-D)).ne').1
    rw [← F_of_nonneg hD.le, ← hy.F_add, F_of_nonneg hs, dilate_dilate, neg_add,
      Real.exp_add, mul_comm]
  rw [S_rotate, bcf_rotate, he, bcf_dilate]
  simp only [probe, inv_op, O3.op_apply]

theorem separation (hy : IsReturning y) (h : Returns y D g)
    (d : Split (monodromy y D g) .all) {x : E} (hx : x ∈ d.Z)
    (hz : fderiv ℝ (fun z => (S (elapsed D) z).bcf) y x = 0) : x = 0 := by
  have ht := (hy.regular _ h.1.le).2
  have hs : fderiv ℝ (S (elapsed D)) y x = 0 := by
    apply E.ext
    have he := fderiv_bcf_ae (elapsed_pos.mpr h.1) ht x
    rw [hz] at he
    exact he.trans (MeasureTheory.Lp.coeFn_zero ..).symm
  have hm : monodromy y D g x = 0 := by
    rw [monodromy_physical (hy.regular _ h.1.le), ContinuousLinearMap.comp_apply, hs, map_zero]
  rw [← d.mem_Z.mp hx, ← d.BM, mul_apply_eq_comp, hm, map_zero]

/-- Observation, and its analytic extension on pose parameters. -/
theorem observations (hy : IsReturning y) (h : Returns y D g)
    (d : Split (monodromy y D g) .all) :
    ∃ J : E → E, ∃ K : Mat × ℝ → E, AnalyticAt ℝ J y ∧
      (∀ x ∈ d.Z, fderiv ℝ J y x = x) ∧ AnalyticAt ℝ K (1, 0) ∧
      ∀ (Q : O3) (s : ℝ), 0 ≤ s+D → J (rotate Q (F s y)) = K (O3.op Q, s) := by
  let f := fun z => (S (elapsed D) z).bcf
  have ha : AnalyticAt ℝ f y := by
    have hc : AnalyticAt ℝ (fun z => (elapsed D, z)) y := analyticAt_const.prod analyticAt_id
    have hb := (analytic_bcf (elapsed_pos.mpr h.1) (hy.regular _ h.1.le).2).comp_of_eq hc rfl
    exact hb
  let a (i : R3) := evalCLM ℝ i ∘L fderiv ℝ f y ∘L d.Z.subtypeL
  have hsep (v) (hv : ∀ i, a i v = 0) : v = 0 :=
    Subtype.ext (separation hy h d v.property (ext hv))
  obtain ⟨s, L, hL⟩ := finite_tests a hsep
  let A := d.Z.subtypeL ∘L L
  let B : (R3 →ᵇ R3) →L[ℝ] (s → R3) := .pi fun i => evalCLM ℝ i.val
  let k (p) := fun i : s => probe y D i p
  refine ⟨(A ∘L B) ∘ f, A ∘ k, ((A ∘L B).analyticAt _).comp ha, ?_, ?_, ?_⟩
  · intro x hx
    rw [((A ∘L B).hasFDerivAt.comp _ ha.differentiableAt.hasFDerivAt).fderiv]
    exact congrArg Subtype.val (hL ⟨x, hx⟩)
  · have hk : ContDiffAt ℝ ⊤ k (1, 0) := contDiffAt_pi.mpr fun i =>
      (analytic_probe hy h.1 i).contDiffAt
    exact (A.analyticAt _).comp hk.analyticAt
  · intro Q t ht
    exact congrArg A (funext fun i => (read_probe hy h.1 Q ht i).symm)

end

/-!
## Analytic orbit sequences

For a rotation/shift parameter near the identity, form the two-sided
orbit by conjugating the rotation by powers of the closing rotation.
The observations depend analytically on this parameter, as a bounded
sequence. Recover analytic dependence of the entire sequence.
-/

local notation "Param" => (Mat × ℝ)
local notation "GroupParam" => (O3 × ℝ)

variable {y : E} {D : ℝ} {g : O3}

def conj (g : O3) (j : ℤ) (Q : O3) : O3 := (g ^ j)⁻¹ * Q * g ^ j

def param (p : GroupParam) : Param := (O3.op p.1, p.2)

theorem param_tendsto : Filter.Tendsto param (𝓝 (1, 0)) (𝓝 (1, 0)) :=
  ((O3.continuous_op.comp continuous_fst).prodMk continuous_snd).continuousAt

/-- Lift the parameter conjugation to a sequence of ambient parameters. -/
theorem conj_seq (g : O3) :
    ∃ L : Param →L[ℝ] (ℤ →ᵇ Param),
      ∀ p j, L (param p) j = param (conj g j p.1, p.2) := by
  let T (U : O3) : Mat →L[ℝ] Mat :=
    ((ContinuousLinearMap.mul ℝ Mat).flip (O3.op U)) ∘L
      (ContinuousLinearMap.mul ℝ Mat (O3.op U⁻¹))
  let S (j : ℤ) : Param →L[ℝ] Param :=
    (T (g ^ j)).prodMap 1
  have ht (U : O3) (A) : ‖T U A‖ ≤ ‖A‖ := by
    calc
      ‖T U A‖ ≤ ‖O3.op U⁻¹ * A‖ * ‖O3.op U‖ := norm_mul_le ..
      _ ≤ ‖A‖ := by
        rw [O3.norm_op, mul_one]
        simpa using norm_mul_le (O3.op U⁻¹) A
  have hs (j) : ‖S j‖ ≤ 1 := by
    refine (S j).opNorm_le_bound zero_le_one (fun p => ?_)
    rw [one_mul]
    show max ‖T _ p.1‖ ‖p.2‖ ≤ max ‖p.1‖ ‖p.2‖
    exact max_le_max (ht ..) le_rfl
  refine ⟨Sequences.family S zero_le_one hs, fun p j => ?_⟩
  show (O3.op (g^j)⁻¹ * O3.op p.1 * O3.op (g^j), p.2) = (O3.op (_ * _ * _), _)
  rw [map_mul, map_mul]

theorem lift_parameter {K : Param → E} (hk : AnalyticAt ℝ K (1, 0)) (g : O3) :
    ∃ w : Param → (ℤ →ᵇ E), AnalyticAt ℝ w (1, 0) ∧ w (1, 0) = 0 ∧
      ∀ᶠ p in 𝓝 (1, 0), ∀ j,
        w (param p) j = K (param (conj g j p.1, p.2)) - K (1, 0) := by
  obtain ⟨L, hl⟩ := conj_seq g
  have h0 (j : ℤ) : L (1, 0) j = (1, 0) := by
    simpa [conj, param] using hl (1, 0) j
  let u := fun p => L p - L (1, 0)
  have hu : AnalyticAt ℝ u (1, 0) := by
    have hc : AnalyticAt ℝ (fun _ : Param => L (1, 0)) (1, 0) := analyticAt_const
    have hh := (L.analyticAt _).sub hc
    exact hh
  have hz : u (1, 0) = 0 := sub_self (L (1, 0))
  obtain ⟨v, hv, _, he⟩ := substitution ℤ hk hk.differentiableAt.hasFDerivAt
  refine ⟨v ∘ u, hv.comp_of_eq hu hz, ?_, ?_⟩
  · ext j
    simp [hz, he.self_of_nhds j]
  · have ht : Filter.Tendsto u (𝓝 (1, 0)) (𝓝 0) := hz ▸ hu.continuousAt
    filter_upwards [param_tendsto.eventually (ht.eventually he)] with p hp j
    simpa only [Function.comp_apply, u, BoundedContinuousFunction.sub_apply, hl p,
      h0, add_sub_cancel] using hp j

variable [SpaceTheory] [FlowTheory]

theorem orbit_small (hy : IsReturning y) (g : O3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (1, 0), ∃ x : ℤ →ᵇ E, ‖x‖ < ε ∧ ∀ j, y + x j = orbitAt y g p j := by
  let f (p : GroupParam) := rotate p.1 (F p.2 y)
  have hf : Continuous f := by
    have hc := continuous_rotate.comp ((continuous_fst (X := O3)).prodMk
      (hy.continuous_F.comp continuous_snd))
    exact hc
  obtain ⟨r, hr, hr'⟩ := exists_between hε
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := (1, 0))) r hr
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun p hp => ?_⟩
  have hm (j) : ‖orbitAt y g p j - y‖ ≤ r := by
    have he : dist (conj g j p.1) 1 = dist p.1 1 := by
      calc
        _ = dist (conj g j p.1) (conj g j 1) := by simp [conj]
        _ = _ := by rw [conj, conj, dist_mul_right, dist_mul_left]
    have hd : dist (conj g j p.1, p.2) (1, 0) < δ := by
      simpa only [Prod.dist_eq, he] using hp
    have ht := (hb hd).le
    rw [show f (1, 0) = y by simp [f], dist_eq_norm] at ht
    exact ht
  exact ⟨ofNormedAddCommGroupDiscrete _ r hm,
    lt_of_le_of_lt ((norm_le hr.le).mpr hm) hr', fun j => add_sub_cancel _ _⟩

theorem orbit_analytic (hy : IsReturning y) (h : Returns y D g)
    (d : Split (monodromy y D g) .all) :
    ∃ a : Param → (ℤ →ᵇ E), AnalyticAt ℝ a (1, 0) ∧
      ∀ᶠ p : GroupParam in 𝓝 (1, 0), ∀ j,
        a (O3.op p.1, p.2) j = orbitAt y g p j := by
  obtain ⟨J, K, hj, hn, hk, hr⟩ := observations hy h d
  obtain ⟨w, hw, hz, he⟩ := lift_parameter hk g
  have hg := close_analytic (hy.regular _ h.1.le) g
  obtain ⟨b, hb, ht⟩ := recovery d hg hg.differentiableAt.hasFDerivAt (close_fix h) hj hn
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp ht
  have hconst : AnalyticAt ℝ (fun _ : Param => BoundedContinuousFunction.const ℤ y) (1, 0) :=
    analyticAt_const
  have ha := hconst.add (hb.comp_of_eq hw hz)
  refine ⟨_, ha, ?_⟩
  have hs : ∀ᶠ p : GroupParam in 𝓝 (1, 0), 0 ≤ p.2 + D :=
    (continuous_snd.add continuous_const).continuousAt.eventually
      (le_mem_nhds (show 0 < 0 + D by simpa using h.1))
  have hy0 : J y = K (1, 0) := by
    simpa using hr 1 0 (by simpa using h.1.le)
  filter_upwards [he, orbit_small hy g hδ, hs] with p hp small hps j
  obtain ⟨x, hx, hx'⟩ := small
  have hbx : b (w (param p)) = x := by
    refine hd (by simpa using hx) (fun i => ?_) _ (fun i => ?_)
    · rw [hx', hx', orbit_step hy h]
    · rw [hp, hx', hy0, orbitAt, hr _ _ hps]
      rfl
  show y + b (w (param p)) j = _
  rw [hbx, hx']

end Spectral

/-!
## Spectrum theory

Package the spectrum and orbit results.
-/

open Spectral

public theorem spectrumTheory [SpaceTheory] [FlowTheory] : SpectrumTheory where
  split {P} _ _ _ hy h k := (split_return (P.returning hy) h k).1
  count_finite {P} _ _ _ hy h k := (split_return (P.returning hy) h k).2.1
  count_eq := count_return
  rank {P} _ _ _ hy h k d :=
    ((split_return (P.returning hy) h k).2.2 d).2.trans (count_return hy h k)
  bijOn {P} _ _ _ _ hy h hs := transport_F (P.returning hy) h hs
  orbit_analytic {P} _ _ _ hy h := by
    obtain ⟨d⟩ := (split_return (P.returning hy) h .all).1
    exact Spectral.orbit_analytic (P.returning hy) h d

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

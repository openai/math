module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.ScopedNS

/-!
# Covariant calculus along curves

Proofs of the APIs in `Lor.Connector.Defs`, and the Gauss lemma in `Lor.Geo.Defs`.
See section introductions below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Connector

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set
open scoped ContDiff Matrix Topology Matrix.Norms.Elementwise
sb_fix_matrix
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-!
# Properties of covariant differentiation

Implements `ConnectAPI` (`Lor.Connector.Defs`). After elementary operations,
we prove covariance under isometries using the coordinate transformation
formula for Christoffels. Applying to a chart as the isometry lets us freely
change charts. As applications we derive the coordinate expression for the
horizontal spray and compute the derivative of energy.
-/

section Connect
open SmoothBranching.Extensions

variable {m n : ℕ} {M N : Mfd n} {g : M → Mat n n} {k : N → Mat n n}
  {c d : ℝ → M} {v z : ℝ → V n} {u u' w w' : V n}
  {s s' : Set ℝ} {t : ℝ} {e : OpenPartialHomeomorph M (V n)}

/-! ## Elementary properties -/

lemma mono_of_mem_nhdsWithin
    (h : M.HasCovWithinAt g c v u w s t) (hs : s ∈ 𝓝[s'] t) :
    M.HasCovWithinAt g c v u w s' t :=
  ⟨h.hasVel.mono_of_mem_nhdsWithin hs, h.hasDeriv.mono_of_mem_nhdsWithin hs⟩

lemma congr_of_eventuallyEq (h : M.HasCovWithinAt g c v u w s t)
    (hc : d =ᶠ[𝓝[s] t] c) (hv : z =ᶠ[𝓝[s] t] v)
    (hc' : d t = c t) (hv' : z t = v t) :
    M.HasCovWithinAt g d z u w s t := by
  refine ⟨h.hasVel.congr_of_eventuallyEq hc hc', ?_⟩
  rw [hc', hv']
  apply h.hasDeriv.congr_of_eventuallyEq
  · filter_upwards [hc, hv] with r hcr hvr
    rw [hcr, hvr]
  · rw [hc', hv']

lemma congr_metric {g' : M → Mat n n}
    (h : M.HasCovWithinAt g c v u w s t) (hg : g =ᶠ[𝓝 (c t)] g') :
    M.HasCovWithinAt g' c v u w s t := by
  refine ⟨h.hasVel, ?_⟩
  rw [Mfd.pchrist, ← Coord.christApply_congr (M.inChart_congr hg (M.mem _))]
  exact h.hasDeriv

lemma hasCov_zero (g : M → Mat n n) (h : HasVelWithinAt M c u s t) :
    M.HasCovWithinAt g c (fun _ => 0) u 0 s t := by
  refine ⟨h, ?_⟩
  simp only [Matrix.mulVec_zero, Mfd.pchrist, Coord.christApply_zero_right, sub_zero]
  exact hasDerivWithinAt_const _ _ _

lemma unique
    (h : M.HasCovWithinAt g c v u w s t) (h' : M.HasCovWithinAt g c v u' w' s t)
    (hs : UniqueDiffWithinAt ℝ s t) :
    u = u' ∧ w = w' := by
  obtain rfl := h.hasVel.unique hs h'.hasVel
  exact ⟨rfl, sub_left_inj.mp (hs.eq_deriv s h.hasDeriv h'.hasDeriv)⟩

lemma comp {f : ℝ → ℝ} {a : ℝ}
    (h : M.HasCovWithinAt g c v u w s' (f t))
    (hf : HasDerivWithinAt f a s t) (hm : MapsTo f s s') :
    M.HasCovWithinAt g (c ∘ f) (v ∘ f) (a • u) (a • w) s t := by
  refine ⟨h.hasVel.scomp t hf hm, ?_⟩
  rw [Mfd.pchrist, Coord.christApply_smul_left, ← smul_sub]
  exact h.hasDeriv.scomp t hf hm

lemma add
    (h : M.HasCovWithinAt g c v u w s t)
    (h' : M.HasCovWithinAt g c z u w' s t) :
    M.HasCovWithinAt g c (fun r => v r + z r) u (w + w') s t := by
  refine ⟨h.hasVel, ?_⟩
  simp only [Matrix.mulVec_add, Mfd.pchrist, Coord.christApply_add_right]
  rw [add_sub_add_comm]
  exact h.hasDeriv.add h'.hasDeriv

lemma smul (h : M.HasCovWithinAt g c v u w s t)
    {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivWithinAt f a s t) :
    M.HasCovWithinAt g c (fun r => f r • v r) u (a • v t + f t • w) s t := by
  refine ⟨h.hasVel, ?_⟩
  simp only [Matrix.mulVec_smul, Mfd.pchrist, Coord.christApply_smul_right]
  rw [add_sub_assoc, ← smul_sub, add_comm]
  simpa only [jac_chart, Matrix.one_mulVec] using! hf.smul h.hasDeriv

lemma eq_covAlong (h : M.HasCovAt g c v u w t) :
    M.covAlong g c v t = w := by
  rw [Mfd.covAlong, (hasDerivWithinAt_univ.mp h.hasDeriv).deriv,
    HasVelAt.vel h.hasVel, sub_add_cancel]

/-! ## Metric compatibility -/

lemma deriv_mulVec {A : ℝ → Mat n n} {A' : Mat n n}
    (hA : HasDerivWithinAt A A' s t) (hv : HasDerivWithinAt v w s t) :
    HasDerivWithinAt (fun r => A r *ᵥ v r) (A t *ᵥ w + A' *ᵥ v t) s t :=
  ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := mulVecB) hA hv

lemma deriv_bil {A : ℝ → Mat n n} {A' : Mat n n}
    (hA : HasDerivWithinAt A A' s t) (hv : HasDerivWithinAt v w s t)
    (hz : HasDerivWithinAt z w' s t) :
    HasDerivWithinAt (fun r => bil (A r) (v r) (z r))
      (bil (A t) (v t) w' + bil A' (v t) (z t) + bil (A t) w (z t)) s t := by
  unfold bil
  rw [← dotProduct_add]
  exact ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := dotProductB) hv
    (deriv_mulVec hA hz)

lemma hasDeriv_bil [CurvatureAPI]
    (h : M.HasCovWithinAt g c v u w s t)
    (h' : M.HasCovWithinAt g c z u w' s t)
    (hg : M.IsMetricAt 1 g (c t)) :
    HasDerivWithinAt (fun r => bil (g (c r)) (v r) (z r))
      (bil (g (c t)) w (z t) + bil (g (c t)) (v t) w') s t := by
  have hc := hasVelWithinAt_iff_chart.mp h.hasVel
  have hg' := (hg.coord.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  have hbil := deriv_bil (hg'.comp_hasDerivWithinAt t hc.2) h.hasDeriv h'.hasDeriv
  refine (hbil.congr_deriv ?_).congr_of_eventuallyEq ?_ ?_
  · rw [hg.coord.bil_fderiv, jac_chart, Matrix.one_mulVec, Matrix.one_mulVec,
      bil_sub_left, bil_sub_right]
    simp only [Function.comp_apply, Mfd.inChart_center, Mfd.pchrist]
    abel
  · filter_upwards [hc.1 ((M.chart (c t)).open_source.mem_nhds (M.mem _))] with r hr
    exact (Mfd.bil_inChart (M.isChart _) hr g _ _).symm
  · exact (Mfd.bil_inChart (M.isChart _) (M.mem _) g _ _).symm

/-! ## Naturality -/

lemma chart_jac {f : M → N} {x p : M} {q : N}
    (hf : CdAt M N 1 f x) (hp : x ∈ (M.chart p).source)
    (hq : f x ∈ (N.chart q).source) :
    jac N (flat n) (N.chart q) (f x) * jac M N f x =
      jacmat (inCharts M N f p q) (M.chart p x) * jac M (flat n) (M.chart p) x := by
  have h : CdAt (flat n) (flat n) 1 (inCharts M N f p q) (M.chart p x) :=
    cdAt_flat_iff.mpr (hf.contDiffAt hp hq)
  rw [jacmat_eq_jac, ← jac_comp x ((N.isChart q).cdAt hq) hf,
    ← jac_comp x h ((M.isChart p).cdAt hp)]
  apply jac_congr
  filter_upwards [(M.chart p).open_source.mem_nhds hp] with y hy
  simp only [Function.comp_apply, inCharts, (M.chart p).left_inv hy]

lemma map [CurvatureAPI] (h : M.HasCovWithinAt g c v u w s t)
    {f : M → N} (hf : CdAt M N 2 f (c t)) (hd : (jac M N f (c t)).det ≠ 0)
    (hk : N.IsMetricAt 1 k (f (c t))) (he : g =ᶠ[𝓝 (c t)] M.pullback N f k) :
    N.HasCovWithinAt k (f ∘ c) (fun r => jac M N f (c r) *ᵥ v r)
      (jac M N f (c t) *ᵥ u) (jac M N f (c t) *ᵥ w) s t := by
  have hf₁ := hf.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  refine ⟨(hf₁.hasJacAt le_rfl).comp_hasVelWithinAt t h.hasVel, ?_⟩
  -- Differentiate in the preferred pair of charts.
  let e := M.chart (c t)
  let d := N.chart (f (c t))
  have hx : c t ∈ e.source := M.mem _
  have hy : f (c t) ∈ d.source := N.mem _
  let F := inCharts M N f (c t) (f (c t))
  have hF : ContDiffAt ℝ 2 F (e (c t)) := hf.contDiffAt hx hy
  have hp : F (e (c t)) = d (f (c t)) :=
    congrArg (fun y => d (f y)) (e.left_inv hx)
  have hj : jacmat F (e (c t)) = jac M N f (c t) := by
    rw [jacmat_eq_jac]
    rfl
  have hc := hasVelWithinAt_iff_chart.mp h.hasVel
  have hj' := ((hF.jacmat (r := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hv := deriv_mulVec (hj'.comp_hasDerivWithinAt t hc.2) h.hasDeriv
  refine (hv.congr_deriv ?_).congr_of_eventuallyEq ?_ ?_
  · have hk' : Coord.IsMetricAt 1 (N.inChart k d) (F (e (c t))) := hp.symm ▸ hk.coord
    have he' := Coord.christApply_congr
      ((M.inChart_congr he hx).trans (Mfd.inChart_pullback hf₁ hx hy k))
    have hs := hk'.christApply_pullback hF (by rwa [hj]) u (v t)
    simp only [Function.comp_apply]
    rw [Matrix.mulVec_sub, Mfd.pchrist, he', jac_chart, Matrix.one_mulVec, hs, hj, hp,
      ← sub_sub, sub_add_cancel]
    rfl
  · filter_upwards [hc.1.eventually (hf₁.eventually M.reg_one N.reg_one (by decide)),
      hc.1 (e.open_source.mem_nhds hx), hc.1 (hf.continuousAt (d.open_source.mem_nhds hy))]
        with r hfr hxr hyr
    simp only [Function.comp_apply]
    rw [Matrix.mulVec_mulVec, chart_jac hfr hxr hyr, ← Matrix.mulVec_mulVec]
  · simp only [Function.comp_apply, jac_chart, Matrix.one_mulVec]
    rw [hj]

lemma hasCov_flat_iff {g : V n → Mat n n} {c : ℝ → V n} :
    (flat n).HasCovWithinAt g c v u w s t ↔
      HasDerivWithinAt c u s t ∧
      HasDerivWithinAt v (w - Coord.christApply g (c t) u (v t)) s t := by
  have hj (x : V n) : jac (flat n) (flat n) ((flat n).chart (c t)) x = 1 := jac_id
  rw [← hasVelWithinAt_flat_iff]
  constructor
  · rintro ⟨hc, h⟩
    simp only [Mfd.pchrist, Mfd.inChart_flat g (c t), hj, Matrix.one_mulVec] at h
    exact ⟨hc, h⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    simp only [Mfd.pchrist, Mfd.inChart_flat g (c t), hj, Matrix.one_mulVec]
    exact h

lemma hasCov_chart_iff [CurvatureAPI]
    (hg : M.IsMetricAt 1 g (c t)) (he : IsChart M 2 e)
    (ht : c t ∈ e.source) :
    M.HasCovWithinAt g c v u w s t ↔
    ContinuousWithinAt c s t ∧
    (flat n).HasCovWithinAt (M.inChart g e) (e ∘ c)
      (fun r => jac M (flat n) e (c r) *ᵥ v r)
      (jac M (flat n) e (c t) *ᵥ u) (jac M (flat n) e (c t) *ᵥ w) s t := by
  have he₁ := he.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  constructor
  · intro h
    exact ⟨h.hasVel.continuousWithinAt, map h (he.cdAt ht) (he₁.det_jac_ne ht)
      (Mfd.isMetricAt_flat_iff.mpr (hg.inChart he ht))
      (Mfd.eventuallyEq_pullback_inChart he₁ ht g).symm⟩
  · rintro ⟨hc, h⟩
    have hd : (jac (flat n) M e.symm (e (c t))).det ≠ 0 := by
      refine left_ne_zero_of_mul (b := (jac M (flat n) e (c t)).det) ?_
      rw [← Matrix.det_mul, he₁.jac_left_inv ht, Matrix.det_one]
      exact one_ne_zero
    have hg' : M.IsMetricAt 1 g (e.symm (e (c t))) := by rwa [e.left_inv ht]
    have h' := map h (he.symm_cdAt (e.map_source ht)) hd hg' (EventuallyEq.refl _ _)
    simp only [Function.comp_apply, Matrix.mulVec_mulVec, he₁.jac_left_inv ht,
      Matrix.one_mulVec] at h'
    have hv (r) (hr : c r ∈ e.source) :
        v r = (jac (flat n) M e.symm (e (c r)) * jac M (flat n) e (c r)) *ᵥ v r := by
      rw [he₁.jac_left_inv hr, Matrix.one_mulVec]
    have hn : ∀ᶠ r in 𝓝[s] t, c r ∈ e.source := hc (e.open_source.mem_nhds ht)
    exact congr_of_eventuallyEq h'
      (hn.mono fun _ hr => (e.left_inv hr).symm) (hn.mono hv)
      (e.left_inv ht).symm (hv _ ht)

/-! ## Tangent-bundle bridge -/

lemma deriv_vprod_iff :
    HasDerivWithinAt (fun r => vprod n n (v r, z r)) (vprod n n (u, w)) s t ↔
    HasDerivWithinAt v u s t ∧ HasDerivWithinAt z w s t := by
  constructor
  · intro h
    have h' : HasDerivWithinAt (fun r => (v r, z r)) (u, w) s t := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply] using!
        (vprod n n).symm.hasFDerivAt.comp_hasDerivWithinAt t h
    exact ⟨(ContinuousLinearMap.fst ℝ (V n) (V n)).hasFDerivAt.comp_hasDerivWithinAt t h',
      (ContinuousLinearMap.snd ℝ (V n) (V n)).hasFDerivAt.comp_hasDerivWithinAt t h'⟩
  · rintro ⟨hv, hz⟩
    exact (vprod n n).hasFDerivAt.comp_hasDerivWithinAt t (hv.prodMk hz)

lemma hasCov_iff_hasVel (hr : Reg M 2) :
    M.HasCovWithinAt g c v u w s t ↔
    HasVelWithinAt (M.TM hr) (fun r => ⟨c r, v r⟩)
      (M.liftConn g ⟨c t, v t⟩ u w) s t := by
  rw [hasVelWithinAt_iff_chart]
  constructor
  · intro h
    have hc := hasVelWithinAt_iff_chart.mp h.hasVel
    refine ⟨?_, deriv_vprod_iff.mpr ⟨hc.2, h.hasDeriv⟩⟩
    exact (Tangent.tendsto_iff (c t) (M.mem _)).mpr ⟨hc.1, h.hasDeriv.continuousWithinAt⟩
  · rintro ⟨hc, hd⟩
    obtain ⟨hc', hv⟩ := deriv_vprod_iff.mp hd
    exact ⟨hasVelWithinAt_iff_chart.mpr
      ⟨Tangent.continuous_base.continuousAt.comp_continuousWithinAt hc, hc'⟩, hv⟩

variable {hr : Reg M 2}

lemma of_hasVelAt {f : ℝ → Tangent M} {a : V (n + n)}
    (h : HasVelAt (M.TM hr) f a t) (g : M → Mat n n) :
    M.HasCovAt g (fun r => (f r).base) (fun r => (f r).vec)
      ((vprod n n).symm a).1 (M.connect g (f t) a) t := by
  apply (hasCov_iff_hasVel hr).mpr
  rw [show (Tangent.mk (f t).base (f t).vec) = f t from rfl, Mfd.liftConn_connect]
  exact h

lemma hasCovAt
    (h : CdAt line (M.TM hr) 1 (fun r => ⟨c r, v r⟩) t)
    (g : M → Mat n n) :
    M.HasCovAt g c v (vel M c t) (M.covAlong g c v t) t := by
  have hc : M.HasCovAt g c v _ _ t := of_hasVelAt (h.hasVelAt le_rfl) g
  rw [eq_covAlong hc, HasVelAt.vel hc.hasVel]
  exact hc

lemma jac_chart_horizontal [CurvatureAPI] {p q : Tangent M}
    (hg : M.IsMetricAt 1 g p.base) (hp : p ∈ ((M.TM hr).chart q).source) :
    let z := (vprod n n).symm ((M.TM hr).chart q p)
    jac (M.TM hr) (flat (n + n)) ((M.TM hr).chart q) p *ᵥ M.horizontal g p p.vec =
      vprod n n (z.2, -Coord.christApply (M.inChart g (M.chart q.base)) z.1 z.2 z.2) := by
  -- Realize the horizontal vector as the velocity of a curve in TM.
  obtain ⟨f, rfl, hf⟩ :=
    exists_hasVelAt (M := M.TM hr) 0 p (M.horizontal g p p.vec)
  have hc : M.HasCovAt g (fun r => (f r).base) (fun r => (f r).vec) (f 0).vec 0 0 :=
    (hasCov_iff_hasVel hr).mpr hf
  have he := hr.isChart q.base
  have hcoord := hasCov_flat_iff.mp (((hasCov_chart_iff hg he hp).mp hc).2)
  rw [Matrix.mulVec_zero, zero_sub] at hcoord
  have hd := hf.chart ((M.TM hr).isChart q) hp
  -- The two descriptions of its chart-velocity must agree.
  have hz : (vprod n n).symm ((M.TM hr).chart q (f 0)) =
      (M.chart q.base (f 0).base,
        jac M (flat n) (M.chart q.base) (f 0).base *ᵥ (f 0).vec) :=
    (vprod n n).symm_apply_apply _
  rw [hz]
  exact hd.unique (hasDerivWithinAt_univ.mp (deriv_vprod_iff.mpr hcoord))

/-! ## Acceleration on open domains -/

lemma eventually_chart_vel (h : CdAt line M 2 c t)
    (he : IsChart M 1 e) (ht : c t ∈ e.source) :
    (fun r => jac M (flat n) e (c r) *ᵥ vel M c r) =ᶠ[𝓝 t] deriv (e ∘ c) := by
  have h₁ := h.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  filter_upwards [h₁.eventually line.reg_one M.reg_one (by decide),
    h.continuousAt (e.open_source.mem_nhds ht)] with r hr her
  exact ((hr.hasVelAt le_rfl).chart he her).deriv.symm

lemma hasCovAt_accel (h : CdAt line M 2 c t) (g : M → Mat n n) :
    M.HasCovAt g c (vel M c) (vel M c t) (M.accel g c t) t := by
  refine ⟨h.hasVelAt (by decide), hasDerivWithinAt_univ.mpr ?_⟩
  rw [Mfd.accel, Mfd.covAlong, add_sub_cancel_right]
  have hc : ContDiffAt ℝ 2 (M.chart (c t) ∘ c) t :=
    (cdAt_iff_contDiffAt line (flat n)).mp (h.chart (M.mem _))
  have hd : ContDiffAt ℝ 1 (deriv (M.chart (c t) ∘ c)) t :=
    (hc.fderiv_right le_rfl).clm_apply contDiffAt_const
  have hd' := hd.congr_of_eventuallyEq (eventually_chart_vel h (M.isChart _) (M.mem _))
  exact (hd'.differentiableAt one_ne_zero).hasDerivAt

lemma accel_chart [CurvatureAPI]
    (h : CdAt line M 2 c t) (hg : M.IsMetricAt 1 g (c t))
    (he : IsChart M 2 e) (ht : c t ∈ e.source) :
    jac M (flat n) e (c t) *ᵥ M.accel g c t =
      deriv (deriv (e ∘ c)) t +
        Coord.christApply (M.inChart g e) (e (c t)) (deriv (e ∘ c) t) (deriv (e ∘ c) t) := by
  have hc := ((hasCov_chart_iff hg he ht).mp (hasCovAt_accel h g)).2
  have hd := hasDerivWithinAt_univ.mp (hasCov_flat_iff.mp hc).2
  have heq := eventually_chart_vel h (he.of_le (by decide)) ht
  rw [← heq.deriv_eq, hd.deriv, ← heq.eq_of_nhds, Function.comp_apply, sub_add_cancel]

/-! ## Metric pairings and energy -/

lemma cdAt_bil
    {N : Mfd m} {f : N → M} {v w : N → V n} {x : N} {k : ℕ∞ω}
    (hg : M.IsMetricAt k g (f x))
    (hv : CdAt N (M.TM hr) k (fun y => ⟨f y, v y⟩) x)
    (hw : CdAt N (M.TM hr) k (fun y => ⟨f y, w y⟩) x) :
    CdAt N line k (fun y => bil (g (f y)) (v y) (w y)) x := by
  let e := M.chart (f x)
  have hx : f x ∈ e.source := M.mem _
  have hf : CdAt N M k f x := hv.tangentBase
  have h := (hf.chart hx).prodMk ((hv.tangentCoord hx).prodMk (hw.tangentCoord hx))
  have h' (a b : V n) : CdAt (flat n ×ᵐ flat n ×ᵐ flat n) line k
      (fun p => bil (M.inChart g e p.1) p.2.1 p.2.2) (e (f x), a, b) := by
    rw [cdAt_iff_contDiffAt]
    have hc := hg.coord.contDiffAt.comp (f := Prod.fst) (e (f x), a, b) contDiffAt_id.fst
    exact contDiffAt_id.snd.fst.dotProduct (hc.matrix_mulVec contDiffAt_id.snd.snd)
  refine ((h' _ _).comp x h).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt (e.open_source.mem_nhds hx)] with y hy
  exact (Mfd.bil_inChart (M.isChart _) hy g _ _).symm

lemma cdAt_half_normSq {p : Tangent M} {k : ℕ∞ω}
    (hg : M.IsMetricAt k g p.base) (hr : Reg M 2) :
    CdAt (M.TM hr) line k (fun q => bil (g q.base) q.vec q.vec / 2) p := by
  -- Test in all charts (not assuming a C^k atlas).
  rw [cdAt_iff_contDiffAt_chart]
  intro q hp
  let e := M.chart q.base
  let z := (vprod n n).symm
  let x := (M.TM hr).chart q p
  have hz : ContDiffAt ℝ k z x := z.contDiff.contDiffAt
  have hx : (z x).1 = e p.base := congrArg Prod.fst ((vprod n n).symm_apply_apply _)
  have hg' : ContDiffAt ℝ k (M.inChart g e) (z x).1 :=
    hx.symm ▸ hg.tensorAt q.base hp
  have hbil : ContDiffAt ℝ k
      (fun y => bil (M.inChart g e (z y).1) (z y).2 (z y).2 / 2) x :=
    (hz.snd.dotProduct ((hg'.comp x hz.fst).matrix_mulVec hz.snd)).div_const _
  refine hbil.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact congrArg (· / 2) ((flat n).bil_pullback M e.symm g (z y).1 (z y).2 (z y).2).symm

lemma jac_half_normSq [CurvatureAPI] {p : Tangent M}
    (hg : M.IsMetricAt 1 g p.base) (hr : Reg M 2) (a : V (n + n)) :
    (jac (M.TM hr) line (fun q => bil (g q.base) q.vec q.vec / 2) p *ᵥ a) 0 =
      bil (g p.base) p.vec (M.connect g p a) := by
  obtain ⟨f, rfl, hf⟩ := exists_hasVelAt (M := M.TM hr) 0 p a
  have hd := hasVelAt_line_iff.mp
    (((cdAt_half_normSq hg hr).hasJacAt le_rfl).comp_hasVelAt 0 hf)
  have hc := of_hasVelAt hf g
  have hb := hasDerivWithinAt_univ.mp (hasDeriv_bil hc hc hg)
  rw [hd.unique (hb.div_const 2), bil_comm hg.isSymm (M.connect g _ a), add_self_div_two]

/-! ## Assembly -/

public theorem makeConnectAPI [CurvatureAPI] : ConnectAPI where
  mono_of_mem_nhdsWithin := mono_of_mem_nhdsWithin
  congr_of_eventuallyEq := congr_of_eventuallyEq
  congr_metric := congr_metric
  hasCov_zero g := hasCov_zero g
  unique := unique
  comp := comp
  add := add
  smul := smul
  hasDeriv_bil := hasDeriv_bil
  map := map
  hasCov_flat_iff := hasCov_flat_iff
  hasCov_chart_iff := hasCov_chart_iff
  hasCov_iff_hasVel := hasCov_iff_hasVel
  jac_chart_horizontal := jac_chart_horizontal
  eq_covAlong := eq_covAlong
  hasCovAt := hasCovAt
  hasCovAt_accel := hasCovAt_accel
  accel_chart := accel_chart
  cdAt_bil := cdAt_bil
  cdAt_half_normSq := cdAt_half_normSq
  jac_half_normSq := jac_half_normSq

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Connector.makeConnectAPI

end Connect

/-!
# Parallel transport

Parallel fields along curves, implementing `ParallelAPI` of
`Lor.Connector.Defs`.

First we prove a general gluing lemma adapted to transport on an interval.
Locally in a chart, existence of parallel fields along a given curve, with
arbitrary initial vector at an arbitrary point, follows by solving a linear
ODE in coordinates. For gluing we also need uniqueness—but where we have
existence, we have enough parallel fields to test against the field of interest;
these pairings are constant, which gives uniqueness. This gives existence and
uniqueness on the whole interval. We also prove higher regularity by bootstrap.
-/

section Parallel

/-!
## Interval gluing

A local solution predicate admits global solutions along an interval,
if every IVP is solvable on small intervals and we have uniqueness on
intervals where every IVP is solvable.
-/

variable {X : Type*}

def Solvable (Sol : (ℝ → X) → Set ℝ → Prop) (U : Set ℝ) : Prop :=
  ∀ t ∈ U, ∀ x : X, ∃ f, Sol f U ∧ f t = x

structure Good (Sol : (ℝ → X) → Set ℝ → Prop) (I U : Set ℝ) : Prop where
  sub : U ⊆ I
  nhds : ∀ {t}, t ∈ U → U ∈ 𝓝[I] t
  conn : IsPreconnected U
  sol : Solvable Sol U

lemma interval_solvable (Sol : (ℝ → X) → Set ℝ → Prop) {I : Set ℝ}
    (hmono : ∀ {U V f}, Sol f U → V ⊆ U → Sol f V)
    (hcongr : ∀ {U f g}, Sol f U → EqOn g f U → Sol g U)
    (hlocal : ∀ {U f}, (∀ t ∈ U, ∃ V ∈ 𝓝[U] t, Sol f V) → Sol f U)
    (hI : IsPreconnected I)
    (hex : ∀ t ∈ I, ∃ U, Good Sol I U ∧ t ∈ U)
    (huniq : ∀ {U}, U ⊆ I → IsPreconnected U → Solvable Sol U →
      ∀ {f g t}, Sol f U → Sol g U → t ∈ U → f t = g t → EqOn f g U) :
    Solvable Sol I := by
  have restrict {U V} (hs : Solvable Sol U) (hsu : V ⊆ U) : Solvable Sol V := by
    intro t ht x
    obtain ⟨f, hf, rfl⟩ := hs t (hsu ht) x
    exact ⟨f, hmono hf hsu, rfl⟩

  -- Union of good intervals through s is good.
  let star (s : ℝ) := {t | ∃ U, Good Sol I U ∧ s ∈ U ∧ t ∈ U}
  have hstar (s : ℝ) : Good Sol I (star s) := by
    have hsub : star s ⊆ I := by
      rintro t ⟨U, hU, -, ht⟩
      exact hU.sub ht
    refine ⟨hsub, ?_, ?_, ?_⟩
    · rintro t ⟨U, hU, hs, ht⟩
      exact mem_of_superset (hU.nhds ht) fun _ h => ⟨U, hU, hs, h⟩
    · refine (ordConnected_of_uIcc_subset_left (x := s) ?_).isPreconnected
      rintro t ⟨U, hU, hs, ht⟩ y hy
      exact ⟨U, hU, hs, hU.conn.ordConnected.uIcc_subset hs ht hy⟩
    rintro t₀ ⟨U₀, hU₀, hs₀, ht₀⟩ x
    obtain ⟨f₀, hf₀, rfl⟩ := hU₀.sol t₀ ht₀ x
    -- Solutions through f₀(s) agree on overlaps by uniqueness on intersections.
    have point (t : ℝ) : ∃ y, ∀ U, Good Sol I U → s ∈ U → t ∈ U →
        ∀ f, Sol f U → f s = f₀ s → y = f t := by
      by_cases ht : t ∈ star s
      · obtain ⟨U, hU, hsU, htU⟩ := ht
        obtain ⟨f, hf, hfs⟩ := hU.sol s hsU (f₀ s)
        refine ⟨f t, ?_⟩
        intro V hV hsV htV g hg hgs
        exact huniq (U := U ∩ V) (inter_subset_left.trans hU.sub)
          (hU.conn.convex.inter hV.conn.convex).isPreconnected
          (restrict hU.sol inter_subset_left)
          (hmono hf inter_subset_left) (hmono hg inter_subset_right)
          ⟨hsU, hsV⟩ (hfs.trans hgs.symm) ⟨htU, htV⟩
      · exact ⟨f₀ t, fun U hU hs htU => (ht ⟨U, hU, hs, htU⟩).elim⟩
    choose f hf using point
    refine ⟨f, hlocal ?_, hf t₀ U₀ hU₀ hs₀ ht₀ f₀ hf₀ rfl⟩
    rintro t ⟨U, hU, hs, ht⟩
    obtain ⟨g, hg, hgs⟩ := hU.sol s hs (f₀ s)
    exact ⟨U, nhdsWithin_mono t hsub (hU.nhds ht),
      hcongr hg fun y hy => hf y U hU hs hy g hg hgs⟩

  intro s hs
  have hsub : I ⊆ star s := by
    intro t ht
    refine hI.induction₂' (fun a b => b ∈ star a) ?_ ?_ hs ht
    · intro a ha
      obtain ⟨V, hV, haV⟩ := hex a ha
      filter_upwards [hV.nhds haV] with b hb
      exact ⟨⟨V, hV, haV, hb⟩, ⟨V, hV, hb, haV⟩⟩
    · rintro a b c - - - ⟨U, hU, ha, hb⟩ hc
      exact ⟨star b, hstar b, ⟨U, hU, hb, ha⟩, hc⟩
  exact restrict (hstar s).sol hsub s hs

/-! ## Uniqueness via pairings -/

variable {n : ℕ} {M : Mfd n} {g : M → Mat n n} {c : ℝ → M}
  {s : Set ℝ} {v w : ℝ → V n} {a b t : ℝ}

lemma uniqueDiff (hs : IsPreconnected s) (hn : s.Nontrivial) :
    UniqueDiffOn ℝ s := by
  intro t ht
  obtain ⟨x, hx, h⟩ := hn.exists_ne t
  exact (uniqueDiffOn_uIcc h t right_mem_uIcc).mono (hs.ordConnected.uIcc_subset hx ht)

lemma bil_eq [ConnectAPI]
    (hv : M.ParallelOn g c v s) (hw : M.ParallelOn g c w s)
    (hg : ∀ t ∈ s, M.IsMetricAt 1 g (c t))
    (hs : IsPreconnected s) (ha : a ∈ s) (hb : b ∈ s) :
    bil (g (c a)) (v a) (w a) = bil (g (c b)) (v b) (w b) := by
  rcases s.subsingleton_or_nontrivial with hn | hn
  · rw [hn ha hb]
  have hd (t) (ht : t ∈ s) :
      HasDerivWithinAt (fun r => bil (g (c r)) (v r) (w r)) 0 s t := by
    obtain ⟨u, huv⟩ := hv t ht
    obtain ⟨u', huw⟩ := hw t ht
    obtain rfl := huv.hasVel.unique (uniqueDiff hs hn t ht) huw.hasVel
    simpa only [bil_zero_left, bil_zero_right, zero_add] using huv.hasDeriv_bil huw (hg t ht)
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using
    hs.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => 0) hd (fun _ _ => norm_zero.le) hb ha

lemma unique_of_solvable [ConnectAPI]
    (hv : M.ParallelOn g c v s) (hw : M.ParallelOn g c w s)
    (hg : ∀ t ∈ s, M.IsMetricAt 1 g (c t)) (hs : IsPreconnected s)
    (hex : Solvable (M.ParallelOn g c) s) (ha : a ∈ s) (he : v a = w a) :
    EqOn v w s := by
  intro b hb
  apply ext_bil_left (hg b hb).det_ne
  intro x
  obtain ⟨z, hz, rfl⟩ := hex b hb x
  rw [bil_eq hv hz hg hs hb ha, he, bil_eq hw hz hg hs ha hb]

/-! ## Existence -/

section
variable [ConnectAPI]

lemma flat_solvable {g : V n → Mat n n} {c : ℝ → V n}
    (hg : ∀ t ∈ s, Coord.IsMetricAt 1 g (c t))
    (hc : ContDiffOn ℝ 1 c s) (hs : IsPreconnected s) :
    Solvable ((flat n).ParallelOn g c) s := by
  let u := derivWithin c s
  let A (t) : V n →L[ℝ] V n := -(IsLinearMap.mk'
    (Coord.christApply g (c t) (u t)) Coord.christApply_linear2).toContinuousLinearMap
  have hA : ContinuousOn A s := by
    rcases s.subsingleton_or_nontrivial with hn | hn
    · exact hn.continuousOn A
    have hu : ContDiffOn ℝ 0 u s :=
      contDiffOn_zero.mpr (hc.continuousOn_derivWithin (uniqueDiff hs hn) le_rfl)
    rw [continuousOn_clm_apply]
    intro v t ht
    exact ((hg t ht).christApply_contDiffWithinAt (by decide)
      ((hc t ht).of_le (show (0 : ℕ∞ω) ≤ 1 by decide)) (hu t ht)
      (contDiffWithinAt_const (c := v))).continuousWithinAt.neg
  intro a ha v₀
  obtain ⟨v, rfl, hv⟩ := exists_homogeneous_ode hs hA ha v₀
  refine ⟨v, ?_, rfl⟩
  intro t ht
  refine ⟨u t, Mfd.hasCov_flat_iff.mpr ⟨(hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt,
    ?_⟩⟩
  rw [zero_sub]
  exact hv t ht

lemma chart_solvable {e : OpenPartialHomeomorph M (V n)}
    (he : IsChart M 2 e) (hm : MapsTo c s e.source)
    (hg : ∀ t ∈ s, M.IsMetricAt 1 g (c t))
    (hc : CdOn line M 1 c s) (hs : IsPreconnected s) :
    Solvable (M.ParallelOn g c) s := by
  have he₁ := he.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have hc' : ContDiffOn ℝ 1 (e ∘ c) s :=
    (cdOn_iff_contDiffOn line (flat n)).mp (he₁.cdOn.comp hc hm)
  intro a ha v₀
  let A (t) := jac (flat n) M e.symm (e (c t))
  obtain ⟨v, hv, hva⟩ := flat_solvable
    (fun t ht => (hg t ht).inChart he (hm ht)) hc' hs a ha
    (jac M (flat n) e (c a) *ᵥ v₀)
  refine ⟨fun t => A t *ᵥ v t, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu⟩ := hv t ht
    have cancel (r) (hr : r ∈ s) (w) :
        jac M (flat n) e (c r) *ᵥ (A r *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, he₁.jac_right_inv (hm hr), Matrix.one_mulVec]
    refine ⟨A t *ᵥ u, (Mfd.hasCov_chart_iff (hg t ht) he (hm ht)).mpr
      ⟨hc.continuousOn t ht, ?_⟩⟩
    rw [cancel t ht, Matrix.mulVec_zero]
    exact hu.congr (fun _ _ => rfl) (fun r hr => cancel r hr _) ht
  · change A a *ᵥ v a = _
    rw [hva, Matrix.mulVec_mulVec, he₁.jac_left_inv (hm ha), Matrix.one_mulVec]

lemma solvable (hr : Reg M 2) (hg : ∀ t ∈ s, M.IsMetricAt 1 g (c t))
    (hc : CdOn line M 1 c s) (hs : IsPreconnected s) :
    Solvable (M.ParallelOn g c) s := by
  refine interval_solvable _ (fun h => h.mono) ?_ ?_ hs ?_ ?_
  · intro U f h hf he t ht
    obtain ⟨u, hu⟩ := hf t ht
    exact ⟨u, hu.congr (fun _ _ => rfl) he ht⟩
  · intro U f h t ht
    obtain ⟨V, hn, hf⟩ := h t ht
    obtain ⟨u, hu⟩ := hf t (mem_of_mem_nhdsWithin ht hn)
    exact ⟨u, hu.mono_of_mem_nhdsWithin hn⟩
  · intro t ht
    obtain ⟨r, hr', hm⟩ := Metric.mem_nhdsWithin_iff.mp
      (hc.continuousOn t ht ((M.chart (c t)).open_source.mem_nhds (M.mem _)))
    have hconn := ((convex_ball t r).inter hs.convex).isPreconnected
    have hsol := chart_solvable (hr.isChart _) hm (fun x hx => hg x hx.2)
      (hc.mono inter_subset_right) hconn
    refine ⟨_, ⟨inter_subset_right, ?_, hconn, hsol⟩, Metric.mem_ball_self hr', ht⟩
    exact fun {_} hx => inter_mem
      (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hx.1)) self_mem_nhdsWithin
  · intro U hsub hU hex v w a hv hw
    exact unique_of_solvable hv hw (fun t ht => hg t (hsub ht)) hU hex

/-! ## Regularity -/

lemma hasCov_par (hv : M.ParallelOn g c v s) (hs : s ∈ 𝓝 t) :
    M.HasCovAt g c v (vel M c t) 0 t := by
  obtain ⟨u, hu⟩ := hv t (mem_of_mem_nhds hs)
  have hu' := hu.hasCovAt hs
  rw [HasVelAt.vel hu'.hasVel]
  exact hu'

omit [ConnectAPI] in
lemma bootstrap {c : ℝ → V n} {g : V n → Mat n n} {k : ℕ∞ω}
    (hc : ContDiffAt ℝ k c t)
    (hg : Coord.IsMetricAt k g (c t))
    (hd : ∀ᶠ x in 𝓝 t, HasDerivAt v (-Coord.christApply g (c x) (deriv c x) (v x)) x)
    (hk : k ≤ ∞) :
    ContDiffAt ℝ k v t := by
  let L : V n ≃L[ℝ] (ℝ →L[ℝ] V n) := ContinuousLinearMap.toSpanSingletonCLE
  let v' (x) := -Coord.christApply g (c x) (deriv c x) (v x)
  obtain ⟨U, hU, hd⟩ : ∃ U ∈ 𝓝 t, ∀ x ∈ U, HasDerivAt v (v' x) x :=
    ⟨_, hd, fun _ h => h⟩
  have h (m : ℕ) (hm : (m : ℕ∞ω) ≤ k) : ContDiffAt ℝ m v t := by
    induction m with
    | zero =>
      exact contDiffAt_zero.mpr ⟨U, hU, fun x hx =>
        (hd x hx).continuousAt.continuousWithinAt⟩
    | succ m ih =>
      rw [Nat.cast_succ] at hm ⊢
      have hm' := le_self_add.trans hm
      have hc' : ContDiffAt ℝ m (deriv c) t := (hc.fderiv_right hm).clm_apply contDiffAt_const
      have hv' : ContDiffAt ℝ m v' t :=
        (hg.christApply_contDiffAt hm (hc.of_le hm') hc' (ih hm')).neg
      exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨L ∘ v',
        ⟨U, hU, fun x hx => (hd x hx).hasFDerivAt⟩,
        L.contDiff.contDiffAt.comp t hv'⟩
  induction k with
  | top => exact (not_le_of_gt (by decide) hk).elim
  | coe k =>
    induction k with
    | top => exact contDiffAt_infty.mpr fun m => h m (WithTop.coe_le_coe.mpr le_top)
    | coe m => exact h m le_rfl

lemma cdAt_par {k : ℕ∞ω}
    (hv : M.ParallelOn g c v s)
    (hr : Reg M 2) (hg : ∀ t ∈ s, M.IsMetricAt k g (c t))
    (hc : CdAt line M k c t) (hs : s ∈ 𝓝 t)
    (hk : 1 ≤ k) (hk' : k ≤ ∞) :
    CdAt line (M.TM hr) k (fun r => ⟨c r, v r⟩) t := by
  refine cdAt_tangent_iff.mpr ⟨hc, ?_⟩
  intro p hp
  rw [cdAt_iff_contDiffAt]
  refine bootstrap ((cdAt_iff_contDiffAt line (flat n)).mp (hc.chart hp))
    ((hg t (mem_of_mem_nhds hs)).chart hp) ?_ hk'
  filter_upwards [eventually_eventually_nhds.mpr hs,
    hc.continuousAt ((M.chart p).open_source.mem_nhds hp)] with x hsx hx
  have hg' := (hg x (mem_of_mem_nhds hsx)).of_le hk
  have hd := ((Mfd.hasCov_chart_iff hg' (hr.isChart p) hx).mp (hasCov_par hv hsx)).2
  obtain ⟨hc', hv'⟩ := Mfd.hasCov_flat_iff.mp hd
  rw [Matrix.mulVec_zero, zero_sub, hasDerivWithinAt_univ] at hv'
  rw [(hasDerivWithinAt_univ.mp hc').deriv]
  exact hv'

end

/-! ## Assembly -/

public theorem makeParallelAPI [ConnectAPI] : ParallelAPI where
  exists_parallel hr hg hc hs ha := solvable hr hg hc hs _ ha
  unique hv hw hr hg hc hs := unique_of_solvable hv hw hg hs (solvable hr hg hc hs)
  bil_eq := bil_eq
  hasCovAt := hasCov_par
  cdAt := cdAt_par

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Connector.makeParallelAPI

end Parallel

/-!
# Two-parameter families and Gauss lemma

Implements `VariationAPI` (`Lor.Connector.Defs`)
and `GaussAPI` (`Lor.Geo.Defs`).

We prove the torsion identity, including at low regularity appropriate to
geodesic variations with C¹ flow: for a two-parameter family mapping into M,
when velocity in one direction is C¹, velocity in the other direction
has covariant derivative in the first direction and we have equality of mixed
derivatives. To this end we use `mixed_deriv`, a mixed derivative theorem
requiring regularity in just one order.

We also calculate in coordinates generally to establish regularity and the
curvature identity. Our parameter domain is ℝ × ℝ; we connect this with
`Coord.along` (covariant derivatives along maps with domain coordinates
indexed by `Fin m`) so as to use `Coord.along_comm` from `SecondAPI`.

Finally we prove the Gauss lemma by applying the C¹ torsion identity to a variation
by geodesics induced by a curve of initial conditions and integrating.
-/

/-! ## Interchange of mixed partials -/

section Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interchange mixed partials when `∂ₜf` is C¹. -/
theorem hasDerivAt_flip_of_contDiffAt {f ft : ℝ × ℝ → E} {fs : ℝ → E}
    {s₀ t₀ : ℝ} {v : E}
    (hs : ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun s => f (s, t)) (fs t) s₀)
    (ht : ∀ᶠ p in 𝓝 (s₀, t₀), HasDerivAt (fun t => f (p.1, t)) (ft p) p.2)
    (hc : ContDiffAt ℝ 1 ft (s₀, t₀))
    (hv : HasDerivAt (fun s => ft (s, t₀)) v s₀) :
    HasDerivAt fs v t₀ := by
  have hst : ∀ᶠ p in 𝓝 (s₀, t₀),
      HasDerivAt (fun s => ft (s, p.2)) (fderiv ℝ ft p (1, 0)) p.1 :=
    (hc.eventually (by decide)).mono fun p hp =>
      (hp.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _
        ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  rw [hv.unique hst.self_of_nhds]
  let L : E ≃L[ℝ] (ℝ →L[ℝ] E) := ContinuousLinearMap.toSpanSingletonCLE
  let a (p) := fderiv ℝ ft p (1, 0)
  have ha : ContinuousAt a (s₀, t₀) :=
    (hc.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have h : HasDerivAt (L ∘ fs) (L (a (s₀, t₀))) t₀ := by
    refine mixed_deriv (x := s₀) (f := f ∘ Prod.swap) (g := ft ∘ Prod.swap)
      (A := L ∘ a ∘ Prod.swap) ?_ ?_ ?_
    · filter_upwards [continuous_swap.continuousAt.eventually (ht.and hst)]
      exact fun _ hp => ⟨hp.1, hp.2.hasFDerivAt⟩
    · exact L.continuous.continuousAt.comp
        (ha.comp (f := Prod.swap) continuous_swap.continuousAt)
    · exact hs.mono fun _ hp => hp.hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using!
    (L.symm.hasFDerivAt.comp_hasDerivAt t₀ h)

/-! ## Directions in parameter space -/

abbrev Plane := line ×ᵐ line

def dir (i : Fin 2) : ℝ × ℝ := if i = 0 then (1, 0) else (0, 1)

def slice (i : Fin 2) (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if i = 0 then (t, p.2) else (p.1, t)

def time (i : Fin 2) (p : ℝ × ℝ) : ℝ := if i = 0 then p.1 else p.2

def partialD (i : Fin 2) (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ f p (dir i)

variable {n : ℕ} {M : Mfd n} {k : ℕ∞ω} {p : ℝ × ℝ}

lemma dir_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  revert i; decide

lemma slice_time (i : Fin 2) (p : ℝ × ℝ) : slice i p (time i p) = p := by
  unfold slice time
  split <;> rfl

lemma cd_slice (i : Fin 2) (p : ℝ × ℝ) : CdAt line Plane k (slice i p) (time i p) := by
  rcases dir_cases i with rfl | rfl
  · exact (reg_line _).prodMk cdAt_const
  · exact cdAt_const.prodMk (reg_line _)

lemma cd_on_slice {F : ℝ × ℝ → M} (h : CdAt Plane M k F p) (i : Fin 2) :
    CdAt line M k (F ∘ slice i p) (time i p) :=
  CdAt.comp (M := line) _ (by rwa [slice_time]) (cd_slice i p)

lemma deriv_slice (i : Fin 2) (p : ℝ × ℝ) :
    HasDerivAt (slice i p) (dir i) (time i p) := by
  rcases dir_cases i with rfl | rfl
  · exact (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  · exact (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)

lemma deriv_partialD {f : ℝ × ℝ → E} (hf : ContDiffAt ℝ 1 f p) (i : Fin 2) :
    HasDerivAt (f ∘ slice i p) (partialD i f p) (time i p) := by
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have h' : HasFDerivAt f (fderiv ℝ f p) (slice i p (time i p)) := by rwa [slice_time]
  exact h'.comp_hasDerivAt _ (deriv_slice i p)

lemma cd_partialD {f : ℝ × ℝ → E} (hf : ContDiffAt ℝ (k + 1) f p) (i : Fin 2) :
    ContDiffAt ℝ k (partialD i f) p :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

variable {F : ℝ × ℝ → M} {g : M → Mat n n} {X : ℝ × ℝ → V n}

-- Partial velocities and covariant derivatives, specializing to M.vel₁ etc.

def velD (i : Fin 2) (F : ℝ × ℝ → M) (p : ℝ × ℝ) :=
  vel M (F ∘ slice i p) (time i p)

def covD (g : M → Mat n n) (i : Fin 2) (F : ℝ × ℝ → M)
    (X : ℝ × ℝ → V n) (p : ℝ × ℝ) :=
  M.covAlong g (F ∘ slice i p) (X ∘ slice i p) (time i p)

lemma vel_slice (h : CdAt Plane M 1 F p) (i : Fin 2) :
    HasVelAt M (F ∘ slice i p) (velD i F p) (time i p) :=
  (cd_on_slice h i).hasVelAt le_rfl

lemma cov_slice [ConnectAPI] {hr : Reg M 2}
    (h : CdAt Plane (M.TM hr) 1 (fun q => ⟨F q, X q⟩) p) (g : M → Mat n n) (i : Fin 2) :
    M.HasCovAt g (F ∘ slice i p) (X ∘ slice i p)
      (velD i F p) (covD g i F X p) (time i p) :=
  (cd_on_slice h i).hasCovAt g

/-! ## Chart formulas -/

def coord (x : M) (F : ℝ × ℝ → M) (X : ℝ × ℝ → V n) (q : ℝ × ℝ) :=
  jac M (flat n) (M.chart x) (F q) *ᵥ X q

def alongD (g : V n → Mat n n) (i : Fin 2) (f Y : ℝ × ℝ → V n) (q : ℝ × ℝ) : V n :=
  partialD i Y q + Coord.christApply g (f q) (partialD i f q) (Y q)

variable {x : M} {hr : Reg M 2}

lemma coord_center : coord (F p) F X p = X p := by
  rw [coord, jac_chart, Matrix.one_mulVec]

lemma cd_base (h : CdAt Plane M k F p) (hp : F p ∈ (M.chart x).source) :
    ContDiffAt ℝ k (M.chart x ∘ F) p :=
  (cdAt_iff_contDiffAt Plane (flat n)).mp (h.chart hp)

lemma cd_coord (h : CdAt Plane (M.TM hr) k (fun q => ⟨F q, X q⟩) p)
    (hp : F p ∈ (M.chart x).source) :
    ContDiffAt ℝ k (coord x F X) p :=
  (cdAt_iff_contDiffAt Plane (flat n)).mp (h.tangentCoord hp)

lemma deriv_chart (h : CdAt Plane M 1 F p)
    (hp : F p ∈ (M.chart x).source) (i : Fin 2) :
    HasDerivAt ((M.chart x ∘ F) ∘ slice i p)
      (coord x F (velD i F) p) (time i p) := by
  have d := (vel_slice h i).chart (M.isChart x) (by rwa [Function.comp_apply, slice_time])
  rw [Function.comp_apply, slice_time] at d
  exact d

lemma coord_vel (h : CdAt Plane M 1 F p) (hp : F p ∈ (M.chart x).source) (i : Fin 2) :
    coord x F (velD i F) p = partialD i (M.chart x ∘ F) p :=
  (deriv_chart h hp i).unique (deriv_partialD (cd_base h hp) i)

lemma coord_cov [ConnectAPI] (h : CdAt Plane (M.TM hr) 1 (fun q => ⟨F q, X q⟩) p)
    (hg : M.IsMetricAt 1 g (F p)) (hp : F p ∈ (M.chart x).source) (i : Fin 2) :
    coord x F (covD g i F X) p =
      alongD (M.inChart g (M.chart x)) i (M.chart x ∘ F) (coord x F X) p := by
  have hg' : M.IsMetricAt 1 g ((F ∘ slice i p) (time i p)) := by
    rwa [Function.comp_apply, slice_time]
  have hc := ((Mfd.hasCov_chart_iff hg' (hr.isChart x)
    (by rwa [Function.comp_apply, slice_time])).mp (cov_slice h g i)).2
  have hd := hasDerivWithinAt_univ.mp (Mfd.hasCov_flat_iff.mp hc).2
  simp only [Function.comp_apply, slice_time] at hd
  have hF : CdAt Plane M 1 F p := h.tangentBase
  rw [alongD, ← coord_vel hF hp i, ← sub_eq_iff_eq_add]
  exact hd.unique (deriv_partialD (cd_coord h hp) i)

lemma eventually_coord_cov [ConnectAPI]
    (h : CdAt Plane (M.TM hr) 1 (fun q => ⟨F q, X q⟩) p)
    (hg : ∀ᶠ q in 𝓝 p, M.IsMetricAt 1 g (F q))
    (hp : F p ∈ (M.chart x).source) (i : Fin 2) :
    coord x F (covD g i F X) =ᶠ[𝓝 p]
      alongD (M.inChart g (M.chart x)) i (M.chart x ∘ F) (coord x F X) := by
  have hF : CdAt Plane M 1 F p := h.tangentBase
  filter_upwards [h.eventually Plane.reg_one (M.TM hr).reg_one (by decide), hg,
    hF.continuousAt ((M.chart x).open_source.mem_nhds hp)]
  exact fun _ hq hgq hx => coord_cov hq hgq hx i

/-! ## Regularity -/

lemma cd_vel (h : CdAt Plane M (k + 1) F p) (hr : Reg M 2) (i : Fin 2) :
    CdAt Plane (M.TM hr) k (fun q => ⟨F q, velD i F q⟩) p := by
  refine cdAt_tangent_iff.mpr ⟨h.of_le le_self_add, ?_⟩
  intro x hp
  rw [cdAt_iff_contDiffAt]
  change F p ∈ (M.chart x).source at hp
  refine (cd_partialD (cd_base h hp) i).congr_of_eventuallyEq ?_
  have h₁ : CdAt Plane M 1 F p := h.of_le le_add_self
  filter_upwards [h₁.eventually Plane.reg_one M.reg_one (by decide),
    h.continuousAt ((M.chart x).open_source.mem_nhds hp)]
  exact fun _ hq hx => coord_vel hq hx i

lemma cd_cov [ConnectAPI]
    (h : CdAt Plane (M.TM hr) (k + 1) (fun q => ⟨F q, X q⟩) p)
    (hg : ∀ᶠ q in 𝓝 p, M.IsMetricAt (k + 1) g (F q)) (i : Fin 2) :
    CdAt Plane (M.TM hr) k (fun q => ⟨F q, covD g i F X q⟩) p := by
  have hF : CdAt Plane M (k + 1) F p := h.tangentBase
  refine cdAt_tangent_iff.mpr ⟨hF.of_le le_self_add, ?_⟩
  intro x hp
  rw [cdAt_iff_contDiffAt]
  change F p ∈ (M.chart x).source at hp
  have hc : ContDiffAt ℝ k
      (alongD (M.inChart g (M.chart x)) i (M.chart x ∘ F) (coord x F X)) p :=
    (cd_partialD (cd_coord h hp) i).add
      ((hg.self_of_nhds.chart hp).christApply_contDiffAt (f := M.chart x ∘ F) le_rfl
        ((cd_base hF hp).of_le le_self_add) (cd_partialD (cd_base hF hp) i)
        ((cd_coord h hp).of_le le_self_add))
  exact hc.congr_of_eventuallyEq
    (eventually_coord_cov (h.of_le le_add_self)
      (hg.mono fun _ hq => hq.of_le le_add_self) hp i)

/-! ## Torsion identity -/

lemma torsion_c1 [ConnectAPI] [CurvatureAPI]
    (h : CdAt Plane (M.TM hr) 1 (fun q => ⟨F q, M.vel₂ F q⟩) p)
    (hg : M.IsMetricAt 1 g (F p)) :
    M.HasCovAt g (fun t => F (p.1, t)) (fun t => M.vel₁ F (p.1, t))
      (M.vel₂ F p) (M.cov₁ g F (M.vel₂ F) p) p.2 := by
  have hF : CdAt Plane M 1 F p := h.tangentBase
  refine ⟨vel_slice hF 1, hasDerivWithinAt_univ.mpr ?_⟩
  -- Swap mixed partials, working in the preferred chart.
  let x := F p
  let f := M.chart x ∘ F
  have hq : ∀ᶠ q in 𝓝 p, CdAt Plane M 1 F q ∧ F q ∈ (M.chart x).source :=
    (hF.eventually Plane.reg_one M.reg_one (by decide)).and
      (hF.continuousAt ((M.chart x).open_source.mem_nhds (M.mem _)))
  have ht : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t => f (q.1, t))
      (coord x F (M.vel₂ F) q) q.2 :=
    hq.mono fun _ h' => deriv_chart h'.1 h'.2 1
  have hl : Tendsto (fun t => (p.1, t)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hs : ∀ᶠ t in 𝓝 p.2, HasDerivAt (fun s => f (s, t))
      (coord x F (M.vel₁ F) (p.1, t)) p.1 :=
    (hl.eventually hq).mono fun _ h' => deriv_chart h'.1 h'.2 0
  change HasDerivAt (fun t => coord x F (M.vel₁ F) (p.1, t))
    (_ - M.pchrist g (F p) (M.vel₂ F p) (M.vel₁ F p)) p.2
  rw [Mfd.pchrist, hg.coord.christApply_symm]
  exact hasDerivAt_flip_of_contDiffAt hs ht (cd_coord h (M.mem _))
    (hasDerivWithinAt_univ.mp (cov_slice h g 0).hasDeriv)

lemma torsion [ConnectAPI] [CurvatureAPI]
    (h : CdAt Plane M 2 F p) (hr : Reg M 2) (hg : M.IsMetricAt 1 g (F p)) :
    M.cov₁ g F (M.vel₂ F) p = M.cov₂ g F (M.vel₁ F) p :=
  (torsion_c1 (cd_vel (k := 1) h hr 1) hg).eq_covAlong.symm

/-! ## Curvature identity -/

-- Translate the coordinate identity from V 2 to the plane ℝ × ℝ.

def pair : V 2 ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.finTwoArrow ℝ ℝ

lemma pd_pair (f : ℝ × ℝ → E) (i : Fin 2) (z : V 2) :
    pd i (f ∘ pair) z = partialD i f (pair z) := by
  have h : pair (Pi.single i 1) = dir i := by
    rcases dir_cases i with rfl | rfl <;> rfl
  rw [pd, pair.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, h]
  rfl

lemma along_pair (g : V n → Mat n n) (f Y : ℝ × ℝ → V n) (i : Fin 2) (z : V 2) :
    Coord.along g (f ∘ pair) (Y ∘ pair) z i = alongD g i f Y (pair z) := by
  rw [Coord.along, pd_pair, pd_pair]
  rfl

lemma alongD_comm [SecondAPI] {g : V n → Mat n n} {f Y : ℝ × ℝ → V n}
    (hg : Coord.IsMetricAt 2 g (f p)) (hf : ContDiffAt ℝ 2 f p)
    (hY : ContDiffAt ℝ 2 Y p) (i j : Fin 2) :
    alongD g i f (alongD g j f Y) p - alongD g j f (alongD g i f Y) p =
      Coord.riemannOp g (f p) (Y p) (partialD i f p) (partialD j f p) := by
  obtain ⟨z, rfl⟩ := pair.surjective p
  have e (k) : alongD g k f Y ∘ pair =
      fun x => Coord.along g (f ∘ pair) (Y ∘ pair) x k :=
    funext fun x => (along_pair g f Y k x).symm
  rw [← along_pair, ← along_pair, e, e, ← pd_pair, ← pd_pair]
  exact Coord.along_comm (f := f ∘ pair) hg
    (hf.comp z pair.contDiff.contDiffAt)
    (hY.comp z pair.contDiff.contDiffAt) i j

lemma alongD_congr {Y Z : ℝ × ℝ → V n} (h : Y =ᶠ[𝓝 p] Z)
    (g : V n → Mat n n) (f : ℝ × ℝ → V n) (i : Fin 2) :
    alongD g i f Y p = alongD g i f Z p := by
  unfold alongD partialD
  rw [h.fderiv_eq, h.eq_of_nhds]

lemma covD_comm [ConnectAPI] [SecondAPI]
    (h : CdAt Plane (M.TM hr) 2 (fun q => ⟨F q, X q⟩) p)
    (hg : ∀ᶠ q in 𝓝 p, M.IsMetricAt 2 g (F q)) (i j : Fin 2) :
    covD g i F (covD g j F X) p - covD g j F (covD g i F X) p =
      M.riemannOp g (F p) (X p) (velD i F p) (velD j F p) := by
  -- Apply in the preferred chart.
  let x := F p
  let f := M.chart x ∘ F
  let k := M.inChart g (M.chart x)
  have hx : F p ∈ (M.chart x).source := M.mem x
  have hF : CdAt Plane M 2 F p := h.tangentBase
  have hk : (1 : ℕ∞ω) ≤ 2 := by decide
  have hg₁ := hg.mono fun _ hq => hq.of_le hk
  have e (i j : Fin 2) : covD g i F (covD g j F X) p =
      alongD k i f (alongD k j f (coord x F X)) p := by
    refine (coord_center (F := F)).symm.trans ?_
    rw [coord_cov (cd_cov (k := 1) h hg j) hg₁.self_of_nhds hx]
    exact alongD_congr (eventually_coord_cov (h.of_le hk) hg₁ hx j) k f i
  have hv (i : Fin 2) : partialD i f p = velD i F p :=
    (coord_vel (hF.of_le hk) hx i).symm.trans coord_center
  rw [e, e, alongD_comm (f := f) hg.self_of_nhds.coord (cd_base hF hx) (cd_coord h hx),
    coord_center, hv, hv]
  rfl

/-! ## Variation assembly -/

public theorem makeVariationAPI [ConnectAPI] [CurvatureAPI] [SecondAPI] :
    VariationAPI where
  cd_vel₁ h hr := cd_vel h hr 0
  cd_vel₂ h hr := cd_vel h hr 1
  cd_cov₁ h hg := cd_cov h hg 0
  cd_cov₂ h hg := cd_cov h hg 1
  torsion := torsion
  torsion_c1 := torsion_c1
  cov_comm h hg := covD_comm h hg 0 1

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Connector.makeVariationAPI

end Variation

/-! ## Gauss lemma -/

variable [Lor.GeoAPI] [VariationAPI] [ConnectAPI]
variable {M : Mfd 4} {g : Lor M} {U : Set M}

lemma gauss {p : Tangent M}
    (hg : g.Regular 2 U) (hl : g.Lives U p 1) (a : V (4 + 4)) :
    bil (g.mat (g.exp U p)) (g.flow U p 1).vec
        (jac (M.TM hg.reg₂) M (g.exp U) p *ᵥ a) =
      bil (g.mat p.base) p.vec (((vprod 4 4).symm a).1 + M.connect g.mat p a) := by
  have hm (x) (hx : x ∈ U) : M.IsMetricAt 1 g.mat x :=
    (hg.isMetricAt hx).of_le (by decide)
  -- Realize a by a C¹ path f in TM; vary using geodesic flow.
  obtain ⟨f, rfl, ha, hf⟩ :=
    exists_curve_hasVelAt (M := M.TM hg.reg₂) 0 p a ((M.TM hg.reg₂).reg_one p)
  let F (q : ℝ × ℝ) := g.pos U (f q.1) q.2
  let P (t : ℝ) := bil (g.mat (F (0, t))) (g.flow U (f 0) t).vec (M.vel₁ F (0, t))
  let b := bil (g.mat (f 0).base) (f 0).vec (M.connect g.mat (f 0) a)
  have hb : HasDerivAt (fun s => g.normSq (f s) / 2) b 0 := by
    have h := hm _ hl.base_mem
    have hd := hasVelAt_line_iff.mp
      (((h.cdAt_half_normSq hg.reg₂).hasJacAt le_rfl).comp_hasVelAt 0 ha)
    rw [h.jac_half_normSq] at hd
    exact hd

  have v (s t) (h : g.Lives U (f s) t) :
      M.vel₂ F (s, t) = (g.flow U (f s) t).vec :=
    (h.hasVelAt_pos hg).vel
  have hd (t : ℝ) (ht : g.Lives U (f 0) t) : HasDerivAt P b t := by
    have hmt : M.IsMetricAt 1 g.mat (F (0, t)) := hm _ ht.pos_mem
    -- Velocity is C¹ in both parameters.
    have hV : CdAt (line ×ᵐ line) (M.TM hg.reg₂) 1
        (fun q => ⟨F q, M.vel₂ F q⟩) (0, t) := by
      have hi := (line ×ᵐ line).reg_one (0, t)
      have harg : CdAt (line ×ᵐ line) (M.TM hg.reg₂ ×ᵐ line) 1
          (fun q => (f q.1, q.2)) (0, t) :=
        (hf.comp (M := line ×ᵐ line) (f := Prod.fst) _ hi.fst).prodMk hi.snd
      refine ((ht.cdAt_flow_one hg).comp (M := line ×ᵐ line)
        (N := M.TM hg.reg₂ ×ᵐ line) (f := fun q => (f q.1, q.2))
        (0, t) harg).congr_of_eventuallyEq ?_
      filter_upwards [harg.continuousAt.eventually (ht.eventually hg)] with q hq
      exact Tangent.ext rfl (v q.1 q.2 hq)
    let w := M.cov₁ g.mat F (M.vel₂ F) (0, t)
    -- D₂ ∂₁ F = D₁ ∂₂ F = w.
    have h₁ : M.HasCovAt g.mat (fun s => F (s, t)) (fun s => M.vel₂ F (s, t))
        (M.vel₁ F (0, t)) w 0 :=
      (hV.comp (M := line) (N := line ×ᵐ line) (f := fun s => (s, t)) 0
        ((line.reg_one 0).prodMk cdAt_const)).hasCovAt _
    have h₂ : M.HasCovAt g.mat (fun τ => F (0, τ)) (fun τ => M.vel₁ F (0, τ))
        (g.flow U (f 0) t).vec w t := by
      rw [← v 0 t ht]
      exact hV.torsion_c1 hmt
    -- b = ∂₁(g(∂₂ F, ∂₂ F)/2) by conservation of energy.
    have hb' : b = bil (g.mat (F (0, t))) (g.flow U (f 0) t).vec w := by
      have hE := (hasDerivWithinAt_univ.mp (h₁.hasDeriv_bil h₁ hmt)).div_const (2 : ℝ)
      rw [bil_comm hmt.isSymm w, add_self_div_two, v 0 t ht] at hE
      refine hb.unique (hE.congr_of_eventuallyEq ?_)
      filter_upwards [hf.continuousAt.eventually (ht.eventually_phase hg)] with s hs
      rw [v s t hs]
      exact congrArg (· / 2) (hs.normSq_flow hg).symm
    -- Differentiate P; ∂₂ F is parallel.
    have hgeo : M.HasCovAt g.mat (fun τ => F (0, τ))
        (fun τ => (g.flow U (f 0) τ).vec) (g.flow U (f 0) t).vec 0 t :=
      (hg.geoOn_flow _ t ht).hasCovAt (ht.eventually_time hg)
    have hP := hasDerivWithinAt_univ.mp (hgeo.hasDeriv_bil h₂ hmt)
    rwa [bil_zero_left, zero_add, ← hb'] at hP

  -- Integrate from t = 0 to t = 1.
  have hd' (t) (ht : t ∈ g.life U (f 0)) :
      HasDerivAt (fun t => P t - t * b) 0 t := by
    simpa only [one_mul, sub_self] using! (hd t ht).sub ((hasDerivAt_id' t).mul_const b)
  have hP := (hg.isOpen_life (f 0)).is_const_of_deriv_eq_zero
    (g.life_ordConnected U (f 0)).isPreconnected
    (fun t ht => (hd' t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd' t ht).deriv) hl hl.zero
  change P 1 - 1 * b = P 0 - 0 * b at hP
  rw [one_mul, zero_mul, sub_zero, sub_eq_iff_eq_add] at hP

  have hzero : M.vel₁ F (0, 0) = ((vprod 4 4).symm a).1 := by
    have hc : M.HasCovAt g.mat (fun s => (f s).base) (fun s => (f s).vec)
        ((vprod 4 4).symm a).1 (M.connect g.mat (f 0) a) 0 := by
      apply (Mfd.hasCov_iff_hasVel hg.reg₂).mpr
      change HasVelAt (M.TM hg.reg₂) f (M.liftConn g.mat (f 0) _ _) 0
      rwa [Mfd.liftConn_connect]
    change vel M (fun s => g.pos U (f s) 0) 0 = _
    simp only [Lor.pos_zero]
    exact HasVelAt.vel hc.hasVel
  have hone : M.vel₁ F (0, 1) = jac (M.TM hg.reg₂) M (g.exp U) (f 0) *ᵥ a :=
    (((hl.cdAt_exp_one hg).hasJacAt le_rfl).comp_hasVelAt 0 ha).vel
  rw [← hone, bil_add_right]
  have hF : F (0, 0) = (f 0).base := g.pos_zero _ _
  unfold P at hP
  rwa [hzero, hF, Lor.flow_zero] at hP

public theorem makeGaussAPI : GaussAPI where
  gauss := gauss

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Connector.makeGaussAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Connector

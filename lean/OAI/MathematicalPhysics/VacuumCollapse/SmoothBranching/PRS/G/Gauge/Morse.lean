module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Step
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Through
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Tools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDECholesky
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The vertex chart

Part of the cylinder-gauge construction. We prove `MorseAPI`:
from `Sketch` + `Straight` get `Sketch` + `Pointed`, i.e. the image
condition and the right scale zero behavior now hold at high times.
We leave cylinder time untouched.

This is the vertex mechanism of PRS V.E.5 (lemma *Matching the
defining scale*). The parameters of that lemma are not ours. There is no
perturbative argument around a background diamond chart here; we are
**building** one. And we match scales up to a positive smooth factor.
The square is as in the formula there with D(w) given by the averaged
Hessian; here we can afford to do that directly to the solution scale,
as it is smooth at the vertex. We interpolate, not necessarily by a small
displacement; the main issue will be keeping the radial test. All steps
are through for the parameter family (`Through`), including at the vertex.

Notation for this file:

* x parameter, p point, v vertex, d = p − v.
* H(p) is a Lorentzian form giving Ω(p) = −H(p)[d,d].
  C(p) gives dΩ(p) = C(p)[d,·]. At v, C = −2H is the Hessian.
* Near v input coordinates are τ = π + slope·d₀ and spatial projection
  of d. Output will be τ with new spatial coordinates Y(u), spending the
  last little interval in τ running u up from 0 to 1.
* u = 1: square = (π − τ)² − |Y|² = k Ω with k positive. Get Y by
  recentering along the normal in H, rescaling to account for lapse
  and slope, and a Cholesky factor. Intermediate u: interpolate
  linearly in recentering and in positive-definite matrices.
* R = `read`: current linear map applied to d to make Y. D = actual
  derivative at fixed u. At v they coincide.

The radial test requires C[d,h] < 0 if d is nonzero H-null, h is a
vector along a slice and D h = R d. Jacobian requires there's no such
h ≠ 0 for d = 0. We have a single open test (`Test`) sufficient for
both: demand the strict inequality for all such pairs (d,h) of norm 1,
d = 0 allowed. Verify at the vertex by polarization and timelike
safety of the recentering (uses `AxisStar`); uniformize by compactness.
No star-shapedness argument on the domain is needed.

Paths through the file:

* `Model` + `Valid` are the local inputs; `Model.Valid.good` is the
  local certification through the interpolation, uniformly at a
  vertex of the family.
* `Model.Valid.region`: works when u becomes a function of τ.
* `adjust`: the change of chart. Localize the change by timing
  (`Ready`), and assemble.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Morse

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter TopologicalSpace
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Taylor representation -/

abbrev Form := V 4 →L[ℝ] V 4 →L[ℝ] ℝ

/-- Weighted average from the vertex to a point. -/
def average (Ω : V 4 → ℝ) (v p : V 4) : Form :=
  ∫ t in (0 : ℝ)..1, (1-t) • fderiv ℝ (fderiv ℝ Ω) (v + t • (p-v))

/-- Average without the weight. -/
def secant (Ω : V 4 → ℝ) (v p : V 4) : Form :=
  segDeriv (fderiv ℝ Ω) v p

lemma average_self (Ω : V 4 → ℝ) (v : V 4) :
    average Ω v v = (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ Ω) v := by
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => t - t*t/2) (1-t) t := by
    rw [show 1 - t = 1 - (1*t + t*1)/2 by rarith]
    exact (hasDerivAt_id' t).sub (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2)
  simp only [average, sub_self, smul_zero, add_zero]
  rw [intervalIntegral.integral_smul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      ((continuous_const.sub continuous_id').intervalIntegrable _ _)]
  congr 1
  rarith

lemma average_apply {Ω : V 4 → ℝ} {v p : V 4}
    (h : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ Ω (v + t • (p-v)))
    (hz : Ω v = 0) (hc : fderiv ℝ Ω v = 0) :
    average Ω v p (p-v) (p-v) = Ω p := by
  let d := p - v
  let q (t : ℝ) := v + t • d
  have dq (t : ℝ) : HasDerivAt q d t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add v
  let f (t : ℝ) := Ω (q t) + (1-t)*fderiv ℝ Ω (q t) d
  let A (t : ℝ) := (1-t) • fderiv ℝ (fderiv ℝ Ω) (q t)
  have hd (t) (ht : t ∈ uIcc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ (fderiv ℝ Ω) (q t) :=
    (h t ht).fderiv_right (by simp)
  have df (t) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt f (A t d d) t := by
    have h₀ : DifferentiableAt ℝ Ω (q t) := (h t ht).differentiableAt (by simp)
    have h₁ := (hd t ht).differentiableAt (by simp)
    have u := (h₁.hasFDerivAt.comp_hasDerivAt t (dq t)).clm_apply (hasDerivAt_const t d)
    rw [map_zero, add_zero] at u
    have e := (h₀.hasFDerivAt.comp_hasDerivAt t (dq t)).add
      (((hasDerivAt_id' t).const_sub 1).mul u)
    simpa only [Function.comp_apply, neg_one_mul, add_neg_cancel_left] using! e
  have ca : ContinuousOn A (uIcc (0 : ℝ) 1) := by
    refine (continuous_const.continuousOn.sub continuousOn_id).smul fun t ht => ?_
    exact (((hd t ht).continuousAt_fderiv (by simp)).comp
      (dq t).continuousAt).continuousWithinAt
  change (∫ t in (0 : ℝ)..1, A t) d d = _
  have cd := ca.clm_apply (continuousOn_const (c := d))
  rw [ContinuousLinearMap.intervalIntegral_apply ca.intervalIntegrable,
    ContinuousLinearMap.intervalIntegral_apply cd.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt df
      ((cd.clm_apply continuousOn_const).intervalIntegrable)]
  simp [f, q, d, hz, hc]

def entries (B : Form) : Mat 4 4 :=
  Matrix.of fun i j => B (Pi.single i 1) (Pi.single j 1)

lemma entries_bil (B : Form) (d h) : bil (entries B) d h = B d h := by
  rw [← sum_smul_single_one d]
  simp only [bil_sum_left, bil_smul_left, map_sum, map_smul,
    sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (d i * ·) ?_
  rw [← sum_smul_single_one h]
  simp only [bil_sum_right, bil_smul_right, bil_single, map_sum, map_smul]
  rfl

lemma entries_cd : ContDiff ℝ ∞ entries :=
  contDiff_matrix.mpr fun _ _ => (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const

/-- The negative symmetric part; using this even away from critical points
saves any separate symmetry conditions to carry on the averaged Hessian. -/
def mirror (B : Form) : Mat 4 4 :=
  (-(2 : ℝ)⁻¹) • (entries B + (entries B)ᵀ)

lemma mirror_symm (B : Form) : (mirror B).IsSymm := by
  rw [mirror, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose]
  rw [add_comm]

lemma mirror_bil (B : Form) (d h) :
    bil (mirror B) d h = -2⁻¹ * (B d h + B h d) := by
  rw [mirror, smul_bil, add_bil, bil_transpose, entries_bil, entries_bil]

lemma mirror_cd : ContDiff ℝ ∞ mirror :=
  (contDiff_const (c := -(2 : ℝ)⁻¹)).smul (entries_cd.add entries_cd.matrix_transpose)

/-- Local problem at the vertex, as a family. -/
structure Model (X : Type) where
  Ω : X → V 4 → ℝ
  v : X → V 4

namespace Model

variable {X : Type} (m : Model X)

/-- Displacement from vertex. -/
def d (x : X) (p : V 4) := p - m.v x

/-- Matrix of the Taylor quadratic form for -Ω. -/
def H (x : X) (p : V 4) := mirror (average (m.Ω x) (m.v x) p)

/-- Bilinear form relating dΩ to the displacement. -/
def C (x : X) := secant (m.Ω x) (m.v x)

variable [TopologicalSpace X]

/-- Hessian at each vertex is -2 times a Lorentzian form;
time slices spacelike and the time axis timelike. -/
structure Valid : Prop where
  cont : Continuous m.v
  smooth (x) : Through m.Ω x (m.v x)
  pos (x) : 0 < m.v x 0
  zero (x) : m.Ω x (m.v x) = 0
  crit (x) : fderiv ℝ (m.Ω x) (m.v x) = 0
  hess (x) : ∃ A : Mat 4 4, Sliced A ∧ bil A (tx 1 0) (tx 1 0) < 0 ∧
    ∀ u w, fderiv ℝ (fderiv ℝ (m.Ω x)) (m.v x) u w = -2 * bil A u w

namespace Valid

variable {m} (hm : m.Valid)
include hm

lemma center (x) :
    Sliced (m.H x (m.v x)) ∧
    bil (m.H x (m.v x)) (tx 1 0) (tx 1 0) < 0 ∧
    ∀ u w, m.C x (m.v x) u w = -2 * bil (m.H x (m.v x)) u w := by
  obtain ⟨A, s, a, e⟩ := hm.hess x
  have r : m.H x (m.v x) = A := by
    refine bil_ext fun u w => ?_
    rw [H, mirror_bil, average_self]
    simp only [smul_apply, smul_eq_mul, e]
    rw [bil_comm s.isSymm w]
    rarith
  rw [r, C, secant, segDeriv_self]
  exact ⟨s, a, e⟩

lemma segment (x) :
    ∀ᶠ z in 𝓝 (x, m.v x), ∀ t ∈ Icc (0 : ℝ) 1,
      Through m.Ω z.1 (m.v z.1 + t • m.d z.1 z.2) := by
  let y : (X × V 4) × ℝ → X := fun z => z.1.1
  let q : (X × V 4) × ℝ → V 4 := fun z => m.v (y z) + z.2 • m.d (y z) z.1.2
  have cy : Continuous y := continuous_fst.fst
  have cv := hm.cont.comp cy
  have cq : Continuous q := cv.add (continuous_snd.smul (continuous_fst.snd.sub cv))
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
  have h : Tendsto (fun z => (y z, q z)) (𝓝 ((x, m.v x), t)) (𝓝 (x, m.v x)) := by
    simpa only [q, d, y, sub_self, smul_zero, add_zero] using (cy.prodMk cq).tendsto ((x, m.v x), t)
  exact h.eventually (hm.smooth x).eventually

lemma taylor (x) :
    ∀ᶠ z in 𝓝 (x, m.v x), bil (m.H z.1 z.2) (m.d z.1 z.2) (m.d z.1 z.2) = -m.Ω z.1 z.2 := by
  filter_upwards [hm.segment x] with ⟨y, p⟩ hp
  have e := average_apply (p := p)
    (fun t ht => (hp t ((uIcc_of_le (zero_le_one (α := ℝ))) ▸ ht)).cd) (hm.zero y) (hm.crit y)
  dsimp only [H, d]
  rw [mirror_bil, e]
  rarith

lemma smooth_H (x) : Through m.H x (m.v x) := by
  suffices s : Through (fun y => average (m.Ω y) (m.v y)) x (m.v x) from
    s.post_global mirror_cd
  filter_upwards [hm.segment x] with ⟨y, p⟩ hp
  let line u (z : V 4 × ℝ) := m.v u + z.2 • m.d u z.1
  let r u (z : V 4 × ℝ) :=
    (1-z.2) • fderiv ℝ (fderiv ℝ (m.Ω u)) (line u z)
  refine TendsCAt.integral_unit (r := r) (r₀ := r y) (x := p) (fun t ht => ?_) (by simp)
  have I : Through (fun _ z => z) y (p, t) := .id
  have v : Through (fun y _ => m.v y) y (p, t) := .param hm.cont
  have l : Through line y (p, t) := v.add (I.snd.smul (I.fst.sub v))
  have h : Through r y (p, t) :=
    (Through.fixed.sub I.snd).smul (l.andThen (hp t ht).fderiv.fderiv)
  exact h.tends

lemma grad (x) :
    ∀ᶠ z in 𝓝 (x, m.v x), m.C z.1 z.2 (m.d z.1 z.2) = fderiv ℝ (m.Ω z.1) z.2 := by
  rw [nhds_prod_eq]
  have h := ((hm.smooth x).fderiv.tends.of_le (m := 1) (by simp)).eventually_segDeriv
  filter_upwards [(tendsto_fst.prodMk ((hm.cont.continuousAt.tendsto.comp tendsto_fst).prodMk_nhds
    tendsto_snd)).eventually h] with z e
  simpa only [Function.comp_apply, hm.crit, sub_zero] using! e

lemma cont_C (x) : ContinuousAt (fun z => m.C z.1 z.2) (x, m.v x) := by
  rw [ContinuousAt, nhds_prod_eq]
  suffices h : TendsCAt ∞ (𝓝 x) m.C (m.C x) (m.v x) from h.tendsto
  refine (tendsCAt_const hm.cont.continuousAt).segDeriv (n := ∞) tendsCAt_id ?_
    (by simp) (by simp)
  rw [_root_.segment_same]
  rintro _ rfl
  exact (hm.smooth _).fderiv.tends

end Valid
end Model

/-! ## Spatial coordinates by completing the square -/

section Interpolation

/-- Spatial positive-definite path, from the identity matrix to the scaled
spatial part of the Taylor quadratic form. -/
def path (A : Mat 4 4) (k u : ℝ) : Mat 3 3 :=
  (1-u) • (1 : Mat 3 3) + u • (k • sliceMetric A)

def tCL : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

/-- Recenter using the shift, and read off coordinates by Cholesky.
`u` interpolates from the original spatial coordinates (`u = 0`) to the
square-completed ones (`u = 1`). -/
def read (A : Mat 4 4) (k u : ℝ) : V 4 →L[ℝ] V 3 :=
  (matCL _ _ (cholesky (path A k u))).comp
    (spCLM 3 + tCL.smulRight (u • sliceShift A))

lemma read_eq (A k u d) :
    read A k u d = cholesky (path A k u) *ᵥ (sp d + d 0 • u • sliceShift A) :=
  matCL_apply _ _

lemma read_zero (A k d) : read A k 0 d = sp d := by
  simp [read_eq, path, cholesky_one]

variable {A : Mat 4 4} {k u : ℝ}

lemma path_pos (ha : Sliced A) (hk : 0 < k) (hu : u ∈ Icc (0 : ℝ) 1) :
    (path A k u).PosDef := by
  have h := ha.sliceMetric_posDef.smul hk
  rcases hu.1.eq_or_lt with rfl | lo
  · simp [path, Matrix.PosDef.one]
  rcases hu.2.eq_or_lt with rfl | hi
  · simpa [path] using h
  exact .add (.smul .one (sub_pos.mpr hi)) (h.smul lo)

lemma read_cd (ha : Sliced A) (hk : 0 < k) (hu : u ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ω (fun z => read z.1 z.2.1 z.2.2) (A, k, u) := by
  have a : ContDiffAt ℝ ω Prod.fst (A, k, u) := contDiffAt_fst
  have b : ContDiffAt ℝ ω Prod.snd (A, k, u) := contDiffAt_snd
  have p : ContDiffAt ℝ ω (fun z => path z.1 z.2.1 z.2.2) (A, k, u) :=
    ((contDiffAt_const.sub b.snd).smul contDiffAt_const).add
      (b.snd.smul (b.fst.smul a.sliceMetric))
  exact ((matCL _ _).contDiff.contDiffAt.comp (A, k, u)
    ((contDiffAt_cholesky (path_pos ha hk hu)).comp (A, k, u) p)).clm_comp
      ((contDiffAt_const (c := spCLM 3)).add
        ((ContinuousLinearMap.smulRightL ℝ (V 4) (V 3) tCL).contDiff.contDiffAt.comp (A, k, u)
          (b.snd.smul (a.sliceShift ha))))

lemma read_one (ha : Sliced A) (hk : 0 < k) (d) :
    read A k 1 d ⬝ᵥ read A k 1 d =
      k * (bil A d d + sliceLapse A ^ 2 * (d 0 * d 0)) := by
  rw [read_eq, ← dot_transpose_mulVec, Matrix.mulVec_mulVec,
    cholesky_spec (path_pos ha hk (right_mem_Icc.mpr zero_le_one)),
    ha.bil_decomp, sub_add_cancel, ← smul_bil]
  simp [path, bil]

/-- At the vertex let d be a null displacement, h the same-time
radial vector reading like d. If not both zero, then A(d, h) > 0.
Indeed d-h is along the interpolated time axis, timelike because
it travels from the old time axis to the normal. -/
lemma polarization (ha : Sliced A) (axis : bil A (tx 1 0) (tx 1 0) < 0)
    (hk : 0 < k) (hu : u ∈ Icc (0 : ℝ) 1)
    {d h : V 4} (null : bil A d d = 0) (space : h 0 = 0)
    (r : read A k u h = read A k u d) (ne : (d, h) ≠ 0) :
    0 < bil A d h := by
  let e := (1-u) • tx (n := 3) 1 0 + u • sliceFlow A
  have timelike : (Cone.ofSlice A).time e :=
    ha.good.convex_time ⟨axis, by simp⟩ ha.sliceFlow_time
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel ..)
  have e₀ : e 0 = 1 := by simp [e, ha.sliceFlow_zero]
  rw [read_eq, read_eq, space, zero_smul, add_zero] at r
  have spatial := mulVec_injective_iff_det_ne.mpr
    (det_cholesky_pos (path_pos ha hk hu)).ne' r
  have diff : d - h = d 0 • e := by
    rw [← tx_sp (d - h), ← tx_sp (d 0 • e)]
    simp only [Pi.sub_apply, space, sub_zero, Pi.smul_apply, e₀, smul_eq_mul, mul_one]
    simp [sp_sub, sp_add, sp_smul, spatial, e, ha.sliceFlow_eq_tx]
  have d₀ : d 0 ≠ 0 := by
    intro z
    have ed := ha.spacelikeTime d null.le z
    rw [z, zero_smul, sub_eq_zero] at diff
    exact ne (by rw [← diff, ed]; rfl)
  have dn : bil A (d - h) (d - h) < 0 := by
    rw [diff, bil_smul_smul]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero d₀) timelike.1
  have hp : 0 ≤ bil A h h := by
    rcases eq_or_ne h 0 with rfl | hn
    · simp [bil]
    exact (ha.bil_pos space hn).le
  rw [bil_sub_left, bil_sub_right, bil_sub_right, null, bil_comm ha.isSymm h d] at dn
  rarith [dn, hp]

end Interpolation

/-! ## Uniform transversality, through the whole interpolation -/

/-- An open test combining non-degeneracy and radial transversality. Its
inputs are the Taylor forms for value and gradient, the readout map and the
derivative of the spatial coordinates. We test on pairs (d, h) of a null
displacement and a time-preserving vector mapped to that reading. -/
def Test (A : Mat 4 4) (B : Form) (R D : V 4 →L[ℝ] V 3) : Prop :=
  ∀ d h, bil A d d = 0 → h 0 = 0 → D h = R d → (d, h) ≠ 0 → B d h < 0

/-- Openness: enough to restrict to pairs on the unit sphere by homogeneity.
On the sphere take the union of open conditions: one of the three equations
fails or we have strict negativity. -/
lemma Test.eventually {Z : Type} [TopologicalSpace Z] {z : Z}
    {A : Z → Mat 4 4} {B : Z → Form} {R D : Z → V 4 →L[ℝ] V 3}
    (t : Test (A z) (B z) (R z) (D z))
    (ca : ContinuousAt A z) (cb : ContinuousAt B z)
    (cr : ContinuousAt R z) (cd : ContinuousAt D z) :
    ∀ᶠ y in 𝓝 z, Test (A y) (B y) (R y) (D y) := by
  let cond (y) (p : V 4 × V 4) :=
    bil (A y) p.1 p.1 = 0 ∧ p.2 0 = 0 ∧ D y p.2 = R y p.1
  have u : ∀ᶠ y in 𝓝 z, ∀ p ∈ Metric.sphere 0 1, cond y p → B y p.1 p.2 < 0 := by
    refine (isCompact_sphere ..).eventually_forall_of_forall_eventually fun p hp => ?_
    have f := continuous_fst.continuousAt (x := (z, p))
    have g := continuous_snd.fst.continuousAt (x := (z, p))
    have j := continuous_snd.snd.continuousAt (x := (z, p))
    by_cases n : bil (A z) p.1 p.1 = 0
    swap
    · exact (((ca.comp f).bil g g).eventually_ne n).mono
        fun _ h c => (h c.1).elim
    by_cases s : p.2 0 = 0
    swap
    · exact ((tendsto_pi_nhds.mp j 0).eventually_ne s).mono
        fun _ h c => (h c.2.1).elim
    by_cases r : D z p.2 = R z p.1
    swap
    · exact ((((cd.comp f).clm_apply j).sub ((cr.comp f).clm_apply g))
        |>.tendsto.eventually_ne (sub_ne_zero.mpr r)).mono
          fun _ h c => (h (sub_eq_zero.mpr c.2.2)).elim
    have a := t _ _ n s r (Metric.ne_of_mem_sphere hp one_ne_zero)
    exact ((((cb.comp f).clm_apply g).clm_apply j).eventually
      (gt_mem_nhds a)).mono fun _ h _ => h
  filter_upwards [u] with y hy d h n s r ne
  obtain ⟨t, tp, e⟩ := exists_pos_smul_unit ne
  have i : (t • d, t • h) ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.mpr e
  have v : B y (t • d) (t • h) < 0 :=
    hy _ i ⟨by simp only [bil_smul_smul, n, mul_zero],
      by simp [s], by simp [r]⟩
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul] at v
  exact lt_of_not_ge fun ge => v.not_ge (mul_nonneg tp.le (mul_nonneg tp.le ge))

namespace Model

variable {X : Type} (m : Model X)

local notation "π" => Real.pi

/-- Time-coordinate slope. -/
def slope (x : X) := π / (m.v x 0 + 4)

/-- Square conversion factor. -/
def k (x : X) (p : V 4) := (m.slope x / sliceLapse (m.H x p)) ^ 2

def R (x : X) (z : V 4 × ℝ) := read (m.H x z.1) (m.k x z.1) z.2

/-- Spatial coordinate at interpolation parameter u. -/
def Y (x : X) (z : V 4 × ℝ) := m.R x z (m.d x z.1)

def D (x : X) (z : V 4 × ℝ) :=
  (fderiv ℝ (m.Y x) z).comp (ContinuousLinearMap.inl ℝ _ ℝ)

lemma Y_zero (x p) : m.Y x (p, 0) = sp p - sp (m.v x) := by
  simp [Y, R, read_zero, d, sp_sub]

lemma point (x p) (sliced : Sliced (m.H x p)) (kp : 0 < m.k x p)
    (tay : bil (m.H x p) (m.d x p) (m.d x p) = -m.Ω x p) :
    (m.slope x * m.d x p 0) ^ 2 - (m.Y x (p, 1) ⬝ᵥ m.Y x (p, 1)) = m.k x p * m.Ω x p := by
  have e : m.k x p * sliceLapse (m.H x p) ^ 2 = m.slope x ^ 2 := by
    rw [k, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ sliced.lapse_pos.ne')]
  dsimp only [Y, R]
  rw [read_one sliced kp, tay, mul_add, ← mul_assoc, e]
  rarith

variable [TopologicalSpace X]

/-- The local interpolation works at this point. -/
structure Good (x : X) (p : V 4) : Prop where
  pos : 0 < m.k x p
  point : (m.slope x * m.d x p 0) ^ 2 - (m.Y x (p, 1) ⬝ᵥ m.Y x (p, 1)) =
    m.k x p * m.Ω x p
  smooth (u : ℝ) : u ∈ Icc 0 1 → Through m.Y x (p, u)
  inj (u : ℝ) (hu : u ∈ Icc 0 1) (h : V 4) : h 0 = 0 → m.D x (p, u) h = 0 → h = 0
  radial (u : ℝ) (hu : u ∈ Icc 0 1) (h : V 4) :
    p ≠ m.v x → m.Ω x p = 0 →
    h 0 = 0 → m.D x (p, u) h = m.Y x (p, u) → fderiv ℝ (m.Ω x) p h < 0

namespace Valid

variable {m} (hm : m.Valid)
include hm

lemma den (x) : 0 < m.v x 0 + 4 := by rarith [hm.pos x]

lemma speed (x) : 0 < m.slope x := div_pos Real.pi_pos (hm.den _)

lemma k_pos (x) : 0 < m.k x (m.v x) :=
  sq_pos_of_pos (div_pos (hm.speed x) (hm.center x).1.lapse_pos)

lemma slope_cont : Continuous m.slope :=
  continuous_const.div (((continuous_apply _).comp hm.cont).add continuous_const)
    (fun x => (hm.den x).ne')

lemma smooth_k (x) : Through m.k x (m.v x) :=
  have s := (hm.center x).1
  ((Through.param hm.slope_cont).div ((hm.smooth_H x).post_analytic (contDiffAt_id.sliceLapse s))
    s.lapse_pos.ne').pow 2

/-- At the vertex, `D = R`, making the open test a consequence of polarization. -/
lemma near (x) {u : ℝ} (hu : u ∈ Icc 0 1) :
    ∀ᶠ z in 𝓝 (x, (m.v x, u)), Through m.Y z.1 z.2 ∧
      Test (m.H z.1 z.2.1) (m.C z.1 z.2.1) (m.R z.1 z.2) (m.D z.1 z.2) := by
  obtain ⟨s, axis, center⟩ := hm.center x
  let w := (m.v x, u)
  have i : Through (fun _ z => z) x w := .id
  have h := i.fst.andThen (hm.smooth_H x)
  have k := i.fst.andThen (hm.smooth_k x)
  have r : Through m.R x w :=
    (h.prodMk (k.prodMk i.snd)).post_analytic (read_cd s (hm.k_pos x) hu)
  have y : Through m.Y x w := r.clm_apply (i.fst.sub (.param hm.cont))
  have d : Through m.D x w := y.fderiv.clm_comp .fixed
  have deriv : m.D x w = m.R x w := by
    have eq := r.da.hasFDerivAt.clm_apply ((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).sub_const (m.v x))
    change HasFDerivAt (m.Y x) _ w at eq
    rw [show w.1 - m.v x = 0 from sub_self _, map_zero, add_zero] at eq
    rw [D, eq.fderiv]
    ext
    rfl
  refine y.eventually.and (Test.eventually ?_ h.ten ?_ r.ten d.ten)
  · change Test (m.H x (m.v x)) (m.C x (m.v x)) (m.R x w) (m.D x w)
    rw [deriv]
    intro d h n sp e ne
    rw [center]
    exact mul_neg_of_neg_of_pos (by rarith) (polarization s axis (hm.k_pos x) hu n sp e ne)
  · exact ContinuousAt.comp (f := fun z : X × V 4 × ℝ => (z.1, z.2.1)) (x := (x, w))
      (hm.cont_C x) (continuous_fst.prodMk continuous_snd.fst).continuousAt

/-- Now uniform over u. Within this neighborhood apply the test twice:
first at zero displacement to get injectivity, then at actual displacement
for the radial property. -/
lemma good (x) : ∀ᶠ z in 𝓝 (x, m.v x), m.Good z.1 z.2 := by
  have s := (hm.smooth_H x).ten.eventually_sliced (hm.center x).1
    (.of_forall fun _ => mirror_symm _)
  have k := (hm.smooth_k x).ten.eventually (lt_mem_nhds (hm.k_pos x))
  have near' : ∀ᶠ z in 𝓝 (x, m.v x), ∀ u ∈ Icc (0 : ℝ) 1, Through m.Y z.1 (z.2, u) ∧
      Test (m.H z.1 z.2) (m.C z.1 z.2) (m.R z.1 (z.2, u)) (m.D z.1 (z.2, u)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    exact ((continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).tendsto
      ((x, m.v x), u)).eventually (hm.near x hu)
  filter_upwards [s, k, near', hm.taylor x, hm.grad x] with ⟨y, p⟩ s k ok t g
  refine ⟨k, m.point _ _ s k t, fun u hu => (ok u hu).1, ?_, ?_⟩
  · intro u hu h hs he
    by_contra hn
    have neg := (ok u hu).2 0 h (bil_zero_right _ _) hs (by rwa [map_zero])
      (fun e => hn (congrArg Prod.snd e))
    simp at neg
  · intro u hu h ne z hs he
    rw [← g]
    exact (ok u hu).2 _ h (by rw [t, z, neg_zero]) hs he
      (fun e => sub_ne_zero.mpr ne (congrArg Prod.fst e))

end Valid
end Model

/-! ## Switching on the local construction -/

local notation "π" => Real.pi

/-- Increase from 0 to 1 as the time runs from `π-2ε` to `π-ε`. -/
def cutoff (ε t : ℝ) := Real.smoothTransition ((t - (π - 2*ε))/ε)

lemma cutoff_mem (ε t) : cutoff ε t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma cutoff_zero {ε t} (hp : 0 < ε) (ht : t < π - 2*ε) : cutoff ε t = 0 :=
  Real.smoothTransition.zero_iff_nonpos.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) hp.le)

lemma cutoff_one {ε t} (hp : 0 < ε) (ht : π - ε < t) : cutoff ε t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hp).mpr (by rarith [ht]))

lemma cutoff_cd (ε) : ContDiff ℝ ∞ (cutoff ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

namespace Model

variable {X : Type} (m : Model X) (ε : ℝ)

def τ (x : X) (p : V 4) := π + m.slope x * m.d x p 0

/-- At high times this will be our output chart. -/
def chart (x : X) (p : V 4) := tx (m.τ x p) (m.Y x (p, cutoff ε (m.τ x p)))

variable [TopologicalSpace X] {m ε} {x : X} {p : V 4}

/-- Along a slice, where the cutoff is frozen, we can use exactly the
nondegeneracy and radial test we proved for fixed u. -/
lemma Valid.region (hm : m.Valid) (hg : m.Good x p) (ε) :
    Through (m.chart ε) x p ∧
    Function.Injective (fderiv ℝ (m.chart ε x) p) ∧
    (p ≠ m.v x → m.Ω x p = 0 → Radial (m.Ω x) (m.chart ε x) p) := by
  let u := cutoff ε (m.τ x p)
  have hu : u ∈ Icc (0 : ℝ) 1 := cutoff_mem ..
  have y := hg.smooth u hu
  have i : Through (fun _ p => p) x p := .id
  have t : Through m.τ x p :=
    .add .fixed ((Through.param hm.slope_cont).mul ((i.sub (.param hm.cont)).eval 0))
  have c : Through (m.chart ε) x p := t.tx ((i.prodMk (t.post_global (cutoff_cd ε))).andThen y)
  have slice (h z) (e : fderiv ℝ (m.chart ε x) p h = tx 0 z) :
      h 0 = 0 ∧ m.D x (p, u) h = z := by
    have dt : HasFDerivAt (m.τ x) (m.slope x • tCL) p :=
      ((tCL.hasFDerivAt.sub_const _).const_mul _).const_add _
    have dg := c.da.hasFDerivAt
    have h₀ := tCL.hasFDerivAt.comp p dg
    rw [show tCL ∘ m.chart ε x = m.τ x from rfl] at h₀
    -- Time component gives h₀ = 0.
    have t0 : m.slope x * h 0 = 0 := by
      change (m.slope x • tCL) h = _
      rw [dt.unique h₀, ContinuousLinearMap.comp_apply, e]
      rfl
    refine ⟨(mul_eq_zero.mp t0).resolve_left (hm.speed x).ne', ?_⟩
    -- Feeding Y with this pair, the derivative input is (h,0).
    let b (q : V 4) := (q, cutoff ε (m.τ x q))
    obtain ⟨B, hb, bh⟩ : ∃ B, HasFDerivAt b B p ∧ B h = (h, 0) := by
      have k := ((cutoff_cd ε).differentiable (by simp) (m.τ x p)).hasFDerivAt.comp p dt
      exact ⟨_, (hasFDerivAt_id p).prodMk k, Prod.ext rfl (by
        change fderiv ℝ (cutoff ε) _ (m.slope x * h 0) = 0; rw [t0, map_zero])⟩
    have h₁ := (spCLM 3).hasFDerivAt.comp p dg
    rw [show spCLM 3 ∘ m.chart ε x = m.Y x ∘ b from rfl] at h₁
    have r := (y.da.hasFDerivAt.comp p hb).unique h₁
    change fderiv ℝ (m.Y x) (p, u) (h, 0) = _
    rw [← bh, ← ContinuousLinearMap.comp_apply, r, ContinuousLinearMap.comp_apply, e]
    rfl
  refine ⟨c, (injective_iff_map_eq_zero _).mpr (fun h e => ?_), fun nv z h e => ?_⟩
  · obtain ⟨hs, d⟩ := slice h 0 (e.trans tx_zero_zero.symm)
    exact hg.inj u hu h hs d
  · obtain ⟨hs, d⟩ := slice h _ e
    exact hg.radial u hu h nv z hs d

lemma Good.square_chart (hp : m.Good x p) (he : 0 < ε) (h : π - ε < m.τ x p) :
    square (m.chart ε x p) = m.k x p * m.Ω x p := by
  rw [square, chart, tx_zero, sp_tx, cutoff_one he h,
    show π - m.τ x p = -(m.slope x * m.d x p 0) by unfold τ; rarith, neg_sq]
  exact hp.point

lemma Valid.τ_eq (hm : m.Valid) (x p) : linear (m.v x) p 0 = m.τ x p := by
  rw [linear, tx_zero, τ, slope, d, Pi.sub_apply, div_mul_eq_mul_div,
    div_eq_iff (hm.den x).ne', add_mul, div_mul_cancel₀ _ (hm.den x).ne']
  rarith

end Model

/-! ## Return to the completed wings -/

open Cabinet

variable {X : Type}

def wing (a : Car X) (b : Bool) : Model X where
  Ω x := (a.cap b x).c.Ω
  v x := (a.cap b x).v

/-- Add in the change of spatial coordinates made in the model.
Thus outside high times this leaves the chart literally unchanged. -/
def adjust (a : Car X) (L : Charts X) (ε : ℝ) : Charts X :=
  fun b x p =>
    let m := wing a b
    let t := L b x p 0
    tx t (sp (L b x p) - (sp p - sp (m.v x)) + m.Y x (p, cutoff ε t))

variable [TopologicalSpace X] {a : Car X} {r : Raw X} {L : Charts X} {ε : ℝ}
  {b : Bool} {x : X} {p : V 4}

lemma vertex (ha : Prepared a r) (b x) : (a.cap b x).v ∈ (a.cap b x).area a.R :=
  .inl (ha.sound b x).shape.vertex

lemma valid (ha : Prepared a r) (b) : (wing a b).Valid where
  cont := (ha.ready.sweep b).vertex
  smooth x := (ha.ready.sweep b).scale x _ (vertex ha b x)
  pos x := (ha.sound b x).shape.time_pos
  zero x := (ha.sound b x).shape.Ω_zero
  crit x := (ha.sound b x).shape.crit
  hess x := by
    let w := a.cap b x
    have sh := (ha.sound b x).shape
    have nv : w.v ≠ 0 := fun e => sh.time_pos.ne' (congrFun e 0)
    have vac := ((ha.sound b x).vacuum (vertex ha b x) nv).self_of_nhds
    obtain ⟨d, dneg, e⟩ := sh.hess
    have dp : 0 < -d/2 := by rarith [dneg]
    refine ⟨_, vac.sliced.self_of_nhds.smul dp, ?_, ?_⟩
    · rw [smul_bil]; exact mul_neg_of_pos_of_neg dp (ha.axis b x).timelike
    · intro u v
      dsimp only [wing]
      have h := Coord.bil_hessian (g := (a.cap b x).c.g) (vac.cd_Ω.of_le (by decide)) u v
      rw [e, sh.crit, zero_apply, sub_zero, smul_bil] at h
      rw [smul_bil, ← h]; rarith

lemma low (s : Sketch a L) (he : 0 < ε)
    (hp : p ∈ (a.cap b x).area a.R) (h : L b x p 0 < π - 2*ε) :
    ∀ᶠ z in 𝓝 (x, p), adjust a L ε b z.1 z.2 = L b z.1 z.2 := by
  filter_upwards [((s.smooth _ _ _ hp).eval 0).ten.eventually (gt_mem_nhds h)]
    with z hz
  dsimp only [adjust]
  rw [cutoff_zero he hz, Model.Y_zero, sub_add_cancel, tx_sp]

lemma high (m : (wing a b).Valid) (e : L b x p = linear ((wing a b).v x) p) :
    L b x p 0 = (wing a b).τ x p ∧
    adjust a L ε b x p = (wing a b).chart ε x p := by
  dsimp only [adjust, Model.chart]
  rw [e, m.τ_eq, linear, sp_tx, sub_self, zero_add]
  exact ⟨rfl, rfl⟩

/-- The model applies with through agreement of the input chart with
its linear model here. -/
def Zone (a : Car X) (L : Charts X) (b : Bool) (x : X) (p : V 4) : Prop :=
  (wing a b).Good x p ∧ ∀ᶠ z in 𝓝 (x, p), L b z.1 z.2 = linear ((wing a b).v z.1) z.2

/-- Localization. The model applies everywhere the chart might change. -/
structure Ready (a : Car X) (L : Charts X) (ε : ℝ) : Prop where
  pos : 0 < ε
  room : 0 < π - 2*ε
  zone (b : Bool) (x : X) (p : V 4) : p ∈ (a.cap b x).area a.R → π - 2*ε ≤ L b x p 0 → Zone a L b x p

/-- On a compact top band, points in the highest 2ε of time must be
in our good zone, for small ε. Indeed this implication holds locally
everywhere at ε = 0 (times away from the top; near a vertex). -/
lemma ready (s : Sketch a L) (st : Straight a L) (m : ∀ b, (wing a b).Valid)
    (band : ∀ b : Bool,
      IsCompact {z : X × V 4 | z.2 ∈ (a.cap b z.1).area a.R ∧ π/2 ≤ L b z.1 z.2 0}) :
    ∃ ε, Ready a L ε := by
  have h : ∀ᶠ ε : ℝ in 𝓝 0, ∀ b,
      ∀ z ∈ {z : X × V 4 | z.2 ∈ (a.cap b z.1).area a.R ∧ π/2 ≤ L b z.1 z.2 0},
      π - 2*ε ≤ L b z.1 z.2 0 → Zone a L b z.1 z.2 := by
    refine eventually_all.mpr fun b =>
      (band b).eventually_forall_of_forall_eventually ?_
    rintro ⟨x, p⟩ ⟨hp, -⟩
    have lim := continuous_snd.tendsto ((0 : ℝ), x, p)
    have tm := s.time b x p hp
    rcases tm.1.2.eq_or_lt with eq | lt
    · rw [tm.2.2.mp eq] at lim ⊢
      exact (lim.eventually (((m b).good x).and
        (eventually_eventually_nhds.mpr (st b x)))).mono fun _ h _ => h
    · have c : Tendsto (fun z => π - 2*z.1) (𝓝 ((0 : ℝ), x, p)) (𝓝 π) := by
        have cc : Continuous (fun z : ℝ × X × V 4 => π - 2*z.1) :=
          continuous_const.sub (continuous_const.mul continuous_fst)
        simpa using cc.tendsto ((0 : ℝ), x, p)
      have near := ((s.smooth b x p hp).eval 0).ten.comp lim
      exact (near.eventually_lt c lt).mono fun _ h e => (h.not_ge e).elim
  suffices r : ∀ᶠ ε : ℝ in 𝓝[>] 0, Ready a L ε from r.exists
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT (show 0 < π/4 by rarith [Real.pi_pos])] with ε h hp
  exact ⟨hp.1, by rarith [hp.2, Real.pi_pos],
    fun b x p ok hi => h b (x, p) ⟨ok, by rarith [hp.2, hi]⟩ hi⟩

/-- At each point transfer smoothness, injective derivative and radial
condition by local agreement with either the old chart or the model one. -/
lemma Ready.conditions (h : Ready a L ε) (s : Sketch a L) (m : ∀ b, (wing a b).Valid)
    (hp : p ∈ (a.cap b x).area a.R) :
    Through (adjust a L ε b) x p ∧
    Function.Injective (fderiv ℝ (adjust a L ε b x) p) ∧
    (p ≠ (a.cap b x).v → (a.cap b x).c.Ω p = 0 →
      Radial (a.cap b x).c.Ω (adjust a L ε b x) p) := by
  obtain ⟨G, eq, sm, inj, rad⟩ :
      ∃ G, (∀ᶠ z in 𝓝 (x, p), adjust a L ε b z.1 z.2 = G z.1 z.2) ∧
        Through G x p ∧ Function.Injective (fderiv ℝ (G x) p) ∧
        (p ≠ (a.cap b x).v → (a.cap b x).c.Ω p = 0 → Radial (a.cap b x).c.Ω (G x) p) := by
    rcases lt_or_ge (L b x p 0) (π - 2*ε) with lo | hi
    · exact ⟨_, low s h.pos hp lo, s.smooth _ _ _ hp, s.inj _ _ _ hp,
        fun nv z => s.radial _ _ _ ⟨hp, z⟩ nv⟩
    · have a := h.zone _ _ _ hp hi
      exact ⟨_, a.2.mono (fun _ e => (high (m b) e).2), (m b).region a.1 _⟩
  have e : adjust a L ε b x =ᶠ[𝓝 p] G x :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually eq
  unfold Radial
  rw [e.fderiv_eq, e.self_of_nhds]
  exact ⟨sm.congr eq, inj, rad⟩

lemma top (m : (wing a b).Valid) (he : 0 < ε)
    (hp : Zone a L b x p) (hi : π - ε < L b x p 0) :
    square (adjust a L ε b x p) = (wing a b).k x p * (a.cap b x).c.Ω p := by
  obtain ⟨t, e⟩ := high (ε := ε) m hp.2.self_of_nhds
  rw [e]
  exact hp.1.square_chart he (hi.trans_eq t)

lemma fits {Ω : V 4 → ℝ} {k : ℝ} {q : V 4}
    (pos : 0 < q 0) (le : q 0 ≤ π) (hk : 0 < k) (hp : 0 ≤ Ω p)
    (e : square q = k * Ω p) : Fits Ω p q := by
  rw [square, ← rad_sq] at e
  have hr := rad_nonneg (sp q)
  have h := sub_nonneg.mpr le
  have w := (sq_le_sq₀ hr h).mp (sub_nonneg.mp (e.symm ▸ mul_nonneg hk.le hp))
  refine ⟨⟨pos.le, by rarith [w], by rarith [w, pos]⟩, ?_⟩
  rw [← mul_eq_zero_iff_left hk.ne', ← e, sub_eq_zero, sq_eq_sq₀ h hr]
  constructor <;> intro g <;> rarith [g]

lemma Ready.pointed (h : Ready a L ε) (ha : Prepared a r) (s : Sketch a L)
    (st : Straight a L) (m : ∀ b, (wing a b).Valid) :
    Pointed a (adjust a L ε) where
  high := by
    refine ⟨ε, h.pos, ?_⟩
    intro b x p hp hi
    change π - ε < L b x p 0 at hi
    have lo : π - 2*ε ≤ L b x p 0 := by rarith [hi, h.pos]
    have g := h.zone _ _ _ hp lo
    exact fits (q := adjust a L ε b x p) (h.room.trans_le lo) (s.time _ _ _ hp).1.2
      g.1.pos ((ha.sound _ _).Ω_nonneg hp) (top (m b) h.pos g hi)
  ratio b x := by
    refine ⟨_, (m b).smooth_k x, (m b).k_pos x, ?_⟩
    have v := vertex ha b x
    have hi : π - ε < L b x (a.cap b x).v 0 := by
      rw [(s.time _ _ _ v).2.2.mpr rfl]; rarith [h.pos]
    filter_upwards [(m b).good x, eventually_eventually_nhds.mpr (st b x),
      ((s.smooth _ _ _ v).eval 0).ten.eventually (lt_mem_nhds hi)]
      with _ good eq hi using top (m b) h.pos ⟨good, eq⟩ hi

public theorem provide [Static.API] : MorseAPI where
  build _ ha s st := by
    have m := valid ha
    obtain ⟨ε, h⟩ := ready s st m (fun b => s.band ha b (half_pos Real.pi_pos))
    refine ⟨_, ?_, h.pointed ha s st m⟩
    exact s.change ha (fun _ _ _ hp => (h.conditions s m hp).1)
      (fun _ _ _ hp => (h.conditions s m hp).2.1)
      (fun _ _ _ hp nv => (h.conditions s m hp.1).2.2 nv hp.2)
      (fun _ _ _ => rfl) ⟨_, h.room, fun _ _ _ hp => low s h.pos hp⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Gauge.Morse.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Morse

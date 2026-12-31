module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Rim.RInfinityMatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.NullBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTSecond
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorConformal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Boundary Hessian and alternative-collar charts (V.R4)

* `boundary_hess`: vanishing Hessian on the edge of a normalized collar.
* `Window`: chart of an arbitrary collar and associated rim/port for
  comparing with the standard one, together with application of the
  vanishing Hessian result.

In `Slack` we'll apply the comparison machinery and globalize.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped Accelerate

section
namespace Global.Rim

/-!
## Boundary Hessian lemma (V.R4)

At an edge point x of any C¹ normalized collar, consider with a fixed inward v

    t Ric(x+t v)                  (conformal Ricci).

By conformal transformation and physical vacuum, this has a limit as
t → 0+, jointly with v near the given inward vector. It will suffice to
show that limit is zero. In the expressions for Ric in terms of Christoffel
symbols, which are continuous, the factor t changes any x derivative into
a v derivative. So we can integrate by parts in v.
-/

namespace Zoom

open MeasureTheory

abbrev V := X 4 → ℝ

def test (x : X 4) (φ f : V) (t : ℝ) (v : X 4) :=
  φ v * (t * f (x+t•v))

/-- Weak vanishing under the zoom, against one test function. -/
structure Weak (x : X 4) (φ f : V) : Prop where
  int : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (test x φ f t)
  lim : Tendsto (fun t => ∫ v, test x φ f t v) (𝓝[>] 0) (𝓝 0)

variable {x : X 4} {φ f g : V}

lemma int_mul (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hf : ∀ v ∈ tsupport φ, ContinuousAt f v) :
    Integrable (fun v => φ v * f v) := by
  apply Continuous.integrable_of_hasCompactSupport _ hk.mul_right
  exact continuous_of_tsupport fun v hv =>
    hc.continuousAt.mul (hf v (tsupport_mul_subset_left hv))

lemma integral_lim (hc : Continuous φ) (hk : HasCompactSupport φ) (F : ℝ × X 4 → ℝ)
    (hf : Tendsto F (𝓝 (0, x)) (𝓝 0)) :
    Tendsto (fun t : ℝ => ∫ v, φ v * F (t, x+t•v)) (𝓝[>] 0) (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (volume.real (tsupport φ))
  have ev : ∀ᶠ t in 𝓝 0, ∀ v ∈ tsupport φ, ‖φ v * F (t, x+t•v)‖ ≤ δ := by
    apply hk.eventually_forall_of_forall_eventually
    intro v _
    have he : Tendsto (fun z => (z.1, x+z.1•z.2)) (𝓝 ((0 : ℝ), v)) (𝓝 (0, x)) := by
      simpa using (continuous_fst.prodMk
        (continuous_const.add (continuous_fst.smul continuous_snd))).tendsto ((0 : ℝ), v)
    exact ((hc.comp continuous_snd).continuousAt.tendsto.mul (hf.comp he)).norm.eventually
      (ge_mem_nhds (by simpa))
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with t ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ)]
  · exact (norm_setIntegral_le_of_norm_le_const hk.measure_lt_top ht).trans_lt (by rwa [mul_comm])
  · exact fun v hv => by simp [image_eq_zero_of_notMem_tsupport hv]

lemma weak_cont (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hf : ContinuousAt f x)
    (ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v ∈ tsupport φ, ContinuousAt f (x+t•v)) :
    Weak x φ f := by
  constructor
  · filter_upwards [ev] with t ht
    unfold test
    apply int_mul hc hk
    intro v hv
    exact continuousAt_const.mul
      ((ht v hv).comp (f := fun v => x+t•v) (by fun_prop))
  · refine integral_lim hc hk (fun z => z.1 * f z.2) ?_
    simpa using (continuous_fst.tendsto ((0 : ℝ), x)).mul (hf.tendsto.comp continuousAt_snd)

lemma weak_deriv (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (hf : ContinuousAt f x) {w : X 4}
    (ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v ∈ tsupport φ, CAt 1 f (x+t•v) ∧
      fderiv ℝ f (x+t•v) w = g (x+t•v)) :
    Weak x φ g := by
  let ψ v := fderiv ℝ φ v w
  let F y := f y - f x
  have kp : HasCompactSupport ψ := hk.fderiv_apply ℝ w
  have cp : Continuous ψ :=
    (hc.continuous_fderiv (by decide)).clm_apply continuous_const
  have sub : tsupport ψ ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ w
  have hF : Tendsto F (𝓝 x) (𝓝 0) := by simpa [F] using hf.tendsto.sub_const (f x)
  have lim := (integral_lim cp kp (F ∘ Prod.snd) (x := x) (hF.comp continuousAt_snd)).neg
  rw [neg_zero] at lim
  suffices H : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (test x φ g t) ∧
      ∫ v, test x φ g t v = -∫ v, ψ v * F (x+t•v) from
    ⟨H.mono (fun _ h => h.1), lim.congr' (H.mono fun _ h => h.2.symm)⟩
  filter_upwards [ev] with t ht
  let G v := F (x+t•v)
  have cr (v) (hv : v ∈ tsupport φ) : CAt 1 G v :=
    ((ht v hv).1.chain (f := fun v => x+t•v) (by unfold CAt; fun_prop)).sub contDiffAt_const
  have eq : test x φ g t = fun v => φ v * fderiv ℝ G v w := by
    funext v
    unfold test
    by_cases hv : v ∈ tsupport φ
    · have hd := (ht v hv).1.diff1.hasFDerivAt.comp v (f := fun v => x+t•v)
        (((hasFDerivAt_id _).const_smul t).const_add x)
      have hd' : HasFDerivAt G _ v := hd.sub_const (f x)
      rw [hd'.fderiv]; simp [(ht v hv).2]
    · simp [image_eq_zero_of_notMem_tsupport hv]
  rw [eq]
  have int : Integrable (fun v => φ v * fderiv ℝ G v w) :=
    int_mul hc.continuous hk fun v hv =>
      ((cr v hv).fderiv_c (l := 0) (by decide)).continuousAt.clm_apply continuousAt_const
  exact ⟨int, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (int_mul cp kp fun v hv => (cr v (sub hv)).continuousAt)
    int (int_mul hc.continuous hk fun v hv => (cr v hv).continuousAt)
    (fun v _ => hc.contDiffAt.differentiableAt (by decide)) (fun v hv => (cr v hv).diff1)⟩

lemma Weak.zero : Weak x φ 0 := by
  constructor
  · unfold test; simp
  · simp [test]

lemma Weak.sub (hf : Weak x φ f) (hg : Weak x φ g) : Weak x φ (f-g) := by
  have eq : test x φ (f-g) = fun t => test x φ f t - test x φ g t := by
    funext t v; simp [test, mul_sub]
  constructor
  · rw [eq]; filter_upwards [hf.int, hg.int] with t h k using h.sub k
  · rw [eq]
    simpa only [sub_zero] using! (hf.lim.sub hg.lim).congr'
      ((hf.int.and hg.int).mono fun _ h => (integral_sub h.1 h.2).symm)

lemma Weak.add (hf : Weak x φ f) (hg : Weak x φ g) : Weak x φ (f+g) := by
  simpa using hf.sub (Weak.zero.sub hg)

lemma Weak.sum {ι : Type} {f : ι → V} (h : ∀ i, Weak x φ (f i)) (s : Finset ι) :
    Weak x φ (fun y => ∑ i ∈ s, f i y) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => Weak.add) Weak.zero (fun i _ => h i)

def component (i j k : Fin 4) : Arr3 4 →L[ℝ] ℝ :=
  let p : Arr3 4 →L[ℝ] Mat 4 := ContinuousLinearMap.proj i
  let q : Mat 4 →L[ℝ] X 4 := ContinuousLinearMap.proj j
  let r : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj k
  r.comp (q.comp p)

lemma weak_ric {R : Rim} (full : R.Full) (hx : x ∈ R.D)
    (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v ∈ tsupport φ, x+t•v ∈ R.inner)
    (i j : Fin 4) :
    Weak x φ (fun y => ric R.h y i j) := by
  let Γ := christ R.h
  have ix := full x hx
  have cx : ContinuousAt Γ x := (christ_reg (k := 0) ix.reg ix.det).continuousAt
  have ci {y} (hy : y ∈ R.inner) : CAt 1 Γ y :=
    let iy := R.inner_reg _ hy.1 hy.2
    christ_reg iy.reg iy.det
  have d (i j k l : Fin 4) : Weak x φ (fun y => pd l Γ y i j k) := by
    let c := component i j k
    apply weak_deriv (w := axis _ l) hc hk (c.continuous.continuousAt.comp cx)
    filter_upwards [ev] with t ht v hv
    have reg := ci (ht v hv)
    refine ⟨c.contDiff.contDiffAt.comp _ reg, ?_⟩
    rw [fderiv_comp _ c.differentiableAt reg.diff1, c.fderiv]
    rfl
  have p (i j k l m n : Fin 4) : Weak x φ (fun y => Γ y i j k * Γ y l m n) := by
    have ct := (component i j k).continuous.mul (component l m n).continuous
    refine weak_cont hc.continuous hk (ct.continuousAt.comp cx) ?_
    exact ev.mono fun _ ht v hv => ct.continuousAt.comp (ci (ht v hv)).continuousAt
  exact Weak.sum (fun a => ((d a j i a).sub (d a a i j)).add
    (Weak.sum (fun c => (p a a c c j i).sub (p a j c c a i)) Finset.univ)) Finset.univ

lemma read_limit {U : Set (X 4)}
    (weak : ∀ φ : V, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v ∈ tsupport φ, x+t•v ∈ U) → Weak x φ f)
    {v : X 4} {c : ℝ}
    (mem : ∀ᶠ z in 𝓝[>] (0:ℝ) ×ˢ 𝓝 v, x+z.1•z.2 ∈ U)
    (lim : Tendsto (fun z => z.1 * f (x+z.1•z.2)) (𝓝[>] (0:ℝ) ×ˢ 𝓝 v) (𝓝 c)) :
    c = 0 := by
  by_contra ne
  obtain ⟨a, ha, hac⟩ := exists_between (mul_self_pos.mpr ne)
  obtain ⟨I, hI, S, hS, e⟩ := mem_prod_iff.mp
    (mem.and ((lim.const_mul c).eventually (lt_mem_nhds hac)))
  obtain ⟨φ, sub, hk, hf, b, one⟩ := exists_contDiff_tsupport_subset (n := 1) hS
  have w := weak φ hf hk (by
    filter_upwards [hI] with t ht v hv
    exact (e (show (t, v) ∈ I ×ˢ S from ⟨ht, sub hv⟩)).1)
  have nn : 0 ≤ φ := fun v => (b (mem_range_self v)).1
  have ii : Integrable φ := hf.continuous.integrable_of_hasCompactSupport hk
  have p := integral_pos_of_integrable_nonneg_nonzero hf.continuous ii nn
    (show φ v ≠ 0 from one ▸ one_ne_zero)
  have L := w.lim.const_mul c
  rw [mul_zero] at L
  apply (mul_pos ha p).not_ge
  apply ge_of_tendsto L
  filter_upwards [hI, w.int] with t ht hi
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono (ii.const_mul a) (hi.const_mul c)
  intro u
  change a * φ u ≤ c * (φ u * _)
  by_cases hu : u ∈ tsupport φ
  · have lt : a < c * (t * f (x+t•u)) := (e (show (t, u) ∈ I ×ˢ S from ⟨ht, sub hu⟩)).2
    rw [mul_left_comm c, mul_comm a]
    exact mul_le_mul_of_nonneg_left lt.le (nn u)
  · simp [image_eq_zero_of_notMem_tsupport hu]

end Zoom

variable {R : Rim} {x : X 4}

lemma omega_ric (hx : x ∈ R.inner) (vac : ric R.metric x = 0) :
    R.omega x • ric R.h x =
      (3 * (R.G x / R.omega x) - box R.h R.omega x) • R.h x - (2:ℝ) • hess R.h R.omega x := by
  have eq := ric_conformal (R.inner_reg x hx.1 hx.2) (R.smooth x hx.1) hx.2.ne'
  change ric R.metric x = _ at eq
  rw [vac] at eq
  rw [show (R.h x).inv.bil (gradCov R.omega x) (gradCov R.omega x) = R.G x from rfl] at eq
  funext i j
  have e := congrFun (congrFun eq i) j
  norm_num at e ⊢
  field_simp [hx.2.ne'] at e ⊢
  linear_combination -e

lemma cone_limit (full : R.Full) (hx : x ∈ R.edge)
    (vac : ∀ y ∈ R.inner, ric R.metric y = 0)
    (null : R.G x = 0)
    {v : X 4} (inward : 0 < fderiv ℝ R.omega x v) :
    let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝 v
    (∀ᶠ z in l, x+z.1•z.2 ∈ R.inner) ∧
    ∃ c : ℝ, Tendsto (fun z => z.1 • ric R.h (x+z.1•z.2)) l
      (𝓝 ((fderiv ℝ R.omega x v)⁻¹ • (c • R.h x - (2:ℝ) • hess R.h R.omega x))) := by
  intro l
  have reg := full x hx.1
  have sm := R.smooth x hx.1
  have ht : Tendsto Prod.fst l (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hv : Tendsto Prod.snd l (𝓝 v) := tendsto_snd
  have x₀ : Tendsto (fun _ => x) l (𝓝 x) := tendsto_const_nhds
  let y (z : ℝ × X 4) := x+z.1•z.2
  have hy : Tendsto y l (𝓝 x) := by simpa [y] using x₀.add (ht.smul hv)
  have ho := slope_lim (sm.lower (by decide)) x₀ hv ht
  have ev : ∀ᶠ z in l, 0 < z.1 ∧ y z ∈ R.inner := by
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
      hy (R.openD.mem_nhds hx.1), ho.eventually (lt_mem_nhds inward)] with z ht hd hp
    refine ⟨ht, hd, ?_⟩
    have p := mul_pos ht hp
    rw [← smul_eq_mul, smul_slopeAt, hx.2, sub_zero] at p; exact p
  have hc := (slope_lim (G_reg full hx.1) x₀ hv ht).div ho inward.ne'
  have hb := (box_reg (k := 0) reg.reg reg.det sm).continuousAt.tendsto.comp hy
  have he := (hess_reg (k := 0) reg.reg reg.det sm).continuousAt.tendsto.comp hy
  have hm := reg.reg.continuousAt.tendsto.comp hy
  refine ⟨ev.mono (fun _ h => h.2), _, ((ho.inv₀ inward.ne').smul
    ((((hc.const_mul 3).sub hb).smul hm).sub (he.const_smul (2:ℝ)))).congr' ?_⟩
  filter_upwards [ev] with z ez
  simp only [Pi.div_apply, Function.comp_apply, slopeAt,
    ite_eq_right ez.1.ne', hx.2, null, sub_zero, smul_eq_mul]
  rw [mul_div_mul_left _ _ (inv_ne_zero ez.1.ne'), ← omega_ric ez.2 (vac _ ez.2)]
  rw [smul_smul, show x + z.1 • z.2 = y z from rfl]
  congr 1
  field_simp [ez.2.2.ne', ez.1.ne']

theorem boundary_hess (full : R.Full) (hx : x ∈ R.edge)
    (vac : ∀ y ∈ R.inner, ric R.metric y = 0)
    (normalization : box R.h R.omega x = 0)
    (null : R.G x = 0)
    {v : X 4} (inward : 0 < fderiv ℝ R.omega x v) :
    hess R.h R.omega x = 0 := by
  obtain ⟨mem, c, lim⟩ := cone_limit full hx vac null inward
  have zero : (fderiv ℝ R.omega x v)⁻¹ •
      (c • R.h x - (2:ℝ) • hess R.h R.omega x) = 0 := by
    funext i j
    exact Zoom.read_limit (fun φ pc pk ev => Zoom.weak_ric full hx.1 pc pk ev i j)
      mem (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) j)
  simp only [smul_eq_zero, inv_eq_zero, inward.ne', false_or, sub_eq_zero] at zero
  have htrace := congrArg ((R.h x).trace) zero
  rw [Mat.trace_smul, Mat.trace_smul, (isMetric hx.1).trace_self, ← box, normalization] at htrace
  rw [show c = 0 by simpa [mul_eq_zero] using htrace, zero_smul] at zero
  exact (smul_eq_zero.mp zero.symm).resolve_left (by norm_num)

/-- The Hessian vanishes on the edge. -/
def Flat (R : Rim) := ∀ x ∈ R.edge, hess R.h R.omega x = 0

end Global.Rim
end

namespace NullBoundary

open Global

variable {S : ST}

/-! ## In a chart of the alternative collar -/

/-- A piece of one collar chart, with representatives across the edge. -/
structure Window (C : NullBoundary S) extends C.Patch where
  valid : C.Basic 0
  reg : S.Regular 2

variable {C : NullBoundary S}

lemma Basic.open_inner {k : ℕ∞} (h : C.Basic k) : RelOpen C.collar.pts C.inner := by
  refine ⟨fun _ hx => hx.1, fun p hp => ?_⟩
  exact (eventually_mem_nhdsWithin.and
    ((h.function.continuousOn h.atlas p hp.1).tendsto.eventually (lt_mem_nhds hp.2)))

namespace Window

variable (W : Window C) {x : X 4}

lemma chart : C.collar.IsChart 3 W.c := W.valid.atlas.isChart W.hc

def inner := {x ∈ W.D | 0 < W.o x}

lemma open_inner : IsOpen W.inner :=
  isOpen_iff_mem_nhds.mpr fun x hx =>
    inter_mem (W.op.mem_nhds hx.1) ((W.sm x hx.1).continuousAt (lt_mem_nhds hx.2))

lemma thick : Thick W.inner := thick_of_isOpen W.open_inner

lemma good : (Atlas.euclid W.inner).Good 3 := Atlas.good_euclid W.thick

lemma pt (hx : x ∈ W.c.box) : W.c.pt x ∈ C.collar.pts :=
  W.chart.isOpen.1 (W.chart.inv_maps hx)

lemma box_inner (hx : x ∈ W.inner) : x ∈ W.c.box :=
  (W.shape x hx.1).mpr hx.2.le

lemma pt_inner (hx : x ∈ W.inner) : W.c.pt x ∈ C.inner :=
  ⟨W.pt (W.box_inner hx), (W.oeq x hx.1 (W.box_inner hx)) ▸ hx.2⟩

local notation "M" => (ST.toAtlas (C.collar.sub C.inner))

include W in
lemma sub_good : (M).Good 3 := W.valid.atlas.sub W.valid.open_inner.thickSub

lemma sub_chart : (M).IsChart 3 (W.c.sub C.inner) :=
  W.chart.sub W.valid.atlas W.valid.open_inner.thickSub

lemma box_sub : W.inner ⊆ (W.c.sub C.inner).box :=
  fun _ hx => ⟨W.box_inner hx, W.pt_inner hx⟩

private lemma inner_chart :
    (M).IsChart 3 { (W.c.sub C.inner).inner W.inner with box := W.inner } := by
  have h := W.sub_chart.inner W.sub_good (relOpen_inter W.open_inner)
  unfold Chart.inner at h
  rw [inter_eq_self_of_subset_right W.box_sub] at h
  exact h

lemma pt_emb : (Atlas.euclid W.inner).Embedding M 3 W.c.pt :=
  W.inner_chart.embedding_pt W.sub_good

lemma pt_diff (hx : x ∈ W.inner) :
    (Atlas.euclid W.inner).diff M W.c.pt x = (W.c.jac (W.c.pt x)).inv :=
  W.inner_chart.diff_pt W.sub_good hx

abbrev map := C.place ∘ W.c.pt

lemma emb : (Atlas.euclid W.inner).Embedding S.toAtlas 3 W.map :=
  W.valid.embedding.comp W.pt_emb W.good W.sub_good W.reg.good (by decide)

abbrev g := Conf.physical W.h W.o
abbrev τ := W.c.cov C.collar.τ

lemma pull (hx : x ∈ W.inner) :
    (Atlas.euclid W.inner).pull S.toAtlas W.map S.g x = W.g x := by
  have h₁ : (M).Map S.toAtlas 1 C.place := W.valid.embedding.toMap.of_le (by decide)
  have h₂ : (Atlas.euclid W.inner).Map M 1 W.c.pt := W.pt_emb.toMap.of_le (by decide)
  rw [map, h₁.pull_comp h₂ W.good W.sub_good W.reg.good hx, Atlas.pull, W.pt_diff hx]
  have bx := W.box_inner hx
  rw [g, Conf.physical, W.heq x hx.1 bx, Chart.metric, W.valid.conformal _ (W.pt_inner hx),
    Mat.smul_pull, ← W.oeq x hx.1 bx, smul_smul, inv_pow,
    inv_mul_cancel₀ (pow_pos hx.2 2).ne', one_smul]

lemma near_g : CNear 2 W.g W.inner := by
  have h := Atlas.metric_euclid.mp (W.reg.metric.pull W.emb.toMap W.good W.reg.good)
  exact h.congr (fun _ hx => (W.pull hx).symm)

/-- Regularity improves in the interior, by pullback. -/
lemma inner_reg (hx : x ∈ W.inner) : MetricAt 2 W.h x := by
  refine ⟨?_, (W.metric x hx.1).symm, (W.metric x hx.1).det⟩
  have hn := W.open_inner.mem_nhds hx
  refine (((W.sm x hx.1).pow 2).smul ((W.near_g x hx).cAt hn)).congr_of_eventuallyEq ?_
  filter_upwards [hn] with y hy
  change _ = W.o y ^ 2 • W.g y
  rw [g, Conf.physical, smul_smul, inv_pow, mul_inv_cancel₀ (pow_pos hy.2 2).ne', one_smul]

/-- Local rim representative. -/
abbrev rim : Rim where
  D := W.D
  openD := W.op
  h := W.h
  omega := W.o
  regular := W.metric
  bound := W.bound
  inner_reg := fun _ d p => W.inner_reg ⟨d, p⟩
  smooth := W.sm

lemma box (hx : x ∈ W.rim.side) : x ∈ W.c.box := (W.shape x hx.1).mpr hx.2

lemma oriented (hx : x ∈ W.rim.side) : Oriented (W.h x) (W.τ x) := by
  rw [W.heq x hx.1 (W.box hx)]
  exact W.valid.regular.oriented_chart W.chart.toValid (W.box hx)

/-- We don't require continuous orientation representatives. -/
lemma marker (hx : x ∈ W.rim.side) :
    ∃ v, ∀ᶠ y in 𝓝[W.rim.side] x, Timelike (W.h y) (W.τ y) v := by
  obtain ⟨v, hv⟩ := W.valid.regular.orient W.c W.hc x (W.box hx)
  refine ⟨v, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hv.filter_mono (nhdsWithin_mono x (fun _ => W.box))]
    with y hy ht
  rwa [W.heq y hy.1 (W.box hy)]

lemma phys_reg : (ST.coord W.inner W.g W.τ).Regular 2 := by
  refine ST.regular_coord_iff.mpr ⟨W.thick, fun x hx => (W.oriented ⟨hx.1, hx.2.le⟩).smul
    (pow_pos (inv_pos.mpr hx.2) 2), W.near_g, ?_⟩
  intro x hx
  have sub : W.inner ⊆ W.rim.side := fun _ h => ⟨h.1, h.2.le⟩
  obtain ⟨v, hv⟩ := W.marker (sub hx)
  refine ⟨v, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hv.filter_mono (nhdsWithin_mono x sub)] with y hy ht
  exact (timelike_smul (pow_pos (inv_pos.mpr hy.2) 2)).mpr ht

lemma future : (ST.coord W.inner W.g W.τ).PreservesFuture S W.map := by
  intro x hx v hv
  change x ∈ W.inner at hx
  have bx := W.box_inner hx
  have h₁ : (M).Map S.toAtlas 1 C.place := W.valid.embedding.toMap.of_le (by decide)
  have h₂ : (Atlas.euclid W.inner).Map M 1 W.c.pt := W.pt_emb.toMap.of_le (by decide)
  rw [map, h₁.diff_comp h₂ W.good W.sub_good W.reg.good hx, W.pt_diff hx, Mat.mm_mv]
  apply W.valid.future _ ⟨W.pt bx, W.pt_inner hx⟩
  have hp := W.chart.inv_maps bx
  apply (ST.future_chart W.chart.toValid hp _).mp
  rw [W.chart.right bx, Mat.mv_inv_mv (W.chart.det _ hp), ← W.heq x hx.1 bx]
  exact (future_smul (pow_pos (inv_pos.mpr hx.2) 2)).mp hv

/-- Interior isometry. -/
abbrev port : W.rim.Port S where
  τ := W.τ
  reg := W.phys_reg
  place := W.map
  emb := ⟨W.emb.of_le (by decide), fun _ hx => W.pull hx, W.future⟩

lemma vac (vac : S.Vacuum 0) (x) (hx : x ∈ W.inner) : ric W.g x = 0 := by
  have h := vac.of_iso W.port.emb.iso W.phys_reg W.reg
  have m : MetricAt 2 W.g x :=
    Conf.metric_physical (W.inner_reg hx) (W.sm _ hx.1) hx.2.ne'
  rw [← W.phys_reg.ric_coord hx m]
  simpa only [zero_smul] using! h x hx

lemma rep_o (hx : x ∈ W.D) : RepAt 2 (C.Ω ∘ W.c.pt) W.c.box x W.o := by
  refine ⟨?_, W.sm _ hx⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (W.op.mem_nhds hx), self_mem_nhdsWithin]
    with y hy hb using W.oeq y hy hb

lemma rep_h (full : W.rim.Full) (hx : x ∈ W.D) : W.c.RepMetricAt 1 C.collar.g x W.h := by
  refine ⟨?_, full _ hx⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (W.op.mem_nhds hx), self_mem_nhdsWithin]
    with y hy hb using W.heq y hy hb

lemma normal {p} (hp : p ∈ W.c.dom) (hx : W.c.coord p ∈ W.D) :
    (W.c.jac p).mv (C.normal p) = W.rim.N (W.c.coord p) := by
  have eq := ((W.valid.function p (W.chart.isOpen.1 hp)).of_le
    (show 1 ≤ 2 by decide)).grad_rep W.valid.atlas W.chart hp ((W.rep_o hx).of_le (by decide))
  change _ = (W.h (W.c.coord p)).inv.mv _
  rw [NullBoundary.normal, eq, W.heq _ hx (W.chart.maps hp), Chart.metric, W.chart.left hp,
    Mat.inv_pull, Mat.inv_inv (W.chart.det _ hp), Mat.pull, Mat.mm_mv, Mat.mm_mv, Mat.tp_tp]
  rfl

lemma edge_pt (hx : x ∈ W.rim.edge) : W.c.pt x ∈ C.edge :=
  ⟨W.pt (W.box (Rim.edge_side hx)), (W.oeq x hx.1 (W.box (Rim.edge_side hx))).symm.trans hx.2⟩

lemma light (hx : x ∈ W.rim.edge) : Lightlike (W.h x) (W.τ x) (W.rim.N x) := by
  have bx := W.box (Rim.edge_side hx)
  have hp := W.chart.inv_maps bx
  have hv := (ST.lightlike_chart W.chart.toValid hp _).mpr (W.valid.null _ (W.edge_pt hx))
  rw [W.normal hp (by rw [W.chart.right bx]; exact hx.1), W.chart.right bx,
    ← W.heq x hx.1 bx] at hv
  exact hv

lemma null (hx : x ∈ W.rim.edge) : W.rim.G x = 0 :=
  (Rim.G_bil hx.1).symm.trans (W.light hx).1

lemma box_zero (v : C.Valid) (full : W.rim.Full) (hx : x ∈ W.rim.edge) :
    StableAttractors.box W.h W.o x = 0 := by
  have bx := W.box (Rim.edge_side hx)
  have d : W.c.coord (W.c.pt x) ∈ W.D := by rw [W.chart.right bx]; exact hx.1
  have eq := v.regular.box_chart (W.chart.of_le (by decide))
    (W.chart.inv_maps bx) (W.rep_h full d) (W.rep_o d)
  rw [W.chart.right bx] at eq
  exact eq.symm.trans (v.normalization _ (W.edge_pt hx))

lemma transverse (hx : x ∈ W.rim.edge) : ∃ v, W.rim.Dry (x, v) := by
  have xs := Rim.edge_side hx
  -- Null-project a transverse vector.
  let u := -(W.rim.h x).inv.mv (W.τ x)
  have pos : 0 < W.rim.q (x, u) := by
    rw [Rim.q, ← Rim.N_bil hx.1, Mat.bil_neg_right, neg_neg,
      (W.oriented xs).isMetric.bil_inv_mv_right, dotProduct_comm]
    exact (W.light hx).2
  exact ⟨(Rim.Projection.π W.rim (x, u)).2, Rim.Projection.good xs pos (W.null hx), hx.2⟩

lemma flat (vac : S.Vacuum 0) (val : C.Valid) (full : W.rim.Full) : W.rim.Flat := by
  intro x hx
  obtain ⟨v, hv⟩ := W.transverse hx
  exact Rim.boundary_hess full hx (W.vac vac) (W.box_zero val full hx) (W.null hx) (v := -v)
    (by rw [map_neg]; exact hv.1.pos)

lemma boundary_hessian (vac : S.Vacuum 0) (v : C.Valid)
    (full : W.rim.Full) (hx : x ∈ W.rim.edge) :
    C.collar.hess C.Ω (W.c.pt x) = 0 := by
  have bx := W.box (Rim.edge_side hx)
  have d : W.c.coord (W.c.pt x) ∈ W.D := by rw [W.chart.right bx]; exact hx.1
  have z : hess W.h W.o x = 0 := W.flat vac v full x hx
  rw [v.regular.hess_chart (W.chart.of_le (by decide)) (W.chart.inv_maps bx)
    (W.rep_h full d) (W.rep_o d), W.chart.right bx, z, Mat.zero_pull]

end Window

lemma Valid.basic (h : C.Valid) : C.Basic 0 :=
  { h.toBasic with regular := h.regular.of_le (by decide) }

lemma Valid.window (h : C.Valid) (reg : S.Regular 2) {p : C.collar} (hp : p ∈ C.edge) :
    ∃ W : Window C, W.rim.Full ∧ ∃ x ∈ W.rim.edge, W.c.pt x = p := by
  obtain ⟨c, hc, cp⟩ := h.atlas.cover p hp.1
  have chart := h.regular.good.isChart hc
  have bx := chart.maps cp
  obtain ⟨o, ho, e, s⟩ := h.shape c hc _ bx
  have rep := h.regular.repMetric chart
  let g := c.repMetric 1 C.collar.g
  have gm : ∀ᶠ y in 𝓝 (c.coord p), MetricAt 1 g y := by
    filter_upwards [(rep.reg _ bx).eventually (by decide),
      eventually_eventually_nhds.mpr (rep.metric _ bx)] with y hy m
    exact ⟨hy, m.mono (fun _ h => h.symm), m.self_of_nhds.det⟩
  obtain ⟨D, sub, op, d⟩ := mem_nhds_iff.mp
    (gm.and ((ho.eventually (by decide)).and (s.and (eventually_nhdsWithin_iff.mp e))))
  refine ⟨⟨⟨c, hc, D, op, g, o, fun _ hy => (sub hy).1.lower (by decide),
    fun _ hy => halfBound (sub hy).1 (sub hy).2.1.continuousAt,
    fun _ hy => (sub hy).2.1, fun _ hy => (sub hy).2.2.1,
    fun _ _ hb => rep.eq hb, fun _ hy => (sub hy).2.2.2⟩, h.basic, reg⟩,
    fun _ hy => (sub hy).1, _, ⟨d, ?_⟩, chart.left cp⟩
  change o (c.coord p) = 0
  rw [e.self_of_nhdsWithin bx, Function.comp_apply, chart.left cp, hp.2]

lemma Competes.window (h : C.Competes) (reg : S.Regular 2)
    {p : C.collar} (hp : p ∈ C.edge) :
    ∃ W : Window C, Nonempty (Shadow W.rim.edge W.h W.o) ∧
      ∃ x ∈ W.rim.edge, W.c.pt x = p := by
  obtain ⟨W, sh, x, hx, hx0, e⟩ := h.cover p hp
  exact ⟨⟨W, h.toBasic, reg⟩, sh, x, ⟨hx, hx0⟩, e⟩

/-- In vacuum the competitors include the divergence-free C¹ collars. -/
lemma Valid.competitor (h : C.Valid) (reg : S.Regular 2) (vac : S.Vacuum 0) :
    C.Competes ∧ ∀ p ∈ C.edge, C.collar.hess C.Ω p = 0 := by
  refine ⟨⟨h.basic, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨W, full, x, hx, e⟩ := h.window reg hp
    refine ⟨W.toPatch, ⟨⟨W.h, fun _ m => full _ m.1, fun _ _ => rfl, ?_⟩⟩, x, hx.1, hx.2, e⟩
    intro y hy v _
    have z : hess W.h W.o y = 0 := W.flat vac h full y hy
    rw [z, Mat.zero_bil]
  · intro p hp
    obtain ⟨W, full, x, hx, rfl⟩ := h.window reg hp
    exact W.boundary_hessian vac h full hx

end NullBoundary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Cartan
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NewtonianGravity.Attitude
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.FullPort

open Filter Symp ContinuousLinearMap
open scoped ContDiff FastNormed RealInnerProductSpace Topology

/-! ### Reflection subspaces -/

variable {x : FullPort}

private lemma neg_fixed {x : Pair} (h : -x = x) : x = 0 :=
  Prod.ext (eq_zero_of_neg_eq (congrArg Prod.fst h))
    (eq_zero_of_neg_eq (congrArg Prod.snd h))

lemma of_meridian (h : meridian x = x) :
    x.1.1 = 0 ∧ x.2.1.1 = 0 :=
  ⟨neg_fixed (congrArg (fun z => z.1.1) h), neg_fixed (congrArg (fun z => z.2.1.1) h)⟩

public lemma of_equator (h : equator x = x) :
    x.1.2 = 0 ∧ x.2.1.2 = 0 :=
  ⟨neg_fixed (congrArg (fun z => z.1.2) h), neg_fixed (congrArg (fun z => z.2.1.2) h)⟩

lemma of_both (h : meridian x = x) (h' : equator x = x) :
    x = axial x.2.2 := by
  obtain ⟨a, b⟩ := of_meridian h
  obtain ⟨c, d⟩ := of_equator h'
  exact Prod.ext (Prod.ext a c) (Prod.ext (Prod.ext b d) rfl)

public lemma equator_plane (z : ℝ × Port 2) : equator (plane z) = plane z := by
  change (((0, z.1), -0), (z.2.1, -0), z.2.2) = _
  rw [neg_zero]
  rfl

private lemma of_neg (h : meridian x = -x) : x.2.2 = 0 :=
  neg_fixed (congrArg (fun z => z.2.2) h.symm)

/-! ### Linear response -/

/-- Project east center and last pair. -/
def side : FullPort →L[ℝ] Port 2 :=
  ((fst ℝ Pair Pair).prodMap (ContinuousLinearMap.id ℝ Pair)) ∘L snd ℝ _ _

lemma side_apply (x : FullPort) : side x = (x.2.1.1, x.2.2) := rfl

/-- East center only. -/
def bend : Pair →L[ℝ] FullPort :=
  planeL ∘L (0 : Pair →L[ℝ] ℝ).prod (inl ℝ _ _)

lemma bend_apply (x : Pair) : bend x = (0, (x, 0), 0) := rfl

def spinVector : FullPort := plane (1, 0)

/-- East response matrix of a linear map. -/
def response (F : FullPort →L[ℝ] FullPort) : Pair →L[ℝ] Pair :=
  fst ℝ _ _ ∘L side ∘L F ∘L bend

lemma response_apply (F : FullPort →L[ℝ] FullPort) (x : Pair) :
    response F x = (F (bend x)).2.1.1 := rfl

variable {ρ σ : ℝ} {f : FullPort → FullPort} {w : Pair}

namespace Aligned

local notation "F" => fderiv ℝ f (axial w)
local notation "M" => response F

variable (h : Aligned ρ σ f w)
include h

lemma centered : ∀ᶠ v in 𝓝 w, f (axial v) = axial (f (axial v)).2.2 := by
  filter_upwards [axial_continuous.continuousAt.eventually (h.mer.and h.eqr)] with v hv
  obtain ⟨hm, he⟩ := hv
  rw [meridian_axial] at hm
  rw [equator_axial] at he
  exact of_both hm.symm he.symm

omit h in
private lemma comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {z : E} (hg : DifferentiableAt ℝ g z)
    (s : E →L[ℝ] E) (hs : s z = z) (he : g ∘ s =ᶠ[𝓝 z] s ∘ g) (x : E) :
    s (fderiv ℝ g z x) = fderiv ℝ g z (s x) := by
  have hg' := hg.hasFDerivAt
  have hl := s.hasFDerivAt.comp z hg'
  have hr : HasFDerivAt g (fderiv ℝ g z) (s z) := by rw [hs]; exact hg'
  exact DFunLike.congr_fun ((hl.congr_of_eventuallyEq he).unique (hr.comp z s.hasFDerivAt)) x

private lemma merF (x : FullPort) : meridian (F x) = F (meridian x) :=
  comm h.diff meridian (meridian_axial w) h.mer x

private lemma eqrF (x : FullPort) : equator (F x) = F (equator x) :=
  comm h.diff equator (equator_axial w) h.eqr x

private lemma plane_only (z : ℝ × Port 2) : (F (plane z)).2.1.2 = 0 :=
  (of_equator (by rw [h.eqrF, equator_plane])).2

private lemma bend_only (x : Pair) : (F (bend x)).2.1 = (M x, 0) :=
  Prod.ext rfl (h.plane_only (0, x, 0))

private lemma axial_only (v : Pair) : (F (axial v)).2.1 = 0 := by
  apply Prod.ext
  · exact (of_meridian (by rw [h.merF, meridian_axial])).2
  · exact (of_equator (by rw [h.eqrF, equator_axial])).2

private lemma bend_output (x : Pair) :
    ∃ a b : ℝ, F (bend x) = (((a, 0), (b, 0)), (M x, 0), 0) := by
  refine ⟨_, _, Prod.ext (Prod.ext (Prod.ext rfl (h.vertical_fderiv _))
    (Prod.ext rfl (h.north_fderiv _))) (Prod.ext (h.bend_only x) (of_neg ?_))⟩
  have e : meridian (bend x) = -bend x := by
    change ((-0, 0), (-x, 0), 0) = ((-0, -0), (-x, -0), -0)
    rw [neg_zero]
  rw [h.merF, e, map_neg]

omit h in
private lemma form_bend (r a b c d : ℝ) (x y : Pair) :
    formAt r (((a, 0), (b, 0)), (x, 0), 0) (((c, 0), (d, 0)), (y, 0), 0) =
      (r • canon ℝ) x y := by
  rw [formAt_apply, canon_apply, canon_apply]
  simp only [inner_zero_right, sub_self, zero_add, portForm, centerForm_three, prodForm_apply,
    map_zero, add_zero]
  rw [prodForm_apply]
  change r * (canon ℝ x y + canon ℝ 0 0) = _
  rw [map_zero, add_zero]
  rfl

lemma preserves : Preserves (ρ • canon ℝ) (σ • canon ℝ) M := by
  intro x y
  obtain ⟨a, b, hx⟩ := h.bend_output x
  obtain ⟨c, d, hy⟩ := h.bend_output y
  rw [← form_bend σ a b c d, ← hx, ← hy, h.symp]
  exact form_bend _ 0 0 0 0 x y

lemma invertible : (M).IsInvertible :=
  h.preserves.isInvertible ((isSymp_canon ℝ).smul h.left)

/-! ### The quadratic axial test -/

omit h in
private lemma quadratic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → ℝ} (hQ : Continuous Q) (sq : ∀ (t : ℝ) x, Q (t • x) = t^2 * Q x)
    {p : ℝ → E} {u : E} (hp : HasDerivAt p u 0) (hp0 : p 0 = 0)
    {a : ℝ → ℝ} (ha : Tendsto a (𝓝 0) (𝓝 1)) {v : E}
    (eq : ∀ᶠ t in 𝓝 0, σ * Q (p t) = ρ * Q (t • v) * a t) :
    σ * Q u = ρ * Q v := by
  have dp : Tendsto (fun t => t⁻¹ • p t) (𝓝[≠] (0 : ℝ)) (𝓝 u) := by
    simpa only [hp0, zero_add, sub_zero] using hp.tendsto_slope_zero
  rw [← mul_one (ρ * Q v)]
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.mul (hQ.continuousAt.tendsto.comp dp))
    (tendsto_const_nhds.mul (ha.mono_left nhdsWithin_le_nhds)) ?_
  filter_upwards [eq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht hn
  change t ≠ 0 at hn
  rw [Function.comp_apply, sq, mul_left_comm, ht, ← mul_assoc,
    mul_left_comm _ ρ, ← sq, inv_smul_smul₀ hn]

open Geographic

private def forward (s : Center 3) := wedgeMap (attFrame s) (front 3)

omit h in
private lemma cosine : Tendsto (fun s => ⟪front 3, forward s⟫) (𝓝 0) (𝓝 1) := by
  have tp : ContinuousAt forward 0 := (pole_analytic _ _).continuousAt
  have t := (tendsto_const_nhds (x := front 3)).inner (𝕜 := ℝ) tp
  have e : ⟪front 3, forward 0⟫ = 1 := by
    rw [forward, attFrame_zero, wedgeMap_one, one_apply_eq_self, front_three, inner_axis_axis]
    simp
  exact e ▸ t

omit h in
private lemma axial_momentum (σ : ℝ) (x : FullPort) :
    ⟪mom σ x, forward x.1⟫ = σ * Center.area 3 x.2.1 := by
  rw [mom, forward, inner_attJ_wedgeMap_attFrame (.inr rfl), inner_attBodyJ_front]

omit h in
private lemma body (ρ : ℝ) (w : Pair) (v : Center 3) :
    mom ρ (0, v, w) = (ρ * Center.area 3 v) • front 3 := by
  change attJ (0 : Center 3) _ = _
  rw [attJ, attFrame_zero, wedgeMap_one, one_apply_eq_self]
  simp [attBodyJ]

/-- Along a line in the center variables, conservation projected on the *outgoing*
axis compares two quadratic quantities with a cosine factor tending to 1. -/
private lemma area (v : Center 3) :
    σ * Center.area 3 (F (0, v, 0)).2.1 = ρ * Center.area 3 v := by
  let p (t : ℝ) : FullPort := (0, t • v, w)
  have dp : HasDerivAt p (0, v, 0) 0 := by
    have dv := (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at dv
    exact (hasDerivAt_const ..).prodMk (dv.prodMk (hasDerivAt_const ..))
  have p0 : p 0 = axial w := by unfold p; rw [zero_smul]; rfl
  have tp : Tendsto p (𝓝 0) (𝓝 (axial w)) := p0 ▸ dp.continuousAt.tendsto
  obtain ⟨b, hb⟩ := h.value
  have q0 : f (p 0) = axial b := (congrArg f p0).trans hb
  have tq : Tendsto (f ∘ p) (𝓝 0) (𝓝 (axial b)) :=
    hb ▸ (h.diff.continuousAt.tendsto.comp tp)
  have df : HasDerivAt (fun t => (f (p t)).2.1) (F (0, v, 0)).2.1 0 :=
    h.diff.hasFDerivAt.snd.fst.comp_hasDerivAt_of_eq _ dp p0.symm
  refine quadratic ?_ ?_ df (by rw [q0]; rfl) (cosine.comp (continuousAt_fst.tendsto.comp tq)) ?_
  · exact continuous_area
  · exact fun _ _ => Center.area_smul ..
  filter_upwards [tp.eventually h.momentum] with t ht
  rw [← axial_momentum, ht, body, real_inner_smul_left]
  rfl

private lemma north_only (y : Pair) : (F (0, (0, y), 0)).2.1.1 = 0 := by
  refine (of_meridian ?_).2
  rw [h.merF]
  congr 1
  change ((-0, 0), (-0, y), 0) = _
  rw [neg_zero]
  rfl

private lemma split (x y : Pair) :
    (F (0, (x, y), 0)).2.1 = (M x, (F (0, (0, y), 0)).2.1.2) := by
  have e : (0, (x, y), 0) = bend x + (0, (0, y), 0) := by
    simp only [bend_apply, Prod.mk_add_mk, zero_add, add_zero]
  rw [e, map_add, Prod.snd_add, Prod.fst_add, h.bend_only]
  apply Prod.ext
  · rw [Prod.fst_add, h.north_only, add_zero]
  · exact zero_add _

omit h in
private lemma area_eq (r : ℝ) (x y : Pair) :
    (r • canon ℝ) x y = r * Center.area 3 (x, y) := by
  change r * canon ℝ x y = _
  rw [canon_apply, Center.area_three, Real.inner_apply, Real.inner_apply]

private lemma same_response (y : Pair) : (F (0, (0, y), 0)).2.1.2 = M y := by
  refine ((isSymp_canon ℝ).smul h.right).ext_left fun z => ?_
  obtain ⟨x, rfl⟩ := h.invertible.surjective z
  rw [h.preserves, area_eq, ← h.split, h.area, area_eq]

omit h in
private lemma decompose (a b u : ℝ) (c : Center 3) (w : Pair) :
    (((a, u), (b, 0)), c, w) =
      (0, c, 0) + u • spinVector + (((a, 0), (b, 0)), 0) + axial w := by
  change _ = _ + u • (((0, 1), 0), 0) + _ + _
  simp only [axial, Prod.mk_add_mk, Prod.smul_mk, smul_zero, smul_eq_mul,
    mul_zero, mul_one, zero_add, add_zero]
  change _ = (((0 + a, u + 0), (0 : Pair) + (b, 0)), c, w)
  rw [zero_add, add_zero, zero_add]

lemma center_response (a b u : ℝ) (x y v : Pair) :
    (F (((a, u), (b, 0)), (x, y), v)).2.1 =
      (M x + u • (F spinVector).2.1.1, M y) := by
  rw [decompose, map_add, map_add, map_add, map_smul, h.tilt]
  simp only [Prod.snd_add, Prod.fst_add, h.axial_only, add_zero, h.split x y, h.same_response]
  refine Prod.ext rfl ?_
  change M y + u • (F spinVector).2.1.2 = _
  rw [spinVector, h.plane_only, smul_zero, add_zero]

end Aligned

end OAI.MathematicalPhysics.NewtonianGravity.Two.FullPort

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Symp Triple
open scoped ContDiff FastNormed Topology

@[expose] public section

/-- A planar reduced passage `f` and a scaled spatial one `g` (`ScaleArgs`), with
duration/yaw pairs and coefficients of the affine response. -/
structure Ramp where
  f : ℝ × Port 2 → Port 2
  fee : ℝ × Port 2 → Pair
  g : ScaleArgs → Port 3
  scaledFee : ScaleArgs → Pair
  lin : Pair → Pair →L[ℝ] Pair
  bias : Pair → Pair

namespace Ramp

/-- The scaled map extends to scale zero with the *same* response matrix on
the two center pairs, and translation proportional to the spin (plane pair only).
The planar derivative determines both matrix and translation.

This statement takes the sections totalized beyond their natural domain; it promises
actual passages, but doesn't repeat domain assertions. In uses where section laws
are needed on the resulting scaled branches, use sections covering a scaling
neighborhood as in `Harbor.Cartanic`. -/
structure Valid (R : Ramp) (m : M) (h ρ ρ' : ℝ)
    (B B' : ℝ × Port 2 → RPt 2) (C C' : ℝ × Port 3 → RPt 3)
    (w w' : Pair) (t : ℝ) : Prop where
  value : R.f (0, 0, w) = (0, w')
  fee_value : R.fee (0, 0, w) = (t, 0)
  smooth : CAt ∞ R.f (0, 0, w)
  smooth_fee : CAt ∞ R.fee (0, 0, w)
  planar : ∀ᶠ z in 𝓝 (0, 0, w), Hop m h (B z) (B' (z.1, R.f z)) (R.fee z)
  centered : ∀ᶠ v in 𝓝 w, (R.f (0, 0, v)).1 = 0 ∧ (R.fee (0, 0, v)).2 = 0
  smooth_lin : CAt ∞ R.lin w
  smooth_bias : CAt ∞ R.bias w
  derivative : ∀ᶠ v in 𝓝 w, ∀ (u : ℝ) (x b : Pair),
    (fderiv ℝ R.f (0, 0, v) (u, x, b)).1 = R.lin v x + u • R.bias v
  preserves : ∀ᶠ v in 𝓝 w, Preserves (ρ • canon ℝ) (ρ' • canon ℝ) (R.lin v)
  invertible : ∀ᶠ v in 𝓝 w, (R.lin v).IsInvertible
  scaled : ∀ᶠ v in 𝓝 w, ∀ u : ℝ, u ≠ 0 → ∀ x : Center 3,
    R.g (0, u, x, v) = ((R.lin v x.1 + u • R.bias v, R.lin v x.2), (R.f (0, 0, v)).2) ∧
    R.scaledFee (0, u, x, v) = R.fee (0, 0, v) ∧
    CAt ∞ R.g (0, u, x, v) ∧
    CAt ∞ R.scaledFee (0, u, x, v) ∧
    ∀ᶠ p : ScaleArgs in 𝓝 (0, u, x, v), p.1 ≠ 0 →
      Hop m h (C p.input) (C' (p.1 * p.2.1, portScale p.1 (R.g p))) (R.scaledFee p)

end Ramp

open FullPort ContinuousLinearMap

/-! ### Smooth entry to the full chart -/

namespace ScaleArgs

variable {ρ u : ℝ} {x : Center 3} {w : Pair}

/-- Full variables from scaled labels. -/
def entry (ρ : ℝ) : ScaleArgs → FullPort := red ρ ∘ input

lemma entry_zero (ρ u : ℝ) (x : Center 3) (w : Pair) :
    entry ρ (0, u, x, w) = axial w := by
  have e := red_incl ρ (0, 0, w)
  change red ρ (0 * u, (0 : ℝ) • x, w) = _
  rw [zero_mul, zero_smul]
  exact e

private def k (ρ : ℝ) (p : ScaleArgs) : Pair :=
  (p.2.1, p.1 * (ρ * Center.area 3 p.2.2.1))

private lemma k_area (ρ : ℝ) (p : ScaleArgs) :
    ρ * Center.area 3 p.input.2.1 = p.1 * (k ρ p).2 := by
  change ρ * Center.area 3 (p.1 • p.2.2.1) = _
  rw [Center.area_smul, mul_left_comm ρ, pow_two, mul_assoc]
  rfl

private lemma k_analytic (ρ : ℝ) (p : ScaleArgs) : AnalyticAt ℝ (k ρ) p := by
  have h := analyticAt_id (𝕜 := ℝ) (z := p)
  exact (AnalyticAt.ngFst (AnalyticAt.ngSnd h)).prod ((AnalyticAt.ngFst h).mul (analyticAt_const.mul
    ((area_analytic _).comp (AnalyticAt.ngFst (AnalyticAt.ngSnd (AnalyticAt.ngSnd h))))))

private lemma k_lt (ρ : ℝ) (hu : u ≠ 0) :
    |(k ρ (0, u, x, w)).2| < |(k ρ (0, u, x, w)).1| := by
  simpa only [k, zero_mul, abs_zero] using abs_pos.mpr hu

lemma eventually_redOK (ρ : ℝ) (hu : u ≠ 0) :
    ∀ᶠ p in 𝓝 (0, u, x, w), p.1 ≠ 0 → RedOK ρ (input p) := by
  have t := (k_analytic ρ (0, u, x, w)).continuousAt
  filter_upwards [t.eventually
    ((isOpen_lt continuous_snd.abs continuous_fst.abs).eventually_mem (k_lt ρ hu))]
    with p hp h
  rw [RedOK, k_area]
  change _ < |p.1 * (k ρ p).1|
  rw [abs_mul, abs_mul]
  exact mul_lt_mul_of_pos_left hp (abs_pos.mpr h)

open Geographic in
lemma analyticAt_entry (ρ : ℝ) (hu : u ≠ 0) :
    AnalyticAt ℝ (entry ρ) (0, u, x, w) := by
  have e : entry ρ = fun p =>
      (((0, p.1 * p.2.1), (reducedAtt 3 0 (k ρ p).1 (k ρ p).2).2),
        p.1 • p.2.2.1, p.2.2.2) := by
    funext p
    have q : (p.1 * (k ρ p).2) / p.input.1 = (k ρ p).2 / (k ρ p).1 := by
      by_cases hp : p.1 = 0
      · simp [k, hp]
      · exact mul_div_mul_left _ _ hp
    rw [entry, Function.comp_apply, red, k_area, reducedAtt_three, q]
    rfl
  rw [e]
  have h := analyticAt_id (𝕜 := ℝ) (z := ((0, u, x, w) : ScaleArgs))
  have g := (attitude_analytic _ (k_lt (x := x) (w := w) ρ hu)).comp (k_analytic _ _)
  exact ((analyticAt_const.prod ((AnalyticAt.ngFst h).mul (AnalyticAt.ngFst
    (AnalyticAt.ngSnd h)))).prod (AnalyticAt.ngSnd g)).prod
    (((AnalyticAt.ngFst h).smul (AnalyticAt.ngFst (AnalyticAt.ngSnd (AnalyticAt.ngSnd h)))).prod
      (AnalyticAt.ngSnd (AnalyticAt.ngSnd (AnalyticAt.ngSnd h))))

private lemma derivative (ρ : ℝ) (hu : u ≠ 0) :
    ∃ b : ℝ, fderiv ℝ (entry ρ) (0, u, x, w) (1, 0) = (((0, u), (b, 0)), x, 0) := by
  let p (t : ℝ) : ScaleArgs := (t, u, x, w)
  have dp : HasDerivAt p (1, 0) 0 := (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const ..)
  have d := (analyticAt_entry (x := x) (w := w) ρ hu).differentiableAt.hasFDerivAt
  have dl := d.comp_hasDerivAt 0 dp
  have da : HasDerivAt (fun t : ℝ => t * u) u 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const u
  have db := ((hasDerivAt_id' (0 : ℝ)).smul_const x).prodMk (hasDerivAt_const 0 w)
  obtain ⟨b, hb⟩ := flat_fderiv dl.differentiableAt rfl da.hasFDerivAt db.hasFDerivAt 1
  refine ⟨b, ?_⟩
  rw [dl.hasFDerivAt.fderiv] at hb
  simpa using! hb

end ScaleArgs

end

open FullPort ContinuousLinearMap

/-! ### Division in the first variable -/

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

private def divFirst (f : ℝ × E → G) : ℝ × E → G :=
  divLast (f ∘ Prod.swap) ∘ Prod.swap

private lemma division {f : ℝ × E → G} {x : E} (hf : CAt ∞ f (0, x))
    (hz : ∀ᶠ y in 𝓝 x, f (0, y) = 0) :
    CAt ∞ (divFirst f) (0, x) ∧
      divFirst f (0, x) = fderiv ℝ f (0, x) (1, 0) ∧
      ∀ᶠ p in 𝓝 (0, x), p.1 • divFirst f p = f p := by
  have hs : CAt ∞ (f ∘ Prod.swap) (x, 0) :=
    hf.comp (f := Prod.swap) _ (cAt_snd.prodMk cAt_fst)
  refine ⟨(hs.divLast (by simp)).comp (f := Prod.swap) _ (cAt_snd.prodMk cAt_fst), ?_, ?_⟩
  · change divLast (f ∘ Prod.swap) (x, 0) = _
    have ds := (snd ℝ E ℝ).hasFDerivAt (x := (x, 0))
    have d := (hf.differentiableAt (by decide)).hasFDerivAt
    rw [divLast_zero, (d.comp (f := Prod.swap) _ (ds.prodMk (fst ℝ E ℝ).hasFDerivAt)).fderiv]
    rfl
  · have e := ContDiffAt.eventually_smul_divLast hs.contDiffAt (by decide)
    have t : Tendsto Prod.swap (𝓝 ((0 : ℝ), x)) (𝓝 (x, 0)) := continuous_swap.tendsto _
    filter_upwards [t.eventually e, continuousAt_snd.eventually hz] with p he hz
    exact he.trans (by rw [Function.comp_apply, Function.comp_apply]; simp [hz])

end

/-! ### From the full passage to the two direct maps -/

namespace Ramp

open ScaleArgs

section
variable (ρ : ℝ) (F : FullPort → FullPort) (T : FullPort → ℝ)

private def onScale : ScaleArgs → FullPort :=
  F ∘ entry ρ

private def onPlane : ℝ × Port 2 → FullPort :=
  F ∘ plane

private def cost (z : FullPort) : Pair :=
  (T z, (F z).1.1.1)

private def small (p : ScaleArgs) : Center 3 :=
  (onScale ρ F p).2.1

private def ofPass : Ramp where
  f := side ∘ onPlane F
  fee := cost F T ∘ plane
  g p := (divFirst (small ρ F) p, (onScale ρ F p).2.2)
  scaledFee := cost F T ∘ entry ρ
  lin v := response (fderiv ℝ F (axial v))
  bias v := (fderiv ℝ F (axial v) spinVector).2.1.1

end

private structure Direct (m : M) (h ρ σ : ℝ) (A A' : FullPort → RPt 3)
    (F : FullPort → FullPort) (T : FullPort → ℝ) (w : Pair) : Prop where
  left : CartanAt ∞ m h ρ A (axial w)
  right : CartanAt ∞ m h σ A' (F (axial w))
  value : ∃ v, F (axial w) = axial v
  smoothF : CAt ∞ F (axial w)
  smoothT : CAt ∞ T (axial w)
  passes : ∀ᶠ z in 𝓝 (axial w), Pass m h (A z) (A' (F z)) (T z)

variable {m : M} {h ρ σ : ℝ} {A A' : FullPort → RPt 3}
  {F : FullPort → FullPort} {T : FullPort → ℝ} {w : Pair}

local notation "ramp" => ofPass ρ F T

namespace Direct

variable (d : Direct m h ρ σ A A' F T w)
include d

private lemma aligned : Aligned ρ σ F w := by
  obtain ⟨v, hv⟩ := d.value
  exact d.left.alignment (hv ▸ d.right)
    (d.smoothF.differentiableAt (by decide)) (d.smoothT.differentiableAt (by decide))
    hv d.passes

private lemma eventually : ∀ᶠ v in 𝓝 w, Direct m h ρ σ A A' F T v := by
  have a := axial_continuous.tendsto w
  have b := d.smoothF.continuousAt.tendsto.comp a
  filter_upwards [a.eventually d.left.eventually, b.eventually d.right.eventually,
    d.aligned.centered, a.eventually d.smoothF.eventually, a.eventually d.smoothT.eventually,
    a.eventually d.passes.eventually_nhds]
    with v l r e f t p using ⟨l, r, ⟨_, e⟩, f, t, p⟩

private lemma smoothCost : CAt ∞ (cost F T) (axial w) :=
  d.smoothT.prodMk d.smoothF.fst.fst.fst

private lemma smoothLin :
    CAt ∞ (ramp).lin w ∧ CAt ∞ (ramp).bias w := by
  have g := (d.smoothF.fderiv_right (m := ∞) (by simp)).comp (f := axial) w
    (CAt.const.prodMk (CAt.const.prodMk .id))
  constructor
  · have hg : ContDiff ℝ ∞ response :=
      contDiff_const.clm_comp (contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const))
    exact (ContDiff.cAt hg).comp _ g
  · exact (g.clm_apply (.const (c := spinVector))).snd.fst.fst

/-! #### Planar passage -/

private lemma smoothPlane :
    CAt ∞ (ramp).f (0, 0, w) ∧ CAt ∞ (ramp).fee (0, 0, w) := by
  have g : CAt ∞ plane (0, 0, w) := ContDiff.cAt planeL.contDiff
  exact ⟨(ContDiff.cAt side.contDiff).comp _ (d.smoothF.comp (f := plane) (0, 0, w) g),
    d.smoothCost.comp (f := plane) (0, 0, w) g⟩

omit d in
private lemma valuePlane {v : Pair} (hv : F (axial w) = axial v) :
    (ramp).f (0, 0, w) = (0, v) ∧ (ramp).fee (0, 0, w) = (T (axial w), 0) := by
  change side (F (axial w)) = _ ∧ (T (axial w), (F (axial w)).1.1.1) = _
  rw [hv]; exact ⟨rfl, rfl⟩

private lemma derivative (u : ℝ) (x b : Pair) :
    (fderiv ℝ (ramp).f (0, 0, w) (u, x, b)).1 = (ramp).lin w x + u • (ramp).bias w := by
  have dd : HasFDerivAt (ramp).f (side ∘L fderiv ℝ F (axial w) ∘L planeL) (0, 0, w) :=
    side.hasFDerivAt.comp _
      (d.aligned.diff.hasFDerivAt.comp (f := planeL) _ planeL.hasFDerivAt)
  rw [dd.fderiv]
  exact congrArg Prod.fst (d.aligned.center_response 0 0 u x 0 b)

omit d in
private lemma restore {y : FullPort} (hy : equator y = y) {j : ℝ} (hj : y.1.1.2 = j) :
    yaw y.1.1.1 (plane (j, side y)) = y := by
  obtain ⟨a, b⟩ := of_equator hy
  have hp : Port.incl (side y) = y.2 := Prod.ext (Prod.ext rfl b.symm) rfl
  change (((0, j), 0), Port.incl (side y)) + _ = y
  rw [hp, Prod.mk_add_mk, add_zero]
  refine Prod.ext (Prod.ext (Prod.ext (zero_add _) ?_) ?_) rfl
  · exact (add_zero j).trans hj.symm
  · exact (add_zero _).trans a.symm

private lemma plane_hop {v : Pair} (hv : F (axial w) = axial v)
    {B B' : ℝ × Port 2 → RPt 2}
    (l : ∀ᶠ z in 𝓝 (0, 0, w), mapR planeIncl (B z) = A (plane z))
    (r : ∀ᶠ z in 𝓝 (0, 0, v), mapR planeIncl (B' z) = A' (plane z)) :
    ∀ᶠ z in 𝓝 (0, 0, w), Hop m h (B z) (B' (z.1, (ramp).f z)) ((ramp).fee z) := by
  have lv : Tendsto plane (𝓝 (0, 0, w)) (𝓝 (axial w)) := planeL.continuous.tendsto _
  obtain ⟨f0, e0⟩ := valuePlane (ρ := ρ) (T := T) hv
  have out : Tendsto (fun z => (z.1, (ramp).f z)) (𝓝 (0, 0, w)) (𝓝 (0, 0, v)) :=
    continuousAt_fst.prodMk_nhds (f0 ▸ d.smoothPlane.1.continuousAt)
  have lon : Tendsto (fun z => ((ramp).fee z).2) (𝓝 (0, 0, w)) (𝓝 0) := by
    have t := d.smoothPlane.2.continuousAt.tendsto
    rw [e0] at t
    exact continuousAt_snd.tendsto.comp t
  have ht : Tendsto (fun z => (((ramp).fee z).2, plane (z.1, (ramp).f z)))
      (𝓝 (0, 0, w)) (𝓝 (0, F (axial w))) := by
    rw [hv]
    exact lon.prodMk_nhds ((planeL.continuous.tendsto _).comp out)
  filter_upwards [l, out.eventually r, lv.eventually d.passes, ht.eventually d.right.yaw,
    lv.eventually d.aligned.eqr, lv.eventually d.aligned.vertical]
    with z l r pass yawLaw equ vert
  rw [equator_plane] at equ
  have eq : yaw ((ramp).fee z).2 (plane (z.1, (ramp).f z)) = F (plane z) :=
    restore equ.symm vert
  apply (hop_planeIncl_iff d.left.cut.pos).mp
  rw [l, r, Hop, ← yawLaw, eq]
  exact pass

/-! #### Spatial passage -/

variable {u : ℝ} {x : Center 3} (hu : u ≠ 0)
include hu

local notation "P" => ((0, u, x, w) : ScaleArgs)

omit hu in
private lemma small_zero :
    ∀ᶠ y in 𝓝 (u, x, w), small ρ F (0, y) = 0 := by
  have e := d.aligned.centered
  have t : Tendsto (fun y => y.2.2) (𝓝 (u, x, w)) (𝓝 w) := continuousAt_snd.snd
  filter_upwards [t.eventually e] with y hy
  change (F (entry ρ (0, y))).2.1 = 0
  rw [entry_zero, hy]
  rfl

omit d in
private lemma enter : Tendsto (entry ρ) (𝓝 P) (𝓝 (axial w)) :=
  entry_zero ρ u x w ▸ (analyticAt_entry ρ hu).continuousAt

private lemma smoothScale : CAt ∞ (onScale ρ F) P :=
  CAt.comp P ((entry_zero ρ u x w).symm ▸ d.smoothF) (AnalyticAt.cAt (analyticAt_entry ρ hu))

private lemma smoothFee : CAt ∞ (ramp).scaledFee P :=
  CAt.comp (f := entry ρ) (g := cost F T) P
    ((entry_zero ρ u x w).symm ▸ d.smoothCost) (AnalyticAt.cAt (analyticAt_entry ρ hu))

private lemma derivativeScale :
    fderiv ℝ (small ρ F) P (1, 0) =
      ((ramp).lin w x.1 + u • (ramp).bias w, (ramp).lin w x.2) := by
  have hf : HasFDerivAt F (fderiv ℝ F (axial w)) (entry ρ P) := by
    rw [entry_zero]
    exact d.aligned.diff.hasFDerivAt
  have dl := hf.comp P (analyticAt_entry ρ hu).differentiableAt.hasFDerivAt
  obtain ⟨b, db⟩ := ScaleArgs.derivative (x := x) (w := w) ρ hu
  change fderiv ℝ (fun p => ((F ∘ entry ρ) p).2.1) P (1, 0) = _
  rw [dl.snd.fst.fderiv]
  change (fderiv ℝ F _ (fderiv ℝ _ P (1, 0))).2.1 = _
  rw [db]
  exact d.aligned.center_response ..

private lemma spatial (scale :
    ∀ᶠ p in 𝓝 P, p.1 • ((ramp).g p).1 = small ρ F p) :
    ∀ᶠ p in 𝓝 P, p.1 ≠ 0 →
      Hop m h (A (entry ρ p)) (A' (red σ (p.input.1, portScale p.1 ((ramp).g p))))
        ((ramp).scaledFee p) := by
  have hz : (F (axial w)).1.1.1 = 0 := by
    obtain ⟨v, hv⟩ := d.value
    rw [hv]
    rfl
  have t : Tendsto (entry ρ) (𝓝 P) (𝓝 (axial w)) := enter hu
  have v := (d.smoothF.continuousAt.tendsto.comp t).eventually (d.right.of_vertical hz)
  filter_upwards [scale, eventually_redOK ρ hu, v, t.eventually d.left.mom, t.eventually d.passes]
    with p sc ok vp mom pass hp
  specialize ok hp
  have e : portScale p.1 ((ramp).g p) = (F (entry ρ p)).2 := Prod.ext sc rfl
  have j : regJ (A' (F (entry ρ p))) = p.input.1 • north 3 :=
    (pass.angular d.left.cut.pos).trans (mom.trans (mom_red ok))
  rw [e]
  have out := (vp ok.j_ne j).2
  exact (out.symm ▸ pass : Pass m h _ _ _)

omit hu

private lemma valid {v : Pair} (hv : F (axial w) = axial v)
    {B B' : ℝ × Port 2 → RPt 2}
    (l : ∀ᶠ z in 𝓝 (0, 0, w), mapR planeIncl (B z) = A (plane z))
    (r : ∀ᶠ z in 𝓝 (0, 0, v), mapR planeIncl (B' z) = A' (plane z)) :
    (ramp).Valid m h ρ σ B B' (A ∘ red ρ) (A' ∘ red σ) w v (T (axial w)) := by
  obtain ⟨f0, e0⟩ := valuePlane (ρ := ρ) (T := T) hv
  refine ⟨f0, e0, d.smoothPlane.1, d.smoothPlane.2, d.plane_hop hv l r, ?_,
    d.smoothLin.1, d.smoothLin.2,
    d.eventually.mono fun _ dv => dv.derivative,
    d.eventually.mono fun _ dv => dv.aligned.preserves,
    d.eventually.mono fun _ dv => dv.aligned.invertible, ?_⟩
  · filter_upwards [d.eventually] with w dw
    obtain ⟨v, hv⟩ := dw.value
    obtain ⟨l, r⟩ := valuePlane (ρ := ρ) (T := T) hv
    rw [l, r]
    exact ⟨rfl, rfl⟩
  · filter_upwards [d.eventually] with w dw u hu x
    have hs := dw.smoothScale (x := x) hu
    obtain ⟨g, g0, gs⟩ := division (f := small ρ F) hs.snd.fst dw.small_zero
    refine ⟨?_, ?_, g.prodMk hs.snd.snd, dw.smoothFee hu, dw.spatial hu gs⟩
    · exact Prod.ext (g0.trans (dw.derivativeScale hu))
        (congrArg (fun z => (F z).2.2) (entry_zero ρ u x w))
    · exact congrArg (cost F T) (entry_zero ρ u x w)

end Direct
end Ramp

/-- An aligned planar collinear passage gives a ramp between twin sections. -/
public theorem TwinAt.ramp {m : M} {h ρ ρ' : ℝ}
    {B B' : ℝ × Port 2 → RPt 2} {C C' : ℝ × Port 3 → RPt 3}
    {w w' : Pair} {t : ℝ}
    (hB : TwinAt m h ρ B C w) (hB' : TwinAt m h ρ' B' C' w')
    (hp : Pass m h (B (0, 0, w)) (B' (0, 0, w')) t) :
    ∃ R : Ramp, R.Valid m h ρ ρ' B B' C C' w w' t := by
  obtain ⟨A, l, rfl, e⟩ := hB
  obtain ⟨A', r, rfl, e'⟩ := hB'
  have hs := (pass_map_iff l.cut.pos norm_planeIncl).mpr hp
  rw [e.self_of_nhds, e'.self_of_nhds] at hs
  obtain ⟨F, T, hF, rfl, sF, sT, pass⟩ := l.cut.exists_continuation r.cut hs
  have d : Ramp.Direct m h ρ ρ' A A' F T w :=
    ⟨l, hF.symm ▸ r, ⟨_, hF⟩, sF, sT, pass⟩
  exact ⟨_, d.valid hF e e'⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two

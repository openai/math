module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalEdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Edge.Internal.Control
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Edge.Internal.Interior
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exclusions at null infinity

These are local arguments near a conformal boundary point q
in a double null chart (`Edge`).

* Geodesic exclusion (`EdgeGeoAPI`): follows the argument of
  “Smooth branching”, `parts/causal`, paragraph “At infinity the null
  affine length ...” (CLK W4a). We can use the energy estimate for
  null geodesics as well as timelike ones. Also we measure energy
  against X = f N in place of N. This only changes the energy by
  a locally bounded positive factor bounded away from zero, and avoids
  the singular factor in the error integral. See `Edge.Interior`.
  We integrate the resulting inequalities using chart time u−y
  in place of auxiliary arclength.

* No trapping (`EdgeTrapAPI`): see “Finally suppose a compact immersed ...”
  in `parts/causal`. In Theorem A we have, as there, a last cut at
  constant optical label. Hence the first-arrival test can use a cut
  of constant optical label too. In the creased application we still
  use such constant cuts (taking advantage of the extension).
  Instead of testing against a final
  physical section at constant y, the variation argument can directly
  use the optical function as barrier, with its Hessian sign coming
  from precisely the same expansion computation (positive definite
  outgoing second form, not only positive trace; see `Edge.Interior`).

We call on general-purpose Lorentzian geometry as well as `VarAPI`
(the second variation component of the trapped-surface exclusion).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Edge.Internal

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

/-! ## Differential inequalities at interval ends -/

section

variable {I : Set ℝ}

/-- Eventually nonpositive derivative gives an eventual upper bound. -/
lemma bounded_derivative_nonpos (hne : I.Nonempty) (hI : I.OrdConnected)
    (f : ℝ → ℝ) (h : ∀ᶠ t in upperEnd I, ∃ d, HasDerivAt f d t ∧ d ≤ 0) :
    ∃ B, ∀ᶠ t in upperEnd I, f t ≤ B := by
  obtain ⟨a, ha, ha'⟩ := (eventually_upperEnd hne).mp h
  let J := I ∩ Ici a
  have H (t : ℝ) (ht : t ∈ J) : DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    obtain ⟨_, hf, hd⟩ := ha' t ht.1 ht.2
    exact ⟨hf.differentiableAt, hf.deriv.trans_le hd⟩
  have hmono : AntitoneOn f J :=
    antitoneOn_of_deriv_nonpos (hI.convex.inter (convex_Ici a))
      (fun t ht => (H t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (H t (interior_subset ht)).1.differentiableWithinAt)
      (fun t ht => (H t (interior_subset ht)).2)
  exact ⟨f a, (eventually_upperEnd hne).mpr
    ⟨a, ha, fun _ ht hta => hmono ⟨ha, le_refl a⟩ ⟨ht, hta⟩ hta⟩⟩

/-- The abstract energy argument. T is the bounded time function u−y;
r is 1/y; e the energy; m is minus the physical squared norm. -/
lemma energy_end (hI : I.OrdConnected) (h0 : (0 : ℝ) ∈ I)
    (T r e : ℝ → ℝ) {t₀ C D m : ℝ}
    (hT : Tendsto T (upperEnd I) (𝓝 t₀))
    (hr : Tendsto r (upperEnd I) atTop) (hC : 0 < C) (hm : 0 ≤ m)
    (h : ∀ᶠ t in upperEnd I,
      ∃ a b d, HasDerivAt T a t ∧ HasDerivAt r b t ∧ HasDerivAt e d t ∧
        0 ≤ a ∧ b ≤ C * e t ∧ d ≤ D * e t * a ∧ m ≤ 2 * e t * a) :
    Ici 0 ⊆ I ∧ m = 0 := by
  have hne : I.Nonempty := ⟨_, h0⟩
  have := upperEnd_neBot hne
  -- Integrating factor bounds the energy.
  obtain ⟨B, hB⟩ := bounded_derivative_nonpos hne hI (fun t => e t / Real.exp (D * T t)) (by
    filter_upwards [h] with t ⟨_, _, _, dt, _, de, _, _, hd, _⟩
    refine ⟨_, de.div ((dt.const_mul D).exp) (Real.exp_pos _).ne', ?_⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rarith [hd * Real.exp_pos (D * T t)])
  obtain ⟨K, hK, hk⟩ : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in upperEnd I, e t ≤ K := by
    obtain ⟨K, hk⟩ := ((hT.const_mul D).rexp.const_mul B).isBoundedUnder_le.eventually_le
    refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    filter_upwards [hB, hk] with t hb hk'
    exact ((div_le_iff₀ (Real.exp_pos _)).mp hb).trans (hk'.trans (le_max_right _ _))
  -- Rate of radial escape then forces infinite parameter.
  have ht : Tendsto (fun t => t) (upperEnd I) atTop := by
    obtain ⟨S, hS⟩ := bounded_derivative_nonpos hne hI (fun t => r t - C * K * t) (by
      filter_upwards [h, hk] with t ⟨_, _, _, _, dr, _, _, hb, _, _⟩ hk'
      refine ⟨_, dr.sub ((hasDerivAt_id' t).const_mul _), sub_nonpos.mpr (hb.trans ?_)⟩
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left hk' hC.le)
    have hck := mul_pos hC hK
    refine tendsto_atTop_mono' _ ?_ ((tendsto_atTop_add_const_right _ (-S) hr).atTop_div_const hck)
    filter_upwards [hS] with t hs
    exact (div_le_iff₀' hck).mpr (sub_le_comm.mp hs)
  constructor
  · intro t ht0
    obtain ⟨s, hts, hs⟩ := ((ht.eventually (eventually_ge_atTop t)).and (upperEnd_mem I)).exists
    exact hI.out h0 hs ⟨ht0, hts⟩
  · -- Positive mass would force T to grow.
    refine le_antisymm (le_of_not_gt fun hm' => ?_) hm
    obtain ⟨S, hS⟩ := bounded_derivative_nonpos hne hI (fun t => m * t - 2 * K * T t) (by
      filter_upwards [h, hk] with t ⟨_, _, _, dt, _, _, ha, _, _, hma⟩ hk'
      refine ⟨_, ((hasDerivAt_id' t).const_mul m).sub (dt.const_mul _), sub_nonpos.mpr ?_⟩
      rw [mul_one]
      rarith [hma, hk' * ha])
    apply not_tendsto_atTop_of_tendsto_nhds ((hT.const_mul (2 * K)).const_add S)
    exact tendsto_atTop_mono' _ (hS.mono fun _ hs => sub_le_iff_le_add.mp hs)
      (ht.const_mul_atTop hm')

end

/-! ## Validity of the local estimates -/

variable {N : Mfd 4} {g h : Lor N} {M : Set N} {E : Edge h} {q : N}

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt jac

lemma metric (hg : g.Regular 2 M) (hq : q ∈ M) :
    N.IsMetricAt 1 g.mat q where
  tensorAt := fun p hp => (hg.smooth q hq p hp).of_le (by decide)
  eventually_isSymm := eventually_of_mem (hg.isOpen.mem_nhds hq)
    fun _ hs => (hg.good _ hs).isSymm
  det_ne := (hg.good q hq).toLorentz.det_ne

lemma chart_one (E : Edge h) : IsChart N 1 E.chart :=
  E.isChart.of_le (by decide)

lemma causal (same : g.SameCones h) (hq : q ∈ E.chart.source)
    {v : V 4} (hc : g.causal q v) :
    E.k.causal (E.chart q) (jac N (flat 4) E.chart q *ᵥ v) := by
  rw [same.causal] at hc
  apply Cone.causal_pull_of
  rw [Matrix.mulVec_mulVec, (chart_one E).jac_left_inv hq, Matrix.one_mulVec,
    E.chart.left_inv hq]
  exact hc

lemma conf (hg : g.Regular 2 M) (hm : E.Matches g M)
    (hq : q ∈ E.chart.source) (hqm : q ∈ M) :
    ∀ᶠ z in 𝓝 (E.chart q), ∀ v w, (z 1)^2 * bil (N.inChart g.mat E.chart z) v w =
      bil (E.H z) v w := by
  have ht := E.chart.map_source hq
  have hs : ∀ᶠ z in 𝓝 (E.chart q), E.chart.symm z ∈ M :=
    (E.chart.continuousAt_symm ht).eventually_mem
      (hg.isOpen.mem_nhds (by rwa [E.chart.left_inv hq]))
  filter_upwards [E.chart.open_target.mem_nhds ht, hs] with z hz hs v w
  obtain ⟨hy, he⟩ := hm _ (E.chart.map_target hz) hs
  rw [E.chart.right_inv hz] at hy he
  rw [Mfd.inChart, Mfd.pullback, he, smul_pull, smul_bil,
    mul_inv_cancel_left₀ (pow_ne_zero _ hy.ne')]
  rfl

attribute [local irreducible] Mfd.inChart Lor.inChart Lor.flow

lemma nearby (hg : g.Regular 2 M) (hm : E.Matches g M)
    (hq : q ∈ E.chart.source) (hy : E.chart q 1 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝 q, r ∈ M →
      r ∈ E.chart.source ∧
      Interior E (N.inChart g.mat E.chart) (E.chart r) C ∧
      16 * C^2 * √(E.chart r 1) ≤ 1 := by
  let := makeEdgeAPI
  obtain ⟨C, hC⟩ := EdgeAPI.control E _ (E.chart.map_source hq)
  have he := E.chart.continuousAt hq
  have hs : ∀ᶠ z in 𝓝 (E.chart q), 16 * C^2 * √(z 1) ≤ 1 :=
    (continuousAt_const.mul ((continuous_apply _).continuousAt.sqrt)).eventually_mem
      (ge_mem_nhds (by simp [hy]))
  refine ⟨C, zero_lt_one.trans_le hC.self_of_nhds.one, ?_⟩
  filter_upwards [E.chart.open_source.mem_nhds hq, he.eventually hC, he.eventually hs]
    with r hr hc hs hM
  exact ⟨hr, {
    toControl := hc
    pos := (hm r hr hM).1
    metric := (metric hg hM).inChart E.isChart hr
    conf := conf hg hm hr hM
  }, hs⟩

lemma flow_derivs [Lor.GeoCore] [ConnectAPI] (hg : g.Regular 2 M)
    {p : Tangent N} {t : ℝ} (ht : g.Lives M p t) (he : g.pos M p t ∈ E.chart.source) :
    let z := E.chart ∘ g.pos M p
    let v := fun s => jac N (flat 4) E.chart (g.pos M p s) *ᵥ (g.flow M p s).vec
    let G := N.inChart g.mat E.chart
    HasDerivAt z (v t) t ∧ HasDerivAt v (-Coord.christApply G (z t) (v t) (v t)) t := by
  have hc := hg.geoOn_flow p t ht
  obtain ⟨_, hc⟩ :=
    (ConnectAPI.hasCov_chart_iff (c := g.pos M p)
      (metric hg ht.pos_mem) E.isChart he).mp hc
  obtain ⟨hz, hv⟩ := ConnectAPI.hasCov_flat_iff.mp hc
  have hm := (hg.isOpen_life p).mem_nhds ht
  rw [Matrix.mulVec_zero, zero_sub] at hv
  exact ⟨hz.hasDerivAt hm, hv.hasDerivAt hm⟩

/-! ## Exclusions -/

theorem exclusion [Lor.GeoAPI] [ConnectAPI] [CurvatureAPI]
    (hg : g.Regular 2 M) (same : g.SameCones h) (hm : E.Matches g M)
    (hq : q ∈ E.chart.source) (hy : E.chart q 1 = 0)
    {p : Tangent N} (hp : p.base ∈ M) (hc : g.IsCausal p)
    (hq' : Tendsto (g.pos M p) (upperEnd (g.life M p)) (𝓝 q)) :
    Ici 0 ⊆ g.life M p ∧ g.normSq p = 0 := by
  let z := E.chart ∘ g.pos M p
  let v := fun t => jac N (flat 4) E.chart (g.pos M p t) *ᵥ (g.flow M p t).vec
  let G := N.inChart g.mat E.chart
  let l := upperEnd (g.life M p)
  have hz : Tendsto z l (𝓝 (E.chart q)) := (E.chart.continuousAt hq).tendsto.comp hq'
  have hz' := tendsto_pi_nhds.mp hz
  obtain ⟨C, hC, hnear⟩ := nearby hg hm hq hy
  have hn : ∀ᶠ t in l, g.Lives M p t ∧ g.pos M p t ∈ E.chart.source ∧
      Interior E G (z t) C := by
    filter_upwards [upperEnd_mem (g.life M p), hq'.eventually hnear] with t ht h
    obtain ⟨he, hi, _⟩ := h (Lor.Lives.pos_mem ht)
    exact ⟨ht, he, hi⟩
  rw [← neg_eq_zero]
  refine energy_end (g.life_ordConnected M p) (hg.lives_zero hp)
    (fun t => z t 0 - z t 1) (fun t => (z t 1)⁻¹)
    (fun t => -bil (G (z t)) (E.X (z t)) (v t)) (D := 49 * C^4)
    ((hz' 0).sub (hz' 1)) ?_ hC (neg_nonneg.mpr hc.1) ?_
  · apply tendsto_inv_nhdsGT_zero.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨hy ▸ hz' 1, ?_⟩
    exact hn.mono fun _ ht => ht.2.2.pos
  · filter_upwards [hn] with t ⟨ht, he, hi⟩
    obtain ⟨hz, hv⟩ := flow_derivs hg ht he
    refine hi.rates hz hv (causal same he (ht.isCausal hg hc)) ?_
    exact congrArg Neg.neg
      (((Mfd.bil_inChart (chart_one E) he g.mat _ _).trans (ht.normSq_flow hg)).symm)

public theorem makeEdgeGeoAPI [Lor.GeoAPI] [ConnectAPI] [CurvatureAPI] : EdgeGeoAPI where
  exclusion hg same _ hm _ hq hy _ hp hc ht := exclusion hg same hm hq hy hp hc ht

/-! ## Barrier from outgoing expansion -/

/-- If the differential of u annihilates the causal vector k, then u
is a strict barrier as in `VarAPI`. Here we write its conditions in
coordinates. -/
lemma coord_barrier [CurvatureAPI] {G : V 4 → Mat 4 4} {x k : V 4} {C : ℝ}
    (hi : Interior E G x C) (hs : 16 * C^2 * √(x 1) ≤ 1)
    (hc : E.k.causal x k) (hk : k ≠ 0) (hku : k 0 = 0) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
      (∀ v : V 4, v 0 = -r * bil (G x) k v) ∧
      ∀ v : V 4, v 0 = 0 → bil (G x) v v = 1 →
        δ ≤ Coord.christApply G x v v 0 := by
  have hL : L ≠ 0 := norm_ne_zero_iff.mp (norm_L ▸ one_ne_zero)
  have hrules := E.rules x hi.target
  obtain ⟨b, hb, hbk⟩ := (good hi.target).eq_smul_pos hrules.causal_L hL hc hk
    (by rw [hrules.pair_L, hku, mul_zero])
  let r := (x 1)^2 / (b * E.f x)
  have hbf := mul_pos hb hi.f_pos
  have hr : 0 < r := div_pos (pow_pos hi.pos _) hbf
  have hu (v : V 4) : v 0 = -r * bil (G x) k v := by
    rw [hbk, bil_smul_left, show -r = (-(x 1)^2) / (b * E.f x) by rw [neg_div],
      div_mul_eq_mul_div]
    apply (eq_div_iff hbf.ne').mpr
    have he := hi.eq L v
    rw [hrules.pair_L] at he
    rarith [he * b]
  refine ⟨r, r * b / 2 / x 1, hr,
    div_pos (div_pos (mul_pos hr hb) two_pos) hi.pos, hu, ?_⟩
  intro v hv hv'
  rw [hu (Coord.christApply G x v v), hbk, bil_smul_left]
  apply (div_le_iff₀ hi.pos).mpr
  rarith [hr * hb * hi.expansion hs v hv hv']

lemma deriv₂_apply {f : ℝ → V 4} (hf : ContDiffAt ℝ 2 f 0) (i : Fin 4) :
    deriv (deriv (fun t => f t i)) 0 = deriv (deriv f) 0 i := by
  have hd : ContDiffAt ℝ 1 (deriv f) 0 := hf.derivWithin (by decide)
  have he : deriv (fun t => f t i) =ᶠ[𝓝 0] fun t => deriv f t i := by
    filter_upwards [hf.eventually (by decide)] with t ht
    exact (hasDerivAt_pi.mp (ht.differentiableAt (by decide)).hasDerivAt i).deriv
  rw [he.deriv_eq]
  exact (hasDerivAt_pi.mp (hd.differentiableAt (by decide)).hasDerivAt i).deriv

lemma barrier [CurvatureAPI] [ConnectAPI]
    (hg : g.Regular 2 M) (same : g.SameCones h)
    {p : Tangent N} {C : ℝ} (hp : p.base ∈ M) (he : p.base ∈ E.chart.source)
    (hi : Interior E (N.inChart g.mat E.chart) (E.chart p.base) C)
    (hs : 16 * C^2 * √(E.chart p.base 1) ≤ 1)
    (hc : g.IsCausal p) (hk : p.vec ≠ 0)
    (hku : (jac N (flat 4) E.chart p.base *ᵥ p.vec) 0 = 0) :
    ∃ r δ, g.Barrier p (fun q => E.chart q 0) r δ := by
  have hinj := mulVec_injective_iff_det_ne.mpr ((chart_one E).det_jac_ne he)
  obtain ⟨r, δ, hr, hδ, hu, hΓ⟩ :=
    coord_barrier hi hs (causal same he hc) (mulVec_ne_zero hinj hk) hku
  let J := jac N (flat 4) E.chart p.base
  have du (v : V 4) : (J *ᵥ v) 0 = -r * bil (g.mat p.base) p.vec v := by
    rw [hu (J *ᵥ v), Mfd.bil_inChart (chart_one E) he]
  have hec := E.isChart.cdAt he
  refine ⟨r, δ, cdAt_pi.mp hec 0, hr, hδ, ?_, ?_⟩
  · intro v
    rw [(hasJacAt_pi.mp (hec.hasJacAt (by decide)) 0).jac]
    exact du v
  intro c hcd h0 hv hv'
  have hce : c 0 ∈ E.chart.source := by rwa [h0]
  let f : ℝ → V 4 := E.chart ∘ c
  have hf : ContDiffAt ℝ 2 f 0 := (cdAt_iff_contDiffAt line (flat 4)).mp
    ((E.isChart.cdAt hce).comp 0 hcd)
  have hd := ((hcd.hasVelAt (by decide)).chart (chart_one E) hce).deriv
  rw [h0] at hd
  have hacc := ConnectAPI.accel_chart hcd (metric hg (by rwa [h0])) E.isChart hce
  rw [hd, h0] at hacc
  -- Apply du to the acceleration formula and use the strict sign.
  have ha := du (N.accel g.mat c 0)
  rw [hacc, Pi.add_apply] at ha
  have hb := hΓ (J *ᵥ vel N c 0)
    (by rw [du, hv', mul_zero])
    (by rw [Mfd.bil_inChart (chart_one E) he]; exact hv)
  change deriv (deriv (fun t => f t 0)) 0 ≤ _
  rw [deriv₂_apply hf]
  rarith [ha, hb]

public theorem makeEdgeTrapAPI [CurvatureAPI] [ConnectAPI] [Lor.GeoAPI] [Lor.PathTheory] [VarAPI] :
    EdgeTrapAPI where
  trap_arrival_false {N g h M K q E p} hVac same hK hq hy hm hp hk hc hnull hlife hlim hmin := by
    have hg : g.Regular 2 M := hVac.toRegular.of_le (by decide)
    obtain ⟨C, _, hn⟩ := nearby hg hm hq hy
    obtain ⟨t, ht0, htnear, htmin⟩ :=
      ((eventually_gt_atTop 0).and ((hlim.eventually hn).and hmin)).exists
    have ht : g.Lives M p t := hlife ht0.le
    obtain ⟨he, hi, hs⟩ := htnear ht.pos_mem
    -- Along the ray itself the optical function has a local minimum.
    have hd := ht.hasVelAt_pos hg
    have hm : IsLocalMin (fun s => E.chart (g.pos M p s) 0) t := by
      filter_upwards [hd.continuousAt.eventually htmin, le_mem_nhds ht0] with s h hs
      have hl : g.Lives M p s := hlife hs
      exact h ⟨_, hp, hl.causal hg hc hs⟩
    have hu := hm.hasDerivAt_eq_zero (hasDerivAt_pi.mp (hd.chart (chart_one E) he) 0)
    obtain ⟨_, _, hb⟩ := barrier hg same (p := g.flow M p t) ht.pos_mem he hi hs
      (ht.isCausal hg hc) (ht.flow_vec_ne_zero hg hk) hu
    exact VarAPI.trap_barrier_false hVac hK hp hc hk hnull ht0.le ht hb htmin

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Cau.Edge.Internal.makeEdgeGeoAPI SmoothBranching.Cau.Edge.Internal.makeEdgeTrapAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Edge.Internal

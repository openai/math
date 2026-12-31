module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge

/-!
# Geometric AP construction

Build AP coordinates by a second-order ODE: the null generators with
their projective parameter, and the multiplier for the conformal scale.
`Guided.solved` verifies the equations of AP gauge. The construction is
inert when applied to a cap which is already AP (`raw_center`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.KArith

open _root_.Filter _root_.Set SmoothBranching.Cartan Kerr SmoothBranching.Coord
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open AP (depthVec)

/-!
## Identities in an AP collar

A centered cap already has AP gauge. We check the equations on
its radial lines (later these are our reference trajectories);
also the Hessian identity at past scri, so as to interface with
AP extraction.
-/
section

variable {c : Cap} {k : ℕ∞ω} {z : V 4}

private lemma bil_detect {g : Mat 4 4} {a b : V 4} (h : g.det ≠ 0)
    (e : ∀ v, bil g v a = bil g v b) : a = b := by
  apply mulVec_injective_iff_det_ne.mpr h
  funext i
  rw [← bil_single_left, ← bil_single_left, e]

private lemma Admits.regphys (h : Admits k c z) (hz : 0 < x z) :
    IsMetricAt k c.physical z :=
  regular_physical h.metric h.Ω (h.law hz).pos.ne'

private lemma scale (h : Admits k c z) (hz : 0 < x z) :
    ∀ᶠ q in 𝓝 z, c.g q = c.Ω q ^ 2 • c.physical q := by
  filter_upwards [h.Ω.continuousAt.eventually_ne (h.law hz).pos.ne'] with q hq
  rw [Cap.physical, inv_pow, smul_inv_smul₀ (pow_ne_zero _ hq)]

variable [CurvatureAPI]

private lemma Admits.pure_trace (h : Admits k c z) (hz : 0 < x z) (hk : 2 ≤ k) :
    ∃ s : ℝ, hessian c.g c.Ω z = s • c.g z - c.Ω z • schouten c.g z :=
  ⟨_, ((h.metric.of_le hk).conformal_ricci_iff ((h.regphys hz).of_le hk)
    (h.Ω.of_le hk) (h.law hz).pos.ne' (scale h hz) 0).mp (by rw [(h.law hz).ricci, zero_smul])⟩

private lemma Admits.null_hess (h : Admits k c z) (hz : 0 < x z) (hk : 2 ≤ k)
    {v : V 4} (hv : bil (c.g z) v v = 0) :
    bil (hessian c.g c.Ω z) v v = -(c.Ω z * bil (schouten c.g z) v v) := by
  obtain ⟨s, e⟩ := h.pure_trace hz hk
  rw [e, sub_bil, smul_bil, smul_bil, hv, mul_zero, zero_sub]

section
variable (hs : z ∈ side) (H : ∀ᶠ q in 𝓝[side] z, Center k c q)
include hs H

-- The cross term says the coordinate depthVec is minus the gradient of v.
-- Since also null, it is affine geodesic.

private lemma center_christ (hk : 1 ≤ k) : christApply c.g z (depthVec z) (depthVec z) = 0 := by
  have h := H.self_of_nhdsWithin hs
  have g := h.metric.of_le hk
  have dg := g.contDiffAt.differentiableAt one_ne_zero
  refine bil_detect g.det_ne fun v => ?_
  have A := side_tan hs (tan_bil (.of_diff dg) (.const _ _ v) (tan_radial h.lt))
    (.const _ _ (-v 0)) (H.mono fun _ h => (h.metric.isSymm.bil_comm _ _).trans (h.cross v))
  rw [bil_zero_left, bil_zero_right, add_zero, add_zero] at A
  have B := side_tan hs (tan_bil (.of_diff dg) (tan_depthVec h.lt v) (.const _ _ (depthVec z)))
    (.const _ _ (-(depthVec z 0))) (H.mono fun _ h => h.cross _)
  rw [bil_zero_right, add_zero, g.isSymm.bil_comm _ (depthVec z), h.cross, tx_zero,
    neg_zero, add_zero] at B
  rw [g.bil_christApply, A, B, add_zero, sub_zero, mul_zero, bil_zero_right]

private lemma radial_zero (hp : 0 < x z) (hk : 2 ≤ k) :
    bil (schouten c.g z) (depthVec z) (depthVec z) = 0 := by
  have h := H.self_of_nhdsWithin hs
  have he : c.Ω =ᶠ[𝓝 z] x := ev_inside hp ▸ H.mono fun _ h => h.omega
  have E := h.toAdmits.null_hess hp hk (v := depthVec z) (by rw [h.cross, depth_time, neg_zero])
  rw [hessian_congr .rfl he, bil_hessian (contDiffAt_x h.lt),
    center_christ hs H ((by decide : (1 : ℕ∞ω) ≤ 2).trans hk), map_zero, sub_zero] at E
  have d := ((contDiffAt_x (k := 2) h.lt).fderiv_right
    (m := 1) le_rfl).differentiableAt one_ne_zero
  have A := side_tan hs ((HasTan.of_diff d).clm_apply (tan_radial h.lt))
    (.const _ _ 1) (H.mono fun _ h => x_depthVec h.lt)
  rw [map_zero, add_zero, E, neg_eq_zero, mul_eq_zero] at A
  exact A.resolve_left (h.law hp).pos.ne'

private lemma center_radial (hk : 2 ≤ k) : bil (schouten c.g z) (depthVec z) (depthVec z) = 0 := by
  have h := H.self_of_nhdsWithin hs
  have cg := (h.metric.schouten_contDiffAt (s := 0) (by rwa [zero_add])).continuousAt
  have w := (cd_depthVec (k := 0) h.lt).continuousAt
  refine side_close ⟨hs, h.lt⟩ (cg.bil w w) continuousAt_const ?_
  filter_upwards [eventually_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr H] with y hy H hp
  exact radial_zero hy H hp hk

end

omit [CurvatureAPI] in
private lemma Center.round_full (h : Center k c z) (hz : x z = 0) (v w : V 4) :
    bil (c.g z) v w = -(v 0 * fderiv ℝ x z w + w 0 * fderiv ℝ x z v) +
      fderiv ℝ ang z v ⬝ᵥ fderiv ℝ ang z w := by
  have t (v : V 4) : fderiv ℝ x z (v - fderiv ℝ x z v • depthVec z) = 0 := by
    rw [map_sub, map_smul, x_depthVec h.lt, smul_eq_mul, mul_one, sub_self]
  have E := h.round hz _ _ (t v) (t w)
  rw [bil_sub_left, bil_sub_right, bil_smul_right, h.metric.isSymm.bil_comm _ (depthVec z),
    h.cross, bil_smul_left, h.cross, Pi.sub_apply, Pi.smul_apply, depth_time, smul_zero, sub_zero,
    map_sub, map_sub, map_smul, map_smul, ang_depthVec h.lt, smul_zero, smul_zero,
    sub_zero, sub_zero] at E
  karith [E]

omit [CurvatureAPI] in
private lemma Center.pair_x (h : Center k c z) (hz : x z = 0) (v : V 4) :
    bil (c.g z) e₀ v = -fderiv ℝ x z v := by
  rw [h.round_full hz, e₀_time, one_mul, xe₀ h.lt, mul_zero, add_zero,
    ange₀ h.lt, zero_dotProduct, add_zero]

section
variable (hz : x z = 0) (H : ∀ᶠ q in 𝓝[side] z, Center k c q)
include hz H

omit [CurvatureAPI] in
private lemma static_scri (hk : 1 ≤ k) : fderiv ℝ c.g z e₀ = 0 := by
  have h := H.self_of_nhdsWithin hz.ge
  let l := fun t : ℝ => z + t • e₀
  have e0 : l 0 = z := by dsimp [l]; rw [zero_smul, add_zero]
  have dl : HasDerivAt l e₀ 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e₀).const_add z
  have ev : c.g ∘ l =ᶠ[𝓝 0] fun _ => c.g z := by
    filter_upwards [dl.continuousAt.eventually
      (eventually_nhdsWithin_iff.mp (by rw [e0]; exact H))] with t ht
    have s : sp (l t) = sp z := by
      dsimp only [l]; rw [sp_add, sp_smul, e₀, sp_single_zero, smul_zero, add_zero]
    have E : x (l t) = x z := congrArg (2 - rad ·) s
    have A : ang (l t) = ang z := congrArg dir s
    have hl := ht (E.trans hz).ge
    refine bil_ext fun v w => ?_
    rw [Function.comp_apply, hl.round_full (E.trans hz), h.round_full hz]
    simp only [fderiv_x hl.lt, fderiv_x h.lt, fderiv_ang hl.lt, fderiv_ang h.lt, A, E]
  have dg := ((h.metric.of_le hk).contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  have d : HasDerivAt (c.g ∘ l) (fderiv ℝ c.g z e₀) 0 :=
    HasFDerivAt.comp_hasDerivAt _ (by rw [e0]; exact dg) dl
  rw [← d.deriv, ev.deriv_eq, deriv_const]

private lemma tang_screen (hk : 1 ≤ k) (v : V 4) (hv : fderiv ℝ x z v = 0) :
    bil (hessian c.g x z) v v = 0 := by
  have h := H.self_of_nhdsWithin hz.ge
  have g := h.metric.of_le hk
  have d := ((contDiffAt_x (k := 2) h.lt).fderiv_right
    (m := 1) le_rfl).differentiableAt one_ne_zero
  have E := scri_tan hz hv
    (tan_bil (.of_diff (g.contDiffAt.differentiableAt one_ne_zero))
      (.const _ _ e₀) (.const _ _ v))
    (((HasTan.of_diff d).clm_apply (.const _ _ v)).neg)
    (H.mono fun _ h hs => h.pair_x hs v)
  rw [bil_zero_left, bil_zero_right, add_zero, add_zero, map_zero, add_zero] at E
  rw [bil_hessian (contDiffAt_x h.lt), sub_eq_add_neg, ← h.pair_x hz, g.bil_christApply,
    static_scri hz H hk, zero_bil, E]
  karith

private lemma center_hessian (hk : 2 ≤ k) : hessian c.g x z = 0 := by
  -- Extend pure-trace relation by continuity, testing also against tangent v on the screen.
  have hk1 : 1 ≤ k := (by decide : (1 : ℕ∞ω) ≤ 2).trans hk
  have h := H.self_of_nhdsWithin hz.ge
  refine bil_ext fun a b => ?_
  let B (q : V 4) := hessian c.g x q + x q • schouten c.g q
  have cB : ContinuousAt B z :=
    ((h.metric.of_le (by simpa using hk1)).hessian_contDiffAt
      (r := 0) (contDiffAt_x h.lt)).continuousAt.add (continuous_x.continuousAt.smul
        (h.metric.schouten_contDiffAt (s := 0) (by rwa [zero_add])).continuousAt)
  have cg := h.metric.contDiffAt.continuousAt
  have E (v : V 4) :
      bil (B z) a b * bil (c.g z) v v = bil (B z) v v * bil (c.g z) a b := by
    refine side_close (z := z) (f := fun q => bil (B q) a b * bil (c.g q) v v)
      (g := fun q => bil (B q) v v * bil (c.g q) a b) ⟨hz.ge, h.lt⟩ ?_ ?_ ?_
    · exact (cB.bil continuousAt_const continuousAt_const).mul
        (cg.bil continuousAt_const continuousAt_const)
    · exact (cB.bil continuousAt_const continuousAt_const).mul
        (cg.bil continuousAt_const continuousAt_const)
    filter_upwards [H, eventually_eventually_nhdsWithin.mpr H] with q h H hp
    have he : c.Ω =ᶠ[𝓝 q] x := ev_inside hp ▸ H.mono fun _ h => h.omega
    obtain ⟨s, e⟩ := h.toAdmits.pure_trace hp hk
    rw [hessian_congr .rfl he, h.omega, eq_sub_iff_add_eq] at e
    change B q = _ at e
    rw [e, smul_bil, smul_bil]
    karith
  rw [zero_bil]
  have eb : B z = hessian c.g x z := by unfold B; rw [hz, zero_smul, add_zero]
  refine (mul_eq_zero.mp ?_).resolve_right two_ne_zero
  rw [← h.toAdmits.screen_trace hz, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← eb, E, eb, tang_screen hz H hk1 _ (x_screen h.lt i), zero_mul]

end

lemma center_good (hz : z ∈ side) (H : ∀ᶠ q in 𝓝[side] z, Center 10 c q) :
    (chart c).GoodAt z := by
  have h := H.self_of_nhdsWithin hz
  refine ⟨h.lt, h.metric.of_le (by decide), h.cd.of_le (by decide), h.cross,
    fun hp => ?_, fun hp => ?_, h.round_full, fun h0 => center_hessian h0 H (by decide),
    center_christ hz H (by decide), center_radial hz H (by decide)⟩
  · refine (ricci_congr ?_).trans (h.law hp).ricci
    exact ev_inside hp ▸ H.mono fun q h => by rw [Cap.physical, h.omega]; rfl
  · rw [← h.omega]
    exact (h.law hp).divided

end

/-!
## Null launch and initial affine/projective scale

The new conformal factor is obtained by multiplying the old one by L.
We use at launch L = 1, ∂L prescribed (`slope`) for trace-free gauge.
-/
section

def proto (g : Mat 4 4) : V 4 := g⁻¹ *ᵥ (-e₀)

/-- Null launch vector. -/
def launch (g : Mat 4 4) : V 4 :=
  proto g + (bil g (proto g) (proto g) / 2) • e₀

/-- Derivative along null launch of each diagonal screen entry, before
rescaling the metric (screen transported by launch variation). -/
def strain (g : Mat 4 4) (d : V 4 →L[ℝ] Mat 4 4) (S : V 4) : ℝ :=
  bil (d (launch g)) S S +
  2 * bil g (fderiv ℝ launch g (d S)) S

/-- Initial derivative of L, chosen to make final trace vanish. -/
def slope (g : Mat 4 4) (d : V 4 →L[ℝ] Mat 4 4) (z : V 4) : ℝ :=
  -(∑ i : Fin 3, strain g d (screen i z)) / 4

variable {g : Mat 4 4} {k : ℕ∞ω}

private lemma cd_launch (h : g.det ≠ 0) : ContDiffAt ℝ k launch g :=
  have c : ContDiffAt ℝ k proto g := (contDiffAt_id.matrix_inv h).matrix_mulVec contDiffAt_const
  c.add (((contDiffAt_id.bil c c).div_const 2).smul contDiffAt_const)

private lemma proto_pair (h : g.det ≠ 0) (v : V 4) : bil g v (proto g) = -v 0 := by
  rw [bil, proto, mulVec_inv_mulVec₀ h, dotProduct_neg, e₀, dotProduct_single, mul_one]

variable {c : Cap} {z : V 4}

namespace Admits

variable (h : Admits k c z) (hz : x z = 0)
include h hz

private lemma scri_time {v : V 4} (hv : fderiv ℝ x z v = 0) :
    bil (c.g z) v e₀ = 0 := by
  rw [h.round hz _ _ hv (xe₀ h.lt), ange₀ h.lt, dotProduct_zero]

private lemma launch_pair {v : V 4} (hv : fderiv ℝ x z v = 0) :
    bil (c.g z) (launch (c.g z)) v = -v 0 := by
  rw [h.metric.isSymm.bil_comm, launch, bil_add_right, proto_pair h.metric.det_ne,
    bil_smul_right, h.scri_time hz hv, mul_zero, add_zero]

lemma launch_Ω : fderiv ℝ c.Ω z (launch (c.g z)) = 1 := by
  have E := h.launch_pair hz (xe₀ h.lt)
  rw [h.metric.isSymm.bil_comm, e₀_time, e₀, h.pairing hz, neg_inj] at E
  exact E

private lemma launch_null : bil (c.g z) (launch (c.g z)) (launch (c.g z)) = 0 := by
  rw [launch, bil_add_self h.metric.isSymm, bil_smul_smul, h.scri_time hz (xe₀ h.lt),
    bil_smul_right, h.metric.isSymm.bil_comm _ e₀, proto_pair h.metric.det_ne e₀, e₀_time]
  karith

end Admits

private lemma Center.launch_eq (h : Center k c z) : launch (c.g z) = depthVec z := by
  have e : proto (c.g z) = depthVec z :=
    bil_detect h.metric.det_ne fun v => by
      rw [proto_pair h.metric.det_ne, h.metric.isSymm.bil_comm, h.cross]
  rw [launch, e, h.cross, depth_time, neg_zero, zero_div, zero_smul, add_zero]

private lemma center_slope (hz : x z = 0) (H : ∀ᶠ q in 𝓝[side] z, Center k c q)
    (hk : 1 ≤ k) : slope (c.g z) (fderiv ℝ c.g z) z = 0 := by
  have h := H.self_of_nhdsWithin hz.ge
  have dg := ((h.metric.of_le hk).contDiffAt).differentiableAt one_ne_zero
  have E (v : V 4) : fderiv ℝ launch (c.g z) (fderiv ℝ c.g z v) = fderiv ℝ depthVec z v :=
    side_tan hz.ge ((HasTan.of_diff dg).comp
      (.of_diff ((cd_launch h.metric.det_ne).differentiableAt one_ne_zero)))
      (.of_diff (tan_depthVec h.lt v).diff) (H.mono fun _ h => h.launch_eq)
  have D (i : Fin 3) :
      HasTan z (depthVec z) (fun q => bil (c.g q) (screen i q) (screen i q))
        (strain (c.g z) (fderiv ℝ c.g z) (screen i z)) := by
    refine tan_adjust (tan_bil (.of_diff dg) (tan_screen h.lt i) (tan_screen h.lt i)) ?_
    rw [strain, h.launch_eq, E, h.metric.isSymm.bil_comm (screen i z) _, two_mul, add_assoc]
  rw [slope, ← (HasTan.sum Finset.univ D).eq, h.trace hz, neg_zero, zero_div]

end

/-!
## Verification of the AP equations

The coordinates Y and conformal multiplier L are constructed on rays by
a regular conformal ODE. With parameter w (the final conformal depth),
write K = dY/dw, r = dL/dw. We prescribe

* ∇_K K = −2 (r/L) K,
* dr/dw = L P(K, K), where P is the Schouten tensor.

This gives pregeodesics with a projective parameter (and after rescaling
they become affine geodesics). The conformal scale equation shows
d²(L Ω)/dw² = 0 along them, so indeed L Ω = w for our launch.
And L² g(K, J) is constant along rays, for any ray variation J;
its value at launch gives the required cross metric components.
The launch choice for r ensures trace zero.
-/
section

/-- Analytic input from the ODE construction. Y and L are the change;
K and r are auxiliary velocities. -/
structure Guided (k : ℕ∞ω) (c : Cap) (Y K : V 4 → V 4) (L r : V 4 → ℝ) (z : V 4) : Prop
    extends Span k Y L z, Projective.Law c depthVec Y K L r z where
  target : Admits k c (Y z)
  sign : ∀ᶠ q in 𝓝 z, (0 ≤ x (Y q) ↔ 0 ≤ x q) ∧ (x (Y q) = 0 ↔ x q = 0)
  fixed : x z = 0 → Y z = z ∧ L z = 1
  init : x z = 0 → K z = launch (c.g z) ∧ r z = slope (c.g z) (fderiv ℝ c.g z) z

variable {c : Cap} {Y K : V 4 → V 4} {L r : V 4 → ℝ} {k : ℕ∞ω} {z : V 4}

private lemma Along.span {P : V 4 → Prop} (h : Along P z) {t} (ht : t ∈ uIcc 0 (x z)) :
    t ∈ Ico 0 2 ∧ Along P (ray z t) := by
  rw [uIcc_of_le h.1.1] at ht
  exact ⟨⟨ht.1, ht.2.trans_lt h.lt⟩, h.earlier (seg_ray_mem ht)⟩

namespace Guided

private lemma base (g : Guided k c Y K L r z) (hz : x z = 0) :
    Admits k c z := (g.fixed hz).1 ▸ g.target

private lemma inside (g : Guided k c Y K L r z) (hp : 0 < x z) : 0 < x (Y z) :=
  let s := g.sign.self_of_nhds
  lt_of_le_of_ne (s.1.mpr hp.le) (Ne.symm (mt s.2.mp hp.ne'))

private lemma d_tangent (h : Along (Guided k c Y K L r) z)
    (hz : x z = 0) {v : V 4} (hv : fderiv ℝ x z v = 0) :
    fderiv ℝ Y z v = v :=
  scri_tan hz hv (.of_diff h.self.dy.diff) (.id ..)
    (h.here.mono fun _ g hz => (g.fixed hz).1)

private lemma pull_eq (v w : V 4) :
    bil ((c.pull Y L).g z) v w = L z ^ 2 * bil (c.g (Y z)) (fderiv ℝ Y z v) (fderiv ℝ Y z w) := by
  change bil (L z ^ 2 • pullback Y c.g z) v w = _
  rw [smul_bil, bil_pullback, jacmat_mulVec, jacmat_mulVec]

private lemma transfer_eq (c : Cap) (Y : V 4 → V 4) (L : V 4 → ℝ) :
    transfer 1 Y L c = c.pull Y L := transfer_one ⟨Y, L⟩ c

variable (hk : 2 ≤ k) [CurvatureAPI] (h : Along (Guided k c Y K L r) z)
include hk h

omit [CurvatureAPI] in
private lemma jet : Projective.Jet c depthVec Y K L r z :=
  ⟨h.self.toLaw, h.self.target.metric.of_le ((by decide : (1 : ℕ∞ω) ≤ 2).trans hk),
    h.self.target.Ω.of_le hk, h.self.chart.of_le (hk.trans le_self_add),
    (cd_depthVec h.lt).differentiableAt one_ne_zero, h.self.pos⟩

omit [CurvatureAPI] in
private lemma segment : Projective.Segment c depthVec Y K L r (ray z) (x z) := by
  refine ⟨?_, fun _ ht => jet hk (h.span ht).2, ?_⟩
  · intro t ht
    rw [depthVec_ray h.lt (h.span ht).1.2]
    exact d_ray z t
  · have hz := ray_x h.lt zero_lt_two
    have g := (h.span left_mem_uIcc).2.self
    rw [(g.fixed hz).1, (g.init hz).1, (g.base hz).launch_null hz]

private lemma null_eq : bil (c.g (Y z)) (K z) (K z) = 0 := by
  simpa only [ray_self] using (segment hk h).null right_mem_uIcc

private lemma thick : Projective.Thick c depthVec Y K z :=
  ⟨_, h.1.1, uniq_side _ h.1.1, h.eventually.mono fun _ g => ⟨g.self.dy.eq, null_eq hk g⟩⟩

private lemma scale_eq : L z * c.Ω (Y z) = x z := by
  have g := (h.span left_mem_uIcc).2.self
  have hz := ray_x h.lt zero_lt_two
  have e := (segment hk h).affine
  rw [ray_self, (g.fixed hz).1, (g.fixed hz).2, (g.init hz).1, (g.base hz).scri hz,
    (g.base hz).launch_Ω hz, mul_zero, mul_zero, one_mul, zero_add, zero_add, mul_one] at e
  refine e fun t ht hn => ?_
  obtain ⟨ht', u⟩ := h.span ht
  exact u.self.target.pure_trace
    (u.self.inside (by rw [ray_x h.lt ht'.2]; exact ht'.1.lt_of_ne (Ne.symm hn))) hk

private lemma cross_const (v : V 4) :
    L z ^ 2 * bil (c.g (Y z)) (K z) (fderiv ℝ Y z v) = -v 0 := by
  let n := fderiv ℝ ang z v
  have orth {t} (ht : t ∈ uIcc 0 (x z)) : ang (ray z t) ⬝ᵥ n = 0 := by
    rw [ray_ang h.lt (h.span ht).1.2]
    exact ang_orth h.lt v
  let X := lift (v 0) n
  conv => lhs; rw [via_lift h.lt v]
  rw [map_add, map_smul, h.self.dy.eq, bil_add_right, bil_smul_right, null_eq hk h,
    mul_zero, add_zero]
  have e := (segment hk h).cross (fun _ ht => thick hk (h.span ht).2) X
    (fun _ ht => comm_field (h.span ht).2.lt (.const _ _ n) (orth ht) (v 0))
  have H := (h.span left_mem_uIcc).2
  have hz := ray_x h.lt zero_lt_two
  have hv := x_lift H.lt (orth left_mem_uIcc) (v 0)
  rw [ray_self, (H.self.fixed hz).1, (H.self.fixed hz).2, (H.self.init hz).1,
    d_tangent H hz hv, (H.self.base hz).launch_pair hz hv, one_pow, one_mul] at e
  exact e

private lemma trace (hz : x z = 0) : TraceZero (c.pull Y L).g z := by
  have g := h.self
  have b := g.base hz
  have dS (i : Fin 3) :
      HasTan z (depthVec z)
        (fun q => bil ((c.pull Y L).g q) (screen i q) (screen i q))
        (2 * r z * bil (c.g z) (screen i z) (screen i z)
          + strain (c.g z) (fderiv ℝ c.g z) (screen i z)) := by
    have d := (jet hk h).variation (thick hk h) (tan_screen h.lt i)
    have hv := x_screen h.lt i
    have e := scri_tan hz hv (.of_diff g.dk.diff)
      ((HasTan.of_diff ((b.metric.of_le hk).contDiffAt.differentiableAt (by decide))).comp
        (.of_diff ((cd_launch b.metric.det_ne).differentiableAt one_ne_zero)))
      (h.here.mono fun _ g hz => (g.init hz).1)
    simp only [pull_eq]
    refine tan_adjust ((g.dl.pow 2).mul (tan_bil (g.dy.comp
      (.of_diff ((jet hk h).metric.contDiffAt.differentiableAt one_ne_zero))) d d)) ?_
    rw [e, d_tangent h hz hv, (g.fixed hz).1, (g.fixed hz).2, (g.init hz).1, strain,
      b.metric.isSymm.bil_comm (screen i z) (fderiv ℝ launch _ _),
      one_pow, one_pow, one_mul, mul_one, Nat.cast_ofNat]
    karith
  rw [TraceZero, (HasTan.sum Finset.univ dS).eq, Finset.sum_add_distrib, ← Finset.mul_sum,
    b.screen_trace hz, (g.init hz).2, slope]
  karith

private lemma valid : Admits k (c.pull Y L) z := by
  have g := h.self
  have hz' (hz : x z = 0) : x (Y z) = 0 := (congrArg x (g.fixed hz).1).trans hz
  have a : Ready k Y L c z :=
    ⟨g.toSpan, g.target.metric, g.target.Ω, g.target.cd,
      fun hp => g.target.law (g.inside hp), fun hz => g.target.scri (hz' hz),
      fun hz => g.target.smooth (hz' hz)⟩
  have m := a.clear hk one_ne_zero
  rw [transfer_eq] at m
  refine ⟨m, h.lt, ?_, ?_⟩
  · intro hz v
    have d := a.face 1 hz
    rw [transfer_eq] at d
    change bil _ e₀ _ = _
    rw [pull_eq, d, (g.fixed hz).2, one_pow, one_mul, one_smul,
      d_tangent h hz (xe₀ h.lt), e₀, g.target.pairing (hz' hz)]
    rfl
  · intro hz v w hv hw
    rw [pull_eq, (g.fixed hz).1, (g.fixed hz).2, one_pow, one_mul,
      d_tangent h hz hv, d_tangent h hz hw, (g.base hz).round hz _ _ hv hw]

/-- The ray construction gives AP gauge wherever successful on the segment. -/
lemma solved : Solved k ⟨Y, L⟩ c z := by
  have g := h.self
  refine ⟨?_, g.toSpan, g.fixed, g.sign⟩
  change Center k (c.pull Y L) z
  refine ⟨valid hk h, scale_eq hk h, ?_, trace hk h⟩
  intro v
  rw [pull_eq, g.dy.eq]
  exact cross_const hk h v

end Guided

end

/-!
## The raw AP rays

Follow the conformal ODE where it lives. Regularity and the radial
equation hold up to the scri face (even across it, individually).
Later we make a Seeley extension instead for uniform results across.
-/
section

open Projective

def start (c : Cap) (q : V 4) : Phase :=
  (q, launch (c.g q), 1, slope (c.g q) (fderiv ℝ c.g q) q)

def init (c : Cap) (z : V 4) : Phase := start c (ray z 0)

abbrev system (c : Cap) : Evolution Phase := odeC fun p => G c p.2

/-- Raw ray evaluated at its depth. -/
def raw (c : Cap) (z : V 4) : Phase := (system c).flow 0 (init c z) (x z)

def lives (c : Cap) (z : V 4) : Prop := (system c).Lives 0 (init c z) (x z)

def Y (c : Cap) (z : V 4) := (raw c z).1

def K (c : Cap) (z : V 4) := (raw c z).2.1

def L (c : Cap) (z : V 4) := (raw c z).2.2.1

def vel (c : Cap) (z : V 4) := (raw c z).2.2.2

-- Smooth formulas for use also in probed convergence.

def startOp (p : V 4 × Mat 4 4 × (V 4 →L[ℝ] Mat 4 4)) : Phase :=
  (p.1, launch p.2.1, 1, slope p.2.1 p.2.2 p.1)

variable {c : Cap} {z : V 4} {j k : ℕ∞ω}

lemma cd_startOp {p : V 4 × Mat 4 4 × (V 4 →L[ℝ] Mat 4 4)}
    (h : p.2.1.det ≠ 0) (hp : x p.1 < 2) :
    ContDiffAt ℝ j startOp p := by
  have a := contDiffAt_snd (𝕜 := ℝ) (n := j) (p := p)
  have l := (cd_launch h).comp p a.fst
  have d := ((cd_launch h).fderiv_right le_rfl).comp p a.fst
  refine contDiffAt_fst.prodMk (l.prodMk (contDiffAt_const.prodMk ?_))
  refine (ContDiffAt.sum fun i _ => ?_).neg.div_const 4
  have s := (cd_screen (k := j) hp i).comp p contDiffAt_fst
  exact ((a.snd.clm_apply l).bil s s).add (contDiffAt_const.mul
    (a.fst.bil (d.clm_apply (a.snd.clm_apply s)) s))

lemma cd_init (hz : x z < 2) (h : IsMetricAt k c.g (ray z 0)) (hj : j+2 ≤ k) :
    ContDiffAt ℝ j (init c) z := by
  have h' : ContDiffAt ℝ j (start c) (ray z 0) :=
    ContDiffAt.comp (ray z 0) (f := fun q => (q, c.g q, fderiv ℝ c.g q))
      (cd_startOp h.det_ne ((ray_x hz zero_lt_two).trans_lt zero_lt_two))
      (contDiffAt_id.prodMk ((h.contDiffAt.of_le (le_self_add.trans hj)).prodMk
        (h.contDiffAt.fderiv_right ((add_le_add_right (by decide) _).trans hj))))
  exact h'.comp z (f := fun q => ray q 0) (cd_ray contDiffAt_id contDiffAt_const hz)

lemma sys_good (c : Cap) : (system c).Good := odeC_good _

lemma raw_scri (hz : x z = 0) : raw c z = start c z := by
  unfold raw init
  rw [hz, Evolution.flow_self, ← hz, ray_self]

lemma Y_scri (hz : x z = 0) : Y c z = z := by rw [Y, raw_scri hz]; rfl

lemma L_scri (hz : x z = 0) : L c z = 1 := by rw [L, raw_scri hz]; rfl

lemma init_ray {t : ℝ} (hz : x z < 2) (ht : t < 2) :
    init c (ray z t) = init c z := by rw [init, ray_ray hz ht]; rfl

lemma raw_ray {t : ℝ} (hz : x z < 2) (ht : t < 2) :
    raw c (ray z t) = (system c).flow 0 (init c z) t := by
  rw [raw, init_ray hz ht, ray_x hz ht]

lemma ev_lives (hi : ContinuousAt (init c) z) (hl : lives c z) :
    ∀ᶠ q in 𝓝 z, lives c q :=
  (tendsto_const_nhds.prodMk_nhds (hi.prodMk continuous_x.continuousAt))
    ((sys_good c).isOpen_flowSet.mem_nhds hl)

lemma cd_raw_one (hz : x z < 2) (hi : ContDiffAt ℝ 1 (init c) z) (hl : lives c z) :
    ContDiffAt ℝ 1 (raw c) z :=
  (odeC_contDiffAt_flowMap hl).comp z (f := fun q => (0, init c q, x q))
    (contDiffAt_const.prodMk (hi.prodMk (contDiffAt_x hz)))

lemma radial_raw (hz : x z < 2) (hi : ContDiffAt ℝ 1 (init c) z) (hl : lives c z) :
    HasTan z (depthVec z) (raw c) (G c (raw c z)) := by
  have d := (cd_raw_one hz hi hl).differentiableAt one_ne_zero
  refine ⟨d, ?_⟩
  have hd : HasDerivAt ((system c).flow 0 (init c z)) (G c (raw c z)) (x z) :=
    (sys_good c).hasDerivAt hl
  have e : raw c ∘ ray z =ᶠ[𝓝 (x z)] _ :=
    (gt_mem_nhds hz).mono fun _ ht => raw_ray hz ht
  have d' : HasFDerivAt (raw c) (fderiv ℝ (raw c) z) (ray z (x z)) := by
    rw [ray_self]; exact d.hasFDerivAt
  exact (d'.comp_hasDerivAt _ (d_ray z _)).unique (hd.congr_of_eventuallyEq e)

-- For higher regularity we require success along the segment.

def Reached (k : ℕ∞ω) (c : Cap) (z : V 4) : Prop :=
  lives c z ∧ Admits k c (Y c z) ∧ 0 < L c z

private lemma init_reached (h : Along (Reached k c) z) (hj : j+2 ≤ k) :
    ContDiffAt ℝ j (init c) z := by
  have a := (h.earlier (seg_ray_mem (left_mem_Icc.mpr h.1.1))).self.2.1.metric
  rw [Y_scri (ray_x h.lt zero_lt_two)] at a
  exact cd_init h.lt a hj

lemma cd_raw (h : Along (Reached k c) z) (hj : 1 ≤ j) (hjk : j+2 ≤ k) (hj' : j ≠ ω) :
    ContDiffAt ℝ j (raw c) z := by
  have f : ContDiffAt ℝ j (system c).flowMap (0, init c z, x z) := by
    refine (sys_good c).contDiffAt_flowMap h.self.1 hj hj' ?_
    rw [uIcc_of_le h.1.1]
    intro t ht
    have a := (h.earlier (seg_ray_mem ht)).self
    change ContDiffAt ℝ j (fun q : ℝ × Phase => G c q.2) (t, (system c).flow 0 (init c z) t)
    rw [← raw_ray h.lt (ht.2.trans_lt h.lt)]
    exact (cd_G (p := raw c (ray z t)) a.2.1.metric a.2.2 hjk).comp
      (t, raw c (ray z t)) contDiffAt_snd
  exact f.comp z (f := fun q => (0, init c q, x q))
    (contDiffAt_const.prodMk ((init_reached h hjk).prodMk (contDiffAt_x h.lt)))

lemma ev_radial_raw (h : Along (Reached k c) z) (hk : 3 ≤ k) :
    ∀ᶠ q in 𝓝 z, HasTan q (depthVec q) (raw c) (G c (raw c q)) := by
  have i := init_reached h (j := 1) hk
  filter_upwards [ev_lt h.lt, i.eventually (by decide), ev_lives i.continuousAt h.self.1]
    with q h i l using radial_raw h i l

def nominal (z : V 4) : Phase := (z, depthVec z, 1, 0)

lemma init_center (h : Along (Center k c) z) (hk : 1 ≤ k) :
    init c z = nominal (ray z 0) := by
  have H := h.earlier (seg_ray_mem (left_mem_Icc.mpr h.1.1))
  rw [init, start, H.self.launch_eq, center_slope (ray_x h.lt zero_lt_two) H.here hk]
  rfl

variable [CurvatureAPI]

lemma nominal_deriv {t : ℝ} (hz : x z < 2) (ht : t < 2)
    (h : Along (Center k c) (ray z t)) (hk : 2 ≤ k) :
    HasDerivAt (fun s => nominal (ray z s)) (G c (nominal (ray z t))) t := by
  simp only [G, nominal, accel, bend,
    center_christ h.1.1 h.here ((by decide : (1 : ℕ∞ω) ≤ 2).trans hk),
    center_radial h.1.1 h.here hk, mul_zero, zero_div, zero_smul, neg_zero, sub_self]
  rw [depthVec_ray hz ht]
  refine (d_ray z t).prodMk (HasDerivAt.prodMk ?_
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)))
  exact (hasDerivAt_const t (depthVec z)).congr_of_eventuallyEq
    ((gt_mem_nhds ht).mono fun _ ht => depthVec_ray hz ht)

lemma raw_center (h : Along (Center k c) z) (hk : 3 ≤ k) :
    raw c z = nominal z := by
  have d : (system c).Sol (fun t => nominal (ray z t)) (Icc 0 (x z)) := by
    intro t ht
    have u := h.earlier (seg_ray_mem ht)
    refine ⟨?_, (nominal_deriv h.lt (ht.2.trans_lt h.lt) u ((by decide :
      (2 : ℕ∞ω) ≤ 3).trans hk)).hasDerivWithinAt⟩
    exact (cd_G (j := 1) (p := nominal (ray z t)) u.self.metric zero_lt_one hk).comp
      (t, nominal (ray z t)) contDiffAt_snd
  rw [raw, init_center h ((by decide : (1 : ℕ∞ω) ≤ 3).trans hk),
    (sys_good c).eq_of_sol isPreconnected_Icc d (left_mem_Icc.mpr h.1.1)
      (right_mem_Icc.mpr h.1.1), ray_self]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar

module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferDeliveryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFLayer
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Schedule
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.PrimitivesProof
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.DifferentialMask
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionPowerSync
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.Stress
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferMask
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Collision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Studio
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Interaction checks and proof of the factory API

Both the wave null condition and the mean calculation use
`Desk.frozen₀_song`: a formula for one part of the unsymmetrized
frozen vertex (specifically, taking the slot with order-zero output
operator and stopping just before that operator).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Micro SmoothBranching.Stat.Rf
local notation "ii" => Complex.I

/-! ## Frozen curvature interaction on two waves

The first term of the vertex linearizes the high column of c₁
with respect to the leg. On a wave, one may add the missing temporal
derivative to spatial curvature in this calculation: mixed output
is constant in the leg. After doing so the variation of the readout
map hread never contributes: it would act on zero. We are left with
the wedge interaction. The second term gives the bracket directly.
-/

section

open Filter
open SmoothBranching.Stat.Rf.F (phi root)

/-- Testing the divided coefficient along a line through zero. -/
private lemma slope_divide {K J H : Type} [Fintype K] [Fintype J] [Fintype H]
    {c : (K → ℝ) → Matrix J H ℂ} (dc : DifferentiableAt ℝ c 0)
    (b : K → ℝ) (u : Arr H) :
    HasDerivAt (fun s : ℝ => c (s • b) *ᵥ u)
      (divide c 0 *ᵥ outer (fun i => (b i : ℂ)) u) 0 := by
  rw [divide_zero_mulVec]
  let A : Matrix J H ℂ →L[ℝ] Arr J := LinearMap.toContinuousLinearMap
    { toFun := fun x => x *ᵥ u
      map_add' := fun _ _ => Matrix.add_mulVec ..
      map_smul' := fun _ _ => Matrix.smul_mulVec .. }
  have h : HasDerivAt (fun s : ℝ => s • b) b 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const b
  have d : HasFDerivAt c (fderiv ℝ c 0) ((0:ℝ) • b) := by simpa using dc.hasFDerivAt
  exact A.hasFDerivAt.comp_hasDerivAt 0 (d.comp_hasDerivAt 0 h)

variable {Y : Mfd 3} [Pack Y] {a : Auxiliary Y} (d : Desk a) [PBun.EmbedAPI]

private lemma line_colegs (t x) (e : Leg) :
    ∀ᶠ s : ℝ in 𝓝 0, colegs (d.M t x (s • lower a x e)) =
      colegs (a.m (tx t x)) + s • e := by
  have hc : ContinuousAt (fun s : ℝ => ‖s • lower a x e‖) 0 :=
    (continuousAt_id.smul continuousAt_const).norm
  filter_upwards [hc.eventually (gt_mem_nhds (by simpa using d.tol_pos))] with s hs
  have h : s • lower a x e = lower a x (s • e) := by
    rw [lower, lower, map_smul, Matrix.mulVec_smul]
  change ‖s • lower a x e‖ < d.tol at hs
  rw [h] at hs
  rw [h, d.M_here t x _ hs.le]
  rfl

variable [FeedbackAPI]

private lemma hout_slope (t x) (e : Leg) (r : Two LorAlg)
    (hr : hWedge (colegs (a.m (tx t x))) r = 0) :
    HasDerivAt (fun s : ℝ => hout (d.M t x (s • lower a x e)) r)
      (hread (a.m (tx t x)) (hWedge e r)) 0 := by
  let f (s : ℝ) := hread (d.M t x (s • lower a x e)) (hWedge e r)
  have h : ContDiffAt ℝ ∞ f 0 :=
    cd_hread (m := fun s : ℝ => d.M t x (s • lower a x e))
      (d.frame ..)
      (d.M_cd contDiff_const contDiff_const (contDiff_id.smul contDiff_const)).contDiffAt
      contDiffAt_const
  have h₁ := (hasDerivAt_id' (0:ℝ)).smul (h.differentiableAt (by simp)).hasDerivAt
  rw [zero_smul, one_smul, zero_add, show f 0 = hread (a.m (tx t x)) (hWedge e r) by
    simp only [f, zero_smul, d.M_zero]] at h₁
  apply h₁.congr_of_eventuallyEq
  filter_upwards [line_colegs d t x e] with s hs
  have lin : IsLinearMap ℝ (fun y => hWedge y r) := by poly_fam
  rw [hout, hs, lin.map_add, hr, zero_add, lin.map_smul, (lin_hread _).map_smul]
  rfl

variable [MaxwellAPI] [GeoAPI]

/-- On input curvature made kinetic-null by adding a mixed piece,
the divided high coefficient simplifies exactly. -/
private lemma divide_hit (t x) (e : Leg) (r r' : Two LorAlg)
    (hr : hWedge (colegs (a.m (tx t x))) r = 0)
    (mixed : ∃ w, r = r' + (w, 0)) :
    divide (d.c₁ t x) 0 *ᵥ outer (fun i => (lower a x e i : ℂ))
        (inRight Leg (Two LorAlg) *ᵥ enc r') =
      enc (hread (a.m (tx t x)) (hWedge e r)) := by
  have dc : DifferentiableAt ℝ (d.c₁ t x) 0 := by
    obtain ⟨_, h⟩ := d.good_c₁.slice_one.exists
    exact (h t x).differentiable (by simp) _
  apply (slope_divide dc (lower a x e) (inRight Leg _ *ᵥ enc r')).unique
  simp only [Matrix.mulVec_mulVec, d.c₁_high, mtx_enc (lin_hout _)]
  refine enc.hasFDerivAt.comp_hasDerivAt 0 (f := fun s : ℝ => hout (d.M t x (s • lower a x e)) r') ?_
  obtain ⟨w, hw⟩ := mixed
  refine ((hout_slope d t x e r hr).sub_const (w, 0)).congr_of_eventuallyEq ?_
  filter_upwards with s
  rw [hw, (lin_hout _).map_add, hout_mixed (d.frame ..), add_sub_cancel_right]

variable [LiftAPI]

def collision (m : Mat 4 4) (σ τ : Bool) (ξ η : V 3) (v w : Pol) : Tri HP :=
  let a := pwSpin m σ ξ v
  let b := pwSpin m τ η w
  hWedge (pwLeg m σ ξ v) (wedgeK (root m τ η) b) +
    hWedge (colegs m) (sqSpin a b)

/-- The curvature-output vertex. Frequencies `k, l` in chart coordinates,
`ξ, η` in the auxiliary spatial basis. -/
lemma Desk.frozen₀_song (o : Ops Y) (t x) (σ τ) {k l : V 3}
    (hk : k ≠ 0) (hl : l ≠ 0) (v w) :
    let m := a.m (tx t x)
    let ξ := a.ξ x k
    let η := a.ξ x l
    (d.model o).frozen₀ t x k l (song m σ ξ v) (song m τ η w) =
      -enc (hread m (collision m σ τ ξ η v w)) := by
  intro m ξ η
  have hm : Adapt m := a.m_adapt _
  have hξ : ξ ≠ 0 := a.ξ_ne _ hk
  have hη : η ≠ 0 := a.ξ_ne _ hl
  let u := song m σ ξ v
  let z := song m τ η w
  change divide (d.c₁ t x) 0 *ᵥ
      outer ((lowerMatrix a x * topLeg m ξ) *ᵥ u) (topU₁ m η *ᵥ z) +
    d.c₂ t x 0 *ᵥ outer (topU₀ m ξ *ᵥ u) (topU₀ m η *ᵥ z) = _
  unfold u z
  rw [← Matrix.mulVec_mulVec, topLeg_song hm hξ, funext (lowerMatrix_enc a x _)]
  simp only [topU₁_song hm hη, topU₀_song hm hξ, topU₀_song hm hη, map_smul,
    LinearMap.smul_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, Matrix.mulVec_neg]
  rw [divide_hit d _ _ _ _ _ (hWedge_wave hm.toTimeFrame hη τ w) (by
    rw [F.root_join, wedgeK_mixed]
    exact ⟨_, rfl⟩)]
  simp only [Desk.c₂, mtx₂_enc (d.bilin_read₂ ..)]
  simp only [Desk.read₂, d.M_zero, hout,
    ← neg_add, ← map_add, ← (lin_hread _).map_add]
  rfl

end

/-! ## Unsymmetrized wave null condition

The tested vertex comes entirely from curvature and even the
curvature feedback term is not seen after wave projection. Thus
the algebraic angular cancellation applies directly. We use it
only at aligned phase normals, which we get from the alignment of
oriented spatial frequencies. As in F.Collision we work on paths
and pass to complex input polarizations by bilinearity.
-/

section

open Filter
open SmoothBranching.Stat.Rf.F (Chord Rest normal size)
open SmoothBranching.Stat.Rf.F.Studio (frozenBi)

private def ear (m : Mat 4 4) (υ : Bool) (ζ : V 3) (h : Tri HP) :=
  readTT m υ ζ (EA m h)

private def angle (m : Mat 4 4) (σ : Bool) (ξ : V 3) (v : Pol) : Angle :=
  (size m σ ξ, normal m σ ξ, v, 0)

section
variable [FeedbackAPI]

private lemma echo {m : Mat 4 4} (hm : Adapt m) {ζ} (hζ : ζ ≠ 0) (υ h) :
    listen m υ ζ *ᵥ (topV₀ m ζ *ᵥ (-enc (hread m h))) =
      -(ii • enc (ear m υ ζ h)) := by
  refine probe_ext fun c => ?_
  rw [Matrix.mulVec_neg, Matrix.mulVec_neg, map_neg, map_neg, listen_V₀ hm hζ,
    probe_csmul, probe_enc, probe_enc, Prod.smul_fst, (lin_readTT ..).map_smul]
  rfl

private lemma ear_collision {m : Mat 4 4} (hm : TimeFrame m) (σ τ υ ξ) {η} (hη : η ≠ 0)
    (ζ v w) :
    let t := size m υ ζ
    let n := normal m υ ζ
    let u := angle m σ ξ v
    let z := angle m τ η w
    ear m υ ζ (collision m σ τ ξ η v w) =
      coframeTerm m 1 t n u z + (2:ℝ)⁻¹ • bracketTerm m t n u z := by
  simp only [coframeTerm, angle, F.freq_eq hm hη, waveE_one, ear, collision, sqSpin]
  rw [(plin% (hWedge (colegs m))).map_smul, (FeedbackAPI.linear_EA _).map_add,
    (FeedbackAPI.linear_EA _).map_smul, (lin_readTT ..).map_add,
    (lin_readTT ..).map_smul]
  rfl

end

variable {Y : Mfd 3} [Pack Y]

/-- Alignment in auxiliary variables from the chart criterion. -/
private lemma convert_orientation (a : Auxiliary Y) (m x σ) {k} (hk : k ≠ 0) :
    normal m true (a.ξ x (oriented σ k)) = normal m σ (a.ξ x k) := by
  have h := a.ξ_ne x hk
  rw [← F.normal_oriented m σ h, oriented, a.ξ_smul]
  have p := eucl_pos hk
  have q := eucl_pos h
  have e : phaseSign σ / eucl k = (eucl (a.ξ x k) / eucl k) * (phaseSign σ / eucl (a.ξ x k)) := by
    field_simp
  rw [e, mul_smul, F.normal_scale _ _ _ (div_pos q p)]
  rfl

section
variable (a : Auxiliary Y) (x : V 3) {m : Mat 4 4} (hm : Adapt m)
include hm

private lemma diff_pair (σ) {p : ℝ → V 3} (dp : ContDiffAt ℝ 1 p 0) (hp : p 0 ≠ 0) :
    DifferentiableAt ℝ (fun y => size m σ (a.ξ x (p y))) 0 ∧
    DifferentiableAt ℝ (fun y => normal m σ (a.ξ x (p y))) 0 := by
  have d := (a.ξ_cd.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).contDiffAt.comp 0
    (f := fun y => (x, p y)) (contDiffAt_const.prodMk dp)
  exact ⟨(F.cd_size σ contDiffAt_const d hm.toTimeFrame (a.ξ_ne _ hp)).differentiableAt one_ne_zero,
    (F.cd_normal σ contDiffAt_const d hm.toTimeFrame (a.ξ_ne _ hp)).differentiableAt one_ne_zero⟩

private lemma diff_angle (σ) {p : ℝ → V 3} (dp : ContDiffAt ℝ 1 p 0) (hp : p 0 ≠ 0)
    {v : ℝ → Pol} (dv : DifferentiableAt ℝ v 0) :
    DifferentiableAt ℝ (fun y => angle m σ (a.ξ x (p y)) (v y)) 0 := by
  have d := diff_pair a x hm σ dp hp
  exact d.1.prodMk (d.2.prodMk (dv.prodMk (differentiableAt_const _)))

/-- Vanishing of value and derivative
for the essential collision. -/
private lemma cancellation [FeedbackAPI] [InteractionAPI] {σ τ υ p q} (h : Chord σ τ υ p q)
    {v w : ℝ → Pol} (dv : DifferentiableAt ℝ v 0) (dw : DifferentiableAt ℝ w 0) :
    Rest (fun y => ear m υ (a.ξ x (p y + q y))
      (collision m σ τ (a.ξ x (p y)) (a.ξ x (q y)) (v y) (w y))) := by
  have d := diff_pair a x hm υ (p := fun y => p y + q y) (h.dp.add h.dq) h.hs
  have u := hm.toTimeFrame
  have e := InteractionAPI.angular hm 1 d.1 d.2 (diff_angle a x hm σ h.dp h.hp dv)
    (diff_angle a x hm τ h.dq h.hq dw)
    (F.size_ne u (a.ξ_ne _ h.hs))
    (h.near.mono fun _ hx => F.normal_unit u (a.ξ_ne _ hx.2.2))
    (h.near.mono fun _ hx => F.normal_unit u (a.ξ_ne _ hx.1))
    (h.near.mono fun _ hx => F.normal_unit u (a.ξ_ne _ hx.2.1))
    (by dsimp only [angle]; rw [← convert_orientation a _ _ _ h.hp, h.ap,
        convert_orientation a _ _ _ h.hs])
    (by dsimp only [angle]; rw [← convert_orientation a _ _ _ h.hq, h.aq,
        convert_orientation a _ _ _ h.hs])
  refine ((F.Rest.of_f e.1.2 e.1.1).add ((F.Rest.of_f e.2.2 e.2.1).const_smul (2:ℝ)⁻¹)).congr ?_
  filter_upwards [h.near] with y hy
  exact ear_collision u σ τ υ _ (a.ξ_ne _ hy.2.1) _ _ _

end

private lemma complexify {B : ℝ → CV Pol →ₗ[ℂ] CV Pol}
    (h : ∀ {v : ℝ → Pol}, DifferentiableAt ℝ v 0 →
      Rest (fun y => B y (enc (v y)))) {u : ℝ → CV Pol} (du : DifferentiableAt ℝ u 0) :
    Rest (fun y => B y (u y)) := by
  have d (c) : DifferentiableAt ℝ (fun y => probe c (u y)) 0 :=
    (probe c).differentiableAt.comp 0 du
  refine ((h (d 1)).add ((h (d ii)).csmul ii).neg).congr ?_
  filter_upwards with y
  rw [← sub_eq_add_neg, ← map_smul, ← map_sub, probe_span]

private lemma complexify₂ (B : ℝ → CV Pol →ₗ[ℂ] CV Pol →ₗ[ℂ] CV Pol)
    (h : ∀ {v w : ℝ → Pol}, DifferentiableAt ℝ v 0 → DifferentiableAt ℝ w 0 →
      Rest (fun y => B y (enc (v y)) (enc (w y)))) {u z : ℝ → CV Pol}
    (du : DifferentiableAt ℝ u 0) (dz : DifferentiableAt ℝ z 0) :
    Rest (fun y => B y (u y) (z y)) := by
  refine complexify (B := fun y => B y (u y)) ?_ dz
  intro w dw
  exact complexify (B := fun y => (B y).flip (enc (w y))) (fun dv => h dv dw) du

variable {a : Auxiliary Y} (d : Desk a) (o : Ops Y)

/-- Use both right lifts and test by the output listen. -/
private def test (t : ℝ) (x : V 3) (σ τ υ : Bool) (k l : V 3) : CV Pol →ₗ[ℂ] CV Pol →ₗ[ℂ] CV Pol :=
  ((frozenBi (d.model o) t x k l).compl₁₂
    (a.lift σ t (x, k)).mulVecLin (a.lift τ t (x, l)).mulVecLin).compr₂
    ((a.listen υ t (x, k+l)).mulVecLin.comp ((d.model o).V₀.top t (x, k+l)).mulVecLin)

private lemma frozenBi_apply {ι : Type} [Fintype ι] {X : Indices} (s : Sys ι X) (t x ξ η u v) :
    frozenBi s t x ξ η u v = s.frozen₀ t x ξ η u v := rfl

private lemma test_apply (t x σ τ υ k l v w) :
    test d o t x σ τ υ k l v w = a.listen υ t (x, k+l) *ᵥ
      ((d.model o).V₀.top t (x, k+l) *ᵥ (d.model o).frozen₀ t x k l
        (a.lift σ t (x, k) *ᵥ v) (a.lift τ t (x, l) *ᵥ w)) := by
  simp only [test, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    Matrix.mulVecLin_apply]
  rw [frozenBi_apply]

variable [PBun.EmbedAPI] [GeoAPI] [FeedbackAPI] [MaxwellAPI] [LiftAPI]
  [InteractionAPI] [PrimitivesAPI]

private lemma test_rest (t x) {σ τ υ p q} (h : Chord σ τ υ p q)
    {v w : ℝ → CV Pol} (dv : DifferentiableAt ℝ v 0) (dw : DifferentiableAt ℝ w 0) :
    Rest (fun y => test d o t x σ τ υ (p y) (q y) (v y) (w y)) := by
  refine complexify₂ (fun y => test d o t x σ τ υ (p y) (q y)) ?_ dv dw
  intro v w dv dw
  have hm := a.m_adapt (tx t x)
  refine (((cancellation a x hm h dv dw).lin enc.isLinear).csmul ii).neg.congr ?_
  filter_upwards [h.near] with y hy
  let m := a.m (tx t x)
  let ξ := a.ξ x (p y)
  let η := a.ξ x (q y)
  let ζ := a.ξ x (p y+q y)
  rw [test_apply]
  change listen m υ ζ *ᵥ (topV₀ m ζ *ᵥ (d.model o).frozen₀ t x (p y) (q y)
    (sing m σ ξ *ᵥ enc (v y)) (sing m τ η *ᵥ enc (w y))) = _
  rw [sing_enc, sing_enc, d.frozen₀_song o t x σ τ hy.1 hy.2.1, echo hm (a.ξ_ne x hy.2.2)]
  rfl

private lemma modal_rest (t x) {σ τ υ p q} (h : Chord σ τ υ p q) (u v) :
    Rest (fun y => (d.model o).modal .raw (.inl σ) (.inl τ) (.inl υ)
      t x (p y) (q y) (p y + q y) u v) := by
  have dp {r : ℝ → V 3} (dr : ContDiffAt ℝ 1 r 0) :
      ContDiffAt ℝ 1 (fun y => (t, x, r y)) 0 :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk dr)
  have dl (i) {r : ℝ → V 3} (dr : ContDiffAt ℝ 1 r 0) (hr : r 0 ≠ 0) (z : CV State) :
      DifferentiableAt ℝ (fun y => a.listen i t (x, r y) *ᵥ z) 0 := by
    exact ((F.bi_apply.left z).cd (((a.listen_cd i t (z := (x, r 0)) hr).of_le
      (show 1 ≤ (∞ : ℕ∞ω) by simp)).comp 0 (f := fun y => (t, x, r y))
        (g := Function.uncurry (a.listen i)) (dp dr))).differentiableAt one_ne_zero
  have dw : DifferentiableAt ℝ (fun y => a.lift υ t (x, p y + q y)) 0 :=
    ((a.lift_cd υ t (z := (x, p 0+q 0)) h.hs).differentiableAt (by simp)).comp 0
      (f := fun y => (t, x, p y + q y)) (g := Function.uncurry (a.lift υ))
      ((dp (h.dp.add h.dq)).differentiableAt one_ne_zero)
  refine ((test_rest d o t x h (dl σ h.dp h.hp u) (dl τ h.dq h.hq v)).apply dw).congr ?_
  have proj (i) {k} (hk : k ≠ 0) :
      (d.model o).proj (.inl i) t (x, k) = a.lift i t (x, k) * a.listen i t (x, k) :=
    d.wave_zero t hk i
  have e (k a₁) :
      a.listen υ t (x, k) *ᵥ ((d.model o).V₁.top t (x, k) *ᵥ a₁) = 0 := by
    rw [Matrix.mulVec_mulVec, show a.listen υ t (x, k) * (d.model o).V₁.top t (x, k) = 0
      from listen_V₁ .., Matrix.zero_mulVec]
  filter_upwards [h.near] with y hy
  simp only [Sys.modal, Sys.frozen, Sys.frozenRaw, proj _ hy.1, proj _ hy.2.1, proj _ hy.2.2,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_add, e, Matrix.mulVec_zero, zero_add, test_apply]

lemma Desk.null_raw : NullQuadratic (d.model o) .raw := by
  intro σ τ υ t x u v
  dsimp only
  intro k l hk hl hs ak al
  refine ⟨(modal_rest d o t x (p := fun _ => k) (q := fun _ => l)
    ⟨contDiffAt_const, contDiffAt_const, hk, hl, hs, ak, al⟩ u v).1, fun r s => ?_⟩
  have h : Chord σ τ υ (fun y => k + y • r) (fun y => l + y • s) := by
    constructor
    · exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    · exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    all_goals simp only [zero_smul, add_zero]; assumption
  exact (modal_rest d o t x h u v).2.deriv

end

/-! ## Mean stress computation

Matching opposite waves, then tracing on polarization and summing
over the two signs yields exactly the negative background source.
Three factors are worth tracking: the CEFE interaction gives the
stress of the wave covector times `|tt|²/4`; the polarization trace
is two; the two signs give another factor two. The stress density
and Fourier normalization are included in our spectrum.

Throughout this computation `m` is the coframe in the auxiliary
basis, `e` in the coordinate basis. We change basis in the pointwise
current formula, not in the fiber integral.
-/

section

open SmoothBranching.Stat.Rf.F (plane size normal root raised)
open SmoothBranching.Stat.Rf.F.Studio (gram_frozen add_frozen current_dyad plane_smul dyad)

/-! ### Opposite frequencies -/

private lemma lin_target : IsLinearMap ℝ (hTarget 1) := by poly_fam

private lemma reverse_spin (m σ ξ v) : pwSpin m (!σ) (-ξ) v = -pwSpin m σ ξ v := by
  rw [pwSpin, F.size_reverse, F.normal_reverse, pwSpin]
  simpa using waveA_scale m (-1) (size m σ ξ) (normal m σ ξ) v

private lemma neg_wedge (k) (a : Spin) : wedgeK (-k) (-a) = wedgeK k a := by
  rw [(plin% (wedgeK (-k) : Spin → _)).map_neg,
    (plin% (fun x => wedgeK x a)).map_neg, neg_neg]

private lemma neg_sq (a b : Spin) : sqSpin a (-b) = -sqSpin a b :=
  (plin% (sqSpin a)).map_neg _

private lemma opposite [LiftAPI] {m : Mat 4 4} (hm : TimeFrame m) {ξ : V 3} (hξ : ξ ≠ 0) (σ v) :
    let u := tt (normal m σ ξ) v
    collision m σ (!σ) ξ (-ξ) v v =
      (dotPol u u / 4) • hTarget 1 (plane m σ ξ) := by
  have ray : rayInt (size m σ ξ) (normal m σ ξ) = m *ᵥ raised m σ ξ := by
    rw [← F.ray_eq hm hξ, ray, F.push_eq, Matrix.mulVec_mulVec, hm.mul_inv, Matrix.one_mulVec]
  have hn := F.normal_unit (σ := σ) hm hξ
  have e := LiftAPI.mean_wave m 1 (size m σ ξ) hn v 0
  dsimp only at e
  rw [LiftAPI.current_wave hm.det _ hn, F.ray_eq hm hξ, ray, waveE_one,
    F.freq_eq hm hξ, (plin% (hWedge _)).map_neg, one_smul, lin_target.map_smul] at e
  dsimp only [collision]
  apply neg_injective
  rw [F.root_reverse, reverse_spin, neg_wedge, neg_sq, sqSpin_diag,
    (plin% (hWedge (colegs m))).map_neg, neg_add, neg_neg]
  exact e

variable {Y : Mfd 3} [Pack Y] {a : Auxiliary Y}

/-- Contribution from one wave covector in current form, in
auxiliary-frame coordinates. -/
private def photon (a : Auxiliary Y) (σ : Bool) (t : ℝ) (x k : V 3) :=
  let m := a.m (tx t x)
  enc (hread m (hTarget 1 (plane m σ (a.ξ x k))))

private lemma photon_reverse (σ t x k) :
    photon a (!σ) t x (-k) = photon a σ t x k := by
  simp only [photon, a.ξ_neg, F.plane_reverse]

private lemma photon_scale (t x k) {N : ℝ} (hN : 0 < N) :
    photon a true t x (N • k) = N ^ 2 • photon a true t x k := by
  simp only [photon, a.ξ_smul, plane_smul _ _ hN, lin_target.map_smul,
    (lin_hread _).map_smul, map_smul]

private lemma col_reverse (σ t x k j) :
    (a.lift (!σ) t (x, -k)).col j = star ((a.lift σ t (x, k)).col j) := by
  let m := a.m (tx t x)
  change song m (!σ) (a.ξ x (-k)) (unitV j) = _
  rw [a.ξ_neg, song_reverse]
  rfl

variable (d : Desk a) (o : Ops Y)

section
variable [LiftAPI] [FeedbackAPI] [MaxwellAPI] [PBun.EmbedAPI] [GeoAPI]

private lemma column (σ t x) {k} (hk : k ≠ 0) (j) :
    let v := (a.lift σ t (x, k)).col j
    let n := normal (a.m (tx t x)) σ (a.ξ x k)
    let u := tt n (unitV j)
    (d.model o).frozen₀ t x k (-k) v (star v) =
      -((dotPol u u / 4) • photon a σ t x k) := by
  dsimp only
  rw [← col_reverse]
  let m := a.m (tx t x)
  change (d.model o).frozen₀ t x k (-k) (song m σ (a.ξ x k) (unitV j))
    (song m (!σ) (a.ξ x (-k)) (unitV j)) = _
  rw [d.frozen₀_song o t x σ (!σ) hk (neg_ne_zero.mpr hk), a.ξ_neg,
    opposite (a.m_adapt _).toTimeFrame (a.ξ_ne _ hk),
    (lin_hread _).map_smul, map_smul]
  rfl

private lemma sum_col (σ t x) {k} (hk : k ≠ 0) :
    (∑ j, (d.model o).frozen₀ t x k (-k) ((a.lift σ t (x, k)).col j)
      (star ((a.lift σ t (x, k)).col j))) = -((2:ℝ)⁻¹ • photon a σ t x k) := by
  rw [← polIndex.sum_comp]
  simp only [column d o σ t x hk, unitV_polIndex, Finset.sum_neg_distrib]
  rw [← Finset.sum_smul, ← Finset.sum_div,
    LiftAPI.trace_tt (F.normal_unit (a.m_adapt _).toTimeFrame (a.ξ_ne x hk))]
  norm_num

private lemma response_spectrum [PrimitivesAPI] (σ t x) {N : ℝ} (hN : 0 < N)
    {k} (hk : k ≠ 0) :
    (d.model o).frozenPair t (a.q N σ t) (x, k) =
      -((2:ℝ)⁻¹ • a.ticket N σ t (x, k) • photon a σ t x k) := by
  have e : a.q N σ t (x, k) = F.Project.Gram (a.ticket N σ t (x, k)) (a.lift σ t (x, k)) :=
    a.q_ticket σ t hN hk
  have h := sum_col d o (!σ) t x (neg_ne_zero.mpr hk)
  simp only [neg_neg, col_reverse, star_star, photon_reverse] at h
  rw [gram_frozen _ e, sum_col d o σ t x hk, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero,
    smul_neg, smul_comm _ (2:ℝ)⁻¹]

end

/-! ### Change of basis for output -/

section

private lemma target_pull (P J) :
    hTarget 1 (pull₃ P J) = pull₃ P (hTarget 1 J) := by
  funext i
  simp [pull₃, push, sum4, hTarget]

variable (a)

private lemma P_cancel (x) (u : Tri HP) :
    pull₃ (a.P x)⁻¹ (pull₃ (a.P x) u) = u := by
  rw [← pull₃_mul, mat_mul_inv (a.P_pos x).ne', pull₃_one]

private def feed (z : V 4) : Mat 4 4 →L[ℝ] CV Out₀ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun s => enc (hread (a.m z) (pull₃ (a.P (sp z))⁻¹
      (hTarget 1 (current (a.e z) s))))
    map_add' := fun _ _ => by
      rw [current_add, lin_target.map_add, (plin% (pull₃ _)).map_add,
        (lin_hread _).map_add, map_add]
    map_smul' := fun _ _ => by
      rw [current_smul, lin_target.map_smul, (plin% (pull₃ _)).map_smul,
        (lin_hread _).map_smul, map_smul]; rfl }

private lemma feed_apply (t x s) :
    feed a (tx t x) s =
      enc (hread (a.m (tx t x)) (pull₃ (a.P x)⁻¹ (hTarget 1 (current (a.e (tx t x)) s)))) := by
  rw [show a.P x = a.P (sp (tx t x)) by rw [sp_tx]]
  rfl

private lemma chart_wave (t x k) :
    feed a (tx t x) (dyad (a.e (tx t x)) k) = photon a true t x k := by
  have de := a.m_decomp (tx t x)
  rw [sp_tx] at de
  have h : dyad (a.e (tx t x)) k = pull (dyad (a.m (tx t x)) (a.ξ x k)) (a.P x) := by
    rw [F.Studio.dyad, F.Studio.dyad, a.root_eq, sp_tx, F.pull₁_eq, pull_vecMulVec]
  rw [feed_apply, h, ← de, current_pull _ _ (a.P_pos x).ne', current_dyad,
    target_pull, P_cancel]
  rfl
end

/-! ### Current density -/

open SmoothBranching.Bichar MeasureTheory

local notation "unitVol" => (2 * Real.pi)^3

section
variable (a)

private def kernel (z : V 4) (k : V 3) :=
  (a.f z k / (√(-(a.G z).det) * (-aff (a.G z) k))) •
    Matrix.vecMulVec (wav (a.G z) k) (wav (a.G z) k)

private lemma price_wave (t x k) :
    a.price true t (x, k) • photon a true t x k =
      unitVol • feed a (tx t x) (kernel a (tx t x) k) := by
  rw [← chart_wave, kernel, map_smul, smul_smul, a.price_eq, ← a.metric]
  rfl

/-- Pointwise output contribution on the positive branch upon
rescaling the spatial frequency by N. -/
private lemma ticket_true (t x) {N : ℝ} (hN : 0 < N) (k) :
    a.ticket N true t (x, N • k) • photon a true t x (N • k) =
      unitVol • feed a (tx t x) (kernel a (tx t x) k) := by
  rw [a.ticket_eq true t hN, photon_scale t x k hN, smul_smul, ← price_wave]
  simp only [inv_smul_smul₀ hN.ne']
  congr 1
  field_simp

private lemma ticket_false (t x) {N : ℝ} (hN : 0 < N) (k) :
    a.ticket N false t (x, N • k) • photon a false t x (N • k) =
      unitVol • feed a (tx t x) (kernel a (tx t x) (-k)) := by
  have p : ∀ k, a.price true t (x, -k) = a.price false t (x, k) :=
    fun k => a.price_reverse false t (x, k)
  rw [← ticket_true a t x hN, smul_neg,
    show photon a true t x (-(N • k)) = _ from photon_reverse false ..,
    a.ticket_eq _ _ hN, a.ticket_eq _ _ hN]
  simp only [smul_neg, p]

end

/-! ### Fiber integral -/

private lemma integrate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : PS 3 → E} {g : V 3 → E} {x : V 3} {N : ℝ} (hN : 0 < N) (ig : Integrable g)
    (h : ∀ k ≠ 0, F (x, N • k) = -((2:ℝ)⁻¹ • unitVol • (g k + g (-k)))) :
    fiberMean N F x = -(∫ k, g k) := by
  have v : 0 < unitVol := by positivity
  calc
    _ = (unitVol)⁻¹ • ∫ k, F (x, N • k) := by
      rw [fiberMean, Measure.integral_comp_smul_of_nonneg volume (fun k => F (x, k)) N (hR := hN.le),
        show Module.finrank ℝ (V 3) = 3 by simp, smul_smul, mul_pow, mul_inv]
    _ = (unitVol)⁻¹ • ∫ k, -((2:ℝ)⁻¹ • unitVol • (g k + g (-k))) := by
      refine congrArg _ (integral_congr_ae ?_)
      filter_upwards [show ∀ᵐ k : V 3 ∂volume, k ≠ 0 by simp [ae_iff]] with k hk
      exact h k hk
    _ = _ := by
      rw [integral_neg, integral_smul, integral_smul, integral_add ig ig.comp_neg,
        integral_neg_eq_self, smul_neg, smul_comm (2:ℝ)⁻¹, inv_smul_smul₀ v.ne',
        ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

private lemma weighted_fiber {ι : Type} [Fintype ι] {X : Indices} (s : Sys ι X) (N t q)
    (c : V 3 → ℝ) (x) :
    fiberMean N (s.frozenPair t fun z => c z.1 • q z) x =
      c x • fiberMean N (s.frozenPair t q) x := by
  have e (k) :
      s.frozenPair t (fun z => c z.1 • q z) (x, k) = c x • s.frozenPair t q (x, k) := by
    simp only [Sys.frozenPair, Matrix.smul_apply, smul_assoc, ← Finset.smul_sum]
  simp only [fiberMean, e, integral_smul]
  exact smul_comm ..

section
variable [LiftAPI] [FeedbackAPI] [MaxwellAPI] [PBun.EmbedAPI] [GeoAPI] [PrimitivesAPI]

/-- Fiber integral for the mean, before inserting the spatial weight. -/
private lemma average {N : ℝ} (hN : 0 < N) (t x) :
    fiberMean N ((d.model o).frozenPair t (qsum (a.q N) t)) x =
      -feed a (tx t x) (stress (a.G (tx t x)) (a.f (tx t x))) := by
  have ig : Integrable (kernel a (tx t x)) := a.integrable_stress _
  rw [show stress _ _ = ∫ k, kernel a (tx t x) k from rfl,
    ← (feed a (tx t x)).integral_comp_comm ig]
  apply integrate hN ((feed a (tx t x)).integrable_comp ig)
  intro k hk
  have h := smul_ne_zero hN.ne' hk
  simp only [qsum, Fintype.sum_bool, add_frozen, response_spectrum d o _ t x hN h,
    ticket_true a t x hN, ticket_false a t x hN, ← neg_add, ← smul_add]

end

/-! ### Cancellation where needed -/

open Pack

variable [GeoAPI]

private lemma background (a : Auxiliary Y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {x} (hx : joined (pcut Y) x ≠ 0) :
    feed a (tx t x) (stress (a.G (tx t x)) (a.f (tx t x))) =
      enc (source a t x) := by
  obtain ⟨i, k, h⟩ := (pmask_pcut Y).joined_mem hx
  have loc : tx t (x + grid k) ∈ box i := ⟨ht, by rw [sp_tx]; exact disk_target (by norm_num) h⟩
  have e := a.facts.source loc
  simp only [sp_tx, a.P_per x k, a.m_per t x k, a.facts.r_per t x k, a.e_per t x k,
    a.G_per t x k, a.f_per t x k] at e
  rw [feed_apply, ← e, P_cancel]
  rfl

variable [LiftAPI] [FeedbackAPI] [MaxwellAPI] [PBun.EmbedAPI] [PrimitivesAPI]

lemma Desk.mean {N : ℝ} (hN : 0 < N) {t} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    drive a o t + (d.model o).principalStress N t
      (fun z => joined (pcut Y) z.1 • qsum (a.q N) t z) = 0 := by
  have e :
      fiberMean N ((d.model o).frozenPair t fun z => joined (pcut Y) z.1 • qsum (a.q N) t z) =
        -(fun x => joined (pcut Y) x • enc (source a t x)) := by
    funext x
    rw [weighted_fiber, Pi.neg_apply, average d o hN]
    by_cases hx : joined (pcut Y) x = 0
    · rw [hx, zero_smul, zero_smul, neg_zero]
    rw [background a ht hx, smul_neg]
  rw [Sys.principalStress, e, map_neg, map_neg]
  exact add_neg_cancel _

end

/-! ## The plan exists -/

section

variable [FeedbackAPI] [GeoAPI]

section
open SmoothBranching.Extensions

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)

private lemma cd_source :
    ContDiff ℝ ∞ (fun z : ℝ × V 3 => source a z.1 z.2) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × V 3 => tx z.1 z.2) := contDiff_fst.tx contDiff_snd
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  exact cd_hout (x := z) (a.m_adapt (tx z.1 z.2)).toTimeFrame
    (m := fun z => a.m (tx z.1 z.2)) (r := fun z => a.r (tx z.1 z.2))
    (a.m_cd.comp h).contDiffAt (a.facts.r_cd.comp h).contDiffAt

private lemma section_source (t) : SectionAt a 1 (source a t) where
  cd := (cd_source a).comp (f := fun x => (t, x)) (contDiff_const.prodMk contDiff_id)
  per x k := by simp only [source, a.m_per t x k, a.facts.r_per t x k]
  coh := by
    intro i j x h
    rw [source, source, (a.rot_overlap h).rotate_hout, a.m_coh t h,
      a.facts.r_coh t h]

private lemma array_source (k) : ArraySmooth k (fun t => store Y (source a t)) := by
  simp only [store_eq]
  refine ArraySmooth.analyze (RF.macro_of_fixed ?_ ?_ 2 ?_) _
  · exact ((pmask_pcut Y).joined_cd.comp contDiff_snd).smul
      (enc.contDiff.comp (cd_source a))
  · intro t x j
    dsimp only
    rw [(pmask_pcut Y).joined_per, (section_source a t).per]
  · intro t u ht hu x
    rw [source, source, a.m_tail ht, a.m_tail hu, a.facts.r_tail ht, a.facts.r_tail hu]

end

variable [FIO.API] [DeliveryAPI] [QTAPI] [LiftAPI] [MaxwellAPI] [InteractionAPI]
  [PrimitivesAPI] [PBun.EmbedAPI]

section

variable {Y : Mfd 3} [Pack Y] {a : Auxiliary Y} (d : Desk a)

private lemma valid (o : Ops Y) (ho : ReadyOps a o) : RF.Valid (stage a d.plan o) where
  toModes := d.modes o
  d := {
    smooth k := (array_source a k).op (ho.V₀.smooth k)
    real := .of_forall fun t => by
      change vflipConj (o.V₀ t (store Y (source a t))) = _
      rw [ho.V₀.real, store_real]
      rfl }
  pack t := by
    change (a.bundle State).proj (o.V₀ t (store Y (source a t))) = _
    have h := section_source a t
    rw [← ho.V₀.commute t (h.store_rapid (Y := Y)), h.proj_store (by norm_num)]
    rfl
  L := ho.L
  U₀ := ho.U₀
  U₁ := ho.U₁
  V₀ := ho.V₀
  V₁ := ho.V₁
  c₀ := d.good_c₀
  c₁ := d.good_c₁
  c₂ := d.good_c₂
  c₀_sync := d.c₀_aligned
  c₁_sync := d.c₁_aligned
  c₂_sync := d.c₂_aligned
  wave_sync := d.wave_sync
  damp_sync := d.damp_sync
  length_sync _ _ _ h _ := a.length_jump (h.mono Rad.buffer.lt_one.le)
  phase_sync := d.phase_sync
  R := d.R_hom
  Rinv := d.Rinv_hom
  D := d.D_hom
  perturbed t b _ h := d.perturbed o t h b
  null := d.null_raw o

private lemma conforms : Conforms a d.plan where
  valid := valid d
  reads := ⟨d.tol, d.tol_pos, d.reads⟩
  c₁_zero_high t x := by
    have e := d.c₁_high t x 0
    rw [d.M_zero] at e
    exact e
  phase_zero σ t _ hz := d.phase_zero t hz σ
  wave_zero σ t _ hz := d.wave_zero t hz σ
  mean o := d.mean o

end

public theorem factory : FactoryAPI where
  plan a := by
    obtain ⟨d⟩ := exists_desk a
    exact ⟨d.plan, conforms d⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Reduction.factory

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

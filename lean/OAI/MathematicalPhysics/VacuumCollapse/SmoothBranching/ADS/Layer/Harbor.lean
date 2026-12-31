module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBump

/-!
# Wall identification near the layer; boosted comparator

Scaling from layer coordinates to the canvas gives a local embedding
of walls (`Boost.Bridge.glass`), in particular for reading radiation.
We also verify the requirements on the comparison background at
both scales once navigation and the basic estimates are in place.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith
open _root_.Set _root_.Filter
open Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

section Glass
variable [Request] [Design] [Moment]
variable {L : Plan} {t p : V 4} {n : Nav} {k : ℕ∞ω}
variable {W : Wall (flat 4)} {U : Set (V 4)}

namespace Plan

/-- The layer boost as a gauge change of a pullback. -/
def glass (L : Plan) (n : Nav) (W : Wall (flat 4)) : Wall (flat 4) where
  h := ⟨fun q =>
    ((W.h.cone (L.ref.world n q)).pull (jacmat (L.ref.world n) q)).scale
      ((L.ref.stretch (L.ref.world n q))⁻¹ ^ 2)⟩
  Ω := L.ref.Ω
  mark := W.mark ∘ L.ref.world n

lemma glass_mat : (L.glass n W).h.mat = L.ref.boost n W.h.mat := rfl

end Plan

lemma Plan.glass_cone (q : V 4) : (L.glass n W).h.cone q =
    ((W.pullback (flat 4) (L.ref.world n)).h.cone q).scale
      ((L.ref.stretch (L.ref.world n q))⁻¹ ^ 2) := by
  unfold glass
  rw [jacmat_eq_jac]
  rfl

namespace Boost.Bridge
variable (h : L.ref.Bridge n t p)
include h

/-- Boost to a near-rim wall. We allow cone fields agreeing as germs
with the pullback orientation. -/
lemma glass_of [CurvatureAPI] (hw : W.Good k U) (hp : p ∈ U)
    (hf : W.Ω = Canvas.factor 1) {field : Lor (flat 4)}
    (hg : field.cone =ᶠ[𝓝 (L.ref.cast t)] (L.glass n W).h.cone) :
    let X := { L.glass n W with h := field }
    ∃ U', L.ref.cast t ∈ U' ∧ X.Good k U' ∧ X.Emb W k U' U (L.ref.world n) := by
  intro X
  let f := L.ref.world n
  let Y := W.pullback (flat 4) f
  let a q := (L.ref.stretch (f q))⁻¹
  have ku : k + 1 ≤ ∞ := le_trans (add_le_add_left hw.high 1) (by decide)
  have hnear : ∀ᶠ q in 𝓝 (L.ref.cast t),
      Arrow f (L.ref.chart n) q (f q) ∧ ContDiffAt ℝ k (fun q => a q ^ 2) q ∧
        ContDiffAt ℝ k X.Ω q ∧ 0 < a q ∧ X.Ω q = a q * Y.Ω q := by
    apply h.near_cast
    filter_upwards with s hs

    dsimp only [a, f]
    have he : L.ref.α * L.ref.μ = 1 := mul_inv_cancel₀ m_pos.ne'
    refine ⟨?_, (hs.reciprocal_cd.of_le hw.high).pow _, hs.cd_omega, ?_, ?_⟩
    · rw [hs.world_eq]; exact hs.atlas
    · rw [hs.world_eq]; exact inv_pos.mpr hs.stretch_pos
    · change L.ref.Ω _ = _ * W.Ω (L.ref.world n _)
      rw [hs.world_eq, hf, hs.scale, he, div_one, mul_comm _ (_ * _), mul_assoc,
        mul_inv_cancel₀ hs.stretch_pos.ne', mul_one]
  have ge : ∀ᶠ q in 𝓝 (L.ref.cast t), X.h.cone q = (Y.h.cone q).scale (a q ^ 2) := by
    filter_upwards [hg] with q e using e.trans (Plan.glass_cone q)
  obtain ⟨O, hO, op, hm⟩ := mem_nhds_iff.mp (hnear.and ge)
  let T := f ⁻¹' U ∩ O
  have ho : RelOpen T (f ⁻¹' U) := (.inter_open (.refl _) op)
  have fr q (hq : q ∈ O) := (hO hq).1.1
  have pos q (hq : q ∈ O) := (hO hq).1.2.2.2.1
  have eqo q (hq : q ∈ O) : X.Ω q = a q * Y.Ω q := (hO hq).1.2.2.2.2
  have eqc q (hq : q ∈ O) : X.h.cone q = (Y.h.cone q).scale (a q ^ 2) := (hO hq).2

  have rc : CdNear (flat 4) (flat 4) (k + 1) f T :=
    cdNear_iff.mpr fun q hq => (fr q hq.2).smooth.mono fun _ hd =>
      cdAt_flat_iff.mpr (hd.of_le ku)
  have byy : Y.Basic k T :=
    hw.toBasic.pullback reg_flat ho rc fun q hq => by
      rw [← jacmat_eq_jac]
      exact (fr q hq.2).det
  have ca : CdNear (flat 4) line k (fun q => a q ^ 2) T :=
    cdNear_iff.mpr fun _ hq => (op.eventually_mem hq.2).mono fun _ hz =>
      CmAt.cdAt _ (cmAt_flat_iff.mpr (hO hz).1.2.1)
  have g : Y.GaugeChange X k T :=
    { regularNear := (RegNear.scale byy.regularNear ca
        (fun _ hq => pow_pos (pos _ hq.2) _)).congr
          (fun _ hq => (op.eventually_mem hq.2).mono eqc)
      cdNear := cdNear_iff.mpr fun _ hq => (op.eventually_mem hq.2).mono fun _ hz =>
        CmAt.cdAt _ (cmAt_flat_iff.mpr (hO hz).1.2.2.1)
      scale := fun q hq => ⟨_, pos q hq.2, eqo q hq.2, eqc q hq.2⟩
      mark := fun _ _ => rfl }
  have bx := g.basic byy
  have em : X.Emb W k T U f := by
    refine ⟨Wall.Imm.of_conformal bx hw.toBasic ho.subset rc ?_ (fun _ _ => rfl),
      LeftInvOn.injOn (fun {q} hq => (fr q hq.2).backward)⟩
    intro q hq
    have ha := pos q hq.2
    refine ⟨_, inv_pos.mpr ha, ?_, ?_⟩
    · rw [eqo q hq.2, inv_mul_cancel_left₀ ha.ne']; rfl
    · rw [eqc q hq.2, Cone.scale_scale, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), Cone.scale_one]; rfl
  refine ⟨T, ⟨?_, hm⟩, hw.transfer bx em, em⟩
  rwa [mem_preimage, show f = L.ref.world n from rfl, h.world_eq]

lemma glass [CurvatureAPI] (hw : W.Good k U) (hp : p ∈ U)
    (hf : W.Ω = Canvas.factor 1) :
    ∃ U', L.ref.cast t ∈ U' ∧ (L.glass n W).Good k U' ∧
      (L.glass n W).Emb W k U' U (L.ref.world n) :=
  h.glass_of hw hp hf (field := (L.glass n W).h) .rfl

end Boost.Bridge
end Glass

/-- Reference time vector in boost coordinates. -/
def axis : V 4 := tx 1 0

structure Posture (g : Mat 4 4) : Prop where
  sliced : Sliced g
  time : bil g axis axis < 0

lemma posture_eta : Posture (eta 4) := by
  refine ⟨sliced_eta _, ?_⟩
  rw [axis, bil_eta_tx, zero_dotProduct]
  rarith

lemma Posture.eventually {g : Mat 4 4} (h : Posture g) :
    ∀ᶠ a in 𝓝 g, Lorentz a → Posture a := by
  have hc : Continuous (fun a => bil a axis axis) :=
    continuous_id.bil continuous_const continuous_const
  filter_upwards [h.sliced.eventually_symm, hc.continuousAt.eventually (gt_mem_nhds h.time)]
    with a ha ht hl using ⟨ha hl.isSymm, ht⟩

lemma Sound.posture {Ω : V 4 → ℝ} {κ : ℝ} {k : ℕ∞ω} {g : Rep} {q : V 4}
    (hg : Sound Ω κ k g q) (h : Posture (g q)) : ∀ᶠ x in 𝓝 q, Posture (g x) := by
  filter_upwards [hg.lorentz, hg.cd.continuousAt.eventually h.eventually] with x hl e using e hl

lemma posture_of_near {g : Hy (Mat 4 4)} (hg : Near (𝓝 (eta 4)) g) (hl : Ev (Lorentz g)) :
    Ev (Posture g) :=
  hl.mp (hg.eventually posture_eta.eventually)

lemma Plan.vU_last (L : Plan) (θ : V 3) : L.last.vU θ = axis := by
  simp [Rig.vU, Plan.last, axis]

lemma wall_factor_one (g : Rep) : (Canvas.wall 1 g).Ω = Canvas.factor 1 := by
  funext x; simp [Canvas.wall]

namespace Boost.Bridge
variable [Request] [Design] [Moment]
variable {L : Plan} {n : Nav} {t p : V 4} {g : Rep} {k : ℕ∞ω}
variable (h : L.ref.Bridge n t p)
include h

lemma jac_axis :
    jacmat (L.ref.world n) (L.ref.cast t) *ᵥ axis = tx m 0 := by
  rw [← L.vU_last (angle t)]
  exact h.jac_vU

lemma slice_glass (hg : Sliced (g p)) (hp : Posture (L.ref.boost n g (L.ref.cast t))) :
    Cone.ofSlice (L.ref.boost n g (L.ref.cast t)) =
      (L.glass n (Canvas.wall 1 g)).h.cone (L.ref.cast t) := by
  have hc : ((L.glass n (Canvas.wall 1 g)).h.cone (L.ref.cast t)).Good := by
    apply Cone.Good.scale
    · rw [h.world_eq]; exact hg.good.pull h.atlas.det
    · rw [h.world_eq]; exact pow_pos (inv_pos.mpr h.stretch_pos) _
  apply hp.sliced.good.eq_of_time hc rfl ⟨hp.time, zero_lt_one⟩
  apply (hc.time_or_neg hp.time).resolve_right
  intro hneg
  have hw : 0 < (jacmat (L.ref.world n) (L.ref.cast t) *ᵥ -axis) 0 := hneg.2
  rw [Matrix.mulVec_neg, h.jac_axis, Pi.neg_apply, tx_zero] at hw
  exact lt_asymm m_pos (neg_pos.mp hw)

lemma slice_local [CurvatureAPI] {U : Set (V 4)} (hw : (Canvas.wall 1 g).Good k U)
    (hp : p ∈ U) (hg : ∀ᶠ x in 𝓝 p, Sliced (g x))
    (hs : L.ref.Exact k (L.ref.boost n g) t)
    (hb : Posture (L.ref.boost n g (L.ref.cast t))) :
    ∃ U', L.ref.cast t ∈ U' ∧ Wall.Local (M := flat 4)
      ⟨Lor.ofSlice (L.ref.boost n g), L.ref.Ω, Canvas.mark 1 ∘ L.ref.world n⟩ k U' := by
  have he : (Lor.ofSlice (L.ref.boost n g)).cone =ᶠ[𝓝 (L.ref.cast t)]
      (L.glass n (Canvas.wall 1 g)).h.cone := by
    apply h.near_cast
    filter_upwards [h.toLink.arrow.tends.eventually hg,
      h.tag_arrow.tends.eventually (Sound.posture hs hb)] with s hs hp h using h.slice_glass hs hp
  obtain ⟨U', hmem, hx, -⟩ := h.glass_of hw hp (wall_factor_one _) he
  exact ⟨U', hmem, hx.toLocal⟩

end Boost.Bridge

/-! ## Local validity and boundary condition -/

section
variable {p : V 4} {g : Rep} {k : ℕ∞ω}

lemma ball_one : p ∈ Canvas.ball 1 ↔ radius p ≤ π / 2 := by
  simp [Canvas.ball, radius]

lemma factor_pos (hp : radius p ≤ π) :
    0 < Canvas.factor 1 p ↔ radius p < π / 2 := by
  rw [Canvas.factor, one_mul, ← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.lt_iff_gt
    ⟨Real.pi_div_two_pos.le, by rarith [Real.pi_pos]⟩ ⟨rad_nonneg _, hp⟩

lemma factor_nonneg (hp : radius p ≤ π) :
    0 ≤ Canvas.factor 1 p ↔ radius p ≤ π / 2 := by
  rw [Canvas.factor, one_mul, ← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.le_iff_ge
    ⟨Real.pi_div_two_pos.le, by rarith [Real.pi_pos]⟩ ⟨rad_nonneg _, hp⟩

lemma factor_zero (hp : radius p ≤ π) :
    Canvas.factor 1 p = 0 ↔ radius p = π / 2 := by
  rw [Canvas.factor, one_mul, ← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.injOn.eq_iff
    ⟨rad_nonneg _, hp⟩ ⟨Real.pi_div_two_pos.le, by rarith [Real.pi_pos]⟩

lemma phys_one (g : Rep) : Canvas.phys 1 g = physical (Canvas.factor 1) g := by
  funext p
  rw [Canvas.phys, physical, inv_pow]

/-- A germ of solution, with boundary data; no orientation or slicing. -/
structure Coast (k : ℕ∞ω) (g : Rep) (p : V 4) : Prop
    extends Sound (Canvas.factor 1) 1 k g p where
  boundary : ∀ᶠ y in 𝓝 p, Canvas.Boundary 1 g y

namespace Coast

lemma of_le (h : Coast k g p) {j} (hj : j ≤ k) : Coast j g p :=
  ⟨h.toSound.of_le hj, h.boundary⟩

lemma congr (h : Coast k g p) {g' : Rep} (e : g' =ᶠ[𝓝 p] g) : Coast k g' p := by
  refine ⟨h.toSound.congr e, ?_⟩
  filter_upwards [h.boundary, e] with y hy ey
  rwa [Canvas.Boundary, ey]

lemma interior (h : Genuine k g p) (hp : radius p < π / 2) : Coast k g p := by
  refine ⟨h, ?_⟩
  filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hp)]
    with y hy hm
  rw [one_mul] at hm
  exact ((show radius y < _ from hy).ne hm).elim

end Coast

/-- Validity on a canvas neighborhood. -/
structure Trust (k : ℕ∞ω) (g : Rep) (p : V 4) : Prop where
  mem : radius p ≤ π / 2
  near : ∀ᶠ y in 𝓝 p, radius y ≤ π / 2 → Canvas.Valid 1 k g y

namespace Trust
variable (h : Trust k g p)
include h

lemma valid : Canvas.Valid 1 k g p := h.near.self_of_nhds h.mem

lemma of_le {j} (h₂ : 2 ≤ j) (hj : j ≤ k) : Trust j g p :=
  ⟨h.mem, h.near.mono fun _ hy hy' => (hy hy').of_le h₂ hj⟩

lemma congr [Canvas.API] {g' : Rep} (e : g' =ᶠ[𝓝 p] g) : Trust k g' p := by
  refine ⟨h.mem, ?_⟩
  filter_upwards [h.near, e.symm.eventuallyEq_nhds] with y hy ey hr using
    Canvas.API.valid_congr (hy hr) ey

lemma genuine : Genuine k g p := by
  refine ⟨h.valid.near_cd, h.valid.near_sliced.mono (fun _ hs => hs.toLorentz), ?_⟩
  have hp := h.mem.trans_lt (show π / 2 < π by rarith [Real.pi_pos])
  filter_upwards [h.near, continuous_radius.continuousAt.eventually (gt_mem_nhds hp)]
    with y hy hm hf
  have hlt := (factor_pos (show radius y < π from hm).le).mp hf
  have rr := (hy hlt.le).ricci (by rwa [one_mul])
  rwa [phys_one, one_pow] at rr

lemma coast : Coast k g p := by
  refine ⟨h.genuine, ?_⟩
  filter_upwards [h.near] with y hy hm using (hy (by rw [one_mul] at hm; exact hm.le)).boundary hm

lemma wall [Canvas.API] : ∃ U, p ∈ U ∧ (Canvas.wall 1 g).Good k U := by
  obtain ⟨O, hO, op, hm⟩ := mem_nhds_iff.mp h.near
  exact ⟨Canvas.ball 1 ∩ O, ⟨ball_one.mpr h.mem, hm⟩,
    Canvas.API.wall_good zero_lt_one h.valid.low h.valid.high
      (.inter_open (.refl _) op) (fun _ hy => hO hy.2 (ball_one.mp hy.1))⟩

lemma edge [Canvas.API] [Wall.FGAPI] (hk : 16 ≤ k) :
    ∀ᶠ y in 𝓝 p, Canvas.factor 1 y = 0 → Coord.IsMetricAt 2 g y ∧ Coord.weyl g y = 0 := by
  obtain ⟨U, hp, hw⟩ := h.wall
  filter_upwards [hw.eventually hp, Sound.eventually h.genuine] with y hy hs he
  rw [← wall_factor_one g] at he
  have hg := Wall.FGAPI.weyl_eq hw.toLocal hk (hy.mpr he.ge)
  rw [he, zero_smul, Mfd.weyl_flat] at hg
  exact ⟨(hs.of_le h.valid.low).metric, hg⟩

end Trust

end

/-! ## Background -/

section
open scoped DecArith
variable [Request] [Design] [Scene] {L : Plan} {j : ℕ} {B : Hy Rep}

/-- Strict timing margins on the exterior region up to the rim. -/
def Room [Moment] (p : V 4) : Prop :=
  radius p ≤ π / 2 ∧ p 0 ∈ Ioo (1.9 * r0) (radius p + 0.05 * r0)

lemma Ahead.trust (hB : Ahead B) : Ev (∀ p, Room p → Trust ∞ B p) := by
  filter_upwards [hB.valid] with i hv p hp
  refine ⟨hp.1, ?_⟩
  filter_upwards [(continuous_apply _).continuousAt.eventually (lt_mem_nhds hp.2.1),
    (continuous_apply _).continuousAt.eventually_lt
      (continuous_radius.add continuous_const).continuousAt hp.2.2] with y hy hz hm
  exact hv y ⟨⟨(show _ < y 0 from hy).le, hz.le⟩, hm⟩

variable [Sparse] {n : Hy Nav} {t : Hy (V 4)} {z : V 4}

lemma IncidentTag.room (ht : IncidentTag t z) (h : L.Ok j) (hn : Tame n) :
    Ev (Room (L.inc.point n t)) := by
  filter_upwards [ht.range_inc h, ht.margin_inc h hn, ht.bridge_inc h hn] with i hr hm hb
  rw [Room, hb.radius_eq]
  rw [abs_lt] at hm
  exact ⟨hr.2, by darith [hr.1, hm.1, r0_pos], by darith [hm.2, r0_pos]⟩

lemma ExteriorTag.room (ht : ExteriorTag t z) (L : Plan) (hn : Tame n) :
    Ev (Room (L.ref.point n t)) := by
  filter_upwards [ht.range_ref L, ht.margin_ref L hn, ht.bridge_ref L hn] with i hr hm hb
  rw [Room, hb.radius_eq]
  rw [abs_lt] at hm
  exact ⟨hr.2, by darith [hr.1, hm.1, r0_pos], by darith [hm.2, r0_pos]⟩

lemma Ahead.trust_inc (hB : Ahead B) (h : L.Ok j) (hn : Tame n)
    (ht : IncidentTag t z) :
    Ev (Trust ∞ B (L.inc.point n t)) := by
  filter_upwards [hB.trust, ht.room h hn] with i h hr using h _ hr

lemma Ahead.trust_ref (hB : Ahead B) (L : Plan) (hn : Tame n) (ht : ExteriorTag t z) :
    Ev (Trust ∞ B (L.ref.point n t)) := by
  filter_upwards [hB.trust, ht.room L hn] with i h hr using h _ hr

/-- Complete the requirements on the boosted comparator. -/
lemma survey [Canvas.API] [Wall.FGAPI] [CurvatureAPI] [ConformalAPI]
    [Navigation] [PilotAPI] [DivisionAPI]
    (h : L.Ok j) (hB : Ahead B) : Surveyed L (navigate B) B := by
  have hn := PilotAPI.tame hB
  have hi : L.IncBase (L.inc.boost (navigate B) B) :=
    { sound := fun t z ht => by
        filter_upwards [ht.bridge_inc h hn, hB.trust_inc h hn ht] with i a b using
          a.exact (by decide) le_rfl b.genuine
      edge := fun t z ht => by
        filter_upwards [ht.bridge_inc h hn, hB.trust_inc h hn ht] with i a b using
          a.edge (b.edge (by decide))
      metric := PilotAPI.inc h hB }
  have hr : L.LayerBase (L.ref.boost (navigate B) B) :=
    { sound := fun t z ht => by
        filter_upwards [ht.bridge_ref L hn, hB.trust_ref L hn ht] with i a b using
          a.exact (by decide) le_rfl b.genuine
      edge := fun t z ht => by
        filter_upwards [ht.bridge_ref L hn, hB.trust_ref L hn ht] with i a b using
          a.edge (b.edge (by decide))
      estimate := PilotAPI.layer h hB }
  refine ⟨hn, DivisionAPI.inc h hi, DivisionAPI.layer h hr, Canvas.mark 1 ∘ L.ref.world (navigate B),
    fun t z ht => ?_⟩
  have hs := hr.sound t z ht
  have hp := posture_of_near (hr.estimate t z ht 0).1.near (hs.mono fun s => (Sound.lor s :))

  filter_upwards [ht.bridge_ref L hn, hB.trust_ref L hn ht, hs, hp] with i a b s p
  obtain ⟨U, hu, hw⟩ := b.wall
  exact a.slice_local hw hu b.valid.near_sliced s p

end

/-! ## Traces -/

namespace Boost.Bridge
variable [Request] [Design] [Moment]
variable {b : Boost} {n : Nav} {G B : Rep} {k : ℕ∞ω} {t p : V 4}
variable (h : b.Bridge n t p)
include h

lemma omega_chart :
    (b.Ω ∘ b.chart n) =ᶠ[𝓝 p] (b.toDepth ∘ radius) := by
  filter_upwards [h.near_point] with y h
  rw [Function.comp_apply, h.chart_eq, h.omega, Function.comp_apply, h.depth_eq]

lemma tangent {v : V 4} (hv : sp p ⬝ᵥ sp v = 0) :
    fderiv ℝ b.Ω (b.cast t) (jacmat (b.chart n) p *ᵥ v) = 0 := by
  have hr : fderiv ℝ radius p v = 0 := by
    rw [fderiv_radius h.range.1, angle, dir, smul_dotProduct, hv, smul_zero]
  have he := DFunLike.congr_fun (h.omega_chart.fderiv_eq (𝕜 := ℝ)) v
  have ho := (h.cd_omega (k := 1)).differentiableAt one_ne_zero
  rw [← h.chart_eq] at ho
  rw [fderiv_comp p ho h.atlas.symm.diff,
    fderiv_comp p ((b.cd_toDepth h.range).differentiableAt one_ne_zero)
      ((cd_radius h.range.1).differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hr, map_zero, h.chart_eq] at he
  rwa [jacmat_mulVec]

lemma coast [CurvatureAPI] (h₂ : 2 ≤ k) (hk : k ≤ ∞) (hs : b.Exact k G t)
    (hb : Trust ∞ B p) (ht : b.Traces G (b.boost n B) t) :
    Coast k (b.restore n G) p := by
  refine ⟨h.genuine h₂ hk hs, ?_⟩
  filter_upwards [hb.coast.boundary, h.near_point, h.atlas.symm.tends.eventually ht]
    with y hy h ht he
  rw [h.chart_eq] at ht
  obtain ⟨c, hc, ec⟩ := hy he
  obtain ⟨a, ha, ea⟩ := ht (h.factor_zero.mp (Canvas.factor_eq_zero he))
  refine ⟨a * c, mul_pos ha hc, fun v w hv hw => ?_⟩
  rw [mul_assoc, ← ec v w hv hw, ← h.restore_boost B,
    h.restore_eq, h.restore_eq, smul_bil, smul_bil, bil_pull, bil_pull,
    ea _ _ (h.tangent hv) (h.tangent hw), mul_left_comm]

end Boost.Bridge

/-! ## One-sided agreements and pasting -/

lemma continuous_factor_one : Continuous (Canvas.factor 1) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_radius)

/-- Agreement up to and including the rim. -/
def Match (g g' : Rep) (p : V 4) : Prop :=
  ∀ᶠ y in 𝓝 p, 0 ≤ Canvas.factor 1 y → g y = g' y

section
variable {p : V 4} {g g' : Rep} {k : ℕ∞ω}

lemma Match.eq (h : Match g g' p) (hp : 0 ≤ Canvas.factor 1 p) : g p = g' p :=
  (show ∀ᶠ y in 𝓝 p, 0 ≤ Canvas.factor 1 y → g y = g' y from h).self_of_nhds hp

lemma Match.symm (h : Match g g' p) : Match g' g p := by
  filter_upwards [h] with y hy hm using (hy hm).symm

lemma Match.of_germ (e : g =ᶠ[𝓝 p] g') : Match g g' p :=
  e.mono fun _ e _ => e

lemma Match.trans {g'' : Rep} (h : Match g g' p) (h' : Match g' g'' p) :
    Match g g'' p := by
  filter_upwards [h, h'] with y e e' hm using (e hm).trans (e' hm)

lemma Match.of_pos (h : Match g g' p) (hp : 0 < Canvas.factor 1 p) :
    g =ᶠ[𝓝 p] g' := by
  filter_upwards [h, continuous_factor_one.continuousAt.eventually (lt_mem_nhds hp)]
    with y e hm using e (le_of_lt hm)

lemma Match.eventually (h : Match g g' p) : ∀ᶠ y in 𝓝 p, Match g g' y :=
  eventually_eventually_nhds.mpr h

lemma Coast.congr_right (h : Coast k g p) (hp : 0 ≤ Canvas.factor 1 p)
    (e : Match g' g p) (cd : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ k g' y)
    (hs : ∀ᶠ y in 𝓝 p, (g' y).IsSymm) : Coast k g' p where
  regular := cd
  lorentz := by
    have hl : Lorentz (g' p) := (e.eq hp).symm ▸ h.lor
    filter_upwards [hs, cd.self_of_nhds.continuousAt.eventually hl.eventually_symm]
      with y hy hz using hz hy
  ricci := by
    filter_upwards [e.eventually, h.toSound.eventually] with y ey hy hm using
      (hy.congr (ey.of_pos hm)).ric hm
  boundary := by
    filter_upwards [h.boundary, e] with y hy ey hm
    rw [ey (Canvas.factor_eq_zero hm).ge]
    exact hy hm

end

/-- Glue unspecified functions on closed sets: use the first on a
neighborhood through the interface, the second outside some
prescribed region of comfortable overlap. -/
lemma paste_germs {E : Type*} {f g : V 4 → E} {S T : Set (V 4)}
    (hs : IsClosed S) (ht : IsClosed T) (e : ∀ p ∈ S ∩ T, f =ᶠ[𝓝 p] g) :
    ∃ h : V 4 → E, (∀ p ∈ S, h =ᶠ[𝓝 p] f) ∧ ∀ p ∈ T, h =ᶠ[𝓝 p] g := by
  classical
  let A := interior {p | f p = g p}
  have sub : S ⊆ Tᶜ ∪ A := by
    intro p hp
    by_cases hp' : p ∈ T
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr (e p ⟨hp, hp'⟩))
    · exact Or.inl hp'
  obtain ⟨O, op, hO, hsub⟩ :=
    normal_exists_closure_subset hs (ht.isOpen_compl.union isOpen_interior) sub
  refine ⟨O.piecewise f g, fun p hp => ?_, fun p hp => ?_⟩
  · filter_upwards [op.mem_nhds (hO hp)] with y hy using piecewise_eq_of_mem _ _ _ hy
  · by_cases hc : p ∈ closure O
    · have ha : p ∈ A := (hsub hc).resolve_left (not_not.mpr hp)
      have he : f =ᶠ[𝓝 p] g := mem_interior_iff_mem_nhds.mp ha
      filter_upwards [he] with y hy
      simp only [piecewise, hy, ite_self]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      simp [piecewise, show y ∉ O from fun h => hy (subset_closure h)]

/-- One-sided agreement suffices here: on any transition region
we take a cutoff, which affects only the values outside the wall. -/
lemma paste_coast {g f : Rep} {k : ℕ∞ω} {S T : Set (V 4)} (hk : k ≤ ∞)
    (hs : IsClosed S) (ht : IsClosed T)
    (hg : ∀ p ∈ S, Coast k g p) (hf : ∀ p ∈ T, Coast k f p)
    (hm : ∀ p ∈ T, 0 ≤ Canvas.factor 1 p)
    (e : ∀ p ∈ S ∩ T, Match g f p) :
    ∃ F : Rep, (∀ p ∈ S, F =ᶠ[𝓝 p] g) ∧ (∀ p ∈ T, Match F f p) ∧
      ∀ p ∈ S ∪ T, Coast k F p := by
  let A := {p | ContDiffAt ℝ k g p ∧ Lorentz (g p) ∧ Match g f p}
  have sub : S ⊆ interior (Tᶜ ∪ interior A) := by
    rw [(ht.isOpen_compl.union isOpen_interior).interior_eq]
    intro p hp
    by_cases hp' : p ∈ T
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr
        ((hg p hp).regular.and ((hg p hp).lorentz.and (e p ⟨hp, hp'⟩).eventually)))
    · exact Or.inl hp'
  obtain ⟨r, hr, -, one, sup⟩ := (flat 4).exists_cutoff hs sub
  have cd (p : V 4) : ContDiffAt ℝ k r p :=
    cmAt_flat_iff.mp ((hr.cd reg_flat hk p).cmAt)
  let F (y : V 4) := r y • (g y - f y) + f y

  have left (p : V 4) (hp : p ∈ S) : F =ᶠ[𝓝 p] g := by
    filter_upwards [one p hp] with y hy
    simp only [F, hy, Pi.one_apply, one_smul, sub_add_cancel]
  have right (p : V 4) (hp : p ∈ T) : Match F f p ∧ Coast k F p := by
    by_cases hp' : p ∈ tsupport r
    · have ha : p ∈ interior A := (sup hp').resolve_left (not_not.mpr hp)
      have hf' : Match F f p := by
        filter_upwards [(interior_subset ha).2.2] with y hy hm
        simp only [F, hy hm, sub_self, smul_zero, zero_add]
      refine ⟨hf', (hf p hp).congr_right (hm p hp) hf' ?_ ?_⟩
      · filter_upwards [mem_interior_iff_mem_nhds.mp ha, (hf p hp).regular] with y hy he
        exact ((cd y).smul (hy.1.sub he)).add he
      · filter_upwards [mem_interior_iff_mem_nhds.mp ha, (hf p hp).lorentz] with y hy he
        exact ((hy.2.1.isSymm.sub he.isSymm).smul _).add he.isSymm
    · have e' : F =ᶠ[𝓝 p] f := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp'] with y hy
        simp only [F, hy, Pi.zero_apply, zero_smul, zero_add]
      exact ⟨.of_germ e', (hf p hp).congr e'⟩
  exact ⟨F, left, fun p hp => (right p hp).1,
    fun p hp => hp.elim (fun h => (hg p h).congr (left p h)) (fun h => (right p h).2)⟩

section
variable {b : Boost} {G H : Rep} {t : V 4}

lemma Boost.Same.of_germ (e : G =ᶠ[𝓝 (b.cast t)] H) : b.Same G H t :=
  e.mono fun _ e _ => e

lemma Boost.Same.trans {G' : Rep} (h : b.Same G H t) (h' : b.Same H G' t) :
    b.Same G G' t := by
  filter_upwards [h, h'] with q e e' hq using (e hq).trans (e' hq)

namespace Boost.Bridge
variable [Request] [Design] [Moment] {n : Nav} {p : V 4} (h : b.Bridge n t p)
include h

lemma same (e : b.Same G H t) : Match (b.restore n G) (b.restore n H) p := by
  filter_upwards [h.near_point, h.atlas.symm.tends.eventually e] with y h e hy
  rw [h.chart_eq] at e
  rw [h.restore_eq, h.restore_eq, e (h.factor_nonneg.mp hy)]

lemma of_match {g g' : Rep} (e : Match g g' p) :
    b.Same (b.boost n g) (b.boost n g') t := by
  apply h.near_cast
  filter_upwards [h.toLink.arrow.tends.eventually e] with s e h hs
  rw [h.boost_eq, h.boost_eq, e (h.factor_nonneg.mpr hs)]

lemma boost_same_iff {g : Rep} :
    b.Same (b.boost n g) G t ↔ Match g (b.restore n G) p :=
  ⟨fun e => (.trans (.of_germ (h.near_restore_boost g).symm) (h.same e)),
   fun e => (h.of_match e).trans (.of_germ (h.near_boost_restore G))⟩

end Boost.Bridge
end

/-! ### Transfer of estimates -/

lemma iter_eq_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V 4 → F} {t : V 4} {j k : ℕ} (hj : j ≤ k) (ht : 0 ≤ depth t)
    (hf : ContDiffAt ℝ k f t) (hg : ContDiffAt ℝ k g t)
    (e : ∀ᶠ s in 𝓝 t, 0 ≤ depth s → f s = g s) :
    iteratedFDeriv ℝ j f t = iteratedFDeriv ℝ j g t := by
  let φ (x : ℝ) := x • t
  have hφ : Tendsto φ (𝓝[>] 1) (𝓝 t) := by
    simpa [φ] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (1 : ℝ)) (a := (1 : ℝ)) (tendsto_id.smul (tendsto_const_nhds (x := t))))
  have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  apply tendsto_nhds_unique ((hf.continuousAt_iteratedFDeriv hj').tendsto.comp hφ)
  apply ((hg.continuousAt_iteratedFDeriv hj').tendsto.comp hφ).congr'
  filter_upwards [hφ.eventually (eventually_eventually_nhds.mpr e),
    self_mem_nhdsWithin] with x he hx
  have hp : 0 < depth (φ x) := by
    change 1 < x at hx
    unfold φ
    unfold depth radius at ht ⊢
    rw [sp_smul, rad_smul, abs_of_pos (zero_lt_one.trans hx)]
    rw [sub_pos]
    exact one_lt_mul_of_lt_of_le hx (sub_nonneg.mp ht)
  have he' : f =ᶠ[𝓝 (φ x)] g := by
    filter_upwards [he, continuous_depth.continuousAt.eventually (lt_mem_nhds hp)] with y a b
    exact a (le_of_lt b)
  exact (he'.symm.iteratedFDeriv ℝ j).eq_of_nhds

namespace Boost
variable {b : Boost} {G H : Rep} {t : V 4}

lemma Same.tag (h : b.Same G H t) (hs : b.rig.Source b.α t) :
    ∀ᶠ s in 𝓝 t, 0 ≤ depth s → b.atTag G s = b.atTag H s := by
  filter_upwards [hs.eventually, hs.arrow.tends.eventually h] with s hs he hd using
    he (show 0 ≤ b.rig.D _ _ from hs.D_cast.symm ▸ hd)

lemma Same.of_pos (h : b.Same G H t) (hs : b.rig.Source b.α t) (ht : 0 < depth t) :
    G =ᶠ[𝓝 (b.cast t)] H := by
  apply hs.arrow.event_iff.mpr
  filter_upwards [h.tag hs, continuous_depth.continuousAt.eventually (lt_mem_nhds ht)]
    with s e hp using e (le_of_lt hp)

lemma divided_congr {q : V 4} (b : Boost) (e : G =ᶠ[𝓝 q] H) :
    b.divided G =ᶠ[𝓝 q] b.divided H := by
  filter_upwards [e.eventuallyEq_nhds] with y ey
  rw [divided, divided, Coord.weyl_congr ey]

end Boost

namespace Plan
variable [Request] [Design] [Scene] {L : Plan} {s : Bool} {k : ℕ}
variable {G H B : Hy Rep} {t : Hy (V 4)} {z : V 4} {test : V 4 → T4 4}

lemma Shows.of_le (h : L.Shows k G t z test) {j} (hj : j ≤ k) :
    L.Shows j G t z test :=
  ⟨h.metric.of_le hj, fun hd => (h.curvature hd).of_le hj⟩

lemma Shows.congr [Sparse] (h : L.Shows k G t z test) (ht : ExteriorTag t z)
    (e : Ev (H =ᶠ[𝓝 (L.ref.cast t)] G)) :
    L.Shows k H t z test where
  metric := h.metric.congr (by
      filter_upwards [e, ht.source_ref L] with i e hs using hs.arrow.tends.eventually e.symm) .rfl
  curvature hp := by
    refine (h.curvature hp).congr ?_ .rfl
    filter_upwards [e, ht.source_ref L] with i e hs
    filter_upwards [hs.arrow.tends.eventually (L.ref.divided_congr e.symm)] with a ha
    rw [Boost.atTag, Boost.atTag, Boost.cast, ha]

lemma Shows.of_same [Sparse] (h : L.Shows k G t z test) (ht : ExteriorTag t z)
    (e : Ev (L.ref.Same H G t)) (hc : Ev (ContDiffAt ℝ k H (L.ref.cast t))) :
    L.Shows k H t z test where
  metric := by
    have hs := ht.source_ref L
    have cd : Ev (ContDiffAt ℝ k (L.ref.atTag H) t) := by
      filter_upwards [hc, hs] with i hc hs using
        hc.comp _ (hs.arrow.cd.of_le (grade_le false k))
    refine ⟨ht.near, h.metric.cd₀, cd, fun j hj => ?_⟩
    apply Near.congr (h.metric.iter j hj)
    filter_upwards [e, h.metric.cd, cd, ht.nonneg, hs] with i e cd cd' ht hs
      using (iter_eq_right hj ht cd' cd (e.tag hs)).symm
  curvature hp := (h.congr ht (by
      filter_upwards [hp, ht.source_ref L, e] with i hp hs e using e.of_pos hs hp)).curvature hp

lemma Tracks.of_le (h : L.Tracks s k B G t) {j} (hj : j ≤ k) : L.Tracks s j B G t :=
  ⟨h.sound.mono (fun hg => Sound.of_le hg (grade_mono _ hj)),
   h.metric.of_le (.of_forall hj), fun hp => (h.curvature hp).of_le (.of_forall hj)⟩

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

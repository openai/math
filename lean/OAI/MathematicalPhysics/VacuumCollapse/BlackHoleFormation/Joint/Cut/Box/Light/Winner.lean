module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.BoxProof
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light.Face
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Winning rays and feet at the gate

Here we tie together:

* segments — affine future causal geodesic arcs from seeds;
* rays — shot back from the face;
* winners — segments ending at cut points (necessarily null).

Using the ODE of `Light.Ray`, through the winning segment we trace
a ray back to its gate foot. Considering all winners gives a proper
set of active ray labels.

We also give a tangent cone test at the cut to avoid the paint.
A direction pairing positively with all winning (future) velocities
clears all segments: otherwise near a limiting segment we could
reach cut points chronologically, by a timelike kick at the endpoint.

This module proves `Optic.Ok` properties except for slope injection,
supports and calibrations — short-ray geometry left to `Light.Finish`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Set _root_.Filter Topology
open scoped _root_.Matrix Matrix.Norms.Elementwise unitInterval
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open Optic

variable (B : Box) (b : Bool)

@[expose] public def edge (a : V 2) : Face := (B.phi b a, a)

-- Feed ray labels to the reduced flow, starting at the face with
-- momentum specified by the slope.

def request (z : Param) : ℝ × State :=
  (z.1, B.pos b z.2.1, head B b z.2.1 z.2.2)

def shot (z) := advance B (request B b z)

/-- Ray request with this label and depth lies in the flow domain. -/
public def Live (z : Param) : Prop :=
  Start B b z.2.1 ∧ Run B (request B b z)

def segments := {w | Beam B.g B.core w ∧ w.x 0 ∈ B.entry '' B.seeds}

structure Winner (a : V 2) (w : Arc) : Prop where
  seg : w ∈ segments B
  endpoint : w.x 1 = B.pos b (edge B b a)

def labelOf (a : V 2) (w : Arc) := grade B b (edge B b a) (w.mom B 1)

public def model : B.Optic b where
  vel z := (rate B (request B b z)).1
  active a := {s | ∃ w, Winner B b a w ∧ s = labelOf B b a w}

variable {B b} {z : Param} {q : Face} {a : V 2} {w : Arc}

public lemma tip (B b q s) : (model B b).F (0, q, s) = B.pos b q := by
  simp only [Optic.F, zero_smul, add_zero]

/-! ## Ray calculus -/

public lemma Start.live (d : Start B b q) (s) : Live B b (0, q, s) :=
  ⟨d, run_zero (d.allowed _)⟩

namespace Live

variable (h : Live B b z)
include h

public lemma start : Start B b z.2.1 := h.1

lemma run : Run B (request B b z) := h.2

lemma cr : ContDiffAt ℝ 1 (request B b) z :=
  contDiffAt_fst.prodMk ((cd_comp contDiffAt_snd.fst h.start.cd rfl).prodMk
    (cd_comp contDiffAt_snd (h.start.cd_head _) rfl))

public lemma eventually : ∀ᶠ y in 𝓝 z, Live B b y :=
  (continuousAt_snd.fst.eventually h.start.eventually).and (h.cr.continuousAt.eventually h.run.eventually)

lemma along {t} (ht : t ∈ uIcc 0 z.1) : Live B b (t, z.2) :=
  ⟨h.start, h.run.along ht⟩

lemma eq : (model B b).F z = (shot B b z).1 :=
  congrArg Prod.fst h.run.eq.symm

public lemma cd_vel : ContDiffAt ℝ 1 (model B b).vel z :=
  (h.run.cd_rate.comp z h.cr).fst

public lemma cd : ContDiffAt ℝ 1 (model B b).F z :=
  (cd_comp contDiffAt_snd.fst h.start.cd rfl).add (contDiffAt_fst.smul h.cd_vel)

public lemma tan (d) :
    HasTan z d (model B b).F (fderiv ℝ (model B b).F z d) :=
  .of_diff (h.cd.differentiableAt one_ne_zero)

lemma ok : OK B (shot B b z) := h.run.ok

public lemma dom : (model B b).F z ∈ B.domain := h.eq.symm ▸ h.ok.dom

public lemma depth : (model B b).F z 0 = z.1 := by
  rw [h.eq, shot, h.run.depth]
  exact add_zero _

lemma tangent (d : Param) :
    fderiv ℝ (model B b).F z d =
      (fderiv ℝ (advance B) (request B b z)
        (d.1, fderiv ℝ (B.pos b) z.2.1 d.2.1, fderiv ℝ (Function.uncurry (head B b)) z.2 d.2)).1 := by
  have i := HasTan.id z d
  have a := i.snd.comp (HasTan.of_diff ((h.start.cd_head _).differentiableAt one_ne_zero))
  have c := i.fst.prod ((i.snd.fst.comp (h.start.tan _)).prod a)
  exact tangent_eq (h.tan _) (c.comp (HasTan.of_diff (h.run.cd.differentiableAt one_ne_zero))).fst
    (h.eventually.mono fun _ hh => hh.eq)

lemma velocity : fderiv ℝ (model B b).F z (1, 0) = (rhs B (shot B b z)).1 := by
  rw [h.tangent, Prod.fst_zero, map_zero, map_zero]
  exact congrArg Prod.fst h.run.velocity

lemma contact (d : Param) :
    bil (B.g.mat ((model B b).F z))
      (fderiv ℝ (model B b).F z (1, 0)) (fderiv ℝ (model B b).F z d)
      = k B (shot B b z) * (d.2.1.1 - z.2.2 ⬝ᵥ d.2.1.2) := by
  rw [h.eq, h.velocity, h.ok.bil_rhs, h.tangent, shot, h.run.contact]
  exact congrArg (_ * ·) (h.start.contact (lift_sp ..) _)

lemma null :
    bil (B.g.mat ((model B b).F z))
      (fderiv ℝ (model B b).F z (1, 0)) (fderiv ℝ (model B b).F z (1, 0)) = 0 := by
  rw [h.eq, h.velocity, h.ok.null_rhs]

public lemma tangent_depth (d) : fderiv ℝ (model B b).F z d 0 = d.1 :=
  tangent_eq ((h.tan d).eval 0) (HasTan.id z d).fst
    (h.eventually.mono fun _ a => a.depth)

public lemma leg [BoxTheory] : (model B b).Leg z := by
  refine ⟨h.depth, ?_, _, h.ok.kp, h.contact⟩
  -- Null velocity cannot flip orientation.
  let K := uIcc 0 z.1
  let x t := (model B b).F (t, z.2)
  let v t := fderiv ℝ (model B b).F (t, z.2) (1, 0)
  have g := h.start.reg.domain_reg.toGoodOn
  have cx : ContinuousOn x K := fun _ ht =>
    ((h.along ht).cd.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt
  have cc := g.continuousOn.comp cx (fun _ ht => (h.along ht).dom)
  have cv : ContinuousOn v K := fun _ ht =>
    ((((h.along ht).cd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt
  have good {t} (ht : t ∈ K) := g.good _ (h.along ht).dom
  have alt {t} (ht : t ∈ K) := (good ht).causal_or_neg (h.along ht).null.le
  have L : 0 ∈ K := left_mem_uIcc
  have n : ¬ B.g.causal (x 0) (v 0) := fun c => not_le.mpr zero_lt_one
    (le_trans ((h.along L).tangent_depth (1, 0)).ge (face_causal (h.along L).dom (h.along L).depth c))
  have R : z.1 ∈ K := right_mem_uIcc
  refine (alt R).resolve_left fun c => ?_
  obtain ⟨t, ht, f, p⟩ := isPreconnected_closed_iff.mp isPreconnected_uIcc _ _
    ((cc.prodMk cv).preimage_isClosed_of_isClosed isClosed_Icc Cone.isClosed_causal)
    ((cc.prodMk cv.neg).preimage_isClosed_of_isClosed isClosed_Icc Cone.isClosed_causal)
    (fun _ ht => (alt ht).imp (fun c => ⟨ht, c⟩) (fun c => ⟨ht, c⟩))
    ⟨_, R, R, c⟩ ⟨_, L, L, (alt L).resolve_left n⟩
  exact one_ne_zero (((h.along ht).tangent_depth (1, 0)).symm.trans
    (congrArg (· 0) ((good ht).eq_zero f.2 p.2)))

public lemma reach [BoxTheory] [Lor.PathTheory] (hz : z.1 ∈ Icc 0 B.G) :
    Far.t ((model B b).F z) < B.last ∧
      B.Causal ((model B b).F z) (B.pos b z.2.1) := by
  have c : B.g.Causal B.domain ((model B b).F z) (B.pos b z.2.1) := by
    have hh {t} (ht : t ∈ Icc (-z.1) 0) : Live B b (-t, z.2) :=
      h.along (Icc_subset_uIcc ⟨neg_nonneg.mpr ht.2, neg_le.mp ht.1⟩)
    have a : B.g.CausalOn (fun t => (model B b).F (-t, z.2)) (Icc (-z.1) 0) := by
      refine Lor.CausalOn.of_hasVelWithinAt fun t ht => ⟨_, hasVelWithinAt_flat_iff.mpr ?_,
        (hh ht).leg.causal⟩
      rw [← map_neg, Prod.neg_mk, neg_zero]
      exact (((hh ht).cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t
        ((hasDerivAt_id' t).neg.prodMk (hasDerivAt_const _ _)) rfl).hasDerivWithinAt
    have c := a.causal_of_le (fun _ ht => (hh ht).dom) (neg_nonpos.mpr hz.1) Subset.rfl
    rwa [neg_neg, neg_zero, tip] at c
  have m := h.start.info
  have l := (monoD c).trans_lt (m.2.2.trans_lt h.start.lt)
  exact ⟨l, h.start.reg.causal_core
    ⟨(reg h.dom).dn.sp_ne, h.depth.symm ▸ hz, l.le⟩ m.1 c⟩

end Live

lemma initial (h : Start B b q) (s) :
    (model B b).vel (0, q, s) = (rhs B (B.pos b q, head B b q s)).1 :=
  congrArg Prod.fst (rate_zero (h.allowed s))

/-- Recovering slope at zero depth. -/
public lemma read_vel (h : Start B b q) (s) :
    let π := B.g.mat (B.pos b q) *ᵥ (model B b).vel (0, q, s)
    weight B b q π ≠ 0 ∧ grade B b q π = s := by
  intro π
  let x := (B.pos b q, head B b q s)
  have a : OK B x := h.allowed s
  have e d : π ⬝ᵥ fderiv ℝ (B.pos b) q d = k B x * (d.1 - s ⬝ᵥ d.2) := by
    rw [dotProduct_comm]
    change bil _ _ _ = _
    rw [(reg h.dom).dn.bil_comm, initial h, a.bil_rhs, h.contact (lift_sp ..)]
  obtain ⟨hw, hg⟩ := read a.kp.ne' e
  exact ⟨hw.symm ▸ a.kp.ne', hg⟩

/-! ## Tracking winners -/

/-- Conversion from affine to depth parameter with constant
rescaling of momentum by `n`. -/
lemma convert_velocity {x v : V 4} (hx : x ∈ B.domain)
    (hn : bil (B.g.mat x) v v = 0) (hv : v 0 < 0) {n : ℝ} (h : n < 0) :
    let y := (x, sp (n • (B.g.mat x *ᵥ v)))
    OK B y ∧ v 0 • rhs B y = (v, sp (n • force B x v)) := by
  let π := n • (B.g.mat x *ᵥ v)
  have s : sharp B x π = n • v := by rw [show π = _ from (Matrix.mulVec_smul ..).symm, sharp_lower hx]
  have q : H B x π = 0 := by
    rw [H, s, dotProduct_comm, smul_dotProduct, dotProduct_smul,
      show _ ⬝ᵥ _ = _ from hn, smul_zero, smul_zero, zero_div]
  obtain ⟨ok, e⟩ := reduce hx q (by rw [s]; exact mul_pos_of_neg_of_neg h hv)
  intro y
  have w : W B y = n • v := (congrArg (sharp B x) e).trans s
  have a : v 0 * k B y = n⁻¹ := by
    rw [k, w, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_inv_cancel_left₀ hv.ne]
  refine ⟨ok, ?_⟩
  rw [rhs, Prod.smul_mk, smul_smul, smul_smul, a, w, force_smul, inv_smul_smul₀ h.ne,
    ← sp_smul, smul_smul, sq, inv_mul_cancel_left₀ h.ne]

variable {s : V 2} {t : ℝ}

public lemma cut_start [BoxTheory] (h : B.Good) (b a) : Start B b (edge B b a) :=
  ⟨h.toRegular, h.cut_lt _⟩

namespace Winner

variable (p : Winner B b a w)
include p

lemma gate : w.x 0 0 = B.G := by
  obtain ⟨_, _, e⟩ := p.seg.2
  rw [← e]; rfl

lemma zero : w.x 1 0 = 0 := by rw [p.endpoint]; rfl

variable (h : B.Good) [Lor.PathTheory] [CurvatureAPI]
include h

lemma down (ht : t ∈ I) : w.v t 0 < 0 :=
  let pos := p.gate.symm ▸ h.G_pos
  h.down p.seg.1 (fun e => pos.ne' ((congrArg (· 0) e).trans p.zero)) pos ht

variable [BoxTheory]

lemma wt : weight B b (edge B b a) (w.mom B 1) < 0 := by
  obtain ⟨c, cp, hc⟩ := (cut_start h b a).gen
  rw [hc, ← p.endpoint, Arc.mom, sharp_lower (h.through (p.seg.1.mem _))]
  exact mul_neg_of_pos_of_neg cp (p.down h unitInterval.one_mem)

variable [Lor.PushAPI]

/-- Through a winning segment we get a ray with the corresponding
label, valid back to the gate. Normalize segment momentum by a
constant `n` so the final weight is one. This matches the segment's
final reduced state to the initial one of the ray. Now it's a change
of parameter in ODEs. -/
lemma trace :
    let q := edge B b a
    let s := labelOf B b a w
    w.v 1 0 • (model B b).vel (0, q, s) = w.v 1 ∧
      ∀ t ∈ I, Live B b (w.x t 0, q, s) ∧ (model B b).F (w.x t 0, q, s) = w.x t := by
  intro q s
  let n := (weight B b q (w.mom B 1))⁻¹
  let y t := (w.x t, sp (n • w.mom B t))
  have d := cut_start h b a
  have e : y 1 = (B.pos b q, head B b q s) :=
    Prod.ext p.endpoint (d.normalized (p.wt h).ne)
  have m t := h.through (p.seg.1.mem t)
  have nc : ¬ B.Chron (w.x 0) (w.x 1) := by
    obtain ⟨_, hz, e⟩ := p.seg.2
    rw [← e, p.endpoint]
    exact h.not_chron_corner hz _
  have v t (ht : t ∈ I) := convert_velocity (m t) (h.null p.seg.1 nc ht) (p.down h ht)
    (show n < 0 from inv_neg''.mpr (p.wt h))
  constructor
  · rw [initial d, ← e]
    exact congrArg Prod.fst (v 1 unitInterval.one_mem).2
  intro t ht
  have tr := track (x := y) (fun _ ht => hasDerivWithinAt_pi.mp (p.seg.1.dx ht) 0)
    (fun _ => p.down h) p.zero (fun t ht => (v t ht).1)
    (fun t ht => by
      rw [show _ • rhs B (y t) = _ from (v t ht).2]
      exact (p.seg.1.dx ht).prodMk ((p.seg.1.dm (m t) ht).const_smul n).sp)
    ht
  rw [e] at tr
  have l : Live B b (w.x t 0, q, s) := ⟨d, tr.1⟩
  exact ⟨l, l.eq.trans (congrArg Prod.fst tr.2)⟩

lemma at_gate :
    Live B b (B.G, edge B b a, labelOf B b a w) ∧
      (model B b).foot a (labelOf B b a w) = sp (w.x 0) := by
  have k := (p.trace h).2 0 unitInterval.zero_mem
  rw [p.gate] at k
  exact ⟨k.1, congrArg sp k.2⟩

end Winner

/-! ## Consistency and compactness -/

lemma paints [Lor.PathTheory] (hw : w ∈ segments B) (t) : w.x t ∈ B.painted := by
  obtain ⟨z, hz, e⟩ := hw.2
  exact ⟨z, hz, e.symm ▸ (hw.1.split t).1⟩

section
variable [BoxTheory] (h : B.Good)
include h

public lemma edge_continuous (b) : Continuous (edge B b) := by
  refine (h.continuous_cut.comp ?_).prodMk continuous_id
  exact continuous_iff_continuousAt.mpr fun a => (sph.stereo b).symm.continuousAt (by simp [sph.stereo_target])

def cornerAt (B : Box) (b : Bool) (a) := B.pos b (edge B b a)

lemma c_corner (b) : Continuous (cornerAt B b) :=
  continuous_iff_continuousAt.mpr fun a =>
    (cut_start h b a).cd.continuousAt.comp (edge_continuous h b).continuousAt

variable [Lor.PathTheory]

lemma segments_compact : IsCompact (segments B) := by
  have s : B.painted ⊆ B.core := fun _ => mem_core_of_painted
  have c := beam_compact h.domain_reg h.compact_painted (s.trans h.through) (h.temporal.mono s)
  have e : Continuous B.entry := continuous_const.tx continuous_id'
  convert c.inter_right ((h.seed_compact.image e).isClosed.preimage
    (show Continuous (fun w : Arc => w.x 0) from (continuous_eval_const _).fst)) using 1
  ext w
  constructor
  · intro p
    exact ⟨{ p.1 with mem := paints p }, p.2⟩
  · rintro ⟨k, l⟩
    exact ⟨{ k with mem := fun t => s (k.mem t) }, l⟩

variable [CurvatureAPI]

public lemma active_painted [Lor.PushAPI] (hs : s ∈ (model B b).active a) (ht : t ∈ Icc 0 B.G) :
    (model B b).F (t, edge B b a, s) ∈ B.painted := by
  obtain ⟨w, p, rfl⟩ := hs
  have c : ContinuousOn (fun u => w.x u 0) I := fun _ hu =>
    (hasDerivWithinAt_pi.mp (p.seg.1.dx hu) _).continuousWithinAt
  rw [← p.zero, ← p.gate] at ht
  obtain ⟨u, hu, rfl⟩ := isPreconnected_Icc.intermediate_value unitInterval.one_mem
    unitInterval.zero_mem c ht
  rw [((p.trace h).2 u hu).2]
  exact paints p.seg u

lemma label_continuous (p : Winner B b a w) :
    ContinuousAt (fun p => labelOf B b p.1 p.2) (a, w) := by
  have c : ContinuousAt (fun p => p.2.mom B 1) (a, w) := by
    have e := (continuous_eval_const (pathProj 1)).continuousAt.comp
      (continuousAt_snd (p := (a, w)))
    exact ((h.atCore (p.seg.1.mem 1)).c1.continuousAt.comp_of_eq e.fst rfl).matrix_mulVec e.snd
  have f : ContinuousAt (fun p => edge B b p.1) (a, w) :=
    ((edge_continuous h b).comp continuous_fst).continuousAt
  unfold labelOf
  have k := ((cut_start h b a).cd_grade (p.wt h).ne).continuousAt.comp_of_eq (f.prodMk c) rfl
  simpa only [Function.uncurry, Function.comp_def] using k

public lemma proper (b) (K : Set (V 2)) (hk : IsCompact K) :
    IsCompact {p : V 2 × V 2 | p.1 ∈ K ∧ p.2 ∈ (model B b).active p.1} := by
  have e : IsClosed {p : V 2 × Arc | p.2.x 1 = cornerAt B b p.1} :=
    isClosed_eq ((continuous_eval_const _).fst.comp continuous_snd)
      ((c_corner h b).comp continuous_fst)
  convert ((hk.prod (segments_compact h)).inter_right e).image_of_continuousOn
    (continuousOn_fst.prodMk (fun _ p => (label_continuous h ⟨p.1.2, p.2⟩).continuousWithinAt)) using 1
  ext z
  constructor
  · rintro ⟨ha, w, p, hz⟩
    exact ⟨(z.1, w), ⟨⟨ha, p.seg⟩, p.endpoint⟩, Prod.ext rfl hz.symm⟩
  · rintro ⟨_, ⟨⟨ha, w⟩, l⟩, rfl⟩
    exact ⟨ha, _, ⟨w, l⟩, rfl⟩

public lemma foot_cts [Lor.PushAPI] (hs : s ∈ (model B b).active a) :
    ContinuousAt (Function.uncurry (model B b).foot) (a, s) := by
  have l : Live B b (B.G, edge B b a, s) := by
    obtain ⟨w, p, rfl⟩ := hs
    exact (p.at_gate h).1
  have g : ContinuousAt (fun p => (B.G, edge B b p.1, p.2)) (a, s) :=
    continuousAt_const.prodMk
      (((edge_continuous h b).comp continuous_fst).continuousAt.prodMk continuousAt_snd)
  have c := (l.cd.continuousAt.comp_of_eq g rfl).sp
  unfold Function.uncurry foot
  simpa only [Function.comp_def, edge] using c

variable [Lor.PushAPI] [Lor.GeoAPI] [Lor.NormalAPI]

public lemma feet_image (b a) :
    (model B b).foot a '' (model B b).active a = B.feet ((sph.stereo b).symm a) := by
  ext z
  constructor
  · rintro ⟨_, ⟨w, p, rfl⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := p.seg.2
    rw [(p.at_gate h).2, ← e, show sp (B.entry y) = y from sp_tx ..]
    refine ⟨hy, ?_⟩
    change B.Causal _ (B.pos b (edge B b a))
    exact e.symm ▸ p.endpoint ▸ (p.seg.1.split 1).1
  · rintro ⟨hz, c⟩
    obtain ⟨w, bw, e, f⟩ := h.beam c
    have p : Winner B b a w := ⟨⟨bw, z, hz, e.symm⟩, f⟩
    refine ⟨_, ⟨w, p, rfl⟩, ?_⟩
    rw [(p.at_gate h).2, e]
    exact sp_tx ..

end

/-! ## Tangent cone test -/

/-- To exclude a bad event, pass to ultrafilters along which it persists. -/
public lemma via_ultra {ι : Type*} {l : Filter ι} {P : ι → Prop}
    (hu : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → (∀ᶠ i in (u : Filter ι), P i) → False) :
    ∀ᶠ i in l, ¬ P i :=
  mem_iff_ultrafilter.mpr (fun u le => Ultrafilter.compl_mem_iff_notMem.mpr (hu u le))

variable [BoxTheory] (h : B.Good) [Lor.PathTheory] [Lor.PushAPI] [Lor.GeoAPI] [Lor.NormalAPI]
include h

omit [BoxTheory] in
lemma segment_to {x} (mx : x ∈ B.painted) : ∃ w ∈ segments B, w.x 1 = x := by
  obtain ⟨_, hz, c⟩ := mx
  obtain ⟨w, bw, e, l⟩ := h.beam c
  exact ⟨w, ⟨bw, _, hz, e.symm⟩, l⟩

variable {ι : Type} {U : Ultrafilter ι} {A : ι → V 2} {D : ι → V 4} {d : V 4} {S : ι → ℝ}

/-- If small displacements from moving corners reach the paint, their
limiting direction pairs nonpositively with some winning velocity. -/
lemma forced
    (lx : Tendsto (fun i => cornerAt B b (A i)) (U : Filter ι) (𝓝 (cornerAt B b a)))
    (ls : Tendsto S U (𝓝[>] 0))
    (ld : Tendsto D U (𝓝 d))
    (ev : ∀ᶠ i in (U : Filter ι), cornerAt B b (A i) + S i • D i ∈ B.painted) :
    ∃ w, Winner B b a w ∧
      bil (B.g.mat (cornerAt B b a)) (w.v 1) d ≤ 0 := by
  obtain ⟨W, ev⟩ := (ev.mono fun _ => segment_to h).choice
  obtain ⟨l, p⟩ := tendsto_nhdsWithin_iff.mp ls
  obtain ⟨w, bw, lw⟩ : ∃ w ∈ segments B, Tendsto W U (𝓝 w) :=
    (segments_compact h).ultrafilter_le_nhds' (U.map W) (ev.mono fun _ e => e.1)
  have e : w.x 1 = cornerAt B b a := by
    have l := lx.add (l.smul ld)
    rw [zero_smul, add_zero] at l
    exact tendsto_nhds_unique (((continuous_eval_const _).fst.tendsto w).comp lw)
      (l.congr' (ev.mono fun _ e => e.2.symm))
  refine ⟨w, ⟨bw, e⟩, ?_⟩
  rw [← e] at lx ⊢
  rw [← neg_nonneg, ← bil_neg_right]
  refine le_of_not_gt fun n => ?_
  have c := kick bw.1 h.toRegular n lw (ev.mono fun _ e => e.1.1) lx ls
    (ld.neg.congr' (by
      filter_upwards [ev, p] with i m pi
      rw [m.2, sub_add_cancel_left, smul_neg, inv_smul_smul₀ (ne_of_gt pi)]))
  obtain ⟨i, m, q⟩ := (ev.and c).exists
  obtain ⟨z, hz, f⟩ := m.1.2
  rw [← f] at q
  exact h.not_chron hz _ q

public lemma clearance [CurvatureAPI] (b) (a) (d)
    (n : ∀ s ∈ (model B b).active a,
      bil (B.g.mat (B.pos b (edge B b a))) ((model B b).vel (0, edge B b a, s)) d < 0) :
    ∀ᶠ z in 𝓝 (a, d, (0 : ℝ)), 0 < z.2.2 →
      B.pos b (edge B b z.1) + z.2.2 • z.2.1 ∉ B.painted := by
  simp only [← not_and]
  refine via_ultra fun U le ev => ?_
  have t := tendsto_id.mono_left le
  obtain ⟨w, p, e⟩ := forced h (((c_corner h b).tendsto _).comp t.fst_nhds)
    (tendsto_nhdsWithin_iff.mpr ⟨t.snd_nhds.snd_nhds, ev.mono fun _ h => h.1⟩)
    t.snd_nhds.fst_nhds (ev.mono fun _ h => h.2)
  rw [← (p.trace h).1, bil_smul_left] at e
  exact (mul_pos_of_neg_of_neg (p.down h unitInterval.one_mem) (n _ ⟨w, p, rfl⟩)).not_ge e

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light

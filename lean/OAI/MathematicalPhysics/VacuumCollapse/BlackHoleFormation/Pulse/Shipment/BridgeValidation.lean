module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeEdgeTrack
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeAgreement
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeCross
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeBoundary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# The resulting Ferry
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## Uniform curvature bound on the early compact part

Here "compact part" means finite v, through a large part of
the AP tank. Enclose the relevant piece in a compact set in
parameters × events, uniqueness or regularity of the varying
bottom set not being needed. Up to scri on that compact set we
have representatives of joint high regularity.
-/

section
open Kerr Ferry AP AP.Scri Edge
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

def sill (s : Shipment) : Set (V 4) :=
  {z | z 0 ∈ Icc s.t.a (5.2*s.A) ∧ x z ∈ Icc 0 0.6}

def sillRoof (s : Shipment) :=
  {q ∈ params ×ˢ s.sill | x q.2 ≤ s.height q.1 (q.2 0) (ang q.2)}

structure Allowance (s : Shipment) (K k : ℝ) : Prop where
  tail : K ≤ s.R^4 * k
  sill {p z} : (p, z) ∈ s.sillRoof → 0 < x z →
    |Coord.K (unitMetric (oriented (s.skin p))) z| ≤ s.R^4 * k

variable {s : Shipment} {p : Param} {z : V 4} {q : Pt}

variable {n : V 3} {t v : ℝ} {h : Lor (flat 4)} {k : ℝ}
local notation "b" => s.ship p h k

lemma Good.compact_roof [GeometryAPI] (gs : s.Good) : IsCompact s.sillRoof := by
  have hs : IsCompact s.sill :=
    compact_of_profile _ _ ((isClosed_Icc.preimage cont_time).inter
      (isClosed_Icc.preimage continuous_x)) (fun _ hz => ⟨hz.1, hz.2.1⟩)
  have hc := isCompact_params.prod hs
  refine hc.of_isClosed_subset (hc.isClosed.isClosed_le
    (continuous_x.comp continuous_snd).continuousOn ?_) (fun _ h => h.1)
  intro y hy
  have hx := hy.2.2.2.trans_lt six_two
  have d := (gs.trim hy.1).height_cont hy.2.1.1 (rad_ang hx)
  have c : ContinuousAt (fun q : Param × V 4 => (q.1, q.2 0, ang q.2)) y :=
    continuousAt_fst.prodMk (((cont_time.comp continuous_snd).continuousAt).prodMk
      ((contDiffAt_ang (k := 0) hx).continuousAt.comp continuousAt_snd))
  have e := d.comp_of_eq c rfl
  exact e.continuousWithinAt

namespace Trim
variable (tr : s.Trim p)
include tr

lemma roof (hz : z ∈ (b).earlyP) (hv : z 0 ≤ 5.2*s.A) : (p, z) ∈ s.sillRoof :=
  ⟨⟨tr.param, ⟨hz.1, hv⟩, Ico_subset_Icc_self hz.2.1⟩, sub_nonneg.mp hz.2.2.1⟩

lemma hem (hv : z 0 = s.t.a) (hx : x z ∈ Ico 0 2)
    (hd : x z ≤ s.height p s.t.a (ang z)) : Hem s z :=
  ⟨hv, hx, hd.trans_eq (tr.first (rad_ang hx.2)),
    hd.trans_lt (tr.room ⟨le_rfl, tr.gs.aZ.le⟩ _)⟩

variable [PhysicalAPI] [Tank.PerturbAPI]

lemma wear (hz : (p, z) ∈ s.sillRoof) : Livery s.skin p z := by
  obtain ⟨⟨-, ⟨hv, hv'⟩, hx, hx'⟩, hd⟩ := hz
  change x z ≤ s.height p (z 0) (ang z) at hd
  have ht := hv'.trans_lt (show _ < s.Z by unfold Z; linarith only [tr.gs.size])
  rcases hv.eq_or_lt with e | hv
  · change s.t.a = z 0 at e
    rw [← e] at hd
    exact tr.gs.livery_cut tr.param (tr.hem e.symm ⟨hx, hx'.trans_lt six_two⟩ hd)
  · exact tr.gs.livery tr.param ⟨⟨hv, ht⟩, hd.trans_lt (tr.room ⟨hv.le, ht.le⟩ _)⟩ hx

lemma rich_cold {K} (ha : s.Allowance K k)
    (hz : z ∈ (b).earlyP) (hs : z ∈ strip) (hv : z 0 ≤ 5.2*s.A) :
    Rich (s.pp p h) z (s.R^4 * k) ∧ Incoming (s.pp p h) z := by
  have hc := cold_strip tr.gs.size hs hv (earlyP_t hz hs)
  have hr := tr.roof hz hv
  have l := tr.wear hr
  exact ⟨Rich.congr ⟨l.port hs.1, ha.sill hr⟩ (s.cold_near p h hc),
    (l.incoming hs.1).congr (s.pp_cold p h hc)⟩

end Trim

lemma Good.cost [GeometryAPI] [PhysicalAPI] [Tank.PerturbAPI] [KBoundAPI]
    (gs : s.Good) (K) : ∃ k, s.Allowance K k := by
  obtain ⟨C, hC⟩ := Livery.uniform gs.compact_roof
    (fun _ h => ⟨h.1.2.2.1, (gs.trim h.1.1).wear h⟩)
  let k := max K C / s.R^4
  have e : s.R^4 * k = max K C := mul_div_cancel₀ _ (pow_pos gs.length _).ne'
  exact ⟨k, (le_max_left ..).trans_eq e.symm, fun hz hx =>
    ((hC _ hz hx).trans (le_max_right ..)).trans_eq e.symm⟩

end

/-!
## Delivery of a family of Ferries

This is the check of the Fair criterion, together with the
metric seam properties and dependence on parameters around
the edge as required for the family. The only remaining step
for `Shipment.API` is to make the choices in the right order.
-/

section
open Kerr Ferry AP AP.Scri Edge Handoff Physical
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {s : Shipment} {p : Param} {z : V 4} {q : Pt}

variable {n : V 3} {t v : ℝ} {h : Lor (flat 4)} {k : ℝ}
local notation "b" => s.ship p h k

local notation "D" => 4*s.A

lemma strip_cut (hz : z ∈ (b).earlyP) : x z = 0 ∨ z ∈ strip :=
  (x_earlyP hz).1.eq_or_lt.imp Eq.symm (fun hx => ⟨hx, (x_earlyP hz).2⟩)

lemma laneF_side (hz : z ∈ (b).laneF (D)) :
    x z = 0 ∨ (z ∈ strip ∧ 1 ≤ seam (D) (radial s.spin z)) :=
  or_iff_not_imp_left.mpr fun he => ⟨(hz.1.2.resolve_left he).1, hz.2.resolve_left he⟩

namespace Hook

variable {K : ℝ} {g : V 4 → Mat 4 4} {d : Backdrop} (hk : s.Hook p h K g d)
include hk

lemma trim [GeometryAPI] : s.Trim p := hk.gs.trim hk.param

lemma rich_tail (ha : s.Allowance K k)
    (hz : z ∈ (b).earlyP) (hs : z ∈ strip) (hv : 5.2*s.A < z 0) :
    Rich (b).hF ((b).toF z) (s.R^4 * k) :=
  have r := hk.rich (pool_zone s.spin ⟨hs, far_pos hk.gs.size hv,
    (earlyP_t hz hs).trans_lt (by norm_num)⟩)
    (hv.trans_eq (strip_advanced _ hs).symm)
  ⟨r.1, fun hx => (r.2 hx).trans ha.tail⟩

variable [PhysicalAPI]

lemma seam_now (hz : z ∈ (b).earlyP) (he : seam (D) z = 1) :
    (b).hP.TemporalAt (seam (D)) z := by
  rcases strip_cut hz with e | hs
  · rw [seam, e, mul_zero] at he
    exact (zero_ne_one he).elim
  · have ht := earlyP_t hz hs
    have hv : 5.2*s.A < z 0 :=
      lt_trans (by linarith only [hk.gs.size])
        (splitP hk.big hs (ht.trans_lt (by norm_num)) he.ge)
    exact (hk.past hs ht hv he.le).2.2 he

variable [Tank.PerturbAPI] [Seeley.Theory] [GeometryAPI]

lemma fair (ha : s.Allowance K k) : (b).Fair (D) where
  toBasin := hk.trim.basin
  toGuides := hk.trim.guides
  length := hk.gs.length
  agree := hk.agree
  native {z} hz := by
    rcases strip_cut hz with e | hs
    · exact .inl ⟨(hk.shimmer.luster e hz.1).port, fun hx => (hx.ne' e).elim⟩
    rcases le_or_gt (z 0) (5.2*s.A) with hv|hv
    · exact .inl (hk.trim.rich_cold ha hz hs hv).1
    · exact .inr ⟨hs, hk.rich_tail ha hz hs hv⟩
  late := hk.late
  clock hz _ := hk.clock hz
  smooth hz := (hk.shimmer.luster hz.2 hz.1).smooth
  past hz := (hk.shimmer.luster hz.2 hz.1).past
  large := by linarith only [hk.big.large]
  inlet {z} hz := by
    rcases strip_cut hz.1 with e | hs
    · exact (hk.shimmer.luster e hz.1.1).coming
    rcases le_or_gt (z 0) (5.2*s.A) with hv|hv
    · exact (hk.trim.rich_cold ha hz.1 hs hv).2
    · exact (hk.past hs (earlyP_t hz.1 hs) hv hz.2).1
  seam_now := hk.seam_now
  seam_late := seam_face _ _
  vanishingP := ⟨_, fun _ hz hv hx =>
    have hs := (strip_cut hz.1).resolve_left hx.ne'
    (hk.past hs (earlyP_t hz.1 hs) hv hz.2).2.1⟩
  widthF hz := (hk.future hz.1.1 (laneF_side hz)).1
  deep hz := (hk.future hz.1.1 (laneF_side hz)).2.1
  vanishingF hz := (hk.future hz.1.1 (laneF_side hz)).2.2

lemma deliver [FairAPI] (ha : s.Allowance K k) : s.Delivery p d (b) where
  available := FairAPI.available (hk.fair ha)
  length := rfl
  v0 := rfl
  height _ := hk.trim.first
  seam _ hz := hk.gs.pp_seam h hk.param
    (hk.trim.hem hz.1 ⟨hz.2.2.1, hz.2.1⟩ hz.2.2.2)
    (x_earlyP (hk.trim.basin.bottom_sub hz)).2
  reads := hk.shimmer.minus
  edge := rfl
  addr := rfl
  finale := hk.finale

end Hook

variable [PhysicalAPI] [Tank.PerturbAPI]

lemma Trim.local_joint (tr : s.Trim p) (H : Param → Lor (flat 4)) (hz : z ∈ (b).ch) :
    ContDiffAt ℝ 2 (fun q => (s.pp q.1 (H q.1)).mat q.2) (p, z) ∧
    ∀ᶠ q in 𝓝 (p, z), ((s.pp q.1 (H q.1)).cone q.2).Good ∧
      Incoming (s.pp q.1 (H q.1)) q.2 := by
  have hc := tr.ch_cold hz
  have l := (tr.wear (tr.roof hz.1 (tr.ch_v hz))).positive hc.1.1
  have e : ∀ᶠ q in 𝓝 (p, z),
      (s.pp q.1 (H q.1)).cone q.2 = (oriented (s.skin q.1)).cone q.2 :=
    (show ∀ᶠ q in 𝓝 (p, z), q.2 ∈ cold s.A from
      continuousAt_snd ((cold_open _).mem_nhds hc)).mono fun q h => s.pp_cold q.1 _ h
  refine ⟨(l.self_of_nhds.1.of_le (by decide)).congr_of_eventuallyEq
    (e.mono fun _ e => congrArg Cone.g e), ?_⟩
  filter_upwards [l, e] with q hl e
  exact ⟨e.symm ▸ hl.2.good, hl.2.incoming.congr e⟩

omit [PhysicalAPI] [Tank.PerturbAPI] in
private lemma pair_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : Fin 3 → ℝ) (a : ℝ) (x : E) :
    ContDiffAt ℝ 2 (fun q : ℝ × E => ((q.1, y), q.2)) (a, x) :=
  (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd

lemma series {U : Set Param} (tr : ∀ p ∈ U, s.Trim p)
    (H : Param → Lor (flat 4)) (k : ℝ) (y) :
    Ferry.Series {x | (x, y) ∈ U}
      (fun x => s.ship (x, y) (H (x, y)) k) where
  stationary _ _ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  path_cd {a n t} ha hn ht := by
    have c := ((tr (a, y) ha).sail_cd hn ht).comp (a, n, t) (pair_cd y _ _)
    exact c
  h_cd {a z} ha hz := by
    have c := ((tr (a, y) ha).local_joint H hz).1.comp (a, z) (pair_cd y _ _)
    exact c
  lag_cd {a z} ha hz := by
    have c := ((tr (a, y) ha).wake_cd hz).comp (a, z) (pair_cd y _ _)
    exact c
  label_cd {a z} ha hz := by
    have c := ((tr (a, y) ha).tag_cd hz).comp (a, z) (pair_cd y _ _)
    exact c
  inward_near {a z} ha hz :=
    ((pair_cd y a z).continuousAt.eventually ((tr (a, y) ha).local_joint H hz).2).mono
      fun _ h _ => ⟨h.1, h.2.1, fun _ => h.2.nonneg h.1⟩

end

/-!
## Room around the spatial cone

At tiny depth x and vx close to 1 we are well inside the early
slab and on the explicitly controlled side of the handoff. The
fixed-v inward vector is future-directed; to see this a little
beyond our lane marker, we use continuity.
-/

open Kerr Ferry AP AP.Scri Handoff Physical Edge
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

section
open SmoothBranching.Extensions

variable {b : Ferry} {δ : ℝ}

private lemma flip_side {I : Set ℝ} (conn : IsPreconnected I)
    {f : ℝ → Cone 4 × V 4} (cf : ContinuousOn f I)
    (hf : ∀ t ∈ I, (f t).1.Good ∧ (f t).2 ≠ 0 ∧ bil (f t).1.g (f t).2 (f t).2 ≤ 0)
    (init : ∃ t ∈ I, (f t).1.causal (f t).2) :
    ∀ t ∈ I, (f t).1.causal (f t).2 := by
  obtain ⟨a, ha, hc⟩ := init
  intro t ht
  rcases (hf t ht).1.causal_or_neg (hf t ht).2.2 with h|h
  · exact h
  have cn : IsClosed {p : Cone 4 × V 4 | p.1.causal (-p.2)} :=
    Cone.isClosed_causal.preimage (continuous_fst.prodMk continuous_snd.neg)
  obtain ⟨_, ⟨r, hr, rfl⟩, hp, hn⟩ := isPreconnected_closed_iff.mp (conn.image _ cf)
    _ _ Cone.isClosed_causal cn (by
      rintro _ ⟨u, hu, rfl⟩
      exact (hf u hu).1.causal_or_neg (hf u hu).2.2)
    ⟨f a, mem_image_of_mem _ ha, hc⟩ ⟨f t, mem_image_of_mem _ ht, h⟩
  exact ((hf r hr).2.1 ((hf r hr).1.eq_zero hp hn)).elim

lemma cone_continuous (hb : b.Available) :
    (∀ z ∈ b.earlyP, (b.hP.cone z).Good) ∧ ContinuousOn b.hP.cone b.earlyP := by
  obtain ⟨_, _, _, reg, yes, -⟩ := hb
  have r := reg.toGoodOn.inChart (yes.chartP.of_le (by decide))
    (S := b.earlyP) (fun _ hz => yes.srcP (.inl hz)) (mapsTo_univ ..)
  obtain ⟨hg, hc⟩ := Lor.goodOn_flat.mp r
  exact ⟨fun _ hz => yes.metricP (yes.srcP (.inl hz)) ▸ hg _ hz,
    hc.congr (fun _ hz => (yes.metricP (yes.srcP (.inl hz))).symm)⟩

lemma nook_causal (hb : b.Available)
    (he : nook δ ⊆ b.earlyP)
    (hn : ∀ z ∈ nook δ, bil (b.hP.mat z) (inward z) (inward z) ≤ 0)
    (hi : ∀ z ∈ nook δ, z 0 * x z = 1 → b.hP.causal z (inward z))
    (z) (hz : z ∈ nook δ) : b.hP.causal z (inward z) := by
  let I := Ioo (0.997:ℝ) 1.003
  let g (t : ℝ) := tx (t / x z) (sp z)
  have xg (t) : x (g t) = x z := by unfold g; rw [x, sp_tx]; rfl
  have ig (t) : inward (g t) = inward z := by unfold g; rw [inward, ang, sp_tx]; rfl
  have vg (t) : g t 0 * x (g t) = t := by rw [xg]; exact div_mul_cancel₀ _ hz.1.1.ne'
  have hg : MapsTo g I (nook δ) := fun t ht =>
    ⟨xg t ▸ hz.1, (vg t).symm ▸ ht⟩
  have cg : Continuous g :=
    (continuous_id.div_const _).tx continuous_const
  have ez : g (z 0 * x z) = z := by unfold g; rw [mul_div_cancel_right₀ _ hz.1.1.ne', tx_sp]
  obtain ⟨good, c⟩ := cone_continuous hb
  have h1 : (1:ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  suffices ∀ t ∈ I, b.hP.causal (g t) (inward z) by
    have := this _ hz.2
    rwa [ez] at this
  exact flip_side (f := fun t => (b.hP.cone (g t), inward z)) isPreconnected_Ioo
    ((c.comp cg.continuousOn (hg.mono_right he)).prodMk continuousOn_const)
    (fun t ht => ⟨good _ (he (hg ht)), inward_ne ((x_earlyP (he hz)).2.trans six_two),
      ig t ▸ hn _ (hg ht)⟩)
    ⟨1, h1, ig 1 ▸ hi _ (hg h1) (vg _)⟩

end

variable {s : Shipment} {p : Param} {z : V 4} {q : Pt}

variable {n : V 3} {t v : ℝ} {h : Lor (flat 4)} {k : ℝ}
local notation "b" => s.ship p h k

lemma Trim.deep_compact (tr : s.Trim p) {δ} (hδ : 0 < δ) :
    IsCompact {z ∈ (b).earlyP | δ ≤ x z} := by
  refine compact_of_profile s.t.a (vShift δ) (tr.basin.closed_earlyP.inter
    (isClosed_Ici.preimage continuous_x)) ?_
  rintro z ⟨hz, hx⟩
  have hs : z ∈ strip := ⟨hδ.trans_le hx, (x_earlyP hz).2⟩
  have ht : z 0 ≤ vShift (x z) := sub_nonpos.mp (earlyP_t hz hs)
  exact ⟨⟨hz.1, ht.trans (vShift_anti hδ hs.1 hx)⟩, hs.1.le⟩

lemma small_nook (T : ℝ) : ∃ δ > 0, ∀ z ∈ nook δ,
    x z < 0.4 ∧ T < z 0 ∧ cTime z < -T := by
  have h : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 0.4 ∧ T*r < 0.5 ∧ 1.6 < r*vShift r := by
    have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact (hr.eventually (eventually_lt_nhds (by norm_num))).and
      (((tendsto_const_nhds.mul hr).eventually (eventually_lt_nhds
        (by rw [mul_zero]; norm_num))).and
        (tendsto_mul_vShift.eventually (eventually_gt_nhds (by norm_num))))
  obtain ⟨δ, hδ, e⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨δ, hδ, fun z hz => ?_⟩
  obtain ⟨hx, hT, hv⟩ := e hz.1
  rw [cTime, ← mul_lt_mul_iff_left₀ hz.1.1 («b» := T),
    ← mul_lt_mul_iff_left₀ hz.1.1 («b» := z 0 - _)]
  exact ⟨hx, hT.trans (lt_trans (by norm_num) hz.2.1),
    by linarith only [hz.2.2, hT, hv]⟩

namespace Hook
variable [GeometryAPI] [PhysicalAPI] {K : ℝ} {g : V 4 → Mat 4 4} {d : Backdrop}
    (hk : s.Hook p h K g d)
include hk

lemma from_nook (ha : (b).Available) {m} (f : Far m s.A 0.02 s.spin g) (T : ℝ) :
    ∃ δ > 0, (∀ z ∈ nook δ, z ∈ (b).earlyP ∧ T < z 0 ∧
        (b).toF z 0 < -T ∧ 0 < (b).lag z ∧ (b).hP.causal z (inward z)) ∧
      EqOn (b).hP.mat (back s.spin g) (nook δ) := by
  let R := max T (5.2*s.A)
  obtain ⟨δ, hδ, n⟩ := small_nook R
  have h₁ : T ≤ R := le_max_left ..
  have h₂ : 5.2*s.A ≤ R := le_max_right ..
  have h₃ : 0 ≤ R := by linarith only [h₂, hk.gs.size]
  have hs {z} (hz : z ∈ nook δ) : z ∈ strip :=
    ⟨hz.1.1, (n z hz).1.trans (by norm_num)⟩
  have hv {z} (hz : z ∈ nook δ) := h₂.trans_lt (n z hz).2.1
  have ht {z} (hz : z ∈ nook δ) : cTime z ≤ 0 :=
    (n z hz).2.2.le.trans (neg_nonpos.mpr h₃)
  have seam_le {z} (hz : z ∈ nook δ) : seam (4*s.A) z ≤ z 0 * x z :=
    mul_le_mul_of_nonneg_right (by linarith only [hk.gs.size]) hz.1.1.le
  have e : EqOn (b).hP.mat (back s.spin g) (nook δ) := by
    intro z hz
    have hp := far_pos hk.gs.size (hv hz)
    refine (congrArg Cone.g ((s.pp_pos p h hz.1.1).trans (hk.raw_farther (hs hz) hp))).trans ?_
    change pull (h.mat (radInv s.spin z)) (jac (flat 4) (flat 4) (radInv s.spin) z) = _
    rw [hk.spliced.match_ (pool_zone _ ⟨hs hz, hp, (ht hz).trans_lt (by norm_num)⟩),
      ← jacmat_eq_jac]
    rfl
  have hlo {z} (hz : z ∈ nook δ) : (b).v0 ≤ z 0 :=
    hk.gs.neg.le.trans (h₃.trans (n z hz).2.1.le)
  have hl {z} (hz : z ∈ nook δ) : 0 < (b).lag z :=
    sub_pos.mpr ((n z hz).1.trans (hk.trim.wide (hlo hz) _).1)
  have sub : nook δ ⊆ (b).earlyP := fun _ hz =>
    ⟨hlo hz, ⟨hz.1.1.le, (hs hz).2⟩, (hl hz).le, .inr (ht hz)⟩
  have null : ∀ z ∈ nook δ, bil ((b).hP.mat z) (inward z) (inward z) ≤ 0 := by
    intro z hz
    have hz' : z ∈ pastZone s.A 0.02 :=
      ⟨hv hz, hz.1.1, (seam_le hz).trans_lt (hz.2.2.trans (by norm_num)),
        (ht hz).trans_lt (by norm_num)⟩
    rw [e hz]
    exact ((f.affine z hz' (inward z)).trans neg_zero).le
  have c := nook_causal ha sub null (fun _ hz he =>
    (hk.past (hs hz) (ht hz) (hv hz) ((seam_le hz).trans_eq he)).1.1)
  exact ⟨δ, hδ, fun z hz => ⟨sub hz, h₁.trans_lt (n z hz).2.1,
    (n z hz).2.2.trans_le (neg_le_neg h₁), hl hz, c z hz⟩, e⟩

lemma room (ha : (b).Available) {m} (f : Far m s.A 0.02 s.spin g) :
    (b).From (back s.spin g) := by
  obtain ⟨δ, hδ, -, e⟩ := hk.from_nook ha f 0
  refine ⟨⟨fun T => ?_, hk.trim.deep_compact⟩, δ, hδ, e⟩
  obtain ⟨δ, hδ, h, -⟩ := hk.from_nook ha f T
  exact ⟨δ, hδ, h⟩

end Hook

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment

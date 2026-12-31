module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRContinuation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityLands
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Transversality.RSeparation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicChange -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RAttachInstall -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Experiment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Flight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RInfinityReception -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Attach

/-!
# Distinguishable futures

Select and distinguish simultaneous attachment families. This file has:

* Patch selection (`Roster`).
* Tidal observations on actual extensions (`Attach` namespace).
* Putting it all together (`differentFutures`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

noncomputable section
open scoped Accelerate FastAdditive

/-!
## Disjoint patches covering almost all of a bridge edge

Place local experiments around edge points, then trim the patches for
causality and take disjoint portions.
-/

section

open Set Filter Topology MeasureTheory Control

variable {S : ST} {base : Set S} {B : Bridge S} {Λ : ℝ} {J : ℕ}

/-- A trimmed attachment within an experiment. -/
structure Exhibit (B : Bridge S) (Λ : ℝ) (J : ℕ) where
  A : Attachment B
  T : Trial Λ J
  trimmed : A.Trimmed
  sub : A.W ⊆ T.W
  depth : A.d = T.d
  sound : ∀ c ∈ T.U, A.Sound (T.g c) Λ J

/-- Neighborhoods of edge points with a causally convex interior,
allowing arbitrary open shrink of the edge portion. -/
private theorem diamond (w : B.Window base Λ J) {p} (hp : p ∈ B.edge)
    {U} (hu : U ∈ 𝓝[B.world.pts] p) :
    ∃ V, RelOpen B.edge V ∧ p ∈ V ∧ ∀ E, RelOpen B.edge E → E ⊆ V →
      ∃ D, RelOpen B.world.pts D ∧ D ⊆ U ∧ B.edge ∩ D = E ∧ B.world.CausalConvex (D \ B.edge) := by
  have reg : B.world.Regular 1 := lower1 w.reg
  obtain ⟨v, hv, c⟩ := w.strong _ (w.panel.edge_sub hp) _ hu
  obtain ⟨u, o, up, s⟩ := exists_relOpen (w.panel.edge_sub hp)
    (inter_mem hv (inter_mem hu (w.panel.offFoot.nhds
      ⟨w.panel.edge_sub hp, disjoint_right.mp w.panel.disjoint hp⟩)))
  let d := {x | (∃ a ∈ u, B.world.Lt a x) ∧ ∃ b ∈ u, B.world.Lt x b}
  have op : RelOpen B.world.pts d := by
    constructor
    · rintro _ ⟨⟨_, -, h⟩, -⟩; exact h.right
    · rintro x ⟨⟨a, ha, ax⟩, b, hb, xb⟩
      filter_upwards [ax.eventually_right reg w.gated, xb.eventually_left reg w.gated] with y ay yb
      exact ⟨⟨_, ha, ay⟩, _, hb, yb⟩
  have su : d ⊆ U := by
    rintro _ ⟨⟨_, ha, ax⟩, _, hb, xb⟩
    exact c (s ha).1 (s hb).1 (ax.le reg) (xb.le reg)
  have cv : B.world.CausalConvex d := by
    rintro _ _ _ ⟨⟨_, ha, ax⟩, -⟩ ⟨-, _, hb, zb⟩ xy yz
    exact ⟨⟨_, ha, ax.trans_le reg w.gated xy⟩, _, hb, yz.trans_lt reg w.gated zb⟩
  have off : Disjoint B.edge d :=
    disjoint_left.mpr fun _ he ⟨_, _, _, lt⟩ => w.noLt he lt
  have near : u \ B.edge ⊆ d := by
    rintro x ⟨hx, n⟩
    have i := w.panel.interior _ (o.mem hx) (s hx).2.2.2 n
    have e : ∀ᶠ y in 𝓝[B.world.pts] x, y ∈ u := o.nhds hx
    obtain ⟨_, ax, a⟩ := ((reg.freq_gt i).and_eventually e).exists
    obtain ⟨_, xb, b⟩ := ((reg.freq_lt i).and_eventually e).exists
    exact ⟨⟨_, a, ax⟩, _, b, xb⟩
  refine ⟨_, o.restrict w.panel.edge_sub, ⟨hp, up⟩, ?_⟩
  intro E hE hsub
  obtain ⟨e, oe, rfl⟩ := relOpen_iff.mp hE
  refine ⟨d ∪ (u ∩ e), op.union (o.trans (relOpen_inter oe)),
    union_subset su (fun _ h => (s h.1).2.1), ?_, ?_⟩
  · rw [inter_union_distrib_left, off.inter_eq, empty_union]
    exact Subset.antisymm (fun _ h => ⟨h.1, h.2.2⟩) (fun _ h => ⟨h.1, (hsub h).2, h.2⟩)
  · have eq : (d ∪ (u ∩ e)) \ B.edge = d := by
      ext x
      refine ⟨?_, fun h => ⟨.inl h, disjoint_right.mp off h⟩⟩
      rintro ⟨hx, n⟩
      exact hx.elim id (fun h => near ⟨h.1, n⟩)
    rw [eq]
    exact cv

namespace Attachment

private def cut (A : Attachment B) (V : Set (X 4)) : Attachment B :=
  { A with W := V }

variable {A : Attachment B} {G : X 4 → Mat 4}

/-- Keep open connected components touching the negative part. -/
private theorem components (h : A.Sound G Λ J)
    {L} (hl : RelOpen A.pre L) :
    ∃ V, IsOpen V ∧ V ⊆ A.W ∧ A.pre ∩ V = L ∧
      ∀ x ∈ V, ∃ s ⊆ V, x ∈ s ∧ IsPreconnected s ∧
        (s ∩ (A.cut V).neg).Nonempty := by
  obtain ⟨U, uo, rfl⟩ := relOpen_iff.mp hl
  let O := A.W ∩ U
  have oo := h.openW.inter uo
  let C := fun x => connectedComponentIn O x
  let V := ⋃ x ∈ A.pre ∩ U, C x
  have sub : V ⊆ O := iUnion₂_subset fun _ _ => connectedComponentIn_subset _ _
  refine ⟨V, isOpen_biUnion (fun _ _ => oo.connectedComponentIn),
    sub.trans inter_subset_left, ?_, ?_⟩
  · exact Subset.antisymm (fun _ h => ⟨h.1, (sub h.2).2⟩)
      (fun x h => ⟨h.1, mem_iUnion₂.mpr ⟨x, h, mem_connectedComponentIn ⟨h.1.1, h.2⟩⟩⟩)
  intro x hx
  obtain ⟨y, hy, m⟩ := mem_iUnion₂.mp hx
  have hc : y ∈ closure A.neg :=
    hy.1.2.lt_or_eq.elim (fun n => subset_closure ⟨hy.1.1, n⟩)
      (fun e => h.closure_front ⟨hy.1.1, e⟩)
  have cv : C y ⊆ V := fun _ hz => mem_iUnion₂.mpr ⟨y, hy, hz⟩
  obtain ⟨z, zc, zn⟩ := mem_closure_iff.mp hc (C y) oo.connectedComponentIn
    (mem_connectedComponentIn ⟨hy.1.1, hy.2⟩)
  exact ⟨_, cv, m, isPreconnected_connectedComponentIn, _, zc, cv zc, zn.2⟩

/-- Shrink the patch. Its pre-part is set by `diamond` in the bridge;
`components` puts back enough of the other side. -/
private theorem trim (h : A.Sound G Λ J) (w : B.Window base Λ J)
    {p} (hp : p ∈ A.portion) :
    ∃ R, RelOpen B.edge R ∧ p ∈ R ∧
      ∀ E, RelOpen B.edge E → E ⊆ R → E.Nonempty →
      ∃ V, IsOpen V ∧ V ⊆ A.W ∧ (A.cut V).Trimmed ∧ (A.cut V).portion = E := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨R, hr, r, g⟩ := diamond w (h.at_edge hx)
    (h.piece.relOpen.nhds ⟨_, A.front_pre hx, rfl⟩)
  refine ⟨_, hr, r, fun E oe es ne => ?_⟩
  obtain ⟨D, od, s, ed, c⟩ := g E oe es
  obtain ⟨V, o, t, e, conn⟩ := components h
    (od.preimage h.piece.reg.maps h.piece.reg.cont)
  have m (x) (hx : x ∈ A.pre) : x ∈ V ↔ A.link x ∈ D :=
    ⟨fun v => (e.subset ⟨hx, v⟩).2, fun d => (e.symm.subset ⟨hx, d⟩).2⟩
  have q : (A.cut V).portion = E := by
    rw [← ed]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have f : z ∈ A.front := ⟨t hz.1, hz.2⟩
      exact ⟨h.at_edge f, (m _ (A.front_pre f)).mp hz.1⟩
    · rintro ⟨a, d⟩
      obtain ⟨z, hz, rfl⟩ := s d
      exact ⟨_, ⟨(m _ hz).mpr d, (h.edge _ hz).mp a⟩, rfl⟩
  have l : (A.cut V).link '' (A.cut V).neg = D \ B.edge := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have n : z ∈ A.neg := ⟨t hz.1, hz.2⟩
      exact ⟨(m _ (A.neg_pre n)).mp hz.1, (h.inside n).2⟩
    · rintro ⟨d, b⟩
      obtain ⟨z, hz, rfl⟩ := s d
      exact ⟨_, ⟨(m _ hz).mpr d, hz.2.lt_of_ne (mt (h.edge _ hz).mpr b)⟩, rfl⟩
  rw [← l] at c
  rw [← q] at ne
  exact ⟨_, o, t, ⟨image_nonempty.mp ne, conn, c⟩, q⟩

end Attachment

/-- Available patches can be shrunk to any smaller open. -/
private def Avail (B : Bridge S) (Λ : ℝ) (J : ℕ) (p : B.world) : Prop :=
  ∃ R, RelOpen B.edge R ∧ p ∈ R ∧
    ∀ E, RelOpen B.edge E → E ⊆ R → E.Nonempty →
      ∃ Z : Exhibit B Λ J, Z.A.portion = E

private theorem piece_of_reparam {s t : Set (X 4)} {G H : X 4 → Mat 4}
    {φ : X 4 → X 4} (hs : Thick s) (reg : COn 41 φ s)
    (inj : InjOn φ s) (det : ∀ x ∈ s, (jac φ x).det ≠ 0)
    (equiv : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, y ∈ s ↔ φ y ∈ t)
    (pull : EqOn (pullMetric φ H) G s)
    (future : ∀ x ∈ s, ∀ v, Future (G x) dtCov v →
      Future (H (φ x)) dtCov ((jac φ x).mv v)) :
    (ST.coord s G).OpenPiece (ST.coord t H) 40 φ := by
  have c x hx : CAt 1 φ x := (reg x hx).of_le (by decide)
  have m : MapsTo φ s t := fun _ hx => (equiv _ hx).self_of_nhds.mp hx
  have d x (hx : x ∈ s) : (Atlas.euclid s).diff (Atlas.euclid t) φ x = jac φ x :=
    (Atlas.diff_euclid hx (m hx)).trans (eJac_of_cAt hs hx (c _ hx))
  have onto x (hx : x ∈ s) : 𝓝[t] (φ x) ≤ map φ (𝓝[s] x) := by
    have e : map φ (𝓝 x) = 𝓝 (φ x) :=
      (CNearAt.of_cAt (c x hx) (by decide)).map_nhds thick_univ (mem_univ _)
        (by rw [eJac_of_cAt thick_univ (mem_univ _) (c x hx)]; exact det _ hx) univ_mem
    have he : 𝓝[s] x = 𝓝[φ ⁻¹' t] x := nhdsWithin_eq_iff_eventuallyEqSet.mpr
      ((equiv x hx).mono fun _ h => propext h)
    rw [he, nhdsWithin, nhdsWithin, map_inf_principal_preimage, e]
  have a := Atlas.map_euclid.mpr ⟨m, reg.cNear⟩
  have b := a.embedding_of_onto inj
    (fun x hx => by rw [d x hx]; exact Mat.mv_injective (det x hx)) onto
  refine ⟨⟨⟨b.of_le (by decide), ?_, ?_⟩, a⟩, a.relOpen_of_onto onto⟩
  · intro x hx
    change (H (φ x)).pull ((Atlas.euclid s).diff (Atlas.euclid t) φ x) = G x
    rw [d x hx]
    exact pull hx
  · intro x hx v hv
    change Future _ _ (((Atlas.euclid s).diff (Atlas.euclid t) φ x).mv v)
    rw [d x hx]
    exact future x hx v hv

private theorem coord_level {W : Set (X 4)} {G : X 4 → Mat 4}
    (hJ : 200 ≤ J) (hw : IsOpen W)
    (hr : (ST.coord W G).Regular 40) (high : ∀ x ∈ W, HAt J G x) :
    (ST.coord W G).Level J := by
  refine ST.Level.of_cover (by exact_mod_cast (show 100 ≤ J by omega)) hr (fun x hx =>
    ⟨Chart.euclid W, ⟨hr.good.isChart Atlas.euclid_mem, hw, ?_⟩, hx⟩)
  rw [Chart.euclid_metric]
  exact high

section Trial

variable {U : Set (X 4)} {G : X 4 → Mat 4} {d : X 4 → ℝ} {f : X 4 → B.world}
    (hJ : 200 ≤ J) (w : B.Window base Λ J)
    (chart : B.world.EdgeChart B.foot B.edge Λ J U G d f)
    {T : Trial Λ J} {φ : X 4 → X 4} (sit : T.Sits U G d φ)

include hJ w chart sit in
/-- A trial provides the metric data; the reparametrization and edge
chart provide the link. -/
private theorem sound_trial {V} (o : IsOpen V) (sub : V ⊆ T.W)
    (c : T.P) (hc : c ∈ T.U) :
    (⟨V, T.d, f ∘ φ⟩ : Attachment B).Sound (T.g c) Λ J := by
  let A : Attachment B := ⟨V, T.d, f ∘ φ⟩
  have a : A.Region (T.g c) :=
    ⟨o, fun _ h => T.reg _ hc _ (sub h), fun _ h => T.temporal _ hc _ (sub h),
      fun _ h => (T.regD _ (sub h)).of_le (by decide),
      fun _ h => T.null _ hc _ (sub h.1) h.2⟩
  have pc : (ST.coord A.pre (T.g c)).OpenPiece
      (ST.coord {x ∈ U | d x ≤ 0} G) 40 φ := by
    refine piece_of_reparam a.thick (fun _ h => sit.reg _ (sub h.1))
      (sit.inj.mono fun _ h => sub h.1) (fun _ h => sit.jac_det _ (sub h.1)) ?_
      (fun _ h => sit.pull _ hc _ (sub h.1) h.2)
      (fun _ h => sit.future _ hc _ (sub h.1) h.2)
    intro x hx
    filter_upwards [o.mem_nhds hx.1] with y hy
    change (y ∈ V ∧ T.d y ≤ 0) ↔ _ ∧ _
    rw [sit.depth _ (sub hy)]
    exact ⟨fun h => ⟨sit.maps (sub hy), h.2⟩, fun h => ⟨hy, h.2⟩⟩
  refine ⟨a, fun _ h => T.vacuum _ hc _ (sub h),
    coord_level hJ o a.regular (fun _ h => T.high _ hc _ (sub h)), ?_, ?_⟩
  · have hpre : (ST.coord {x ∈ U | d x ≤ 0} G).Regular 40 :=
      coordRegular chart.thick (fun _ hp => (chart.regular _ hp.1).reg)
        (fun _ hp => chart.temporal _ hp.1)
    exact chart.piece.comp pc a.preReg hpre w.reg (by decide)
  · intro x hx
    have m := pc.reg.maps hx
    change f (φ x) ∈ B.edge ↔ T.d x = 0
    rw [sit.depth _ (sub hx.1)]
    exact chart.edge_at _ m.1 m.2

include hJ w chart sit in
private theorem avail_trial {x} (hx : d x = 0) (m : x ∈ φ '' T.W) :
    Avail B Λ J (f x) := by
  obtain ⟨y, hy, rfl⟩ := m
  let A : Attachment B := ⟨T.W, T.d, f ∘ φ⟩
  obtain ⟨c, hc⟩ := T.nonempty
  have a : A.Sound (T.g c) Λ J := sound_trial hJ w chart sit T.openW Subset.rfl c hc
  have p : f (φ y) ∈ A.portion := ⟨y, ⟨hy, (sit.depth y hy).trans hx⟩, rfl⟩
  obtain ⟨R, o, r, t⟩ := Attachment.trim a w p
  refine ⟨R, o, r, fun E oe es ne => ?_⟩
  obtain ⟨V, ov, s, tr, eq⟩ := t E oe es ne
  exact ⟨⟨A.cut V, T, tr, s, rfl, sound_trial hJ w chart sit ov s⟩, eq⟩

end Trial

variable (hJ : 200 ≤ J) (w : B.Window base Λ J)
include w

include hJ in
/-- Use level charts and the almost everywhere conclusion of the
experiment theorem. -/
private theorem avail_ae :
    B.world.Null 3 {p ∈ B.edge | ¬ Avail B Λ J p} := by
  let s := {p ∈ B.edge | ¬ Avail B Λ J p}
  refine w.reg.good.null_local ?_
  intro p hp
  obtain ⟨U, G, d, f, h, m⟩ := w.level p hp.1
  let L := {x ∈ U | d x ≤ 0}
  have ae : ∀ᵐ x ∂(μH[3]), x ∈ L → f x ∉ s := by
    filter_upwards [experiments hJ h.isOpen h.temporal h.level h.vac
      (fun _ hx => (h.reg _ hx).of_le (by decide)) h.null] with x hx
    intro hm bad
    have z := (h.edge_at _ hm.1 hm.2).mp bad.1
    obtain ⟨T, φ, sit, im⟩ := hx hm.1 z
    exact bad.2 (avail_trial hJ w h sit z im)
  have n : μH[3] (L ∩ f ⁻¹' s) = 0 :=
    measure_mono_null (by exact fun _ hx k => k hx.1 hx.2) (ae_iff.mp ae)
  have sub : s ⊆ B.world.pts := fun _ h => w.panel.edge_sub h.1
  refine ⟨f '' (L ∩ f ⁻¹' s), ?_, ?_⟩
  · rw [image_inter_preimage]
    exact inter_mem (nhdsWithin_mono _ sub (h.piece.relOpen.nhds m)) self_mem_nhdsWithin
  · exact (Atlas.map_from_euclid.mp (h.piece.reg.of_le (by decide))).null_image
      inter_subset_left (by norm_num) n

omit w in
private theorem volume3 : (μH[3] : Measure (X 3)) = volume := by
  simpa using (hausdorffMeasure_pi_real (ι := Fin 3))

private theorem edge_major : ¬ B.world.Null 3 B.edge := by
  intro n
  obtain ⟨_, hp⟩ := w.nonempty
  obtain ⟨U, V, f, g, o, m, v, h, p⟩ := w.edge_patch hp
  have bad := (p U Subset.rfl).mp (n.mono (h.maps.image_subset.trans v.subset))
  rw [volume3] at bad
  exact o.measure_ne_zero volume ⟨_, h.inv_maps m⟩ bad

/-- Small patch with negligible boundary on the edge. -/
private theorem edge_ball {p} (hp : p ∈ B.edge) {D}
    (hd : D ∈ 𝓝[B.edge] p) :
    ∃ R, RelOpen B.edge R ∧ p ∈ R ∧ R ⊆ D ∧ B.world.Null 3 (closure R \ R) := by
  obtain ⟨U, V, f, g, o, m, v, h, z⟩ := w.edge_patch hp
  obtain ⟨x, hx, rfl⟩ := h.surj m
  have nh : U ∩ f ⁻¹' D ∈ 𝓝 x := by
    rw [← nhdsWithin_eq_nhds.mpr (o.mem_nhds hx)]
    exact inter_mem self_mem_nhdsWithin (h.tendsto hx (nhdsWithin_mono _ v.subset hd))
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nh
  have s := Metric.ball_subset_closedBall.trans sub
  have t := sub.trans inter_subset_left
  refine ⟨f '' Metric.ball x r,
    v.trans (h.image_relOpen (relOpen_of_open Metric.isOpen_ball
      (s.trans inter_subset_left))), ⟨_, Metric.mem_ball_self hr, rfl⟩,
    image_subset_iff.mpr (s.trans inter_subset_right), ?_⟩
  have n := (z (Metric.closedBall x r \ Metric.ball x r) (sdiff_subset.trans t)).mpr
    (by rw [Metric.closedBall_sdiff_ball, volume3]; exact volume.addHaar_sphere _ _)
  apply n.mono
  rintro y ⟨yc, yb⟩
  obtain ⟨a, ha, rfl⟩ := closure_minimal (image_mono Metric.ball_subset_closedBall)
    ((isCompact_closedBall x r).image_of_continuousOn (h.cont.mono t)).isClosed yc
  exact ⟨_, ⟨ha, fun hb => yb ⟨_, hb, rfl⟩⟩, rfl⟩

/-- A family of exhibits covering a full measure open set. -/
structure Roster (B : Bridge S) (Λ : ℝ) (J : ℕ) where
  Idx : Type
  [count : Countable Idx]
  showpiece : Idx → Exhibit B Λ J
  pairwise : Pairwise fun i j => Disjoint (showpiece i).A.portion (showpiece j).A.portion
  open_portion (i : Idx) : RelOpen B.edge (showpiece i).A.portion
  full : B.world.Null 3 (B.edge \ ⋃ i, (showpiece i).A.portion)

include hJ in
/-- Countable cover, then remove overlaps. -/
theorem roster : Nonempty (Roster B Λ J) := by
  let s := {p ∈ B.edge | Avail B Λ J p}
  have se : s ⊆ B.edge := fun _ hp => hp.1
  have := w.sc
  have := (Topology.IsEmbedding.inclusion (se.trans w.panel.edge_sub)).secondCountableTopology
  have lind : IsLindelof s := isLindelof_iff_lindelofSpace.mpr inferInstance
  let P (R : Set B.world) :=
    RelOpen B.edge R ∧ B.world.Null 3 (closure R \ R) ∧
      ∀ E, RelOpen B.edge E → E ⊆ R → E.Nonempty →
        ∃ Z : Exhibit B Λ J, Z.A.portion = E
  have loc : ∀ p ∈ s, ∃ t ∈ 𝓝[s] p, P t := by
    rintro p ⟨hp, V, ov, pv, a⟩
    obtain ⟨R, o, r, u, n⟩ := edge_ball w hp (ov.nhds pv)
    exact ⟨_, nhdsWithin_mono _ se (o.nhds r), o, n, fun _ oo h => a _ oo (h.trans u)⟩
  obtain ⟨ι, c, R, cov, good⟩ := countable_pieces_of_lindelof lind loc
  -- Remove from each piece all closures of predecessors.
  obtain ⟨j, inj⟩ := Countable.exists_injective_nat ι
  let E i := R i \ ⋃ k ∈ j ⁻¹' Iio (j i), closure (R k)
  have o i : RelOpen B.edge (E i) :=
    (good i).1.trans (relOpen_inter (((finite_Iio _).preimage inj.injOn).isClosed_biUnion
      (fun _ _ => isClosed_closure)).isOpen_compl)
  have sep {i k} (h : j i < j k) : Disjoint (E i) (E k) :=
    disjoint_left.mpr fun _ hi hk =>
      hk.2 (mem_iUnion₂.mpr ⟨i, h, subset_closure hi.1⟩)
  let I := {i // (E i).Nonempty}
  choose Z eq using fun i : I => (good i.val).2.2 _ (o i.val) sdiff_subset i.property
  refine ⟨⟨I, Z, ?_, ?_, ?_⟩⟩
  · intro i k h
    rw [eq, eq]
    have ne : j i.val ≠ j k.val := inj.ne (mt Subtype.ext h)
    exact (lt_or_gt_of_ne ne).elim (fun l => sep l) (fun l => (sep l).symm)
  · intro i
    rw [eq]
    exact o _
  · apply ((avail_ae hJ w).union (Atlas.null_iUnion fun i => (good i).2.1)).mono
    rintro x ⟨hx, hn⟩
    by_cases a : Avail B Λ J x
    · obtain ⟨i, m⟩ := mem_iUnion.mp (cov (show x ∈ s from ⟨hx, a⟩))
      obtain ⟨k, hk, first⟩ := (measure j).wf.has_min {l | x ∈ closure (R l)}
        ⟨i, subset_closure m⟩
      refine Or.inr (mem_iUnion.mpr ⟨k, hk, fun h => hn ?_⟩)
      have e : x ∈ E k := ⟨h, fun b => by
        obtain ⟨l, hl, hc⟩ := mem_iUnion₂.mp b
        exact first l hc hl⟩
      exact mem_iUnion.mpr ⟨⟨k, x, e⟩, by rw [eq]; exact e⟩
    · exact Or.inl ⟨hx, a⟩

omit w in
def Roster.covered (r : Roster B Λ J) : Set B.world :=
  ⋃ i, (r.showpiece i).A.portion

omit w in
theorem Roster.relOpen (r : Roster B Λ J) : RelOpen B.edge r.covered :=
  relOpen_iUnion r.open_portion

theorem Roster.nonempty (r : Roster B Λ J) : r.covered.Nonempty := by
  by_contra h
  exact edge_major w (r.full.mono (fun x hx => ⟨hx, fun m => h ⟨x, m⟩⟩))

end

/-!
## Simultaneously distinguishing all the futures by tidal readings

* Compare local tidal readouts with the geometry of a continuation.
* Follow an observer through crossing.
* Assemble the distinction theorem.
-/

namespace Attach

open Set Filter Topology Control Continuation Transversality

variable {S T : ST} {base : Set S} {Λ : ℝ} {J : ℕ}

lemma rest_iff {f : S → T} {p : S} {F : Mat 4} (hf : S.IsoAt T f p)
    (hs : S.Regular 2) (ht : T.Regular 2) (hp : p ∈ S.pts) :
    Rest T (f p) ((S.diff T.toAtlas f p).mm F) ↔ Rest S p F := by
  unfold Rest OrthoFrame
  rw [column, hf.timelike_iff hs ht hp, Mat.pull_mm, hf.eq hp]

def log (S : ST) (p : S) (F : Mat 4) (δ : ℝ) : Record :=
  fun i => S.tide p F (tick δ i)

/-! ## Display a family sample in spacetime -/

section

variable {B : Family} {q : B.P} {W : Set (X 4)} {τ : X 4 → X 4} {f : X 4 → S}
local notation "C" => (ST.coord W (B.g q) τ)

/-- A trial (or more generally a family like those we use to compare
with background charts), displayed at some parameter q in a spacetime S.
That is: we have an isometry into S on an open subset W of the family chart. -/
structure Show (S : ST) (B : Family) (q : B.P) (W : Set (X 4)) (τ : X 4 → X 4)
    (f : X 4 → S) : Prop where
  mem : q ∈ B.U
  sub : W ⊆ B.W
  openW : IsOpen W
  reg : (ST.coord W (B.g q) τ).Regular 2
  metric : ∀ x ∈ W, MetricAt 2 (B.g q) x
  map : (ST.coord W (B.g q) τ).IsoEmb S f

namespace Show

variable (h : Show S B q W τ f)

include h

lemma metric_one : ∀ x ∈ W, MetricAt 1 (B.g q) x :=
  fun x hx => { h.metric x hx with reg := (h.metric x hx).reg.of_le (by decide) }

lemma time {x : X 4} {G : Mat 4} {t : ℝ} (ht : Travels (B.g q) W x G t) :
    t ∈ (C).times x (G.col 0) := by
  obtain ⟨γ, E, r⟩ := ht
  exact ⟨_, _, (ST.geodesic_coord (one h.reg) h.metric_one r.mem).mpr r.geodesic,
    r.start, congrArg (·.col 0) r.frame⟩

variable {x : X 4} {G : Mat 4}

lemma read {t : ℝ} (ht : t ∈ (C).times x (G.col 0)) :
    B.Goes q x G t ∧ B.readout q x G t = (C).tide x G t := by
  have hx := ST.mem_of_time ht
  let γ := (C).shoot x (G.col 0)
  let E s := ((C).transport x (G.col 0) s).mm G
  have vel : EqOn ((C).shootVel x (G.col 0)) (fun s => (E s).col 0) (uIcc 0 t) :=
    fun _ hs => (h.reg.transport_vel (ST.time_mono ht hs)).symm
  have g : (C).Geodesic γ (fun s => (E s).col 0) (uIcc 0 t) :=
    (h.reg.geodesic_to ht).congr (fun _ _ => rfl) vel
  have r : Carries (B.g q) W x G t γ E := by
    refine ⟨ST.shoot_zero hx _, ?_, g.maps,
      (ST.geodesic_coord (one h.reg) h.metric_one g.maps).mp g, ?_⟩
    · dsimp only [E]
      rw [h.reg.transport_zero hx, Mat.one_mm]
    intro i
    apply (ST.parallel_coord (one h.reg) h.metric_one g.tangent).mp
    exact ((h.reg.parallel_transport x (G.col 0) (G.col i)).mono (ST.time_mono ht)).congr
      (fun _ _ => rfl) vel (fun _ _ => rfl)
  refine ⟨(r.mono h.sub).travels, ((r.mono h.sub).tidal_eq B.openW (B.regΓ_slice h.mem)).trans ?_⟩
  have hy := ST.shoot_mem ht
  unfold ST.tide; dsimp only
  rw [h.reg.riem_coord hy (h.metric _ hy)]
  rfl

lemma lift (hx : x ∈ W) (F : Mat 4) :
    ∃ G : Mat 4, ((C).diff S.toAtlas f x).mm G = F := by
  refine ⟨((C).diff S.toAtlas f x).inv.mm F, ?_⟩
  rw [← Mat.mm_assoc, Mat.mm_inv ((h.map.isoAt hx).det h.reg hx), Mat.one_mm]

lemma near (hx : x ∈ W) (v : X 4) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, tick δ i ∈ (C).times x v :=
  eventually_all.mpr fun i =>
    tick_near i ((h.reg.isOpen_times (Atlas.open_euclid h.openW)).mem_nhds
      (ST.zero_mem_times.mpr hx))

lemma sample (hs : S.Regular 2) {F : Mat 4} (hF : ((C).diff S.toAtlas f x).mm G = F)
    {δ : ℝ} (ht : ∀ i, tick δ i ∈ (C).times x (G.col 0)) :
    (∀ i, tick δ i ∈ S.times (f x) (F.col 0)) ∧ Sample B q δ (log S (f x) F δ) x G := by
  subst F
  have m i := tide_map h.reg hs h.map.map h.map.metric (ht i)
  exact ⟨fun i => (m i).1, fun i => (h.read (ht i)).1,
    fun i => (h.read (ht i)).2.trans (m i).2⟩

/-- From any start here, a sufficiently short-time reading
satisfies the `Seen` predicate. -/
lemma seen (hs : S.Regular 2) (hx : x ∈ W) (F : Mat 4) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Seen B q δ (log S (f x) F δ) := by
  obtain ⟨G, e⟩ := h.lift hx F
  filter_upwards [h.near hx (G.col 0)] with δ ht
  exact ⟨x, G, (h.sample hs e ht).2⟩

lemma post (hs : S.Regular 2) (ht : T.Regular 2) {g : S → T} (hg : S.IsoEmb T g) :
    Show T B q W τ (g ∘ f) :=
  ⟨h.mem, h.sub, h.openW, h.reg, h.metric, hg.comp h.map (one h.reg) (one hs) (one ht)⟩

end Show
end

section Trial
variable {A : Trial Λ J} {a : A.P} {W : Set (X 4)} {f : X 4 → S}
variable (h : Show S A.toFamily a W (fun _ => dtCov) f) (hs : S.Regular 2)
variable {x : X 4} (hx : x ∈ W) (hd : A.d x = 0)
include h hs hx hd

local notation "C" => (ST.coord W (A.g a))

/-- Transfer to the trial provided the sample times are available in W
for the given velocity. -/
lemma Show.test_velocity {δ : ℝ} {v : X 4}
    (ht : ∀ i, tick δ i ∈ (C).times x v) {F : Mat 4}
    (hf : Rest S (f x) F) (hv : ((C).diff S.toAtlas f x).mv v = F.col 0) :
    (∀ i, tick δ i ∈ S.times (f x) (F.col 0)) ∧ Tested A a δ (log S (f x) F δ) := by
  obtain ⟨G, rfl⟩ := h.lift hx F
  have e : v = G.col 0 := Mat.mv_injective ((h.map.isoAt hx).det h.reg hx) hv
  subst v
  obtain ⟨t, r⟩ := h.sample hs rfl ht
  exact ⟨t, x, G, r, h.sub hx, hd, (rest_iff (h.map.isoAt hx) h.reg hs hx).mp hf⟩

lemma Show.eventually_test {F : Mat 4} (hf : Rest S (f x) F) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Tested A a δ (log S (f x) F δ) := by
  obtain ⟨G, rfl⟩ := h.lift hx F
  filter_upwards [h.near hx (G.col 0)] with δ ht
  exact (h.test_velocity hs hx hd ht hf rfl).2

end Trial

/-- Short times uniform in compact parameter. -/
lemma uniform (B : Family) (p : Label → B.P) (hp : IsCompact (range p))
    (hm : ∀ c, p c ∈ B.U) {W : Set (X 4)} (ho : IsOpen W) (hw : W ⊆ B.W)
    {x : X 4} (hx : x ∈ W) (G : Mat 4) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c, Travels (B.g (p c)) W x G t := by
  let B' := B.restrict ho hw
  let e (z : ℝ × B.P) := (z.2, x, G, z.1)
  have ce : Continuous e := by unfold e; fun_prop
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ range p, e (t, q) ∈ B'.domain := by
    apply hp.eventually_forall_of_forall_eventually
    rintro _ ⟨c, rfl⟩
    exact (B'.isOpen_domain.preimage ce).mem_nhds ⟨hm c, travels_zero hx⟩
  exact ev.mono fun _ ht c => (ht _ (mem_range_self c)).2

/-! ## Background -/

/-- One background experiment for an ordinary chart (constant family).
Any reading at a point in the image, at short enough times, is a
sample from this family. -/
structure Page (S : ST) where
  B : Family
  q : B.P
  τ : X 4 → X 4
  f : X 4 → S
  shows : Show S B q B.W τ f

def Page.contains (p : Page S) : Set S := p.f '' p.B.W

lemma page (hs : S.Regular 40) (ho : S.Open) (p : S.pts) :
    ∃ b : Page S, Subtype.val ⁻¹' b.contains ∈ 𝓝 p := by
  obtain ⟨c, hc, hp⟩ := hs.good.cover _ p.property
  have i := hs.good.isChart hc
  have o := i.open_box hs.good ho
  have m (x) (hx : x ∈ c.box) := hs.metricAt i (mem_interior_iff_mem_nhds.mpr (o.mem_nhds hx))

  let B : Family := {
    P := ℝ
    U := univ
    W := c.box
    g := fun _ => c.metric S.g
    openU := isOpen_univ
    openW := o
    nonempty := univ_nonempty
    regΓ := by
      rintro z ⟨-, hx⟩
      exact CAt.chain (f := Prod.snd)
        (christ_reg ((m _ hx).reg.of_le (by decide)) (m _ hx).det) contDiffAt_snd
    regR := by
      rintro z ⟨-, hx⟩
      exact CAt.chain (f := Prod.snd)
        (riem_reg ((m _ hx).reg.of_le (by decide)) (m _ hx).det) contDiffAt_snd }
  have sh : Show S B 0 B.W (c.cov S.τ) c.pt := {
    mem := trivial
    sub := Subset.rfl
    openW := o
    reg := two (hs.chart i)
    metric := fun x hx => { m x hx with reg := (m x hx).reg.of_le (by decide) }
    map := hs.isoEmb_pt (i.of_le (by decide)) }
  refine ⟨⟨_, _, _, _, sh⟩, ?_⟩
  have h : Tendsto Subtype.val (𝓝 p) (𝓝[S.pts] p.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_subtype_val, Eventually.of_forall Subtype.property⟩
  filter_upwards [h (i.dom_mem hp)] with q hq
  exact ⟨c.coord q.val, i.maps hq, i.left hq⟩

lemma background (hs : S.Regular 40) (ho : S.Open) (hc : SecondCountableTopology S.pts) :
    ∃ (κ : Type) (_ : Countable κ) (b : κ → Page S), ∀ p ∈ S.pts, ∃ i, p ∈ (b i).contains := by
  choose b hb using page hs ho
  obtain ⟨D, c, hcov⟩ := TopologicalSpace.countable_cover_nhds hb
  refine ⟨D, c.to_subtype, fun i => b i, ?_⟩
  intro p hp
  have h : (⟨p, hp⟩ : S.pts) ∈ univ := trivial
  rw [← hcov] at h
  obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp h
  exact ⟨⟨i, hi⟩, hm⟩

/-- To exclude isometries one only needs distinction for fixed frames
and sufficiently small times (depending on frames). -/
lemma excludes {e : Continuation S} (he : e.T.Regular 2) (ho : e.T.Open) (ht : T.Regular 2)
    (hd : ∀ p ∈ e.horizon base, ∀ F, Rest e.T p F → ∀ q ∈ T.pts, ∀ G,
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), log e.T p F δ ≠ log T q G δ) :
    e.Excludes base T := by
  rintro p hp U hU hu ⟨f, hf, hg⟩
  have hw : e.T.ThickSub U := Atlas.thickSub_of_relOpen (by
    rw [inter_eq_self_of_subset_right hU.subset]; exact hU)
  have hr := he.sub hw
  have hs : p ∈ (e.T.sub U).pts := ⟨hU.mem hu, hu⟩
  have i := (one he).isoEmb_incl hw
  obtain ⟨F, hF⟩ := exists_rest hr hs
  have d := hd p hp _ ((rest_iff (i.isoAt hs) hr he hs).mpr hF) _ (hf.maps hs)
    (((e.T.sub U).diff T.toAtlas f p).mm F)
  have t : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, tick δ k ∈ (e.T.sub U).times p (F.col 0) :=
    eventually_all.mpr fun k => tick_near k ((hr.isOpen_times
      (ho.sub he.good hU)).mem_nhds (ST.zero_mem_times.mpr hs))
  obtain ⟨δ, hδ, t'⟩ := (d.and t).exists
  apply hδ
  funext k
  exact (tide_map hr he i.map i.metric (t' k)).2.symm.trans
    (tide_map hr ht hf hg (t' k)).2

/-! ## Crossing -/

/-- If two segments agree on a final interval (excluding the endpoint)
and one reaches the endpoint, both do. -/
lemma rebase {s t : ℝ} (hs : S.Regular 2) (hst : s < t)
    {γ : ℝ → S} {w : ℝ → X 4} {p : S} {v : X 4}
    (h : S.Geodesic γ w (Icc s t)) (hr : Ico s t ⊆ S.times p v)
    (he : EqOn γ (S.shoot p v) (Ico s t)) :
    t ∈ S.times p v ∧ S.shoot p v t = γ t ∧ S.shootVel p v t = w t := by
  have sz : s ∈ Ico s t := ⟨le_rfl, hst⟩
  have sl := Ico_subset_Icc_self sz
  have tr : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  have vel := (((hs.geodesic_shoot p v).mono hr).tangent _ sz).unique
    (((h.mono Ico_subset_Icc_self).tangent _ sz).congr sz
      (eventually_mem_nhdsWithin.mono fun _ hz => (he hz).symm))
    hs.good sz (uniqueDiffOn_Ico s t _ sz)
  have time : s + (t-s) ∈ S.times p v := by
    rw [hs.times_add (hr sz), vel, ← he sz]
    exact h.mem_times ordConnected_Icc sl tr
  have x := hs.shoot_add (hr sz) time
  have u := hs.shootVel_add (hr sz) time
  rw [vel, ← he sz] at x u
  rw [add_sub_cancel] at time x u
  exact ⟨time, x.trans (h.shoot hs ordConnected_Icc sl tr),
    u.trans (h.shootVel hs ordConnected_Icc sl tr)⟩

section Cross

variable {B : Bridge S} {A : Attachment B} {G : X 4 → Mat 4}
variable {u : S.TanPt} {e : Continuation S} {f : X 4 → e.T}

/-- Velocity in common patch coordinates, computed in the bridge. -/
def lifted (A : Attachment B) (x v : X 4) : X 4 :=
  ((Atlas.euclid A.pre).diff B.world.toAtlas A.link x).inv.mv v

/-- Once we have transferred the geodesic into the continuation up to
just before the endpoint, it extends to there too, crossing in the patch
with known velocity. -/
lemma travel_end
    (hB : B.world.Regular 1) (hA : A.Sound G Λ J)
    (hf : A.Realized G base e f) (he : e.T.Regular 2)
    {t : ℝ} {x : ℝ → B.world} {v : ℝ → X 4} (g : B.Flight u t x v)
    {z : X 4} (hz : z ∈ A.front) (hl : A.link z = x t)
    (ht : Ico 0 t ⊆ e.T.times (e.incl u.base) (e.initial u))
    (hp : EqOn (e.pos u) (e.incl ∘ B.into ∘ x) (Ico 0 t)) :
    t ∈ e.T.times (e.incl u.base) (e.initial u) ∧
      e.pos u t = f z ∧
      ((Atlas.euclid A.W).diff e.T.toAtlas f z).mv (lifted A z (v t)) = e.velocity u t := by
  have tr : t ∈ Icc 0 t := ⟨g.pos.le, le_rfl⟩
  have zr := A.front_pre hz
  -- Use a short final segment that lifts to A.pre.
  have lim := (g.geo.cont t tr).tendsto_nhdsWithin g.geo.maps
  obtain ⟨s, hst, near⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_of_mem (Icc_mem_nhdsLE g.pos) (inter_mem self_mem_nhdsWithin
      (lim (hA.piece.relOpen.nhds ⟨_, zr, hl⟩))))
  have hseg := near.trans inter_subset_left
  have s0 := (hseg ⟨le_rfl, hst.le⟩).1
  have has (l) (h : l ∈ Icc s t) : ∃ y ∈ A.pre, A.link y = x l := (near h).2
  choose! y hy ey using has
  have yt : y t = z := by
    have h : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
    exact hA.piece.emb.inj (hy t h) zr ((ey t h).trans hl.symm)
  let w l := lifted A (y l) (v l)
  have rr := lower1 hA.preReg
  have ro := lower1 hA.regular
  have g₁ : (ST.coord A.pre G).Geodesic y w (Icc s t) :=
    hA.piece.toIsoEmb.lift_geodesic rr hB hy
      ((g.geo.mono hseg).congr (fun _ h => (ey _ h).symm) (fun _ _ => rfl))
  have m l (h : l ∈ A.W) := hA.metric (k := 1) (by decide) l h
  have g₂ := (ST.geodesic_coord ro m (fun l h => (hy l h).1)).mpr
    ((ST.geodesic_coord rr (fun _ h => m _ h.1) hy).mp g₁)
  have g₃ := g₂.map ro (one he) hf.piece.map hf.piece.metric
  have ss : Ico s t ⊆ Ico 0 t := Ico_subset_Ico s0 le_rfl
  -- Match on the overlap to propagate both point and velocity by uniqueness.
  have eq : EqOn (f ∘ y) (e.pos u) (Ico s t) := by
    intro l hl
    have i := Ico_subset_Icc_self hl
    have n : y l ∈ A.neg := by
      have h := hy l i
      exact ⟨h.1, h.2.lt_of_ne fun he => (g.inside (ss hl)).2
        (ey l i ▸ (hA.edge _ h).mpr he)⟩
    rw [hp (ss hl), Function.comp_apply, hf.agree n]
    simp only [Function.comp_apply, ey l i]
  obtain ⟨time, pos, vel⟩ := rebase he hst g₃ (ss.trans ht) eq
  subst z
  exact ⟨time, pos, vel.symm⟩

/-- Crossing at point z with velocity w in patch coordinates. -/
structure Cross (base : Set S) (e : Continuation S) (u : S.TanPt) (t : ℝ)
    (W : Set (X 4)) (f : X 4 → e.T) (z w : X 4) : Prop where
  crosses : e.Crosses base u t
  timelike : e.T.Timelike (e.pos u t) (e.velocity u t)
  point : e.pos u t = f z
  vel : ((Atlas.euclid W).diff e.T.toAtlas f z).mv w = e.velocity u t

lemma crosses (hs : S.Stage base Λ J) (hB : B.Portal base Λ J)
    (hA : A.Sound G Λ J) (hf : A.Realized G base e f) (he : e.Good base Λ J)
    (hu : u ∈ S.launch base)
    {t : ℝ} {x : ℝ → B.world} {v : ℝ → X 4} (g : B.Flight u t x v)
    {z : X 4} (hz : z ∈ A.front) (hl : A.link z = x t) :
    Cross base e u t A.W f z (lifted A z (v t)) := by
  obtain ⟨halt, ep⟩ := hB.halt hs g
  have rr := two he.regular
  have ro := two hs.regular
  have inc := he.iso
  have h := ((ro.geodesic_shoot u.base u.vec).mono halt.2.1).map
    (one ro) (one rr) inc.map inc.metric
  obtain ⟨ht, hp, -⟩ := h.eq_shoot (v := e.initial u) rr ordConnected_Ico ⟨le_rfl, g.pos⟩
    (congrArg e.incl (ST.shoot_zero hu.1 u.vec))
    (by rw [ST.pushAlong, ST.shoot_zero hu.1, ST.shootVel_zero hu.1]; rfl)
  obtain ⟨time, pos, vel⟩ := travel_end (lower1 hB.reg) hA hf rr g hz hl ht
    (fun _ i => (hp i).symm.trans (congrArg e.incl (ep i)))
  have iso := inc.isoAt hu.1
  refine ⟨⟨time, hp.symm, pos ▸ (hf.horizon _ hz.1).mpr hz.2, ?_⟩,
    rr.shoot_timelike time ((iso.timelike_iff ro rr hu.1).mpr hu.2.2.1), pos, vel⟩
  exact (rr.lorentz (ST.shoot_mem time)).exists_frame_at
    ((rr.shoot_bil time).trans ((iso.bil hu.1 _ _).trans hu.2.2.2))

/-- At sufficiently short sampling times in patch coordinates,
each observer's frame yields a tested record in the experiment. -/
lemma Cross.test {A : Trial Λ J} {a : A.P} {W : Set (X 4)} {z w : X 4}
    {t δ : ℝ} (g : Cross base e u t W f z w) (he : e.T.Regular 2)
    (h : Show e.T A.toFamily a W (fun _ => dtCov) f) (hz : z ∈ W) (hd : A.d z = 0)
    (ht : ∀ i, tick δ i ∈ (ST.coord W (A.g a)).times z w)
    {F : Mat 4} (hf : e.Frame u t F) :
    e.CanRead u t δ ∧ Tested A a δ (e.readings u t δ F) := by
  have r : Rest e.T (e.pos u t) F := ⟨hf.1, hf.2.symm ▸ g.timelike⟩
  rw [g.point] at r
  have s := h.test_velocity he hz hd ht r (g.vel.trans hf.2.symm)
  rw [← g.point, hf.2] at s
  exact s

end Cross

/-- With one crossing observer at a common point and velocity
in shared coordinates, apply both separation conclusions. -/
lemma distinguish
    {u : S.TanPt} {t : ℝ} {e : Label → Continuation S}
    {A : Trial Λ J} {a : Label → A.P} {W : Set (X 4)} {z w : X 4}
    {f : ∀ c, X 4 → (e c).T}
    (reg : ∀ c, (e c).T.Regular 2)
    (compact : IsCompact (range a)) (hz : z ∈ W) (hd : A.d z = 0)
    (sh : ∀ c, Show (e c).T A.toFamily (a c) W (fun _ => dtCov) (f c))
    (cross : ∀ c, Cross base (e c) u t W (f c) z w)
    (sep : ∀ c d, c ≠ d → Apart A (a c) A.toFamily (a d))
    (same : ∀ c d, A.g (a c) z = A.g (a d) z)
    {region : Set S}
    (agree : ∀ x ∈ W, ∀ p ∈ S.pts, ∀ c, f c x = (e c).incl p →
      p ∈ region ∧ ∀ d, f d x = (e d).incl p)
    (early : Early A a) :
    AtCrossing e u t region ∧ SampleDistinction e u t := by
  let C c := ST.coord W (A.g (a c))
  have iso c := (sh c).map.isoAt hz
  -- Lift a crossing frame from any one continuation.
  let c₀ : Label := ⟨0, by simp⟩
  have h := sh c₀
  obtain ⟨F₀, hf₀⟩ := (cross c₀).crosses.frame
  obtain ⟨G, rfl⟩ := h.lift hz F₀
  have gw : G.col 0 = w := (sh c₀).map.emb.immersion z hz (hf₀.2.trans (cross c₀).vel.symm)
  let F c := ((C c).diff (e c).T.toAtlas (f c) z).mm G
  have fw c : (F c).col 0 = (e c).velocity u t := by
    unfold F; rw [column, gw]
    exact (cross c).vel
  have rest c := rest_iff (F := G) (iso c) (sh c).reg (reg c) hz
  have gr : Rest (C c₀) z G := (rest c₀).mp (by
    rw [← (cross c₀).point]
    exact ⟨hf₀.1, hf₀.2.symm ▸ (cross c₀).timelike⟩)
  have gc c : Rest (C c) z G := by
    change OrthoFrame (A.g (a c) z) G ∧ Timelike (A.g (a c) z) _ _
    rw [same c c₀]
    exact gr
  have fc c : (e c).Frame u t (F c) :=
    ⟨(cross c).point.symm ▸ ((rest c).mpr (gc c)).1, fw c⟩
  have time : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ c, δ ∈ (C c).times z (G.col 0) :=
    (uniform _ _ compact (fun c => (sh c).mem) h.openW h.sub hz G).mono
      fun _ ht c => (sh c).time (ht c)
  constructor
  · refine ⟨F, ⟨fc, W, z, f, G, ⟨h.openW, hz, fun c => (sh c).map.emb,
      fun c => (cross c).point.symm, agree⟩, fun _ => rfl⟩, ?_⟩
    filter_upwards [time.filter_mono nhdsWithin_le_nhds,
      early z G (fun c => ⟨h.sub hz, hd, gc c⟩)] with δ ht hi
    have m c := tide_map (sh c).reg (reg c) (sh c).map.map (sh c).map.metric (ht c)
    have eq c : A.readout (a c) z G δ = (e c).T.tide ((e c).pos u t) (F c) δ := by
      rw [(cross c).point]
      exact ((sh c).read (ht c)).2.trans (m c).2
    exact ⟨fun c => by rw [(cross c).point, ← fw]; exact (m c).1,
      (funext eq) ▸ hi (fun c => ((sh c).read (ht c)).1)⟩
  · filter_upwards [eventually_all.mpr fun i => (tick_near i).eventually time,
      self_mem_nhdsWithin] with δ ht hδ
    have test c K := (cross c).test (reg c) (sh c) hz hd (δ := δ) (F := K)
      (fun i => gw ▸ ht i c)
    refine ⟨fun c => (test c _ (fc c)).1, ?_⟩
    intro c d n K L hK hL eq
    exact sep c d n hδ (test c K hK).2 (eq.symm ▸ (test d L hL).2.seen)

end Attach
end

/-! ## Final assembly -/

public section

open Set

variable {S : ST} {base : Set S} {Λ : ℝ} {J : ℕ}

open Topology Filter Control Continuation Transversality Attach
attribute [local instance] Roster.count

/-- One system of continuations for all observers crossing an open full
measure portion of each bridge edge. -/
theorem differentFutures {ι : Type} [Countable ι] [Nonempty ι]
    (hJ : 200 ≤ J) (h : S.Stage base Λ J) (B : ι → Bridge S)
    (hB : ∀ i, (B i).Portal base Λ J)
    (hsep : Pairwise fun i j => Disjoint (B i).region (B j).region) :
    ∃ D : ∀ i, Set (B i).world,
      (∀ i, RelOpen (B i).edge (D i) ∧ (D i).Nonempty ∧
        (B i).world.Null 3 ((B i).edge \ D i)) ∧
      ∃ e, ∀ i region, (B i).region ⊆ region →
        S.Departs base Λ J region ((B i).landings base (D i)) e := /-impl-/ by
  -- Select experiments and controls.
  let r i := (roster hJ (hB i).toWindow).some
  have ne i := (r i).nonempty (hB i).toWindow
  let I := Σ i, (r i).Idx
  have : Nonempty I := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨_, hx⟩ := ne i
    obtain ⟨j, -⟩ := mem_iUnion.mp hx
    exact ⟨i, j⟩
  let R (s : I) := (r s.1).showpiece s.2
  obtain ⟨κ, hκ, b, bcover⟩ := background h.regular h.open_ h.sc
  obtain ⟨a, ha⟩ := separate (fun s => (R s).T) (fun i => (b i).B) (fun i => (b i).q)
    (fun i => (b i).shows.mem)
  have sound s c := (R s).sound _ (ha.mem s c)
  -- Install the resulting attachments.
  let deck (c : Label) : Deck S base Λ J I := {
    stage := h
    B := fun s => B s.1
    A := fun s => (R s).A
    G := fun s => (R s).T.g (a s c)
    portal := fun s => hB s.1
    sound := fun s => sound s c
    trimmed := fun s => (R s).trimmed
    sep := by
      rintro ⟨i, j⟩ ⟨k, l⟩ n
      by_cases eq : i = k
      · subst k
        exact (sound ⟨i, j⟩ c).separate_portions (sound ⟨i, l⟩ c) (hB i).toWindow
          ((r i).pairwise (fun e => n (congrArg (fun v => (⟨i, v⟩ : I)) e)))
      · exact (sound ⟨i, j⟩ c).separate_sites (sound ⟨k, l⟩ c) (hsep eq) }
  choose e f install using fun c => (deck c).install
  have good c := (install c).good hJ
  have reg c := two (good c).regular
  have sh c s : Show (e c).T (R s).T.toFamily (a s c) (R s).A.W
      (fun _ => dtCov) (f c s) :=
    ⟨ha.mem s c, (R s).sub, (sound s c).openW, two (sound s c).regular,
      (sound s c).metric (by decide),
      ((install c).place s).toIsoEmb⟩
  have tidal : TidalExclusion base e := by
    -- Exclude local isometries from every horizon point. Compare two
    -- records; first is a test, second either from a trial or from
    -- one of the countably many fixed background charts.
    intro c d n p hp F hF q hq G
    change ∀ᶠ δ in 𝓝[>] (0 : ℝ), log (e c).T p F δ ≠ log (e d).T q G δ
    rw [(install c).horizon] at hp
    obtain ⟨s, ⟨y, hy, rfl⟩, -⟩ := (install c).cover _ hp.1.1 hp.2
    have hd : (R s).T.d y = 0 := by
      rw [← (R s).depth]
      exact ((install c).front_of_closure hy hp.2 hp.1.2).2
    have t := (sh c s).eventually_test (reg c) hy hd hF
    by_cases o : q ∈ (e d).old
    · obtain ⟨x, hx, rfl⟩ := o
      obtain ⟨i, z, hz, rfl⟩ := bcover x hx
      have k := (b i).shows.post (two h.regular) (reg d) (good d).iso
      filter_upwards [t, k.seen (reg d) hz G, self_mem_nhdsWithin] with δ r u hδ eq
      exact ha.background s i c hδ r (eq.symm ▸ u)
    · obtain ⟨s', ⟨z, hz, rfl⟩, -⟩ := (install d).cover _ hq o
      filter_upwards [t, (sh d s').seen (reg d) hz G, self_mem_nhdsWithin] with δ r u hδ eq
      exact ha.apart s s' c d n hδ r (eq.symm ▸ u)
  refine ⟨fun i => (r i).covered, fun i => ⟨(r i).relOpen, ne i, (r i).full⟩, e,
    fun i _ sub => ⟨fun _ h => h.1, good, ?_, tidal, ?_⟩⟩
  · exact fun c d h => excludes (reg c) (good c).open_manifold (reg d) (tidal c d h)
  · -- All covered observers distinguish all labels. Use common
    -- crossing point and velocity in the patch coordinates.
    rintro u ⟨hu, t, x, v, g, hcov⟩
    obtain ⟨j, y, hy, ey⟩ := mem_iUnion.mp hcov
    let s : I := ⟨i, j⟩
    let w := lifted (R s).A y (v t)
    have cros c : Cross base (e c) u t (R s).A.W (f c s) y w :=
      crosses h (hB i) (sound s c) ((install c).realized s) (good c) hu g hy ey
    have cross c := (cros c).crosses
    have hh := ((hB i).halt h g).1
    refine ⟨t, hh, cross, (And.imp_left (atLaunch (two h.regular) hu hh good cross)) ?_⟩
    have hd : (R s).T.d y = 0 := by rw [← (R s).depth]; exact hy.2
    refine distinguish reg (ha.compact s) hy.1 hd (fun c => sh c s) cros
      (ha.apart s s) ?_ ?_ (ha.early s)
    · have yp := (R s).A.front_pre hy
      exact fun c d => ((sound s c).piece.metric yp).symm.trans ((sound s d).piece.metric yp)
    · intro z hz p hp c eq
      have rel n := (install n).realized s
      have hn : z ∈ (R s).A.neg :=
        ⟨hz, ((rel c).old z hz).mp ⟨p, hp, eq.symm⟩⟩
      have hq := (hB i).isoEmb.map.maps ((sound s c).inside hn)
      have bp : _ = p := (good c).iso.emb.inj hq hp (((rel c).agree hn).symm.trans eq)
      exact ⟨bp ▸ sub ((sound s c).region hn),
        fun d => ((rel d).agree hn).trans (congrArg _ bp)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

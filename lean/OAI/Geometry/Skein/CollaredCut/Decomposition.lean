import OAI.Geometry.Skein.Collar.SmoothFamilies
import OAI.Geometry.Skein.CollaredCut.Intervals
import OAI.Geometry.Skein.CollaredCut.Restriction
import OAI.Geometry.Skein.SeamGrammar.Realization

/-!
The pieces of a collared decomposition cover the ambient space. Near a cut the two descriptions of
the field agree with the prescribed boundary label.
-/

/-! ## Panel criterion for a cut -/

namespace OAI.Geometry.Skein.CollaredCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing PhasedTangle FramedFamily
open Collar SeamGrammar
open Set Filter Function _root_.Topology

variable {h : PhaseMode}

structure CutPort (h : PhaseMode) where
  b : BoundaryColor h
  Y : OpenManifold 2
  [sep : T2Space Y.X]
  port : Port Y b.region
  closed : IsClosed (range port.f)
  unmarked (y s) : labelField (b.boundaryData.sideLabels s) (port.f y) = 0

attribute [instance] CutPort.sep

namespace CutPort

def ofAnchoredEdge {C : Type*} [CategoryTheory.DG.WordGrammar C] {r : AnchorSystem C}
    {g : SeamGrammar.Background (C := C)} {c : C} (s : ColorModel r g h c)
    (e : CategoryTheory.DG.WordGrammar.Edge c) (he : ∀ b, r.Anchor e b) : CutPort h where
  b := s.toBoundaryColor
  Y := g.Y.toOpenManifold
  port := s.port e
  closed := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    rcases s.cover y with ⟨d,y,rfl⟩ | ⟨l,y,rfl⟩
    · have ne : d ≠ e := by rintro rfl; exact hy (mem_range_self _)
      rw [← ((s.port d).localDiffeo y).map]
      exact mem_map.mpr (Eventually.of_forall fun _ ⟨_, h⟩ => ne (s.port_eq h.symm).1)
    · rw [← ((s.aux l).localDiffeo y).map]
      exact mem_map.mpr (Eventually.of_forall fun _ ⟨_, h⟩ => s.port_ne h)
  unmarked _ _ := s.boundaryData.vanishes_at_anchor _ _ ((s.anchor ..).mpr (he _))

variable (B : CutPort h)

lemma proper (u v : Band) : IsClosed (B.port.slot '' (Prod.snd ⁻¹' Icc u v)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hr : x ∈ range B.b.region.slot
  · obtain ⟨z, rfl⟩ := hr
    have hz : z ∈ (range B.port.f ×ˢ Icc u v)ᶜ := by
      rintro ⟨⟨y, hy⟩, ht⟩
      exact hx ⟨(y, z.2), ht, congrArg B.b.region.slot (show (B.port.f y, z.2) =
            z from Prod.ext hy rfl)⟩
    rw [← (B.b.region.localDiffeo z).map]
    refine mem_map.mpr (mem_of_superset
      ((B.closed.prod isClosed_Icc).isOpen_compl.mem_nhds hz) ?_)
    rintro w hw ⟨p, hp, h⟩
    exact hw (B.b.region.inj h ▸ ⟨mem_range_self p.1, hp⟩)
  · have k (b : Bool) : ∀ᶠ t in endFilter b, t ∉ Icc u v := by
      cases b
      · exact (eventually_lt_atBot u).mono fun _ h ht => h.not_ge ht.1
      · exact (eventually_gt_atTop v).mono fun _ h ht => h.not_ge ht.2
    exact (near_core B.b.region ⟨x, hr⟩ (fun _ t => t ∉ Icc u v)
      (fun b => (k b).mono fun _ h _ _ => h)).mono fun _ h ⟨_, hp, e⟩ =>
        h _ _ e hp

def cutCollar : CutCollar h where
  z := B.b.site
  Y := B.Y
  band := B.port.slot
  localDiffeoAt := B.port.slot_here
  inj := B.b.region.inj.comp (B.port.inj.prodMap injective_id)
  proper := B.proper
  exists_zeroOnCollar := by
    refine ⟨B.b.region.baseline B.b.boundaryData.sideLabels,
      ⟨B.b.boundaryData.small.mono fun _ h _ => h, B.b.boundaryData.collar.mono fun _ h _ => h⟩, ?_⟩
    rintro ⟨y, t⟩
    change B.b.region.baseline B.b.boundaryData.sideLabels (B.b.region.slot (B.port.f y, t)) = _
    rw [CollaredRegion.baseline, CollaredRegion.extendByZero_slot, B.unmarked, extendConstant_zero,
        send_zero]

variable {B} {ι : Type} {S : ι → CollaredRegion} {a : ∀ i, BoundaryData h (S i)}
  {s : CutScale}

variable (B) in

/-- Lanes fill all of the scale spans and carry the indicated labels. -/
structure Decomposition (r : CompatibleEmbeddings a B.b.boundaryData) (s : CutScale)
    (d : s.Pos → PhasedPoints h B.Y) :
    Prop where
  elsewhere : (range B.port.slot)ᶜ ⊆ r.covered
  interval_boundary (y : B.Y.X) (j : s.GapIndex) : ∃ l : r.Fiber (B.port.f y),
    range l.bandEmbedding.mapBand = (s.cutInterval j).region ∧
      ∀ i : s.Pos, j = i.castSucc →
        (r.fiberLabels _).inputLabel l true = send (B.port.localDiffeo y) (labelField (d i) y)

lemma gapIndex_below {W : CollaredRegion} {b : BoundaryData h W} {r : CompatibleEmbeddings a b}
    {y : W.surface.X} {l : r.Fiber y} {k : CutInterval}
    (full : range l.bandEmbedding.mapBand = k.region)
    (j : r.Fiber y) :
    (∀ t, ((r.fiberLabels y).height j ≤ (r.fiberLabels y).height l ↔
          (j.bandEmbedding.mapBand t).val < k.b)) ∧
    (∀ t, (j.bandEmbedding.mapBand t).val ≠ k.b) := by
  rcases le_or_gt ((r.fiberLabels y).height j) ((r.fiberLabels y).height l) with h|h
  · have lt (t) : (j.bandEmbedding.mapBand t).val < k.b := by
      have hx (t) : (l.bandEmbedding.mapBand t).val < k.b :=
        (show _ ∈ k.region from full ▸ mem_range_self t).2
      rcases h.lt_or_eq with h|h
      · exact lt_trans (r.earlier h t 0) (hx _)
      obtain rfl := r.inj h
      exact hx _
    exact ⟨fun t => iff_of_true h (lt t), fun t => (lt t).ne⟩
  · have gt (t) : k.b < (j.bandEmbedding.mapBand t).val := by
      have open' := j.bandEmbedding.localDiffeo t
      obtain ⟨_, h', u, rfl⟩ := (frequently_lt_nhds (j.bandEmbedding.mapBand t)).and_eventually
        (show ∀ᶠ z in 𝓝 (j.bandEmbedding.mapBand t), z ∈ range j.bandEmbedding.mapBand by
          rw [← open'.map]
          exact mem_map.mpr (Eventually.of_forall fun _ => mem_range_self _)) |>.exists
      refine lt_of_le_of_lt ?_ (show (j.bandEmbedding.mapBand u).val < _ from h')
      by_contra! hs
      have ha : k.a < (l.bandEmbedding.mapBand 0).val :=
        (show _ ∈ k.region from full ▸ mem_range_self 0).1
      obtain ⟨v, hv⟩ : j.bandEmbedding.mapBand u ∈ range l.bandEmbedding.mapBand := by
        rw [full]
        exact ⟨ha.trans (r.earlier h 0 u), hs⟩
      exact (r.earlier h v u).ne hv
    exact ⟨fun t => iff_of_false h.not_ge (gt t).not_gt, fun t => (gt t).ne'⟩

variable {r : CompatibleEmbeddings a B.b.boundaryData} {d : s.Pos → PhasedPoints h B.Y}

lemma Decomposition.covers (hr : B.Decomposition r s d) :
    r.covered = (B.cutCollar.cutLocus s)ᶜ := by
  ext x
  constructor
  · intro hx
    rintro ⟨⟨y, t⟩, ⟨i, hi⟩, rfl⟩
    change s.height i = t at hi
    subst t
    obtain ⟨k, z, hz⟩ := mem_iUnion.mp hx
    change (r.embeddings k).ambient.f z = B.b.region.slot (B.port.f y, s.height i) at hz
    have : z ∈ range (S k).slot := by_contradiction fun h =>
      (r.embeddings k).core h ⟨_, hz.symm⟩
    obtain ⟨⟨w, u⟩, rfl⟩ := this
    rw [Embedding.slot] at hz
    have e := B.b.region.inj hz
    let j : r.Fiber (B.port.f y) := ⟨k, w, (Prod.mk.inj e).1⟩
    have hu : j.bandEmbedding.mapBand u = s.height i := (Prod.mk.inj e).2
    obtain ⟨l, hl, -⟩ := hr.interval_boundary y i.castSucc
    exact (gapIndex_below hl j).2 u (by rw [hu, s.cutInterval_cast])
  · intro hx
    by_cases hx' : x ∈ range B.port.slot
    · obtain ⟨⟨y, t⟩, rfl⟩ := hx'
      obtain ⟨j, hj⟩ := (s.exists_mem_region t).mpr fun ht => hx ⟨(y, t), ht, rfl⟩
      obtain ⟨l, hl, -⟩ := hr.interval_boundary y j
      obtain ⟨u,rfl⟩ : t ∈ range l.bandEmbedding.mapBand := by rwa [hl]
      refine mem_iUnion.mpr ⟨l.i, (S l.i).slot (l.x, u), ?_⟩
      rw [Embedding.slot, l.eq]
      rfl
    exact hr.elsewhere hx'

variable [Finite ι]

/-- Centers do not separate t from x (center at x itself excepted). -/
def Nearby (g : ∀ i, Embedding (S i) B.b.region) (x t : Band) :=
  ∀ i y, ((g i).profile y).mapBand 0 ≠ x →
    (((g i).profile y).crossed t ↔ ((g i).profile y).mapBand 0 < x)

lemma eventually_nearby (g : ∀ i, Embedding (S i) B.b.region) (x : Band) :
    ∀ᶠ t in 𝓝 x, Nearby (B := B) g x t := by
  refine eventually_all.mpr fun i => ev_finite (g i).fin ?_ ?_
  · intro y
    rcases lt_trichotomy (((g i).profile y).mapBand 0) x with h|h|h
    · exact (eventually_gt_nhds h).mono fun _ ht _ => iff_of_true (.inl ht) h
    · exact .of_forall fun _ ne => (ne h).elim
    · exact (eventually_lt_nhds h).mono fun _ ht _ =>
        iff_of_false (fun e => ht.not_ge (BandEmbedding.lo _ e)) h.not_gt
  · intro t y z e
    rw [e]
    exact id

lemma Decomposition.field_near_level (hr : B.Decomposition r s d) (i : s.Pos)
    {t} (ht : Nearby (B := B) r.embeddings (s.height i) t) (y) :
    r.gapLabel (B.port.f y) t = send (B.port.localDiffeo y) (labelField (d i) y) := by
  obtain ⟨l, hl, h⟩ := hr.interval_boundary y i.castSucc
  refine r.gapLabel_eq ⟨some l, true, ?_, (h i rfl).symm⟩
  ext j
  have e := gapIndex_below hl j
  rw [s.cutInterval_cast] at e
  exact (ht _ _ fun k => e.2 0 (congrArg Subtype.val k)).trans (e.1 0).symm

lemma Decomposition.gaugePull_gapField_near_cut (hr : B.Decomposition r s d) (i : s.Pos)
    {t} (ht : Nearby (B := B) r.embeddings (s.height i) t) (y) :
    gaugePull B.cutCollar.collarDomain B.cutCollar.band 1 r.gapField (y, t) =
    gaugePull B.cutCollar.collarDomain Prod.fst 1 (boundaryOfBeads (d i)).field (y, t) := by
  have hf : SmoothAt (B.Y.prod openBand) (B.b.region.surface.prod openBand)
      (Prod.map B.port.f id) (y, t) := ((B.port.localDiffeo _).prod localDiffeoAt_id).smoothAt
  change gaugePull (B.Y.prod openBand) (B.b.region.slot ∘ Prod.map B.port.f id) 1 _ _ = _
  rw [← CutCollar.pullField_comp hf (B.b.region.localDiffeo _).smoothAt, look_apply]
  rw [look_apply r.gapField]
  rw [show Prod.map B.port.f id (y, t) = (B.port.f y, t) from rfl,
    CompatibleEmbeddings.gapField_slot, pullFiber_send, hr.field_near_level i ht]
  rw [extendConstant_eq_pullFiber]
  refine (pullFiber_comp hf smoothAt_fst (send (B.port.localDiffeo y) (labelField (d i) y))).trans
    ?_
  refine ((pullFiber_comp (A := B.Y.prod openBand) (x := (y, t)) smoothAt_fst
        (B.port.localDiffeo _).smoothAt
    (send (B.port.localDiffeo y) (labelField (d i) y))).symm).trans ?_
  rw [pullFiber_send]
  rfl

variable {P : Topology.Prism}

lemma step_tail {W : CollaredRegion} {a : P → BoundaryData h W} (ha : PiecewiseData a) :
    UniformEnds (fun p => (a p).background) (fun p => W.baseline (a p).sideLabels) :=
  UniformEnds.of_pull (ha.mono fun _ hs ρ hρ =>
    ⟨(hs ρ hρ).small.mono fun _ h p => h p.val p.prop,
     (hs ρ hρ).collar.mono fun _ h p => h p.val p.prop⟩)

lemma uniformEnds_gapField {W : CollaredRegion} {a : P → ∀ i, BoundaryData h (S i)} {b : BoundaryData h W}
    (r : (p : P) → CompatibleEmbeddings (a p) b)
    (ha : ∀ i, PiecewiseData (fun p => a p i))
    (fixed : ∀ p q, (r p).embeddings = (r q).embeddings) :
    UniformEnds (fun _ => b.background) (fun p => (r p).gapField) := by
  apply UniformEnds.of_pull
  refine (eventually_all.mpr ha).mono fun s hs ρ hρ => ?_
  let f := s.i ∘ ρ
  have hw : SmoothPlacements (vec P.E) s.v (fun x => r (f x)) := by
    refine ⟨fun i => hs i ρ hρ, .const _, fun i => ?_⟩
    erw [show (fun x => (r (f x)).embeddings i) = (fun _ => (r P.point).embeddings i) from
        funext fun _ => congrFun (fixed _ _) i]
    exact SmoothEmbedding.const _
  exact ((step_tail (P := P) (.const b)).pre (fun x : s.v => f x)).mono
    ((hw.outer s.cell.compact).mono fun _ h x => h x.val x.prop)

lemma cut (B : CutPort h) (l : LabeledScale (B.cutCollar.LabelFamily P))
    {a : P → ∀ i, BoundaryData h (S i)}
    (r : (p : P) → CompatibleEmbeddings (a p) B.b.boundaryData)
    (ha : ∀ i, PiecewiseData (fun p => a p i))
    (fixed : ∀ p q, (r p).embeddings = (r q).embeddings)
    (lists : ∀ p, B.Decomposition (r p) l.cutScale (fun i => (l.label i).pointLabel p)) :
    B.cutCollar.Cut l (fun p => (r p).op) where
  fixed p q i := congrArg Embedding.ambient (congrFun (fixed p q) i)
  cover p := (lists p).covers
  plain _ _ := rfl
  gauge _ _ := rfl
  realization := by
    refine ⟨_, uniformEnds_gapField r ha fixed, fun i => ?_, fun i => ?_, ?_⟩
    · refine (step_tail (ha i)).mono (.of_forall ?_)
      intro x p
      rw [look_apply, CompatibleEmbeddings.op_e, CompatibleEmbeddings.gapField_in, pullFiber_send]
    · refine (eventually_nearby (B := B) (r P.point).embeddings (l.cutScale.height i)).mono fun t ht
        p =>
        (lists p).gaugePull_gapField_near_cut i ?_
      rw [fixed p P.point]; exact ht
    · intro p a x hx
      refine (r p).actOnField_of_not_covered (fun i => (a i).field) ?_
      rw [(lists p).covers]
      exact not_not.mpr hx

end CutPort

end

end OAI.Geometry.Skein.CollaredCut

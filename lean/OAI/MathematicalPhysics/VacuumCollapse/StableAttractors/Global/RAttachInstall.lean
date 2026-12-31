module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRContinuation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityLands
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCauchy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueOpen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTIso
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI

/-!
# Installing attachments at a Cauchy horizon

Gluing and causality. Applications
(`Attach.Far` and `Different`).

Key results are `attachOne` and (for many attachments) `Deck.install`
with the conclusions in `Deck.Installed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false
@[expose] public section
noncomputable section

/-!
## Patches to be glued at a horizon

The input patch data given a bridge (one-sided geometry) are:
* An `Attachment`: a chart domain with depth `d` and a link to the bridge.
* Some metric on it satisfying `Sound`: in particular the link identifies
  its `pre` part (`d≤0`) with part of the bridge up to and including
  some `portion` of the bridge edge.
* `Trimmed` for connectivity and causal convexity.

We keep the metric separate since the same attachment can serve
in different continuations, with metrics differing past the horizon.
-/

section

open Set Filter Topology

variable {S : ST}

/-- A patch identified on its pre portion with the bridge. -/
structure Attachment (B : Bridge S) where
  W : Set (X 4)
  d : X 4 → ℝ
  link : X 4 → B.world

namespace Attachment

variable {B : Bridge S} (A : Attachment B)

def pre := {x ∈ A.W | A.d x ≤ 0}
def neg := {x ∈ A.W | A.d x < 0}
def front := {x ∈ A.W | A.d x = 0}

def portion : Set B.world := A.link '' A.front

/-- Basic requirements for the metric on this patch. -/
structure Region (G : X 4 → Mat 4) : Prop where
  openW : IsOpen A.W
  reg : COn 40 G A.W
  temporal : ∀ x ∈ A.W, Temporal (G x)
  depth : COn 2 A.d A.W
  null : ∀ x ∈ A.front,
    Lightlike (G x) dtCov (-(G x).inv.mv (fun i => pd i A.d x))

structure Sound (G : X 4 → Mat 4) (Λ : ℝ) (J : ℕ) : Prop extends A.Region G where
  vacuum : ∀ x ∈ A.W, ric G x = Λ • G x
  level : (ST.coord A.W G).Level J
  piece : (ST.coord A.pre G).OpenPiece B.world 40 A.link
  edge : ∀ x ∈ A.pre, A.link x ∈ B.edge ↔ A.d x = 0

/-- Additional requirements to guarantee connectedness, proper extension
and strong causality. -/
structure Trimmed : Prop where
  meets : A.front.Nonempty
  connects : ∀ x ∈ A.W, ∃ s ⊆ A.W, x ∈ s ∧ IsPreconnected s ∧ (s ∩ A.neg).Nonempty
  convex : B.world.CausalConvex (A.link '' A.neg)

/-- Properties of the embedding of the patch into a continuation. -/
structure Realized (G : X 4 → Mat 4) (base : Set S)
    (e : Continuation S) (place : X 4 → e.T) : Prop where
  piece : (ST.coord A.W G).OpenPiece e.T 40 place
  agree : EqOn place (e.incl ∘ B.into ∘ A.link) A.neg
  old : ∀ x ∈ A.W, place x ∈ e.old ↔ A.d x < 0
  horizon : ∀ x ∈ A.W, place x ∈ e.horizon base ↔ A.d x = 0

end Attachment

end

/-!
## Install attachments by open gluing

Here we handle Hausdorff, manifold, connectivity, and regularity
assertions. Causality in the next step.
-/

section
open Filter Set Topology

variable {S : ST} {ι : Type}

theorem lower1 {T : ST} (h : T.Regular 40) : T.Regular 1 := h.of_le (by decide)

theorem coordRegular {W : Set (X 4)} {G : X 4 → Mat 4}
    (ww : Thick W) (reg : COn 40 G W) (time : ∀ x ∈ W, Temporal (G x)) :
    (ST.coord W G).Regular 40 :=
  ST.regular_coord_of_near ww reg.cNear time continuousOn_const

/-! ### A gluing pattern

Spokes attached to the center S. We verify the compatibility hypothesis
for the general open gluing theorem. -/

namespace Star

/-- A spacetime with an open part to be identified with an open part of S. -/
structure Spoke (S : ST) where
  M : ST
  U : Set M
  f : M → S

abbrev center (S : ST) : Spoke S := ⟨S, S.pts, id⟩

namespace Spoke

structure Good (P : Spoke S) : Prop where
  reg : P.M.Regular 40
  relOpen : RelOpen P.M.pts P.U
  piece : ∀ x ∈ P.U, P.M.OpenPieceAt S 40 P.f x
  inj : InjOn P.f P.U

/-- Separation (will require this for all ordered pairs of distinct spokes):
no net of common points converges on both sides with the first limit outside
the gluing region. In particular points can't split as they approach an edge. -/
def Apart (P Q : Spoke S) : Prop :=
  ∀ ⦃α : Type⦄ ⦃l : Filter α⦄ [NeBot l] ⦃x y a b⦄, x ∈ P.M.pts → y ∈ Q.M.pts →
    Tendsto a l (𝓝[P.U] x) → Tendsto b l (𝓝[Q.U] y) → P.f ∘ a =ᶠ[l] Q.f ∘ b → x ∈ P.U

namespace Good

variable {P Q : Spoke S} {x : P.M}

theorem maps (h : P.Good) (hx : x ∈ P.U) : P.f x ∈ S.pts :=
  (h.piece _ hx).reg.mem_pts (h.relOpen.mem hx)

variable {α : Type} {l : Filter α} [NeBot l]
    {a : α → P.M}

omit [NeBot l] in
theorem tends (h : P.Good) (ha : Tendsto a l (𝓝[P.U] x)) (hx : x ∈ P.U) :
    Tendsto (P.f ∘ a) l (𝓝 (P.f x)) :=
  (h.piece _ hx).reg.cont.tendsto.comp (ha.mono_right <| nhdsWithin_mono _ h.relOpen.subset)

theorem pair_limit (h : P.Good) (k : Q.Good) (d : P.Apart Q) (d' : Q.Apart P)
    {b : α → Q.M} {y : Q.M}
    (hx : x ∈ P.M.pts) (hy : y ∈ Q.M.pts)
    (ha : Tendsto a l (𝓝[P.U] x)) (hb : Tendsto b l (𝓝[Q.U] y))
    (he : P.f ∘ a =ᶠ[l] Q.f ∘ b) :
    x ∈ P.U ∧ y ∈ Q.U ∧ P.f x = Q.f y := by
  have px := d hx hy ha hb he
  have qy := d' hy hx hb ha he.symm
  exact ⟨px, qy, tendsto_nhds_unique_of_eventuallyEq (h.tends ha px) (k.tends hb qy) he⟩

end Good
end Spoke

/-- Gluing equivalence. Points in identified openings are glued precisely if
identified with the same point in S; otherwise identity only. -/
inductive R (P : ι → Spoke S) : (i j : ι) → (P i).M → (P j).M → Prop
  | refl {i x} (hx : x ∈ (P i).M.pts) : R P i i x x
  | both {i j x y} (hx : x ∈ (P i).U) (hy : y ∈ (P j).U)
      (he : (P i).f x = (P j).f y) : R P i j x y

variable {P : ι → Spoke S}
section
variable {i j : ι} {x : (P i).M} {y : (P j).M}

theorem R.diag {z} (g : (P i).Good) (h : R P i i x z) : x = z := by
  cases h with
  | refl => rfl
  | both hx hz he => exact g.inj hx hz he

theorem R.parts (n : i ≠ j) (h : R P i j x y) :
    x ∈ (P i).U ∧ y ∈ (P j).U ∧ (P i).f x = (P j).f y := by
  cases h with
  | refl => exact (n rfl).elim
  | both hx hy he => exact ⟨hx, hy, he⟩

end

private theorem compatible (hs : S.Regular 40) (g : ∀ i, (P i).Good)
    (d : Pairwise fun i j => (P i).Apart (P j)) :
    ST.Compatible (fun i => (P i).M) 40 (R P) where
  mem := by
    rintro i j x y (⟨hx⟩ | ⟨hx, -, -⟩)
    · exact hx
    · exact (g i).relOpen.mem hx
  refl _ _ := R.refl
  diag _ _ _ := R.diag (g _)
  symm := by
    rintro i j x y (⟨hx⟩ | ⟨hx, hy, he⟩)
    · exact R.refl hx
    · exact R.both hy hx he.symm
  trans := by
    rintro i j k x y z (⟨hx⟩ | ⟨hx, hy, he⟩)
    · exact id
    rintro (⟨-⟩ | ⟨-, hz, hf⟩)
    · exact R.both hx hy he
    · exact R.both hx hz (he.trans hf)
  closed := by
    intro i j x y hx hy h
    let l := 𝓝[{p | R P i j p.1 p.2}] (x, y)
    have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp h
    have a : Tendsto Prod.fst l (𝓝 x) := continuous_fst.continuousAt.continuousWithinAt
    have b : Tendsto Prod.snd l (𝓝 y) := continuous_snd.continuousAt.continuousWithinAt
    have ev : ∀ᶠ p in l, R P i j p.1 p.2 := self_mem_nhdsWithin
    by_cases n : i = j
    · subst j
      have e : x = y :=
        tendsto_nhds_unique_of_eventuallyEq a b (ev.mono fun _ hp => hp.diag (g i))
      subst y
      exact R.refl hx
    obtain ⟨px, qy, e⟩ := (g i).pair_limit (g j) (d n) (d (Ne.symm n)) hx hy
      (tendsto_nhdsWithin_iff.mpr ⟨a, ev.mono fun _ h => (h.parts n).1⟩)
      (tendsto_nhdsWithin_iff.mpr ⟨b, ev.mono fun _ h => (h.parts n).2.1⟩)
      (ev.mono fun _ h => (h.parts n).2.2)
    exact R.both px qy e
  germ := by
    have b : (1 : ℕ∞) ≤ 40 := by decide
    rintro i k x y (⟨hx⟩ | ⟨hx, hy, he⟩)
    · exact ⟨id, ((g i).reg.openPiece_id b).openPieceAt hx,
        eventually_mem_nhdsWithin.mono fun _ h => R.refl h⟩
    have a := (g i).piece _ hx
    have m := (g k).relOpen.mem hy
    obtain ⟨φ, h, left, right⟩ := ((g k).piece _ hy).exists_inverse (g k).reg hs b m
    have ev : ∀ᶠ p in 𝓝[S.pts] ((P k).f y), φ p ∈ (P k).U := by
      have eq : φ ((P k).f y) = y := left.self_of_nhdsWithin m
      exact h.reg.tendsto ((g k).relOpen.nhds (eq.symm ▸ hy))
    rw [← he] at h right ev
    refine ⟨_, h.comp a (g i).reg hs (g k).reg b ((g i).relOpen.mem hx), ?_⟩
    filter_upwards [(g i).relOpen.nhds hx, a.reg.tendsto.eventually ev,
      a.reg.tendsto.eventually right] with p hp pq eq
    exact R.both hp pq eq.symm

end Star

namespace Attachment

variable {B B' : Bridge S} {A : Attachment B} {A' : Attachment B'} {G : X 4 → Mat 4}
  {base : Set S} {Λ : ℝ} {J : ℕ} {x : X 4}

/-- Map from the negative part into S. -/
def back (A : Attachment B) : X 4 → S := B.into ∘ A.link

abbrev spoke (A : Attachment B) (G : X 4 → Mat 4) : Star.Spoke S :=
  ⟨ST.coord A.W G, A.neg, A.back⟩

theorem neg_pre (A : Attachment B) : A.neg ⊆ A.pre :=
  fun _ h => ⟨h.1, h.2.le⟩

theorem front_pre (A : Attachment B) : A.front ⊆ A.pre :=
  fun _ h => ⟨h.1, h.2.le⟩

namespace Region

variable (h : A.Region G)
include h

theorem openNeg : IsOpen A.neg := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  exact inter_mem (h.openW.mem_nhds hx.1)
    ((h.depth _ hx.1).continuousAt (Iio_mem_nhds hx.2))

theorem pre_of_closure (hx : x ∈ A.W) (hc : x ∈ closure A.neg) : x ∈ A.pre := by
  have he : A.d x ∈ closure (Iio 0) :=
    closure_mono (image_subset_iff.mpr fun _ hz => hz.2)
      (mem_closure_image (h.depth _ hx).continuousAt hc)
  rw [closure_Iio] at he
  exact ⟨hx, he⟩

theorem front_of_closure (hx : x ∈ A.W \ A.neg) (hc : x ∈ closure A.neg) :
    x ∈ A.front :=
  ⟨hx.1, (h.pre_of_closure hx.1 hc).2.antisymm (le_of_not_gt fun hn => hx.2 ⟨hx.1, hn⟩)⟩

theorem closure_front (hx : x ∈ A.front) : x ∈ closure A.neg := by
  by_contra hc
  have hm : IsLocalMin A.d x := by
    filter_upwards [h.openW.mem_nhds hx.1, isClosed_closure.isOpen_compl.mem_nhds hc]
      with y hy hn
    rw [hx.2]
    exact le_of_not_gt fun he => hn (subset_closure ⟨hy, he⟩)
  have hd : fderiv ℝ A.d x = 0 := hm.fderiv_eq_zero
  have e : (G x).inv.mv (fun i => pd i A.d x) = 0 := by
    ext i
    simp [Mat.mv, pd, hd]
  have ht := (h.null _ hx).2
  rw [e, neg_zero, dotProduct_zero] at ht
  exact lt_irrefl _ ht

theorem thick : Thick A.pre := by
  have c : A.neg ⊆ interior A.pre := interior_maximal A.neg_pre h.openNeg
  intro x hx
  rcases hx.2.lt_or_eq with hl | he
  · exact subset_closure (c ⟨hx.1, hl⟩)
  · exact closure_mono c (h.closure_front ⟨hx.1, he⟩)

theorem regular : (ST.coord A.W G).Regular 40 :=
  coordRegular (thick_of_isOpen h.openW) h.reg h.temporal

theorem metric {k : ℕ∞} (hk : k ≤ 40) (x) (hx : x ∈ A.W) : MetricAt k G x := by
  refine ⟨(h.reg x hx).of_le (WithTop.coe_le_coe.mpr hk), ?_, h.regular.det hx⟩
  filter_upwards [h.openW.mem_nhds hx] with y hy
  exact (h.regular.isMetric hy).symm

theorem preReg : (ST.coord A.pre G).Regular 40 :=
  coordRegular h.thick (fun _ p => h.reg _ p.1) (fun _ p => h.temporal _ p.1)

theorem prePiece : (ST.coord A.pre G).Piece (ST.coord A.W G) 40 id :=
  ST.pieceCoordIncl h.thick (thick_of_isOpen h.openW) (fun _ p => p.1)

end Region

namespace Sound

variable (h : A.Sound G Λ J)
include h

theorem inside (hx : x ∈ A.neg) : A.link x ∈ B.inside :=
  ⟨h.piece.reg.maps (A.neg_pre hx), fun he => hx.2.ne ((h.edge _ (A.neg_pre hx)).mp he)⟩

theorem at_edge (hx : x ∈ A.front) : A.link x ∈ B.edge :=
  (h.edge _ (A.front_pre hx)).mpr hx.2

theorem region (hx : x ∈ A.neg) : A.back x ∈ B.region :=
  ⟨_, h.inside hx, rfl⟩

section
variable {α : Type} {l : Filter α} {a : α → X 4}

private theorem pre_tendsto [NeBot l] (hx : x ∈ A.W) (ha : Tendsto a l (𝓝[A.neg] x)) :
    x ∈ A.pre :=
  h.pre_of_closure hx (mem_closure_iff_nhdsWithin_neBot.mpr ha.neBot)

theorem link_tendsto (hx : x ∈ A.pre) (ha : Tendsto a l (𝓝[A.neg] x)) :
    Tendsto (A.link ∘ a) l (𝓝[B.inside] (A.link x)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(h.piece.reg.cont _ hx).tendsto.comp (ha.mono_right (nhdsWithin_mono _ A.neg_pre)),
      (ha.eventually eventually_mem_nhdsWithin).mono fun _ hz => h.inside hz⟩
end

/-- Separation from the center: a limit outside the negative part
would have to be at the edge. But then there can be no limit on the center side. -/
theorem apart_center (p : B.Portal base Λ J) :
    (A.spoke G).Apart (Star.center S) := by
  intro α l _ x y a b hx hy ha hb he
  have m := h.pre_tendsto hx ha
  refine ⟨hx, m.2.lt_of_ne fun e => ?_⟩
  obtain ⟨V, hv, hexc⟩ := p.away _ (h.at_edge ⟨hx, e⟩) y hy
  have hb' : ∀ᶠ t in l, b t ∈ V := hb (mem_nhdsWithin_of_mem_nhds hv)
  obtain ⟨t, eq, vt, nt⟩ := (he.and (hb'.and ((h.link_tendsto m ha).eventually hexc))).exists
  exact nt (show A.back (a t) ∈ V from (show A.back (a t) = b t from eq).symm ▸ vt)

variable {G' : X 4 → Mat 4}

/-- Separation at different sites: no common points. -/
theorem separate_sites (k : A'.Sound G' Λ J) (d : Disjoint B.region B'.region) :
    (A.spoke G).Apart (A'.spoke G') := by
  intro α l _ x y a b hx hy ha hb he
  obtain ⟨t, e, at', bt⟩ := (he.and ((ha.eventually eventually_mem_nhdsWithin).and
    (hb.eventually eventually_mem_nhdsWithin))).exists
  change A.back (a t) = A'.back (b t) at e
  exact (Set.disjoint_left.mp d (h.region at') (e.symm ▸ k.region bt)).elim

/-- Separation at the same site: in the bridge the limits would have to
coincide, but the edge portions are disjoint. -/
theorem separate_portions {A' : Attachment B}
    (k : A'.Sound G' Λ J) (w : B.Window base Λ J)
    (d : Disjoint A.portion A'.portion) :
    (A.spoke G).Apart (A'.spoke G') := by
  intro α l _ x y a b hx hy ha hb he
  have m := h.pre_tendsto hx ha
  have n := k.pre_tendsto hy hb
  have eq : A.link x = A'.link y := by
    have u := h.link_tendsto m ha
    have v := k.link_tendsto n hb
    apply tendsto_nhds_unique_of_eventuallyEq (u.mono_right nhdsWithin_le_nhds)
      (v.mono_right nhdsWithin_le_nhds)
    filter_upwards [he, u.eventually eventually_mem_nhdsWithin,
      v.eventually eventually_mem_nhdsWithin] with t et ht kt
    exact w.isoEmb.emb.inj ht kt et
  refine ⟨hx, m.2.lt_of_ne fun e => ?_⟩
  have f : A'.d y = 0 := (k.edge _ n).mp (eq ▸ h.at_edge ⟨hx, e⟩)
  exact Set.disjoint_left.mp d ⟨_, ⟨hx, e⟩, eq⟩ ⟨_, ⟨hy, f⟩, rfl⟩

private theorem backAt (hs : S.Regular 40) (w : B.Window base Λ J)
    (hx : x ∈ A.neg) : (ST.coord A.W G).OpenPieceAt S 40 A.back x := by
  have b : (1 : ℕ∞) ≤ 40 := by decide
  have px := A.neg_pre hx
  have ix := h.inside hx
  have l : (ST.coord A.W G).OpenPieceAt (ST.coord A.pre G) 40 id x := by
    have i : (ST.coord A.pre G).Interior x :=
      Atlas.interior_euclid.mpr (interior_maximal A.neg_pre h.openNeg hx)
    have e := (h.prePiece.pieceAt px).openPieceAt h.preReg h.regular b i
    exact e.inverse h.preReg h.regular b px (i := id) EventuallyEq.rfl
  have m : B.world.OpenPieceAt B.pre 40 id (A.link x) := by
    have o := w.panel.offEdge
    have t : B.world.ThickSub B.edgeᶜ := fun _ i =>
      subset_closure ⟨i.1, mem_of_superset (o.nhds i) (fun _ n => n.2)⟩
    have e : B.pre.OpenPieceAt B.world 40 id (A.link x) :=
      (w.reg.piece_incl b t).openPieceAt_of_image ix (by rw [image_id]; exact o.nhds ix)
    exact e.inverse w.preReg w.reg b ix (i := id) EventuallyEq.rfl
  have n := (h.piece.openPieceAt px).comp l h.regular h.preReg w.reg b hx.1
  have k := m.comp n h.regular w.reg w.preReg b hx.1
  have piece := (w.piece.pieceAt ix).comp k.toPieceAt h.regular w.preReg hs b hx.1
  exact piece.openPieceAt h.regular hs b
    ((Atlas.open_euclid h.openW).interior h.regular.good hx.1)

theorem good (hs : S.Regular 40) (b : B.Window base Λ J) :
    (A.spoke G).Good where
  reg := h.regular
  relOpen := relOpen_of_open h.openNeg (fun _ hn => hn.1)
  piece _ := h.backAt hs b
  inj := fun _ hx _ hy e => h.piece.emb.inj (A.neg_pre hx) (A.neg_pre hy)
    (b.isoEmb.emb.inj (h.inside hx) (h.inside hy) e)

end Sound

end Attachment

/-- Entire family of attachments to be installed. -/
structure Deck (S : ST) (base : Set S) (Λ : ℝ) (J : ℕ) (ι : Type) where
  stage : S.Stage base Λ J
  B : ι → Bridge S
  A : ∀ i, Attachment (B i)
  G : ι → X 4 → Mat 4
  portal (i : ι) : (B i).Portal base Λ J
  sound (i : ι) : (A i).Sound (G i) Λ J
  trimmed (i : ι) : (A i).Trimmed
  sep : Pairwise fun i j => ((A i).spoke (G i)).Apart ((A j).spoke (G j))

namespace Deck

variable {base : Set S} {Λ : ℝ} {J : ℕ} (D : Deck S base Λ J ι)

abbrev chart (i : ι) := ST.coord (D.A i).W (D.G i)

/-- Result of the gluing. -/
structure Installed (e : Continuation S) (f : ι → X 4 → e.T) : Prop where
  reg : e.T.Regular 40
  open_ : e.T.Open
  sc : e.T.SC
  incl : S.OpenPiece e.T 40 e.incl
  place (i : ι) : (D.chart i).OpenPiece e.T 40 (f i)
  cover : ∀ p ∈ e.T.pts, p ∉ e.old → ∃! i, p ∈ f i '' (D.A i).W
  agree (i : ι) : EqOn (f i) (e.incl ∘ (D.A i).back) (D.A i).neg
  old (i : ι) : ∀ ⦃x⦄, x ∈ (D.A i).W → (f i x ∈ e.old ↔ (D.A i).d x < 0)

private abbrev spokes : Option ι → Star.Spoke S :=
  fun i => i.elim (Star.center S) fun j => (D.A j).spoke (D.G j)

theorem install [Countable ι] : ∃ e f, D.Installed e f := by
  have good (i) : (D.spokes i).Good := by
    cases i with
    | none =>
      exact ⟨D.stage.regular, relOpen_self,
        fun _ => (D.stage.regular.openPiece_id (by decide)).openPieceAt, injOn_id _⟩
    | some i => exact (D.sound i).good D.stage.regular (D.portal i).toWindow
  have apart : Pairwise fun i j => (D.spokes i).Apart (D.spokes j) := by
    rintro (_ | i)
    · exact fun _ _ _ _ _ _ _ _ _ hx _ _ _ _ => hx
    rintro (_ | j) n
    · exact (D.sound i).apart_center (D.portal i)
    exact D.sep (fun e => n (congrArg some e))
  obtain ⟨T, F, h⟩ := ST.glue (by decide) (fun i => (good i).reg)
    (Star.compatible D.stage.regular good apart)
  let e : Continuation S := ⟨T, F none⟩
  have agree (i) (x) (hx : x ∈ (D.A i).neg) :
      F (some i) x = e.incl ((D.A i).back x) :=
    (h.eq (i := some i) (j := none) hx.1 ((good (some i)).maps hx)).mpr
      (.both hx ((good (some i)).maps hx) rfl)
  have old (i) (x) (hx : x ∈ (D.A i).neg) : F (some i) x ∈ e.old :=
    ⟨_, (good (some i)).maps hx, (agree i x hx).symm⟩
  refine ⟨e, fun i => F (some i), h.regular, h.open_ ?_, h.sc inferInstance ?_,
    h.piece none, fun i => h.piece (some i), ?_, fun i x => agree i x, ?_⟩
  · rintro (_ | i)
    · exact D.stage.open_
    · exact Atlas.open_euclid (D.sound i).openW
  · rintro (_ | i)
    · exact D.stage.sc
    · exact inferInstanceAs (SecondCountableTopology (D.A i).W)
  · intro p hp hn
    obtain ⟨_ | i, hi⟩ := h.cover _ hp
    · exact (hn hi).elim
    refine ⟨i, hi, ?_⟩
    rintro j ⟨y, hy, rfl⟩
    obtain ⟨x, hx, eq⟩ := hi
    by_contra n
    have r := (h.eq (i := some j) (j := some i) hy hx).mp eq.symm
    exact hn (old _ _ (r.parts fun e => n (Option.some.inj e)).1)
  · intro i x hx
    refine ⟨?_, fun hn => old i x ⟨hx, hn⟩⟩
    rintro ⟨y, hy, eq⟩
    exact (((h.eq (i := some i) (j := none) hx hy).mp eq.symm).parts (by simp)).1.2

namespace Installed

variable {D} {e : Continuation S} {f : ι → X 4 → e.T}
    (h : D.Installed e f)

include h

theorem connected : IsConnected e.T.pts := by
  have c : IsConnected e.old := D.stage.connected.image _ h.incl.reg.cont
  obtain ⟨p, hp⟩ := c.nonempty
  refine ⟨⟨p, h.incl.relOpen.mem hp⟩, isPreconnected_of_forall p fun q hq => ?_⟩
  by_cases ho : q ∈ e.old
  · exact ⟨e.old, h.incl.relOpen.subset, hp, ho, c.isPreconnected⟩
  obtain ⟨i, ⟨x, hx, rfl⟩, -⟩ := h.cover q hq ho
  obtain ⟨s, hs, xs, cs, y, ys, ny⟩ := (D.trimmed i).connects x hx
  refine ⟨e.old ∪ f i '' s, union_subset h.incl.relOpen.subset
    ((image_mono hs).trans (h.place i).relOpen.subset),
    .inl hp, .inr ⟨_, xs, rfl⟩, ?_⟩
  exact IsPreconnected.union (f i y) ((h.old i (hs ys)).mpr ny.2) ⟨_, ys, rfl⟩
    c.isPreconnected (cs.image _ ((h.place i).reg.cont.mono hs))

theorem level (hJ : 200 ≤ J) : e.T.Level J := by
  refine ST.Level.of_cover (by exact_mod_cast (show 100 ≤ J by omega)) h.reg (fun p hp => ?_)
  by_cases ho : p ∈ e.old
  · obtain ⟨x, hx, rfl⟩ := ho
    exact (ST.levelAt_iff_of_isoAt D.stage.regular h.reg
      (D.stage.open_.interior D.stage.regular.good hx)
      (h.incl.pieceAt hx).toIsoAt).mp (D.stage.level.cover x hx)
  obtain ⟨i, ⟨x, hx, rfl⟩, -⟩ := h.cover p hp ho
  exact (ST.levelAt_iff_of_isoAt (D.sound i).regular h.reg
    ((Atlas.open_euclid (D.sound i).openW).interior (D.sound i).regular.good hx)
    ((h.place i).pieceAt hx).toIsoAt).mp ((D.sound i).level.cover _ hx)

theorem vacuum : e.T.Vacuum Λ := by
  intro p hp
  have le : (2 : ℕ∞) ≤ 40 := by decide
  by_cases ho : p ∈ e.old
  · obtain ⟨x, hx, rfl⟩ := ho
    exact ((h.incl.pieceAt hx).vacuum_iff (D.stage.regular.of_le le)
      (h.reg.of_le le) hx).mp (D.stage.vac x hx)
  obtain ⟨i, ⟨x, hx, rfl⟩, -⟩ := h.cover p hp ho
  have hr := (D.sound i).regular.of_le le
  refine (((h.place i).pieceAt hx).vacuum_iff hr (h.reg.of_le le) hx).mp ?_
  exact (hr.vacuum_coord ((D.sound i).metric le)).mpr (D.sound i).vacuum x hx

end Installed
end Deck
end

/-!
## Causality of attachment extensions and identification of the horizon
-/

section
open Filter Set Topology

variable {S : ST} {base : Set S} {ι : Type} {Λ : ℝ} {J : ℕ}

namespace Deck

variable (D : Deck S base Λ J ι)

theorem regChart (i) : (D.chart i).Regular 1 := lower1 (D.sound i).regular

theorem openChart (i) : (D.chart i).Open := Atlas.open_euclid (D.sound i).openW

abbrev pre (i) := ST.coord (D.A i).pre (D.G i)

theorem regPre (i) : (D.pre i).Regular 1 := lower1 (D.sound i).preReg

theorem regWorld (i) : (D.B i).world.Regular 1 := lower1 (D.portal i).reg

include D in theorem regBase : S.Regular 1 := lower1 D.stage.regular

theorem preChart (i) : (D.pre i).ConeEmb (D.chart i) id :=
  (D.sound i).prePiece.coneEmb (D.regPre i) (D.regChart i)

theorem link (i) : (D.pre i).ConeEmb (D.B i).world (D.A i).link :=
  (D.sound i).piece.coneEmb (D.regPre i) (D.regWorld i)

section Helpers

-- Relative closure in terms of frequency.

private theorem freq_iff {X : Type} [TopologicalSpace X] {s u : Set X}
    (sub : u ⊆ s) {p} :
    (∃ᶠ q in 𝓝[s] p, q ∈ u) ↔ p ∈ closure u := by
  rw [frequently_nhdsWithin_iff, mem_closure_iff_frequently]
  exact ⟨fun h => h.mono fun _ => And.left,
    fun h => h.mono fun _ h => ⟨h, sub h⟩⟩

-- Last entry into U, then a short causal step just within U.

private theorem entry {p q : S} {U : Set S} (ho : RelOpen S.pts U)
    (hpq : S.Le p q) (hp : p ∉ U) (hq : q ∈ U) :
    ∃ r ∈ S.pts \ U, r ∈ closure U ∧ S.Le p r ∧ ∀ V ∈ 𝓝[S.pts] r,
      ∃ s ∈ U, S.LeIn (V ∩ insert r U) r s := by
  obtain ⟨x, hx, -, rfl, rfl⟩ := hpq
  obtain ⟨t, ht, hc, hc', hm⟩ := ST.last_entry hx.cont hx.maps hq
    (fun h => hp (h ⟨le_rfl, zero_le_one⟩))
  have hd := ho.relClosed_diff.2 ⟨hc, hx.maps ht⟩
  refine ⟨_, hd, hc', hx.le ht.1 (Icc_subset_Icc_right ht.2), fun V hV => ?_⟩
  have hl := ht.2.lt_of_ne (by rintro rfl; exact hd.2 hq)
  have hb : Icc (0:ℝ) 1 ∩ x ⁻¹' V ∈ 𝓝[≥] t :=
    (nhdsWithin_le_of_mem (mem_of_superset (Icc_mem_nhdsGE hl)
      (Icc_subset_Icc_left ht.1))) (inter_mem self_mem_nhdsWithin
        ((hx.cont _ ht).tendsto_nhdsWithin hx.maps hV))
  obtain ⟨a, ha, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hb
  refine ⟨x a, hm ⟨ha, (hsub ⟨ha.le, le_rfl⟩).1.2⟩, hx.leIn ha.le (hsub.trans inter_subset_left) ?_⟩
  intro b hba
  refine ⟨(hsub hba).2, ?_⟩
  rcases hba.1.eq_or_lt with rfl | hlt
  · exact mem_insert _ _
  · exact Or.inr (hm ⟨hlt, (hsub hba).1.2⟩)

variable {T : ST} {i : S → T} {p q : S}
    (hs : S.Regular 1) (ht : T.Regular 1) (hi : S.OpenPiece T 40 i)

include hs ht hi

private theorem lift_le (c : T.CausalConvex (i '' S.pts))
    (hp : p ∈ S.pts) (hq : q ∈ S.pts) (hpq : T.Le (i p) (i q)) :
    S.Le p q :=
  ((hi.coneEmb hs ht).leIn hs ht Subset.rfl hp hq).mp
    (c.leIn ⟨_, hp, rfl⟩ ⟨_, hq, rfl⟩ hpq)

private theorem strong_at (c : T.CausalConvex (i '' S.pts)) (strong : S.Strong)
    (hp : p ∈ S.pts) {U} (hU : U ∈ 𝓝[T.pts] (i p)) :
    ∃ V ∈ 𝓝[T.pts] (i p),
      ∀ ⦃x y z⦄, x ∈ V → z ∈ V → T.Le x y → T.Le y z → y ∈ U := by
  rw [← (hi.openPieceAt hp).map_nhdsWithin] at hU ⊢
  obtain ⟨v, hv, d⟩ := strong p hp (i ⁻¹' U) hU
  refine ⟨i '' (v ∩ S.pts), image_mem_map (inter_mem hv self_mem_nhdsWithin), ?_⟩
  rintro _ y _ ⟨x, ⟨hx, hx'⟩, rfl⟩ ⟨z, ⟨hz, hz'⟩, rfl⟩ hxy hyz
  obtain ⟨w, hw, rfl⟩ := c ⟨_, hx', rfl⟩ ⟨_, hz', rfl⟩ hxy hyz
  exact d hx hz (lift_le hs ht hi c hx' hw hxy) (lift_le hs ht hi c hw hz' hyz)

end Helpers

namespace Installed

variable {D} {e : Continuation S} {f : ι → X 4 → e.T}
    (h : D.Installed e f) {p q : e.T} {x y : X 4}

include h

theorem regular : e.T.Regular 1 := lower1 h.reg

theorem inclCone : S.ConeEmb e.T e.incl := h.incl.coneEmb D.regBase h.regular

theorem placeCone (i) : (D.chart i).ConeEmb e.T (f i) :=
  (h.place i).coneEmb (D.regChart i) h.regular

theorem old_open : RelOpen e.T.pts e.old := h.incl.relOpen

theorem front_of_closure {i} (hx : x ∈ (D.A i).W) (hn : f i x ∉ e.old)
    (hc : f i x ∈ closure e.old) : x ∈ (D.A i).front := by
  have ht := (freq_iff h.old_open.subset).mpr hc
  rw [← ((h.place i).openPieceAt hx).map_nhdsWithin, frequently_map] at ht
  refine (D.sound i).front_of_closure ⟨hx, fun m => hn ((h.old i hx).mpr m.2)⟩
    ((freq_iff (s := (D.A i).W) fun _ m => m.1).mp ?_)
  exact (ht.and_eventually eventually_mem_nhdsWithin).mono fun _ hz =>
    ⟨hz.2, (h.old i hz.2).mp hz.1⟩

private theorem transfer_le {i} (hx : x ∈ (D.A i).pre) (hy : y ∈ (D.A i).pre) :
    e.T.LeIn (f i '' (D.A i).pre) (f i x) (f i y) ↔
      (D.pre i).Le x y := by
  refine ((h.placeCone i).leIn (D.regChart i) h.regular (fun _ m => m.1) hx.1 hy.1).trans ?_
  have h' := (D.preChart i).leIn (D.regPre i) (D.regChart i)
    Subset.rfl hx hy
  rw [image_id] at h'
  exact h'

/-- No causal curve leaves the added part. -/
theorem past (hpq : e.T.Le p q) (hq : q ∈ e.old) : p ∈ e.old := by
  by_contra hn
  obtain ⟨r, hr, hc, -, step⟩ := entry h.old_open hpq hn hq
  obtain ⟨i, ⟨x, hx, rfl⟩, -⟩ := h.cover r hr.1 hr.2
  have hf := h.front_of_closure hx hr.2 hc
  have hpx := (D.A i).front_pre hf
  obtain ⟨s, hs, hxs⟩ := step _ ((h.place i).relOpen.nhds ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, rfl⟩ := hxs.right_mem.1
  have neg : y ∈ (D.A i).neg := ⟨hy, (h.old i hy).mp hs⟩
  have lift : (D.pre i).Le x y := by
    refine (h.transfer_le hpx ((D.A i).neg_pre neg)).mp (hxs.mono ?_)
    rintro z ⟨vz, e | m⟩
    · exact ⟨x, hpx, e.symm⟩
    · obtain ⟨w, hw, rfl⟩ := vz
      exact ⟨_, ⟨hw, ((h.old i hw).mp m).le⟩, rfl⟩
  have le := (D.link i).le (D.regPre i) (D.regWorld i) lift
  exact ((D.sound i).inside neg).2 ((D.portal i).edge_future le ((D.sound i).at_edge hf))

theorem convex_old : e.T.CausalConvex e.old :=
  fun _ _ _ _ hr _ le => h.past le hr

private theorem convex_old_part {U} (sub : U ⊆ S.pts) (c : S.CausalConvex U) :
    e.T.CausalConvex (e.incl '' U) := by
  rintro _ q _ ⟨p, hp, rfl⟩ ⟨r, hr, rfl⟩ hpq hqr
  obtain ⟨y, hy, rfl⟩ := h.past hqr ⟨_, sub hr, rfl⟩
  exact ⟨_, c hp hr (lift_le D.regBase h.regular h.incl h.convex_old (sub hp) hy hpq)
    (lift_le D.regBase h.regular h.incl h.convex_old hy (sub hr) hqr), rfl⟩

/-- Causal convexity in the bridge passed through S and the inclusion. -/
theorem convex_overlap (i) : e.T.CausalConvex (e.old ∩ f i '' (D.A i).W) := by
  have eq : e.old ∩ f i '' (D.A i).W = f i '' (D.A i).neg := by
    ext p
    constructor
    · rintro ⟨ho, x, hx, rfl⟩; exact ⟨_, ⟨hx, (h.old i hx).mp ho⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hn⟩, rfl⟩; exact ⟨(h.old i hx).mpr hn, _, hx, rfl⟩
  rw [eq, (h.agree i).image_eq, image_comp, Attachment.back, image_comp]
  have sub : (D.A i).link '' (D.A i).neg ⊆ (D.B i).inside :=
    image_subset_iff.mpr fun _ hx => (D.sound i).inside hx
  refine h.convex_old_part ((image_mono sub).trans (image_subset_iff.mpr
    (D.portal i).map.maps)) ((D.portal i).convex D.stage.regular sub (D.trimmed i).convex)

/-- Each glued chart stays causally convex. Any path into it from
outside passes through its old part. -/
theorem convex_place (i) : e.T.CausalConvex (f i '' (D.A i).W) := by
  intro p q r hp hr hpq hqr
  by_contra hn
  obtain ⟨z, hz, -, hqz, step⟩ := entry (h.place i).relOpen hqr hn hr
  have meet : ∃ s ∈ f i '' (D.A i).W, s ∈ e.old ∧ e.T.Le z s := by
    by_cases ho : z ∈ e.old
    · obtain ⟨s, hs, hzs⟩ := step _ (h.old_open.nhds ho)
      exact ⟨_, hs, hzs.right_mem.1, hzs.le⟩
    obtain ⟨j, hj, -⟩ := h.cover z hz.1 ho
    obtain ⟨s, hs, hzs⟩ := step _ ((h.place j).relOpen.nhds hj)
    refine ⟨_, hs, ?_, hzs.le⟩
    by_contra n
    have he : j = i := (h.cover s hzs.right n).unique hzs.right_mem.1 hs
    exact hz.2 (he ▸ hj)
  obtain ⟨s, hs, so, hzs⟩ := meet
  have hqs := hqz.trans hzs
  exact hn (h.convex_overlap i ⟨h.past (hpq.trans hqs) so, hp⟩ ⟨so, hs⟩ hpq hqs).2

theorem strong : e.T.Strong := by
  intro p hp U hu
  by_cases ho : p ∈ e.old
  · obtain ⟨q, hq, rfl⟩ := ho
    exact strong_at D.regBase h.regular h.incl h.convex_old
      (D.stage.cauchy.gh D.regBase D.stage.open_ D.stage.sc).strong hq hu
  obtain ⟨i, ⟨x, hx, rfl⟩, -⟩ := h.cover p hp ho
  exact strong_at (D.regChart i) h.regular (h.place i) (h.convex_place i)
    (ST.strong_of_tempo (D.regChart i) ((D.regChart i).gated (D.openChart i)).lc
      (fun _ => ST.tempoAt_time (D.regChart i))) hx hu

theorem acausal : e.T.Acausal (e.incl '' base) := by
  rintro _ q _ ⟨p, hp, rfl⟩ ⟨r, hr, rfl⟩ hpq hqr
  have su := D.stage.cauchy.sub
  obtain ⟨y, hy, rfl⟩ := h.past hqr ⟨_, su hr, rfl⟩
  exact congrArg _ (D.stage.cauchy.acausal hp hr
    (lift_le D.regBase h.regular h.incl h.convex_old (su hp) hy hpq)
    (lift_le D.regBase h.regular h.incl h.convex_old hy (su hr) hqr))

private theorem pred (hp : p ∈ e.T.pts \ e.old) :
    ∃ q ≠ p, q ∉ e.old ∧ e.T.Le q p := by
  by_cases hc : p ∈ closure e.old
  · obtain ⟨i, ⟨x, hx, rfl⟩, -⟩ := h.cover p hp.1 hp.2
    have a := D.sound i
    have hf := h.front_of_closure hx hp.2 hc
    have px := (D.A i).front_pre hf
    obtain ⟨_, hne, he, hle⟩ := (D.portal i).edge_pred (a.at_edge hf)
      (a.piece.relOpen.nhds ⟨x, px, rfl⟩)
    obtain ⟨y, py, rfl⟩ := hle.left_mem
    have hy := (a.edge _ py).mp he
    refine ⟨f i y, fun eq => hne (congrArg _ ((h.place i).emb.inj py.1 hx eq)),
      fun ho => ((h.old i py.1).mp ho).ne hy,
      ((h.transfer_le py px).mpr ?_).le⟩
    exact ((D.link i).leIn (D.regPre i) (D.regWorld i) Subset.rfl py px).mp hle
  have r : ∀ᶠ q in 𝓝[e.T.pts] p, q ∉ e.old :=
    not_frequently.mp (mt (freq_iff h.old_open.subset).mp hc)
  obtain ⟨q, hq, hn⟩ :=
    ((h.regular.freq_gt (h.open_.interior h.reg.good hp.1)).and_eventually r).exists
  exact ⟨q, fun he => h.strong.asymm h.regular hq
    (by rw [he]; exact ST.Le.refl hp.1), hn, hq.le h.regular⟩

/-- All new points have past endless curves on the new side. -/
private theorem dom_sub : e.T.DomPlus (e.incl '' base) ⊆ e.old := by
  have step : ∀ p ∈ e.T.pts \ e.old, ∃ q ≠ p, e.T.LeIn (e.T.pts \ e.old) q p := by
    intro p hp
    obtain ⟨q, hne, hq, hle⟩ := h.pred hp
    exact ⟨_, hne, hle.shrink fun _ hqr _ => ⟨hqr.right, mt (h.past hqr) hq⟩⟩
  rintro p ⟨hp, hd⟩
  by_contra hn
  obtain ⟨x, hx, hm, eq, bad⟩ := ST.exists_endless_of_pred h.regular
    (h.regular.gated h.open_).lc h.sc h.old_open.relClosed_diff step ⟨hp, hn⟩
  obtain ⟨t, ht, ht'⟩ := hd x hx eq bad
  exact (hm ht).2 (image_mono D.stage.cauchy.sub ht')

/-- Since the old side is a past set, data-future there stays in D⁺. -/
private theorem mem_dom {a} (ha : a ∈ S.J base) :
    e.incl a ∈ e.T.DomPlus (e.incl '' base) := by
  rw [← D.stage.cauchy.domPlus D.regBase D.stage.open_ D.stage.sc] at ha
  refine ⟨h.incl.reg.maps ha.1, fun x hx hx0 bad => ?_⟩
  have hm : MapsTo x (Iic 0) e.old :=
    fun _ ht => h.past (hx.le ht Icc_subset_Iic_self) ⟨a, ha.1, hx0.symm⟩
  obtain ⟨y, hy, equ⟩ := h.inclCone.lift D.regBase h.regular hx nonempty_Iic hm
  have hy0 : y 0 = a := h.incl.emb.inj (hy.maps self_mem_Iic) ha.1 ((equ self_mem_Iic).trans hx0)
  have ny : ¬ S.Ends y atBot := by
    rintro ⟨b, hb, t⟩
    have tw := tendsto_nhdsWithin_iff.mpr ⟨t, (eventually_le_atBot 0).mono fun _ ht => hy.maps ht⟩
    exact bad ⟨_, h.incl.reg.maps hb, ((h.incl.reg.cont b hb).tendsto.comp tw).congr'
      ((eventually_le_atBot 0).mono fun _ ht => equ ht)⟩
  obtain ⟨t, ht, hb⟩ := ha.2 y hy hy0 ny
  exact ⟨t, ht, _, hb, equ ht⟩

theorem mem_horizon {i} (hx : x ∈ (D.A i).front) :
    f i x ∈ e.horizon base := by
  have ht : ∀ y ∈ (D.A i).neg, f i y ∈ e.T.DomPlus (e.incl '' base) := by
    intro y hy
    rw [h.agree i hy]
    exact h.mem_dom ((D.portal i).above ((D.sound i).region hy))
  refine ⟨⟨(h.place i).reg.maps hx.1, ?_⟩, ?_⟩
  · exact (((h.place i).reg.cont _ hx.1).mono fun _ hn => hn.1).mem_closure
      ((D.sound i).closure_front hx) ht
  intro hc
  obtain ⟨q, hq, hlt⟩ := ST.mem_Chron_rev.mp hc
  have ho := h.past (hlt.le h.regular) (h.dom_sub hq)
  exact ((h.old i hx.1).mp ho).ne hx.2

/-- Horizon identification, using the two domain-of-dependence bounds. -/
theorem horizon : e.horizon base = (e.T.pts ∩ closure e.old) \ e.old := by
  ext p
  constructor
  · intro hp
    refine ⟨⟨hp.1.1, closure_mono h.dom_sub hp.1.2⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    obtain ⟨q, hq, hlt⟩ := D.stage.cauchy.exists_lt_J D.regBase D.stage.open_ D.stage.sc hx
    exact hp.2 (ST.mem_Chron_rev.mpr ⟨_, h.mem_dom hq, h.inclCone.lt D.regBase h.regular hlt⟩)
  · rintro ⟨⟨hp, hc⟩, hn⟩
    obtain ⟨i, ⟨x, hx, rfl⟩, -⟩ := h.cover _ hp hn
    exact h.mem_horizon (h.front_of_closure hx hn hc)

theorem realized (i) : (D.A i).Realized (D.G i) base e (f i) where
  piece := h.place i
  agree := h.agree i
  old _ hx := h.old i hx
  horizon x hx := by
    refine ⟨?_, fun he => h.mem_horizon ⟨hx, he⟩⟩
    rw [h.horizon]
    exact fun hh => (h.front_of_closure hx hh.2 hh.1.2).2

/-- Timelike influence through a glued front lifts. -/
theorem through (i) (hx : x ∈ (D.A i).front) {p}
    (lt : (D.B i).world.Lt p ((D.A i).link x)) :
    e.T.Lt (e.incl ((D.B i).into p)) (f i x) := by
  -- Take the last portion within the link neighborhood.
  have px := (D.A i).front_pre hx
  have o := (D.sound i).piece.relOpen
  obtain ⟨V, hv, d⟩ := (D.portal i).strong _ (lt.right) _ (o.nhds ⟨_, px, rfl⟩)
  obtain ⟨q, ⟨-, lp, lq⟩, qv⟩ := ((lt.split_right (D.regWorld i)).and_eventually hv).exists
  have short := lq.shrink (D.regWorld i)
    (fun _ le1 le2 => d qv (mem_of_mem_nhdsWithin lt.right hv) le1 le2)
  obtain ⟨z, pz, rfl⟩ := short.left_mem
  have zin : z ∈ (D.A i).neg :=
    ⟨pz.1, pz.2.lt_of_ne fun eq => (D.portal i).noLt ((D.sound i).at_edge ⟨pz.1, eq⟩) lq⟩
  have ep := h.inclCone.lt D.regBase h.regular
    ((D.portal i).lt D.stage.regular lp ((D.sound i).inside zin))
  have ep' : e.T.Lt (e.incl ((D.B i).into p)) (f i z) := by rw [h.agree i zin]; exact ep
  exact ep'.trans ((h.placeCone i).lt (D.regChart i) h.regular <|
    (D.preChart i).lt (D.regPre i) (D.regChart i) <|
    ((D.link i).ltIn (D.regPre i) (D.regWorld i) Subset.rfl pz px).mp short)

theorem future [Nonempty ι] :
    ∃ p ∈ e.old, ∃ q ∈ e.T.pts \ e.old, e.T.Lt p q := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨x, hx⟩ := (D.trimmed i).meets
  have hp := h.mem_horizon hx
  rw [h.horizon] at hp
  obtain ⟨q, hq⟩ := (h.regular.freq_lt (h.open_.interior h.reg.good hp.1.1)).exists
  have lt := hq.eventually_left h.regular (h.regular.gated h.open_)
  obtain ⟨p, ho, hl⟩ := (((freq_iff h.old_open.subset).mpr hp.1.2).and_eventually lt).exists
  exact ⟨_, ho, _, ⟨hq.right, mt (h.past (hq.le h.regular)) hp.2⟩, hl⟩

theorem closed : closure (e.incl '' base) ∩ e.T.pts ⊆ e.incl '' base := by
  rintro p ⟨hp, mp⟩
  have ca := D.stage.cauchy
  have sub : e.incl '' base ⊆ e.old := image_mono ca.sub
  have freq := (freq_iff (sub.trans h.old_open.subset)).mpr hp
  by_cases old : p ∈ e.old
  · obtain ⟨q, hq, rfl⟩ := old
    rw [← (h.incl.openPieceAt hq).map_nhdsWithin, frequently_map] at freq
    refine ⟨q, (ca.relClosed D.regBase D.stage.open_ D.stage.sc).2
      ⟨(freq_iff ca.sub).mp ?_, hq⟩, rfl⟩
    apply (freq.and_eventually eventually_mem_nhdsWithin).mono
    rintro z ⟨⟨_, hb, eq⟩, hz⟩
    exact h.incl.emb.inj (ca.sub hb) hz eq ▸ hb
  obtain ⟨i, ⟨x, hx, rfl⟩, -⟩ := h.cover _ mp old
  have fr := h.front_of_closure hx old (closure_mono sub hp)
  rw [← ((h.place i).openPieceAt hx).map_nhdsWithin, frequently_map] at freq
  -- Would then have points of the bridge foot approaching the edge.
  have A := D.sound i
  have B := D.portal i
  have pre := (D.A i).front_pre fr
  have edge := A.at_edge fr
  have fw := (A.piece.reg.mapAt pre).tendsto.eventually <|
    (B.panel.offFoot.nhds ⟨B.panel.edge_sub edge, disjoint_right.mp B.panel.disjoint edge⟩)
  rw [eventually_nhdsWithin_iff] at fw
  obtain ⟨y, ⟨inBase, hy⟩, off⟩ := ((freq.and_eventually
    eventually_mem_nhdsWithin).and_eventually (fw.filter_mono nhdsWithin_le_nhds)).exists
  have neg : y ∈ (D.A i).neg := ⟨hy, (h.old i hy).mp (sub inBase)⟩
  obtain ⟨z, hb, eq⟩ := inBase
  exfalso
  apply (off ((D.A i).neg_pre neg)).2
  have ins := A.inside neg
  apply (B.initial _ ins).mp
  have e : z = (D.B i).into _ :=
    h.incl.emb.inj (ca.sub hb) (B.map.maps ins) (eq.trans (h.agree i neg))
  exact e ▸ hb

theorem good [Nonempty ι] (hJ : 200 ≤ J) : e.Good base Λ J where
  regular := h.reg
  open_manifold := h.open_
  sc := h.sc
  connected := h.connected
  level := h.level hJ
  strong := h.strong
  vac := h.vacuum
  iso := h.incl.toIsoEmb
  open_image := h.old_open
  future := h.future
  acausal := h.acausal
  closed := h.closed
  horizon_eq := h.horizon
  null := by
    intro p hp
    rw [h.horizon] at hp
    obtain ⟨i, ⟨x, hx, rfl⟩, -⟩ := h.cover p hp.1.1 hp.2
    obtain ⟨c, cr, -, ci⟩ := ((h.place i).openPieceAt hx).exists_inverse (D.sound i).regular
      h.reg (by decide) hx
    have reg := D.regChart i
    refine ⟨(D.A i).d ∘ c, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      cr.toIsoAt.eventually h.regular reg hp.1.1, ci] with q hq iso eq
    have hw : c q ∈ (D.A i).W := iso.map.mem_pts hq
    have hd : (D.chart i).FuncAt 2 (D.A i).d (c q) :=
      (Atlas.funcAt_euclid hw).mpr ((D.sound i).depth.cNear _ hw)
    have ho := h.old i hw
    have hf := (h.realized i).horizon _ hw
    change f i (c q) = q at eq
    rw [eq] at ho hf
    refine ⟨hd.comp iso.map h.regular.good reg.good hq, ho, hf, ?_⟩
    intro he
    apply (iso.lightlike_iff h.regular reg hq).mp
    rw [Mat.mv_neg, iso.diff_grad h.regular reg hq (hd.of_le (by decide))]
    have eg : (D.chart i).grad (D.A i).d (c q) = fun j => pd j (D.A i).d (c q) := by
      funext j
      refine (Atlas.deriv_euclid (r := (D.A i).d) hw _).trans ?_
      rw [eDeriv_eq (thick_of_isOpen (D.sound i).openW) hw
        (((D.sound i).depth _ hw).of_le (by decide)) EventuallyEq.rfl]
      rfl
    rw [eg]
    exact (D.sound i).null _ ⟨hw, he⟩

end Installed
end Deck

end

/-!
## Attaching a single patch
-/

open Set

variable {S : ST} {base : Set S} {Λ : ℝ} {J : ℕ}
  {B : Bridge S} {A : Attachment B} {G : X 4 → Mat 4}

/-- Extend across the horizon using a given patch. -/
theorem attachOne (hJ : 200 ≤ J) (h : S.Stage base Λ J) (hB : B.Portal base Λ J)
    (hs : A.Sound G Λ J) (ht : A.Trimmed) :
    ∃ (e : Continuation S) (place : X 4 → e.T),
      e.Good base Λ J ∧
      A.Realized G base e place ∧
      e.old ∪ place '' A.W = e.T.pts ∧
      (∀ x ∈ A.front, ∀ y, B.world.Lt y (A.link x) →
        e.T.Lt (e.incl (B.into y)) (place x)) := by
  let D : Deck S base Λ J Unit :=
    ⟨h, fun _ => B, fun _ => A, fun _ => G, fun _ => hB, fun _ => hs, fun _ => ht,
      fun _ _ n => (n (Subsingleton.elim ..)).elim⟩
  obtain ⟨e, f, k⟩ := D.install
  refine ⟨e, f (), k.good hJ, k.realized (), ?_, fun _ hx _ => k.through () hx⟩
  refine Subset.antisymm (union_subset k.old_open.subset (k.place ()).relOpen.subset) ?_
  intro p hp
  by_cases ho : p ∈ e.old
  · exact Or.inl ho
  obtain ⟨⟨⟩, m, -⟩ := k.cover p hp ho
  exact Or.inr m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoMGLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Build
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueOpen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueClosed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalNormal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicChange
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicShoot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueRigidity
import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# Choquet–Bruhat–Geroch: gluing theorem

Internal to `Geo.MG.API`.

Here we prove that given a supply of partial developments there is
a universal development (`exists_final` below). We introduce comparisons,
isometries on the causal past of a point; define the matching relation;
prove the key closed graph property as in [V] A6.5; deduce results on
embeddings; glue universal developments separately on each side; and
finally join the two.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBG

open Set Filter
open scoped Topology Accelerate FastAdditive

set_option autoImplicit false

variable {P : Prob}

public section

/-- Global marked embedding, with no openness assumption. -/
structure Hom (A B : Core P) (f : A → B) : Prop where
  piece : A.Piece B.toST 40 f
  sub : A.src ⊆ B.src
  marks : EqOn (f ∘ A.mark) B.mark A.src

/-- The input needed for gluing universal developments. -/
structure Ready (P : Prob) : Prop where
  ne : P.M.pts.Nonempty
  sc : SecondCountableTopology P.M.pts
  cover : ∀ x ∈ P.M.pts, ∃ U : Full P, x ∈ U.src

/-- Universal among partial one-sided developments. -/
structure Final (U : Full P) : Prop where
  src : U.src = P.M.pts
  plus : ∀ A : Side P, ∃ e, Hom A.toCore U.toCore e
  minus : ∀ A : Side P.rev, ∃ e, Hom A.toCore U.flip.toCore e

end

/-! ## Comparisons

A comparison at p is an isometry locally preserving markings
on the whole causal past of p. It remains a comparison near p.
Two points **match** when there are comparisons both ways between them.
-/

/-- Isometry germ; if at the seam, it preserves marking locally. -/
structure MapHere (A B : Side P) (f : A → B) (p : A) : Prop where
  pt : p ∈ A.pts
  piece : A.PieceAt B.toST 40 f p
  germ : ∀ ⦃x⦄, x ∈ A.src → p = A.mark x → Germ A B f x

/-- Comparison at p. -/
structure Comp (A B : Side P) (f : A → B) (p : A) : Prop where
  pt : p ∈ A.pts
  past : ∀ ⦃q⦄, A.Le q p → MapHere A B f q

/-- Matching relation. -/
structure Match (A B : Side P) (p : A) (q : B) : Prop where
  there : ∃ f, Comp A B f p ∧ f p = q
  back : ∃ g, Comp B A g q ∧ g q = p

variable {A B C : Side P} {p : A} {q : B} {f : A → B}

theorem Side.closed (A : Side P) : RelClosedEmbedding A.src A.pts A.mark :=
  ⟨A.emb, A.baseOk.relClosed A.r1⟩

theorem Germ.here {x : P.M} (h : Germ A B f x) : MapHere A B f (A.mark x) :=
  ⟨A.pt h.left, h.piece, fun _ hy he => A.emb.inj h.left hy he ▸ h⟩

namespace MapHere

theorem off (hp : p ∈ A.pts) (hn : p ∉ A.seam) (hf : A.PieceAt B.toST 40 f p) :
    MapHere A B f p :=
  ⟨hp, hf, fun _ hx he => False.elim (hn (he.symm ▸ A.mark_mem hx))⟩

theorem eventually (h : MapHere A B f p) : ∀ᶠ y in 𝓝[A.pts] p, MapHere A B f y := by
  have hm := A.closed.push_eventually h.pt fun x hx e =>
    (h.germ hx e.symm).eventually.filter_mono (nhdsWithin_mono x A.srcOpen.1)
  filter_upwards [eventually_mem_nhdsWithin, h.piece.eventually A.reg B.reg k1 h.pt, hm]
    with y hy hf he using ⟨hy, hf, fun x hx e => he x hx e.symm⟩

theorem openPiece (h : MapHere A B f p) : A.OpenPieceAt B.toST 40 f p := by
  by_cases hm : p ∈ A.seam
  · obtain ⟨x, hx, rfl⟩ := hm
    exact (h.germ hx rfl).openSide
  exact h.piece.openPieceAt A.reg B.reg k1 ((A.interior h.pt).mpr hm)

theorem mem (h : MapHere A B f p) : f p ∈ B.pts := h.piece.reg.mem_pts h.pt

theorem comp {g : B → C} (hg : MapHere B C g (f p)) (hf : MapHere A B f p) :
    MapHere A C (g ∘ f) p := by
  refine ⟨hf.pt, hg.piece.comp hf.piece A.reg B.reg C.reg k1 hf.pt, ?_⟩
  rintro x hx rfl
  have u := hf.germ hx rfl
  exact (hg.germ u.right u.eq).comp u

theorem congr (h : MapHere A B f p) {g : A → B} (e : g =ᶠ[𝓝[A.pts] p] f) :
    MapHere A B g p := by
  have hg := h.piece.congr A.reg h.pt e
  refine ⟨h.pt, hg, ?_⟩
  rintro x hx rfl
  have u := h.germ hx rfl
  exact ⟨hx, u.right, hg, (e.comp_tendsto (A.tendsto hx)).trans u.marks⟩

end MapHere

namespace Comp

theorem here (h : Comp A B f p) : MapHere A B f p := h.past (.refl h.pt)

theorem eventually (h : Comp A B f p) : ∀ᶠ x in 𝓝[A.pts] p, Comp A B f x := by
  have he := A.upper h.pt (fun _ le => (h.past le).eventually)
  filter_upwards [eventually_mem_nhdsWithin, he] with x hx hy using ⟨hx, fun _ => hy _⟩

theorem mono (h : Comp A B f p) {x} (hx : A.Le x p) : Comp A B f x :=
  ⟨hx.left, fun _ hy => h.past (hy.trans hx)⟩

theorem refl (hp : p ∈ A.pts) : Comp A A id p :=
  ⟨hp, fun _ le => ⟨le.left, (A.reg.openPiece_id k1).pieceAt le.left,
    fun _ hx _ => .refl hx⟩⟩

theorem agree (hf : Comp A B f p) {g : A → B} (hg : Comp A B g p) :
    f =ᶠ[𝓝[A.pts] p] g := by
  refine A.descend hf.pt (fun q => f =ᶠ[𝓝[A.pts] q] g)
    (fun _ _ => eventually_eventually_nhdsWithin.mpr) (fun q le ih => ?_)
  have u := hf.past le
  have v := hg.past le
  by_cases hm : q ∈ A.seam
  · obtain ⟨x, hx, rfl⟩ := hm
    exact (u.germ hx rfl).agree (v.germ hx rfl) (A.round le.left)
  exact u.piece.rigid_frequently v.piece.toIsoAt A.r2 B.r2 le.left (A.round le.left)
    ((A.r1.freq_gt ((A.interior le.left).mpr hm)).mono fun _ lt =>
      ih _ (lt.le A.r1) (A.ne lt))

theorem eq (hf : Comp A B f p) {g : A → B} (hg : Comp A B g p) : f p = g p :=
  (hf.agree hg).self_of_nhdsWithin hf.pt

theorem le (h : Comp A B f p) {x} (hx : A.Le x p) : B.Le (f x) (f p) := by
  have hj : A.LeIn (A.past p) x p := hx.shrink fun _ _ h' => h'
  exact hj.map_le A.r1 B.r1 fun _ hy =>
    ((h.past hy).piece.coneIsoAt A.r1 B.r1 (h.past hy).pt).toConeMapAt

theorem comp {g : B → C} (hg : Comp B C g (f p)) (hf : Comp A B f p) :
    Comp A C (g ∘ f) p :=
  ⟨hf.pt, fun _ hy => (hg.past (hf.le hy)).comp (hf.past hy)⟩

theorem back (hf : Comp A B f p) {g : B → A} (hg : Comp B A g (f p)) :
    Match A B p (f p) :=
  ⟨⟨f, hf, rfl⟩, g, hg, (hg.comp hf).eq (.refl hf.pt)⟩

end Comp

theorem Germ.comparison {x : P.M} (h : Germ A B f x) : Comp A B f (A.mark x) := by
  refine ⟨A.pt h.left, fun _ hy => ?_⟩
  rw [A.minimal (A.mark_mem h.left) hy]
  exact h.here

namespace Match

theorem seam {x} (hx : x ∈ A.src) (hx' : x ∈ B.src) : Match A B (A.mark x) (B.mark x) := by
  obtain ⟨f, hf⟩ := A.germ B hx hx'
  obtain ⟨g, hg⟩ := B.germ A hx' hx
  exact ⟨⟨f, hf.comparison, hf.eq⟩, g, hg.comparison, hg.eq⟩

theorem symm (h : Match A B p q) : Match B A q p := ⟨h.back, h.there⟩

theorem left (h : Match A B p q) : p ∈ A.pts := by
  obtain ⟨_, hf, -⟩ := h.there
  exact hf.pt

theorem right (h : Match A B p q) : q ∈ B.pts := h.symm.left

theorem refl (hp : p ∈ A.pts) : Match A A p p :=
  (Comp.refl hp).back (.refl hp)

theorem trans (h : Match A B p q) {r} (h' : Match B C q r) : Match A C p r := by
  constructor
  · obtain ⟨f, hf, rfl⟩ := h.there
    obtain ⟨g, hg, rfl⟩ := h'.there
    exact ⟨_, hg.comp hf, rfl⟩
  · obtain ⟨g, hg, rfl⟩ := h'.back
    obtain ⟨f, hf, rfl⟩ := h.back
    exact ⟨_, hf.comp hg, rfl⟩

theorem eq (h : Match A B p q) (hf : Comp A B f p) : q = f p := by
  obtain ⟨g, hg, rfl⟩ := h.there
  exact hg.eq hf

theorem unique (h : Match A B p q) {q'} (h' : Match A B p q') : q = q' := by
  obtain ⟨_, hf, rfl⟩ := h'.there
  exact h.eq hf

theorem self {p'} (h : Match A A p p') : p = p' :=
  (h.eq (.refl h.left)).symm

theorem label (h : Match A B p q) {x} (hx : x ∈ A.src) (he : p = A.mark x) :
    x ∈ B.src ∧ q = B.mark x := by
  obtain ⟨_, hf, rfl⟩ := h.there
  subst p
  have u := hf.here.germ hx rfl
  exact ⟨u.right, u.eq⟩

theorem eventually (h : Match A B p q) (hf : Comp A B f p) :
    ∀ᶠ x in 𝓝[A.pts] p, Match A B x (f x) := by
  obtain ⟨_, hg, -⟩ := h.back
  rw [h.eq hf] at hg
  filter_upwards [hf.eventually, hf.here.piece.reg.tendsto.eventually hg.eventually]
    with x h1 h2 using h1.back h2

theorem lift (h : Match A B p q) {x} (hx : A.Le x p) :
    ∃ y, Match A B x y ∧ B.Le y q := by
  obtain ⟨f, hf, rfl⟩ := h.there
  obtain ⟨_, hg, -⟩ := h.back
  exact ⟨_, (hf.mono hx).back (hg.mono (hf.le hx)), hf.le hx⟩

end Match

def Side.domain (A B : Side P) : Set A :=
  {x | ∃ y, Match A B x y}

theorem Side.domain_open (A B : Side P) : RelOpen A.pts (A.domain B) := by
  constructor
  · rintro p ⟨_, h⟩
    exact h.left
  · rintro p ⟨_, h⟩
    obtain ⟨_, hf, -⟩ := h.there
    exact (h.eventually hf).mono fun _ hx => ⟨_, hx⟩

theorem Side.domain_past (A B : Side P) {x y} (hy : y ∈ A.domain B) (hx : A.Le x y) :
    x ∈ A.domain B := by
  obtain ⟨_, h⟩ := hy
  obtain ⟨_, hx, -⟩ := h.lift hx
  exact ⟨_, hx⟩

/-- Choice of the matching function. -/
def Transfer (A B : Side P) (f : A → B) : Prop :=
  ∀ ⦃x⦄, x ∈ A.domain B → Match A B x (f x)

theorem exists_transfer (A B : Side P) (q : B) : ∃ f, Transfer A B f := by
  classical
  have : Nonempty B := ⟨q⟩
  exact ⟨fun x => Classical.epsilon (Match A B x), fun _ hx => Classical.epsilon_spec hx⟩

theorem Transfer.eq (hf : Transfer A B f) (h : Match A B p q) : f p = q :=
  (hf ⟨_, h⟩).unique h

theorem Transfer.here (hf : Transfer A B f) (hp : p ∈ A.domain B) : MapHere A B f p := by
  have h := hf hp
  obtain ⟨_, hg, -⟩ := h.there
  exact hg.here.congr ((h.eventually hg).mono fun _ => hf.eq)

theorem Transfer.comparison (hf : Transfer A B f) (hp : p ∈ A.domain B) :
    Comp A B f p :=
  ⟨(hf hp).left, fun _ hx => hf.here (A.domain_past B hp hx)⟩

section ClosedGraph

/-! ## Closed graph: earliest missing pair -/

def graph (A B : Side P) : Set (A × B) := {z | Match A B z.1 z.2}

def approx (A B : Side P) (p : A) (q : B) : Filter (A × B) :=
  𝓝[graph A B] (p, q)

theorem approx_match : ∀ᶠ z in approx A B p q, Match A B z.1 z.2 :=
  self_mem_nhdsWithin

theorem approx_left : Tendsto Prod.fst (approx A B p q) (𝓝[A.pts] p) :=
  tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt,
    approx_match.mono fun _ h => h.left⟩

theorem approx_right : Tendsto Prod.snd (approx A B p q) (𝓝[B.pts] q) :=
  tendsto_nhdsWithin_iff.mpr ⟨continuous_snd.continuousWithinAt,
    approx_match.mono fun _ h => h.right⟩

/-- A point of the relative closure of the graph. -/
structure Pair (A B : Side P) (p : A) (q : B) : Prop where
  left : p ∈ A.pts
  right : q ∈ B.pts
  lim : (p, q) ∈ closure (graph A B)

namespace Pair

variable (h : Pair A B p q)
include h

theorem neBot : (approx A B p q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h.lim

theorem symm : Pair B A q p := by
  refine ⟨h.right, h.left, ?_⟩
  have hm : MapsTo Prod.swap (graph A B) (graph B A) :=
    fun _ hz => Match.symm hz
  exact hm.closure continuous_swap h.lim

theorem matched (hp : p ∈ A.domain B) : Match A B p q := by
  have := h.neBot
  obtain ⟨f, hf⟩ := exists_transfer A B q
  have right : Tendsto Prod.snd (approx A B p q) (𝓝 q) :=
    approx_right.mono_right nhdsWithin_le_nhds
  have left := (hf.here hp).piece.reg.cont
  have eq : f p = q := tendsto_nhds_unique_of_eventuallyEq
    (left.tendsto.comp approx_left) right (approx_match.mono fun _ hz => hf.eq hz)
  exact eq ▸ hf hp

/-- Chronological predecessors of p already match. -/
theorem lift {x : A} (hx : A.Lt x p) : ∃ y, Match A B x y ∧ B.Le y q := by
  have := h.neBot
  have ev : ∀ᶠ z in approx A B p q, ∃ y, Match A B x y ∧ B.Le y z.2 :=
    (approx_match.and (approx_left.eventually (hx.eventually_right A.r1 A.gated))).mono
      fun _ ⟨hz, lt⟩ => hz.lift (lt.le A.r1)
  obtain ⟨_, y, hy, -⟩ := ev.exists
  refine ⟨y, hy, B.gh.le_of_tendsto (l := approx A B p q) hy.right h.right tendsto_const_nhds
    (approx_right.mono_right nhdsWithin_le_nhds) ?_⟩
  exact ev.mono fun _ ⟨_, hy', le⟩ => (hy'.unique hy) ▸ le

end Pair

theorem feet_near {x : P.M} (hx : x ∈ A.src) {U} (hu : U ∈ 𝓝 x) :
    ∀ᶠ a in 𝓝[A.pts] (A.mark x), ∀ t ∈ A.src, A.Le (A.mark t) a → t ∈ U := by
  have hm := A.closed.push_eventually (F := fun z => z ∈ U) (A.pt hx) fun _ ht e =>
    mem_nhdsWithin_of_mem_nhds ((A.emb.inj ht hx e).symm ▸ hu)
  exact (A.small (A.mark_mem hx) hm).mono fun _ h _ ht le => h _ le _ ht rfl

/-- At seam, use separation of labels and upper semicontinuity
of footprints. -/
theorem Pair.of_seams (h : Pair A B p q) (hp : p ∈ A.seam) (hq : q ∈ B.seam) :
    Match A B p q := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hq
  by_cases he : x = y
  · subst y
    exact Match.seam hx hy
  exfalso
  obtain ⟨U, V, ou, ov, ux, vy, dis⟩ := t2_separation he
  have := h.neBot
  obtain ⟨z, ⟨m, hu⟩, hv⟩ := ((approx_match.and
    (approx_left.eventually (feet_near hx (ou.mem_nhds ux)))).and
    (approx_right.eventually (feet_near hy (ov.mem_nhds vy)))).exists
  obtain ⟨_, ⟨t, ht, rfl⟩, le⟩ := A.foot m.left
  obtain ⟨_, m', le'⟩ := m.lift le
  obtain ⟨ht', rfl⟩ := m'.label ht rfl
  exact dis.notMem_of_mem_left (hu t ht le) (hv t ht' le')

/-- A missing limit pair minimal in the product causal order. -/
structure Gap (A B : Side P) (p : A) (q : B) : Prop extends Pair A B p q where
  missing : ¬ Match A B p q
  minimal : ∀ ⦃x y⦄, A.Le x p → B.Le y q → Pair A B x y → ¬ Match A B x y →
    x = p ∧ y = q

def slab (A B : Side P) (p : A) (q : B) : Set (A × B) :=
  (A.past p ×ˢ B.past q) ∩ closure (graph A B)

theorem slab_compact (hp : p ∈ A.pts) (hq : q ∈ B.pts) : IsCompact (slab A B p q) :=
  ((A.compact hp).prod (B.compact hq)).inter_right isClosed_closure

theorem slab_sub : slab A B p q ⊆ A.pts ×ˢ B.pts :=
  inter_subset_left.trans (Set.prod_mono (A.past_sub _) (B.past_sub _))

theorem slab_pair {x y} (h : (x, y) ∈ slab A B p q) : Pair A B x y :=
  ⟨(slab_sub h).1, (slab_sub h).2, h.2⟩

/-- Missing limit pair implies a minimal one. Within the slab,
missing pairs form a closed set: missing means precisely not in
the open matching domain on the first side. -/
theorem Pair.gap (h : Pair A B p q) (hn : ¬ Match A B p q) : ∃ x y, Gap A B x y := by
  have missing {x y} (hz : Pair A B x y) (hn : ¬ Match A B x y) :
      x ∈ A.pts \ A.domain B := ⟨hz.left, fun hx => hn (hz.matched hx)⟩
  have H := (A.domain_open B).relClosed_diff.preimage
    (show MapsTo Prod.fst (slab A B p q) A.pts from fun _ hz => (slab_sub hz).1)
    continuous_fst.continuousOn
  obtain ⟨⟨x, y⟩, ⟨hz, hm⟩, min⟩ := A.gh.minimal_prod B.gh (H.subset.trans slab_sub)
    (H.isCompact (slab_compact h.left h.right))
    ⟨(p, q), ⟨⟨.refl h.left, .refl h.right⟩, h.lim⟩, missing h hn⟩
  refine ⟨x, y, slab_pair hz, fun m => hm.2 ⟨_, m⟩, ?_⟩
  intro a b ha hb hz' hm'
  exact Prod.mk.inj (min (a, b) ⟨⟨⟨ha.trans hz.1.1, hb.trans hz.1.2⟩, hz'.lim⟩,
    missing hz' hm'⟩ ha hb)

namespace Gap

variable (h : Gap A B p q)
include h

theorem symm : Gap B A q p := by
  refine ⟨h.toPair.symm, fun m => h.missing m.symm, ?_⟩
  intro y x hy hx hp hm
  exact (h.minimal hx hy hp.symm fun m => hm m.symm).symm

theorem not_domain : p ∉ A.domain B := fun hp => h.missing (h.matched hp)

theorem off : p ∉ A.seam := by
  intro hp
  by_cases hq : q ∈ B.seam
  · exact h.missing (h.of_seams hp hq)
  obtain ⟨_, lt⟩ := (B.r1.freq_gt ((B.interior h.right).mpr hq)).exists
  obtain ⟨x, m, le⟩ := h.symm.lift lt
  obtain rfl := A.minimal hp le
  exact h.not_domain ⟨_, m.symm⟩

theorem int : A.Interior p := (A.interior h.left).mpr h.off

/-- Every proper causal predecessor is matched: the first projection
of the slab contains the chronological past and is closed. -/
theorem past {x} (hx : A.Le x p) (hne : x ≠ p) : x ∈ A.domain B := by
  have hc := ((slab_compact h.left h.right).image continuous_fst).isClosed
  obtain ⟨⟨_, y⟩, hz, rfl⟩ := hc.mem_of_frequently_of_tendsto
    ((A.baseOk.approx_left A.r1 hx hne).mono fun a ⟨_, lt⟩ => by
      obtain ⟨b, m, le⟩ := h.lift lt
      exact ⟨(a, b), ⟨⟨lt.le A.r1, le⟩, subset_closure m⟩, rfl⟩)
    (show Tendsto id (𝓝[A.pts] x) (𝓝 x) from tendsto_id'.mpr nhdsWithin_le_nhds)
  refine ⟨y, ?_⟩
  by_contra hm
  exact hne (h.minimal hx hz.1.2 (slab_pair hz) hm).1

theorem anchor {U V} (hu : U ∈ 𝓝[A.pts] p) (hv : V ∈ 𝓝[B.pts] q) :
    ∃ a ∈ U, ∃ b ∈ V, Match A B a b ∧ A.Lt a p := by
  -- In the slab, only q lies above p. So points near p have partners
  -- there only near q.
  obtain ⟨W, wo, wq, wv⟩ := mem_nhdsWithin.mp hv
  have hc := (((slab_compact h.left h.right).inter_right
    (wo.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  have hnot : p ∉ Prod.fst '' (slab A B p q ∩ Prod.snd ⁻¹' Wᶜ) := by
    rintro ⟨⟨_, b⟩, ⟨hz, hb⟩, rfl⟩
    have eq := (h.minimal hz.1.1 hz.1.2 (slab_pair hz)
      fun m => h.not_domain ⟨_, m⟩).2
    exact hb (eq.symm ▸ wq)
  obtain ⟨a, lt, au, an⟩ := ((A.r1.freq_gt h.int).and_eventually
    (inter_mem hu (mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hnot)))).exists
  obtain ⟨b, m, le⟩ := h.lift lt
  refine ⟨a, au, b, wv ⟨?_, m.right⟩, m, lt⟩
  by_contra hb
  exact an ⟨(a, b), ⟨⟨⟨lt.le A.r1, le⟩, subset_closure m⟩, hb⟩, rfl⟩

end Gap

/-! ### Smooth continuation of coordinates across the gap

Use a nearby match as anchor. Control the matches by shooting
short geodesics from the anchor. -/

theorem shoot_eq {a : A} {v} (hf : Transfer A B f) (h1 : 1 ∈ A.times a v)
    (hv : A.Future a v) (hx : A.exp a v ∈ A.domain B) :
    let w := (A.diff B.toAtlas f a).mv v
    1 ∈ B.times (f a) w ∧ B.exp (f a) w = f (A.exp a v) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, B.Le (f a) (B.shoot (f a) w t) ∧
      B.Le (B.shoot (f a) w t) (f (A.exp a v)) := by
  have ha := ST.mem_of_time h1
  have hI : Icc (0 : ℝ) 1 ⊆ A.times a v :=
    A.toST.ordConnected_times.out (ST.zero_mem_times.mpr ha) h1
  have hc := A.r2.shoot_causal ha hv
  have le t (ht : t ∈ Icc (0 : ℝ) 1) : A.Le (A.shoot a v t) (A.exp a v) :=
    hc.le ht.2 ((Icc_subset_Icc_left ht.1).trans hI)
  have hg := ((A.r2.geodesic_shoot a v).mono hI).isoAt A.r1 B.r1
    fun t ht => ((hf.comparison hx).past (le t ht)).piece.toIsoAt
  intro w
  obtain ⟨sub, eq, -⟩ := hg.eq_shoot (p := f a) (v := w) B.r2 ordConnected_Icc
    (left_mem_Icc.mpr zero_le_one)
    (by rw [Function.comp_apply, ST.shoot_zero ha])
    (by unfold ST.pushAlong; rw [ST.shoot_zero ha, ST.shootVel_zero ha])
  have one := right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  refine ⟨sub one, (eq one).symm, ?_⟩
  intro t ht
  rw [← eq ht]
  exact ⟨((hf.comparison hx).mono (le t ht)).le (A.r2.le_shoot hv (hI ht) ht.1),
    (hf.comparison hx).le (le t ht)⟩

local notation "K" => (35+1 : ℕ∞)

theorem oneK : (1 : ℕ∞) ≤ K := by decide

theorem normal (hp : A.Interior p) :
    ∃ U V L, p ∈ U ∧ U ∈ 𝓝[A.pts] p ∧ U ⊆ V ∧ A.CausalConvex U ∧ A.Normal K V L := by
  obtain ⟨V, pv, -, L, n, -⟩ :=
    (A.reg.of_le (show K+1 ≤ 40 by decide)).exists_normal oneK hp univ_mem
  obtain ⟨U, hu, sub, conv⟩ := A.gh.strong.exists_causalConvex (n.relOpen.1 pv)
    (n.relOpen.2 _ pv)
  exact ⟨U, V, L, mem_of_mem_nhdsWithin (n.relOpen.1 pv) hu,
    hu, sub.trans inter_subset_right, conv, n⟩

/-- Extension as a diffeomorphism, not necessarily an isometry. -/
structure Extension (A B : Side P) (p : A) (q : B) (f F : A → B) : Prop where
  map : A.MapAt B.toAtlas K F p
  det : (A.diff B.toAtlas F p).det ≠ 0
  eq : F p = q
  agree : ∀ᶠ x in 𝓝[A.pts] p, x ∈ A.domain B → F x = f x

theorem Gap.extension (h : Gap A B p q) (hf : Transfer A B f) :
    ∃ F, Extension A B p q f F := by
  obtain ⟨U, _, L, pu, hu, us, cu, n⟩ := normal h.int
  obtain ⟨V, _, R, qv, hv, vs, cv, m⟩ := normal h.symm.int
  obtain ⟨a, au, b, bv, mab, ap⟩ := h.anchor hu hv
  obtain rfl := hf.eq mab
  let D := A.diff B.toAtlas f a
  have det : D.det ≠ 0 := (hf.here ⟨_, mab⟩).piece.det A.reg mab.left
  let W := D.mv ∘ L a
  -- By geodesic uniqueness, on the matching domain we have
  -- f = exp ∘ W. And if f lands in V we have R ∘ f = W.
  have geo : ∀ᶠ x in 𝓝[A.pts] p, x ∈ A.domain B →
      B.exp (f a) (W x) = f x ∧ (f x ∈ V → R (f a) (f x) = W x) := by
    filter_upwards [hu, ap.eventually_right A.r1 A.gated] with x xu lt hx
    have ex := n.exp (us au) (us xu)
    obtain ⟨h1, eq, path⟩ := shoot_eq hf (n.times (us au) (us xu))
      (n.future oneK A.r2 ((cu.leIn au xu (lt.le A.r1)).mono us)) (ex.symm ▸ hx)
    rw [ex] at eq path
    refine ⟨eq, fun xv => ?_⟩
    rw [← eq]
    exact m.unique B.r2 h1 fun t ht => vs (cv bv xv (path t ht).1 (path t ht).2)
  have w : A.FuncAt K W p := (n.reg (us au) (us pu)).post D.clm.contDiff
  have wc := (w.continuousWithinAt A.good h.left).tendsto
  have r := m.reg (vs bv) (vs qv)
  -- Pass to the limit pair.
  have e : R (f a) q = W p := by
    have := h.neBot
    apply tendsto_nhds_unique_of_eventuallyEq (l := approx A B p q)
      ((r.continuousWithinAt B.good h.right).tendsto.comp approx_right) (wc.comp approx_left)
    filter_upwards [approx_match, approx_left.eventually geo, approx_right hv] with z mz hz vz
    change z.2 ∈ V at vz
    rw [Function.comp_apply, ← hf.eq mz]
    exact (hz ⟨_, mz⟩).2 ((hf.eq mz).symm ▸ vz)
  let F := B.exp (f a) ∘ W
  have fp : F p = q := by
    rw [show F p = B.exp (f a) (W p) from rfl, ← e]
    exact m.exp (vs bv) (vs qv)
  have ff : A.MapAt B.toAtlas K F p :=
    Atlas.PlotAt.comp_func (s := univ) (e ▸ m.reg_exp (vs bv) (vs qv))
      w A.good B.good h.left univ_mem
  refine ⟨F, ff, ?_, fp, geo.mono fun _ hx hd => (hx hd).1⟩
  -- Exhibit local inverse.
  let G := A.exp a ∘ D.inv.mv ∘ R (f a)
  have gg : B.MapAt A.toAtlas K G q := by
    refine Atlas.PlotAt.comp_func (s := univ) ?_ (r.post D.inv.clm.contDiff)
      B.good A.good h.right univ_mem
    change A.PlotAt K _ _ (D.inv.mv (R (f a) q))
    rw [e, show W p = D.mv (L a p) from rfl, Mat.inv_mv_mv det]
    exact n.reg_exp (us au) (us pu)
  rw [← fp] at gg
  apply (ff.of_le oneK).det_of_inverse (gg.of_le oneK) A.good B.good h.left
  rw [← e] at wc
  filter_upwards [wc.eventually (m.inv (vs bv) (vs qv)), hu] with x hx xu
  change A.exp a (D.inv.mv (R _ (B.exp _ (W x)))) = x
  rw [hx, show W x = D.mv (L a x) from rfl, Mat.inv_mv_mv det]
  exact n.exp (us au) (us xu)

/-! ### Common chart and PDE continuation -/

theorem gK (A : Side P) : A.Good K := A.good.of_le (by decide)

variable {F : A → B} {c : Chart 4 A} {b : Chart 4 B}

theorem pull_coord (hc : A.IsChart K c) (hb : B.IsChart K b) (hp : p ∈ c.dom)
    (hq : F p ∈ b.dom) (co : c.coord = b.coord ∘ F) (i : A.IsoAt B.toST F p) :
    let x := c.coord p
    c.metric A.g x = b.metric B.g x ∧ ∀ v,
      Future (c.metric A.g x) (c.cov A.τ x) v ↔
        Future (b.metric B.g x) (b.cov B.τ x) v := by
  have pm := hc.isOpen.1 hp
  dsimp only
  have jac v : (c.jac p).mv v =
      (b.jac (F p)).mv ((A.diff B.toAtlas F p).mv v) := by
    rw [← hc.deriv_coord A.good hp, co, ← hb.deriv_coord B.good hq]
    exact (hb.one.funcAt_coord hq).deriv_comp (i.map.of_le (by decide)) A.good B.good pm _
  have surj := Mat.mv_surjective (hc.det _ hp)
  have e : c.coord p = b.coord (F p) := congrFun co p
  constructor
  · apply Mat.ext_bil
    intro v w
    obtain ⟨v, rfl⟩ := surj v
    obtain ⟨w, rfl⟩ := surj w
    rw [hc.bil_metric hp, e, jac, jac, hb.bil_metric hq, i.bil pm]
  intro v
  obtain ⟨v, rfl⟩ := surj v
  rw [ST.future_chart hc.toValid hp, jac, e, ST.future_chart hb.toValid hq,
    i.future_iff A.reg B.reg pm]

/-- A pair of temporal charts identifying matched points and
coordinate metrics on the matching domain near p. -/
structure Common (A B : Side P) (p : A) (q : B) (f : A → B)
    (c : Chart 4 A) (b : Chart 4 B) : Prop where
  left : Tube A.toCore c (c.coord p)
  right : Tube B.toCore b (c.coord p)
  src : p ∈ c.dom
  tgt : b.pt (c.coord p) = q
  agree : ∀ᶠ x in 𝓝[A.pts] p, x ∈ A.domain B →
    b.pt (c.coord x) = f x ∧ c.metric A.g (c.coord x) = b.metric B.g (c.coord x)

theorem Gap.freq (h : Gap A B p q) : ∃ᶠ x in 𝓝[A.pts] p, x ∈ A.domain B :=
  (A.r1.freq_gt h.int).mono fun _ lt => h.past (lt.le A.r1) (A.ne lt)

theorem Gap.common (h : Gap A B p q) (hf : Transfer A B f) :
    ∃ c b, Common A B p q f c b := by
  obtain ⟨F, g⟩ := h.extension hf
  obtain rfl := g.eq
  -- Pull a temporal chart back from B to A.
  obtain ⟨b, hb, fq, ht⟩ :=
    (B.reg.of_le (show (35 : ℕ∞) ≤ 40 by decide)).exists_temporal_chart h.right
  obtain ⟨c, hc, cp, co⟩ := ((hb.funcAt_coord fq).comp g.map A.good B.good h.left).exists_chart
    (gK A) oneK h.left (by
      intro v w e
      simp only [(hb.one.funcAt_coord fq).deriv_comp (g.map.of_le oneK) A.good B.good h.left,
        hb.deriv_coord B.good fq] at e
      exact Mat.mv_injective g.det (Mat.mv_injective (hb.det _ fq) e))
  have eq x : c.coord x = b.coord (F x) := congrFun co x
  have ct := hc.coord_tendsto cp
  have bt : Tendsto c.coord (𝓝[A.pts] p) (𝓝[b.box] (c.coord p)) := by
    rw [co]
    exact (hb.coord_tendsto fq).comp g.map.tendsto
  have bm : c.coord p ∈ b.box := (eq p).symm ▸ hb.maps fq
  -- On the matching domain, coordinate metrics and cones agree. Use a
  -- constant timelike vector to check orientation.
  obtain ⟨v, hv⟩ := A.reg.exists_timelike_chart hc (hc.maps cp)
  have ev : ∀ᶠ x in 𝓝[A.pts] p, x ∈ A.domain B →
      b.pt (c.coord x) = f x ∧ c.metric A.g (c.coord x) = b.metric B.g (c.coord x) ∧
        0 < dtCov ⬝ᵥ v := by
    filter_upwards [hc.isOpen.2 _ cp, g.map.tendsto.eventually (hb.isOpen.2 _ fq),
      eventually_eventually_nhdsWithin.mpr g.agree, ct.eventually hv]
      with x xc xb xe xv xd
    have germ : F =ᶠ[𝓝[A.pts] x] f :=
      (xe.and ((A.domain_open B).2 _ xd)).mono fun _ ⟨e, d⟩ => e d
    have here := hf.here xd
    obtain ⟨em, ef⟩ := pull_coord hc hb xc xb co
      (here.piece.toIsoAt.congr A.reg here.pt germ)
    refine ⟨?_, em, ?_⟩
    · rw [eq, hb.left xb]
      exact germ.eq_of_nhdsWithin here.pt
    have mx := (eq x).symm ▸ hb.maps xb
    exact (B.reg.oriented_chart hb.toValid mx).isTime_iff.mp (ht _ mx) _
      ((ef v).mp xv.future) xv.ne
  -- Pass to the limit at p.
  have freq := h.freq.and_eventually ev
  have em := tendsto_nhds_unique_of_frequently_eq
    (((A.reg.chart_zero hc).near.continuousOn _ (hc.maps cp)).tendsto.comp ct)
    (((B.reg.chart_zero hb).near.continuousOn _ bm).tendsto.comp bt)
    (freq.mono fun _ ⟨d, e⟩ => (e d).2.1)
  obtain ⟨_, d, e⟩ := freq.exists
  refine ⟨c, b, ⟨hc, hc.maps cp, ?_⟩, ⟨hb, bm, ht _ bm⟩, cp,
    by rw [eq, hb.left fq], ev.mono fun _ h d => ⟨(h d).1, (h d).2.1⟩⟩
  exact (A.reg.oriented_chart hc.toValid (hc.maps cp)).isTime_of_pos
    (em.symm ▸ (B.reg.oriented_chart hb.toValid bm).oriented (ht _ bm))
    (mem_of_mem_nhdsWithin (hc.maps cp) hv).future (e d).2.2

/-- Local isometric extension, using the PDE continuation theorem. -/
theorem Gap.cross (h : Gap A B p q) (k : Common A B p q f c b) :
    ∃ F, A.IsoAt B.toST F p ∧ F p = q ∧ ∀ᶠ x in 𝓝[A.pts] p, x ∈ A.domain B → F x = f x := by
  have hc := k.left.chart
  have left := hc.left k.src
  have l := k.left.eventually_of_interior (left.symm ▸ h.int)
  have r := k.right.eventually_of_interior (k.tgt.symm ▸ h.symm.int)
  obtain ⟨s, sub, hs, sp⟩ := mem_nhds_iff.mp (l.and r)
  -- Work in a common box s; use the past set u from the matching domain.
  let u := s ∩ c.pt ⁻¹' A.domain B
  have pt x (hx : x ∈ s) : Tendsto c.pt (𝓝 x) (𝓝[A.pts] (c.pt x)) := by
    have bx := mem_of_superset (hs.mem_nhds hx) (fun _ hy => (sub hy).1.mem)
    rw [← nhdsWithin_eq_nhds.mpr bx]
    exact hc.pt_tendsto (sub hx).1.mem
  have hu : IsOpen u := isOpen_iff_mem_nhds.mpr fun x hx =>
    inter_mem (hs.mem_nhds hx.1) ((pt x hx.1) ((A.domain_open B).2 _ hx.2))
  have cp := pt _ sp
  rw [left] at cp
  have eq : ∀ᶠ x in 𝓝 (c.coord p), x ∈ u → B.metric b x = A.metric c x := by
    filter_upwards [cp.eventually k.agree] with x e hx
    obtain ⟨l, r⟩ := sub hx.1
    have em := (e hx.2).2
    rw [hc.right l.mem] at em
    rw [l.eq, r.eq, em]
  have maple := @tube_le P A c s hs (fun x hx => (sub hx).1)
  -- Apply local extension theorem to get a coordinate isometry germ,
  -- identity on u.
  obtain ⟨G, reg, fix, -, iso⟩ := Loc.extend hs sp (fun _ hx => (sub hx).1.temp) k.right.temp
    ((l.and r).mono fun _ t => ⟨t.1.vac, t.2.vac⟩) hu (by
      intro x ne le
      have le' := maple le
      rw [left] at le'
      exact ⟨le.left, h.past le' fun e => ne ((hc.right (sub le.left).1.mem).symm.trans
        (congrArg c.coord e))⟩)
    (fun _ _ hy le => ⟨le.left, A.domain_past B hy.2 (maple le)⟩) eq
  -- Lift from the chart.
  have tend := reg.continuousAt.tendsto
  rw [fix] at tend
  refine ⟨_, k.left.lift k.src rfl (fix.symm ▸ k.right) reg
    (mem_nhdsWithin_of_mem_nhds (tend (r.mono fun _ t => t.mem)))
    ((iso.mono fun _ e => e.1).filter_mono nhdsWithin_le_nhds), ?_, ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, fix, k.tgt]
  have ct := (hc.coord_tendsto k.src).mono_right nhdsWithin_le_nhds
  filter_upwards [k.agree, ct.eventually iso, ct (hs.mem_nhds sp), hc.isOpen.2 _ k.src]
    with x a i xs xc d
  have xu : c.coord x ∈ u := ⟨xs, show c.pt (c.coord x) ∈ A.domain B from (hc.left xc).symm ▸ d⟩
  rw [Function.comp_apply, Function.comp_apply, i.2 xu, (a d).1]

/-- Cross the gap: obtain a comparison by patching the matching
function and the isometry germ near p. -/
theorem Gap.there (h : Gap A B p q) : ∃ f, Comp A B f p ∧ f p = q := by
  classical
  obtain ⟨f, hf⟩ := exists_transfer A B q
  obtain ⟨_, _, k⟩ := h.common hf
  obtain ⟨F, i, eq, agree⟩ := h.cross k
  let g := (A.domain B).piecewise f F
  have e : g =ᶠ[𝓝[A.pts] p] F := agree.mono fun _ a => by
    unfold g Set.piecewise
    split
    · exact (a ‹_›).symm
    · rfl
  refine ⟨g, ⟨h.left, ?_⟩, (e.eq_of_nhdsWithin h.left).trans eq⟩
  intro x le
  by_cases he : x = p
  · rw [he]
    exact (MapHere.off h.left h.off (A.upgrade i B.reg h.left)).congr e
  have d := h.past le he
  exact (hf.here d).congr (mem_of_superset ((A.domain_open B).2 _ d) fun _ hd => ite_eq_left hd)

theorem closed_graph : RelClosed (A.pts ×ˢ B.pts) (graph A B) := by
  refine ⟨fun _ m => ⟨Match.left m, Match.right m⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨cl, hx, hy⟩
  by_contra hn
  obtain ⟨_, _, h⟩ := Pair.gap ⟨hx, hy, cl⟩ hn
  exact h.missing ⟨h.there, h.symm.there⟩

end ClosedGraph

/-- In fact a comparison already implies matching. Propagate from
the seam using closed graph. -/
theorem Comp.matches (h : Comp A B f p) : Match A B p (f p) := by
  refine A.descend h.pt (fun x => Match A B x (f x))
    (fun _ le m => m.eventually (h.mono le)) (fun x le ih => ?_)
  have hx := h.past le
  by_cases hm : x ∈ A.seam
  · obtain ⟨_, hy, rfl⟩ := hm
    have u := hx.germ hy rfl
    exact u.eq.symm ▸ Match.seam u.left u.right
  change (x, f x) ∈ graph A B
  apply closed_graph.of_closure ⟨hx.pt, hx.mem⟩
  refine mem_closure_of_frequently_of_tendsto ?_
    ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hx.piece.reg.cont)
  exact (A.r1.freq_gt ((A.interior hx.pt).mpr hm)).mono fun _ lt => ih _ (lt.le A.r1) (A.ne lt)

variable {S T : ST}

section Embeddings

/-! ## Embeddings -/

/-- Open embeddings of one-sided developments have past-set image:
the image of a compact past is compact, allowing backward lifting. -/
theorem Side.lift (A : Side P) {e : A → T} (he : A.OpenPiece T 40 e)
    (ht : T.Regular 1) {p : A} (hp : p ∈ A.pts)
    {q : T} (hq : T.Le q (e p)) : q ∈ e '' A.past p := by
  obtain ⟨x, hx, -, rfl, h1⟩ := hq
  have hc := (A.compact hp).image_of_continuousOn
    (he.reg.cont.mono (A.past_sub p))
  have hs := hx.cont.preimage_isClosed_of_isClosed isClosed_Icc hc.isClosed
  rw [inter_comm] at hs
  refine hs.mem_of_ge_of_forall_exists_lt ⟨p, ST.Le.refl hp, h1.symm⟩ zero_le_one ?_
  rintro t ⟨⟨y, hy, hey⟩, htt⟩
  have ym := A.past_sub p hy
  have near := Icc_mem_nhdsLE_of_mem htt
  have tx := ((hx.cont _ (Ioc_subset_Icc_self htt)).tendsto_nhdsWithin hx.maps).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr near))
  obtain ⟨s, hst, sub⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp (inter_mem near
    (tx (he.relOpen.2 (x t) ⟨y, ym, hey⟩)))
  have leg : T.LeIn (e '' A.pts) (x s) (x t) :=
    hx.leIn hst.le (sub.trans inter_subset_left) (fun _ h => (sub h).2)
  obtain ⟨z, zm, hez⟩ := leg.left_mem
  rw [← hey, ← hez] at leg
  have le := ((he.coneEmb A.r1 ht).leIn A.r1 ht Subset.rfl zm ym).mp leg
  exact ⟨s, ⟨z, le.trans hy, hez⟩, (sub (left_mem_Icc.mpr hst.le)).1.1, hst⟩

section

variable {L M N : Core P}

theorem Hom.germ {e : L → M} (he : Hom L M e) {x} (hx : x ∈ L.src) :
    Germ L M e x :=
  ⟨hx, he.sub hx, he.piece.pieceAt (L.pt hx), (L.ev hx).mono fun _ hy => he.marks hy⟩

theorem Hom.seam {e : L → M} (he : Hom L M e) : MapsTo e L.seam M.seam := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, he.sub hx, (he.marks hx).symm⟩

public theorem Hom.refl : Hom L L id :=
  ⟨(L.reg.openPiece_id k1).toPiece, Subset.rfl, fun _ _ => rfl⟩

public theorem Hom.comp {e : L → M} {g : M → N} (hg : Hom M N g) (he : Hom L M e) :
    Hom L N (g ∘ e) :=
  ⟨hg.piece.comp he.piece L.reg M.reg N.reg k1, he.sub.trans hg.sub,
    fun _ hx => (congrArg g (he.marks hx)).trans (hg.marks (he.sub hx))⟩

end

namespace Hom

variable (h : Hom A.toCore B.toCore f)
include h

theorem here (hp : p ∈ A.pts) : MapHere A B f p :=
  ⟨hp, h.piece.pieceAt hp, fun _ hx _ => h.germ hx⟩

theorem comparison (hp : p ∈ A.pts) : Comp A B f p :=
  ⟨hp, fun _ hx => h.here hx.left⟩

theorem openSide : A.OpenPiece B.toST 40 f :=
  .of_local A.reg B.reg k1 h.piece.emb.inj fun _ hp => (h.here hp).openPiece

theorem seam_iff (hp : p ∈ A.pts) : f p ∈ B.seam ↔ p ∈ A.seam :=
  not_iff_not.mp (((B.interior (h.here hp).mem).symm.trans
    ((h.here hp).openPiece.interior_iff A.reg B.reg k1 hp)).trans (A.interior hp))

end Hom

/-- Produce a Hom if every point matches. -/
theorem hom_of_all (A B : Side P) (q : B) (hall : A.pts ⊆ A.domain B) :
    ∃ f, Hom A.toCore B.toCore f := by
  obtain ⟨f, hf⟩ := exists_transfer A B q
  have he (x) (hx : x ∈ A.src) := (hf.here (hall (A.pt hx))).germ hx rfl
  have ho : A.OpenPiece B.toST 40 f := by
    refine .of_local A.reg B.reg k1 ?_ fun _ hp => (hf.here (hall hp)).openPiece
    intro x hx y hy e
    have h := hf (hall hx)
    rw [e] at h
    exact h.symm.unique (hf (hall hy)).symm
  exact ⟨f, ho.toPiece, fun _ hx => (he _ hx).right, fun _ hx => (he _ hx).eq⟩

variable {U V : Full P}

theorem Full.incl (U : Full P) : Hom U.cut.toCore U.toCore id :=
  ⟨U.reg.piece_incl k1 U.thick, Subset.rfl, fun _ _ => rfl⟩

namespace Hom

theorem intoCut {e : A → V} (h : Hom A.toCore V.toCore e) :
    Hom A.toCore V.cut.toCore e := by
  have hm : MapsTo e A.pts V.future := by
    intro x hx
    obtain ⟨y, hy, hle⟩ := A.foot hx
    exact ⟨e y, h.seam hy, (h.piece.coneEmb A.r1 V.r1).le A.r1 V.r1 hle⟩
  exact ⟨⟨h.piece.sub_cod A.reg V.reg hm, h.piece.reg.sub_cod hm⟩, h.sub, h.marks⟩

public theorem prefixOf {e : A → V} (h : Hom A.toCore V.toCore e) :
    A.PrefixOf V.toST A.seam V.seam e := by
  have ho := h.intoCut.openSide
  refine ⟨h.piece, fun _ hp => h.intoCut.seam_iff hp, ?_, ?_⟩
  · change RelOpen V.future _
    rw [← V.pts_cut]
    exact ho.relOpen
  · rintro _ _ le ⟨x, hx, rfl⟩ hp
    obtain ⟨y, hy, rfl⟩ := A.lift ho V.cut.r1 hx (V.le_cut hp le)
    exact ⟨y, A.past_sub x hy, rfl⟩

public theorem flip {e : U → V} (h : Hom U.toCore V.toCore e) :
    Hom U.flip.toCore V.flip.toCore e :=
  ⟨⟨h.piece.rev, h.piece.reg⟩, h.sub, h.marks⟩

theorem agreeFuture {e g : U → V} (he : Hom U.toCore V.toCore e) (hg : Hom U.toCore V.toCore g) :
    EqOn e g U.cut.pts :=
  fun _ hp =>
    ((he.comp U.incl).intoCut.comparison hp).eq ((hg.comp U.incl).intoCut.comparison hp)

public theorem agree {e g : U → V} (he : Hom U.toCore V.toCore e) (hg : Hom U.toCore V.toCore g) :
    EqOn e g U.pts := by
  intro x hx
  rcases U.split hx with h | h
  · exact he.agreeFuture hg h
  exact he.flip.agreeFuture hg.flip h

theorem congr {L M : Core P} {e g : L → M} (he : Hom L M e) (eq : EqOn g e L.pts) :
    Hom L M g :=
  ⟨he.piece.congr L.reg eq, he.sub,
    fun _ hx => (eq (L.pt hx)).trans (he.marks hx)⟩

end Hom

theorem Germ.flip {e : U → V} {x} (h : Germ U.toCore V.toCore e x) :
    Germ U.flip.toCore V.flip.toCore e x :=
  ⟨h.left, h.right, ⟨h.piece.rev, h.piece.reg⟩, h.marks⟩

theorem unrev {e : S → T} {p} (h : S.rev.IsoAt T.rev e p) : S.IsoAt T e p := by
  have i := h.rev
  unfold ST.rev at i
  rw [neg_neg, neg_neg] at i
  exact i

namespace Hom

theorem off {e : U → V} (he : Hom U.cut.toCore V.toCore e)
    {p : U} (hp : p ∈ U.cut.pts) (hn : p ∉ U.seam) : U.IsoAt V.toST e p := by
  have h := U.cut_nhds hp hn
  rw [U.pts_cut] at h
  have hi : (U.sub U.future).IsoAt V.toST e p := he.piece.isoAt hp
  exact hi.of_sub_dom U.reg V.reg U.thick hp.1 h

theorem cross {e : U → V} (he : Hom U.cut.toCore V.toCore e)
    (he' : Hom U.flip.cut.toCore V.flip.toCore e)
    {p q : U} (hp : p ∈ U.cut.pts) (hq : q ∈ U.flip.cut.pts) (eq : e p = e q) : p = q := by
  have hm : e q ∈ V.cut.pts ∩ V.flip.cut.pts :=
    ⟨eq ▸ he.intoCut.piece.reg.maps hp, he'.intoCut.piece.reg.maps hq⟩
  rw [V.inter_cut] at hm
  have hq' : q ∈ U.cut.pts := U.baseFuture.sub ((he'.intoCut.seam_iff hq).mp hm)
  exact he.piece.emb.inj hp hq' eq

end Hom

theorem Full.nhds_split (U : Full P) (p : U) :
    𝓝[U.pts] p = 𝓝[U.cut.pts] p ⊔ 𝓝[U.flip.cut.pts] p := by
  have e : U.cut.pts ∪ U.flip.cut.pts = U.pts := by
    rw [U.pts_cut, U.flip.pts_cut]
    exact U.cauchy.union U.r1 U.op U.sc
  erw [← nhdsWithin_union]
  exact congrArg (fun s : Set U => 𝓝[s] p) e.symm

namespace Hom

/-- Paste isometries of the future and past halves.
Check at the seam by local geometric uniqueness. -/
theorem paste_aux {e : U → V} (he : Hom U.cut.toCore V.toCore e)
    (he' : Hom U.flip.cut.toCore V.flip.toCore e) : Hom U.toCore V.toCore e := by
  have hi : InjOn e U.pts := by
    intro p hp q hq eq
    rcases U.split hp with hp | hp <;> rcases U.split hq with hq | hq
    · exact he.piece.emb.inj hp hq eq
    · exact he.cross he' hp hq eq
    · exact (he.cross he' hq hp eq.symm).symm
    · exact he'.piece.emb.inj hp hq eq
  refine ⟨(ST.OpenPiece.of_local U.reg V.reg k1 hi ?_).toPiece, he.sub, he.marks⟩
  intro p hp
  suffices h : U.IsoAt V.toST e p from
    (show U.PieceAt V.toST 40 e p from
      ⟨h, h.reg_interior U.reg V.reg (U.int hp)⟩).openPieceAt U.reg V.reg k1 (U.int hp)
  by_cases hm : p ∈ U.seam
  · obtain ⟨x, hx, rfl⟩ := hm
    obtain ⟨f, hf⟩ := U.germ V U.op V.op hx (he.sub hx)
    refine hf.piece.toIsoAt.congr U.reg hp ?_
    rw [U.nhds_split]
    exact ⟨(he.germ hx).agree (hf.comp (U.incl.germ hx)) (U.cut.round (U.cut.pt hx)),
      (he'.germ hx).agree (hf.flip.comp (U.flip.incl.germ hx))
        (U.flip.cut.round (U.flip.cut.pt hx))⟩
  rcases U.split hp with h | h
  · exact he.off h hm
  exact unrev (he'.off h hm)

public theorem paste {e g : U → V} (he : Hom U.cut.toCore V.toCore e)
    (hg : Hom U.flip.cut.toCore V.flip.toCore g) : ∃ f, Hom U.toCore V.toCore f := by
  classical
  let f : U → V := fun p => if p ∈ U.cut.pts then e p else g p
  refine ⟨f, paste_aux (he.congr fun _ hp => ite_eq_left hp) (hg.congr ?_)⟩
  intro p hp
  by_cases h : p ∈ U.cut.pts
  · have hm : p ∈ U.seam := by rw [← U.inter_cut]; exact ⟨h, hp⟩
    obtain ⟨x, hx, rfl⟩ := hm
    exact (ite_eq_left h).trans ((he.marks hx).trans (hg.marks hx).symm)
  exact ite_eq_right h

end Hom

end Embeddings

/-! ## Propagate second countability

From a Lindelöf set we can expand to a Lindelöf set covering
any normal patch we touch: use all exponentials from countably many
centers. Iterate (starting from seam); the union is clopen. -/

def LindSet (S : ST) := {s : Set S // s ⊆ S.pts ∧ IsLindelof s}

theorem expand (hs : S.Regular 2) (s : LindSet S) :
    ∃ t : LindSet S, (∀ p ∈ s.val, t.val ∈ 𝓝[S.pts] p) ∧
      ∀ V L, S.Normal 1 V L → (V ∩ s.val).Nonempty → V ⊆ t.val := by
  let leap (x : S) := S.exp x '' {v | S.PlotAt 1 (S.exp x) univ v}
  have sub x : leap x ⊆ S.pts := by
    rintro _ ⟨_, hv, rfl⟩
    exact Atlas.PlotAt.mem_pts hv (mem_univ _)
  have lin x : IsLindelof (leap x) :=
    (Build.lindelof inferInstance).image_of_continuousOn
      (fun _ hv => (Atlas.PlotAt.cont hv).mono (subset_univ _))
  obtain ⟨u, hu, su, sc⟩ := Build.sc_nhds hs.good s.2.1 s.2.2
  obtain ⟨c, co, dense⟩ := TopologicalSpace.exists_countable_dense u
  have := co.to_subtype
  refine ⟨⟨u ∪ ⋃ i : c, leap i.val, union_subset hu.1 (iUnion_subset fun _ => sub _),
    (Build.lindelof sc).union (isLindelof_iUnion fun _ => lin _)⟩,
    fun _ hp => mem_of_superset (hu.2 _ (su hp)) subset_union_left, ?_⟩
  rintro V L n ⟨p, pv, ps⟩ y yv
  have ht : Tendsto Subtype.val (𝓝 (⟨p, su ps⟩ : u)) (𝓝[S.pts] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      Eventually.of_forall fun x => hu.1 x.property⟩
  obtain ⟨x, xc, xv⟩ := ((mem_closure_iff_frequently.mp (dense _)).and_eventually
    (ht (n.relOpen.2 _ pv))).exists
  exact Or.inr (mem_iUnion.mpr ⟨⟨x, xc⟩, _, n.reg_exp xv yv, n.exp xv yv⟩)

theorem propagate_sc (hs : S.Regular 2) (s : LindSet S)
    (hi : ∀ p ∈ S.pts, p ∉ s.val → S.Interior p)
    (join : ∀ p ∈ S.pts, ∃ t ⊆ S.pts, IsPreconnected t ∧ p ∈ t ∧ (s.val ∩ t).Nonempty) :
    S.SC := by
  choose step nb normal using expand hs
  let seq : ℕ → LindSet S := Nat.rec s (fun _ => step)
  let u := ⋃ n, (seq n).val
  have su : s.val ⊆ u := subset_iUnion (fun n => (seq n).val) 0
  have clopen p (hp : p ∈ S.pts) : ∀ᶠ q in 𝓝[S.pts] p, p ∈ u ↔ q ∈ u := by
    by_cases ps : p ∈ s.val
    · filter_upwards [nb s p ps] with q hq using
        iff_of_true (su ps) (mem_iUnion.mpr ⟨1, hq⟩)
    obtain ⟨V, pv, -, L, h, -⟩ := ST.Regular.exists_normal (k := 1) hs le_rfl
      (hi p hp ps) univ_mem
    have cover x (xv : x ∈ V) (xu : x ∈ u) : V ⊆ u := by
      obtain ⟨n, hx⟩ := mem_iUnion.mp xu
      exact fun _ hy => mem_iUnion.mpr ⟨n+1, normal (seq n) V L h ⟨x, xv, hx⟩ hy⟩
    filter_upwards [h.relOpen.2 _ pv] with q qv using
      ⟨fun pu => cover p pv pu qv, fun qu => cover q qv qu pv⟩
  have all : S.pts ⊆ u := by
    intro p hp
    obtain ⟨t, sub, conn, pt, x, xs, xt⟩ := join _ hp
    exact (conn.induction₂ (fun p q => p ∈ u ↔ q ∈ u)
      (fun y hy => (clopen y (sub hy)).filter_mono (nhdsWithin_mono _ sub))
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) xt pt).mp (su xs)
  apply Build.sc_of_lindelof hs.good
  rw [all.antisymm (iUnion_subset fun n => (seq n).2.1)]
  exact isLindelof_iUnion fun n => (seq n).2.2

/-! ## Gluing sides -/

variable {I : Type}

/-- Open gluing by the matching relation, equipped with a marking. -/
structure Union (L : I → Side P) (S : ST) (e : (i : I) → L i → S) (m : P.M → S) : Prop
    extends ST.Glued (fun i => (L i).toST) 40 (fun i j => Match (L i) (L j)) S e where
  mark : ∀ x ∈ P.M.pts, ∃ i, x ∈ (L i).src ∧ m x = e i ((L i).mark x)

theorem glue (hp : Ready P) (L : I → Side P) (hc : ∀ x ∈ P.M.pts, ∃ i, x ∈ (L i).src) :
    ∃ S e m, Union L S e m := by
  have h : ST.Compatible (fun i => (L i).toST) 40 (fun i j => Match (L i) (L j)) :=
    { mem := fun _ _ _ _ => Match.left
      refl := fun _ _ => Match.refl
      diag := fun _ _ _ => Match.self
      symm := fun _ _ _ _ => Match.symm
      trans := fun _ _ _ _ _ _ m => Match.trans m
      closed := fun _ _ _ _ hx hy => closed_graph.of_closure ⟨hx, hy⟩
      germ := by
        intro i j x y m
        obtain ⟨f, hf, -⟩ := m.there
        exact ⟨f, hf.here.openPiece, m.eventually hf⟩ }
  obtain ⟨S, e, g⟩ := ST.glue k1 (fun i => (L i).reg) h
  obtain ⟨x, hx⟩ := hp.ne
  have := (hc x hx).nonempty
  choose! i mem using hc
  exact ⟨S, e, fun x => e (i x) ((L (i x)).mark x), g, fun x hx => ⟨_, mem x hx, rfl⟩⟩

namespace Union

variable {L : I → Side P} {e : (i : I) → L i → S} {m : P.M → S}
  (g : Union L S e m) {x : P.M}
include g

theorem mark_eq {i} (hx : x ∈ (L i).src) : m x = e i ((L i).mark x) := by
  obtain ⟨j, hx', eq⟩ := g.mark _ ((L i).mem hx)
  exact eq.trans ((g.eq ((L j).pt hx') ((L i).pt hx)).mpr (.seam hx' hx))

theorem label {i} (hx : x ∈ P.M.pts) {p} (hp : p ∈ (L i).pts) (eq : m x = e i p) :
    x ∈ (L i).src ∧ p = (L i).mark x := by
  obtain ⟨j, hx', eq'⟩ := g.mark x hx
  exact ((g.eq ((L j).pt hx') hp).mp (eq'.symm.trans eq)).label hx' rfl

theorem real (hx : x ∈ P.M.pts) : RealAt P S m x := by
  obtain ⟨i, hx', -⟩ := g.mark x hx
  exact (((L i).real hx').post ((g.piece i).pieceAt ((L i).pt hx')) (L i).reg g.regular).congr
    (((L i).ev hx').mono fun _ => g.mark_eq)

theorem emb : RelEmbedding P.M.pts S.pts m := by
  refine ⟨fun _ hx => (g.real hx).pt, ?_, fun _ hx => (g.real hx).map.cont, ?_⟩
  · intro x hx y hy eq
    obtain ⟨i, hx', ex⟩ := g.mark x hx
    obtain ⟨hy', he⟩ := g.label hy ((L i).pt hx') (eq.symm.trans ex)
    exact (L i).emb.inj hx' hy' he
  intro x hx l hl ht
  obtain ⟨i, hx', ex⟩ := g.mark x hx
  have h : Tendsto m l (𝓝[S.pts] (m x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, mem_of_superset hl fun _ hy => (g.real hy).pt⟩
  rw [ex] at h
  -- To check the marking has continuous inverse, we may work in piece i.
  have ev : ∀ᶠ y in l, y ∈ (L i).src := by
    filter_upwards [hl, h ((g.piece i).relOpen.2 _ ⟨_, (L i).pt hx', rfl⟩)] with y hy hy'
    obtain ⟨_, hp, eq⟩ := hy'
    exact (g.label hy hp eq.symm).1
  have emb := ((g.piece i).emb.relEmbedding.comp (L i).emb).congr
    (fun _ hy => g.mark_eq hy)
  exact emb.tendsto_inv x hx' l ev ht

theorem r1 : S.Regular 1 := g.regular.of_le k1
theorem r2 : S.Regular 2 := g.regular.of_le k2

theorem seam_iff {i} {p} (hp : p ∈ (L i).pts) :
    p ∈ (L i).seam ↔ e i p ∈ m '' P.M.pts := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (L i).mem hx, g.mark_eq hx⟩
  · rintro ⟨x, hx, eq⟩
    obtain ⟨hx', rfl⟩ := g.label hx hp eq
    exact (L i).mark_mem hx'

theorem base : S.Base (m '' P.M.pts) := by
  have sub := g.emb.maps.image_subset
  refine ⟨sub, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, p, hp, rfl⟩ := g.cover q (sub hq)
    have op := (g.piece i).openPieceAt hp
    exact ((op.coneIsoAt (L i).r1 g.r1 hp).baseAt (L i).r1 g.r1 hp op.onto
      (mem_of_superset self_mem_nhdsWithin (fun _ hx => g.seam_iff hx))).mp
        ((L i).baseOk.face p ((g.seam_iff hp).mpr hq))
  · intro q hq hn
    obtain ⟨i, p, hp, rfl⟩ := g.cover q hq
    exact ((g.piece i).isoAt hp).interior (L i).r1 g.r1
      ((L i).baseOk.interior p hp (fun h => hn ((g.seam_iff hp).mp h)))

theorem vac : S.Vacuum P.Λ := by
  intro q hq
  obtain ⟨i, p, hp, rfl⟩ := g.cover q hq
  exact (((g.piece i).isoAt hp).vacuum_iff (L i).r2 g.r2 hp).mp ((L i).vac _ hp)

/-- Past endpoint property: lift into a piece containing the final point. -/
theorem based : S.Based := by
  intro x hx
  obtain ⟨i, p, hp, eq⟩ := g.cover (x 0) (hx.maps self_mem_Iic)
  have ei := g.piece i
  obtain ⟨y, hy, ey⟩ := (ei.coneEmb (L i).r1 g.r1).lift (L i).r1 g.r1 hx ⟨0, self_mem_Iic⟩
    (fun t ht => image_mono ((L i).past_sub p)
      ((L i).lift ei g.r1 hp (by rw [eq]; exact hx.le ht Icc_subset_Iic_self)))
  obtain ⟨a, ha, ty⟩ := (L i).based y hy
  have ty' := tendsto_nhdsWithin_iff.mpr
    ⟨ty, (eventually_le_atBot 0).mono fun _ ht => hy.maps ht⟩
  exact ⟨_, ei.reg.maps ha, ((ei.reg.cont _ ha).tendsto.comp ty').congr'
    ((eventually_le_atBot 0).mono fun _ ht => ey ht)⟩

theorem sc' (hp : Ready P) : S.SC := by
  apply propagate_sc g.r2 ⟨m '' P.M.pts, g.base.sub,
    (Build.lindelof hp.sc).image_of_continuousOn g.emb.cont⟩ g.base.interior
  intro q hq
  obtain ⟨i, p, pm, rfl⟩ := g.cover q hq
  obtain ⟨_, hx, le⟩ := (L i).foot pm
  exact attached ⟨_, (g.seam_iff le.left).mp hx,
    ((g.piece i).coneEmb (L i).r1 g.r1).le (L i).r1 g.r1 le⟩

end Union

theorem upper_bound (hp : Ready P) (L : I → Side P) (hc : ∀ x ∈ P.M.pts, ∃ i, x ∈ (L i).src) :
    ∃ A : Side P, A.src = P.M.pts ∧ ∀ i, ∃ e, Hom (L i).toCore A.toCore e := by
  obtain ⟨S, e, m, g⟩ := glue hp L hc
  let A : Side P :=
    { toST := S
      mark := m
      reg := g.regular
      vac := g.vac
      src := P.M.pts
      srcOpen := relOpen_self
      emb := g.emb
      real := fun _ => g.real
      sc := g.sc' hp
      baseOk := g.base
      based := g.based }
  exact ⟨A, rfl, fun i => ⟨_, (g.piece i).toPiece, (L i).srcOpen.1,
    fun _ hx => (g.mark_eq hx).symm⟩⟩

/-- Any small family of partial one-sided developments embeds in
another. Supplement the family to cover all initial points and glue. -/
theorem bound (hp : Ready P) (L : I → Side P) :
    ∃ A : Side P, A.src = P.M.pts ∧ ∀ i, ∃ e, Hom (L i).toCore A.toCore e := by
  choose U hU using hp.cover
  obtain ⟨A, src, h⟩ := upper_bound hp
    (Sum.elim L fun x : P.M.pts => (U x x.property).cut)
    fun x hx => ⟨Sum.inr ⟨x, hx⟩, hU x hx⟩
  exact ⟨A, src, fun i => h (.inl i)⟩

/-! ### Small family that suffices -/

/-- If in every family indexed by a certain large set the number
of equivalence classes is bounded, the quotient is small. -/
theorem small_cover {X : Type 1} (r : Setoid X)
    (bound : ∀ f : Set (Set ℕ) → X, ∃ code : Set (Set ℕ) → Set ℕ,
      ∀ a b, code a = code b → r.r (f a) (f b)) :
    ∃ (J : Type) (f : J → X), ∀ x, ∃ j, r.r x (f j) := by
  rcases Function.Embedding.total (Quotient r) (Set (Set ℕ)) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · let g := Equiv.ofInjective _ e.injective
    refine ⟨_, Quotient.out ∘ g.symm, fun x => ⟨g (Quotient.mk r x), Quotient.exact ?_⟩⟩
    rw [Function.comp_apply, g.symm_apply_apply, Quotient.out_eq]
  obtain ⟨code, h⟩ := bound (Quotient.out ∘ e)
  refine False.elim (Function.cantor_injective code fun a b hab => e.injective ?_)
  have eq := Quotient.sound (h a b hab)
  simpa only [Function.comp_apply, Quotient.out_eq] using eq

/-- Universal among Sides. -/
structure Universal (A : Side P) : Prop where
  src : A.src = P.M.pts
  hom : ∀ B : Side P, ∃ e, Hom B.toCore A.toCore e

theorem universal (hp : Ready P) : ∃ A : Side P, Universal A := by
  -- The quotient of pointed Sides by matching is small. Indeed, given
  -- any small family, map into a common A and code points there.
  let r : Setoid ((A : Side P) × A.pts) := {
    r := fun x y => Match x.1 y.1 x.2 y.2
    iseqv := ⟨fun x => .refl x.2.property, Match.symm, fun m => Match.trans m⟩ }
  obtain ⟨J, F, cover⟩ := small_cover r (by
    intro f
    obtain ⟨A, -, h⟩ := bound hp (fun i => (f i).1)
    choose e he using h
    have m i := ((he i).comparison (f i).2.property).matches
    have : SecondCountableTopology A.pts := A.sc
    obtain ⟨u, -, sep⟩ := exists_seq_separating A isOpen_univ A.pts
    refine ⟨fun i => {n | e i (f i).2 ∈ u n}, fun i j eq => (m i).trans (Match.symm ?_)⟩
    rw [sep _ (m i).right _ (m j).right (Set.ext_iff.mp eq)]
    exact m j)
  -- Now take an upper bound for representatives.
  obtain ⟨A, ha, h⟩ := bound hp (fun i => (F i).1)
  obtain ⟨x, -⟩ := hp.ne
  refine ⟨A, ha, fun B => hom_of_all B A (A.mark x) ?_⟩
  intro p pm
  obtain ⟨i, m⟩ := cover ⟨B, p, pm⟩
  obtain ⟨e, he⟩ := h i
  exact ⟨_, Match.trans m (he.comparison m.right).matches⟩

/-! ## Join future and past along the seam -/

theorem flip_germ {e : S → T} {p} (h : S.PieceAt T.rev 40 e p) :
    S.rev.PieceAt T 40 e p := by
  have i := h.rev
  unfold ST.rev at i
  rw [neg_neg] at i
  exact ⟨i, h.reg⟩

theorem flip_piece {e : S → T} (h : S.rev.Piece T 40 e) :
    S.Piece T.rev 40 e := by
  have i := h.rev
  unfold ST.rev at i
  rw [neg_neg] at i
  exact ⟨i, h.reg⟩

theorem Universal.mem (h : Universal A) {x : P.M} (hx : x ∈ P.M.pts) : x ∈ A.src :=
  h.src.symm ▸ hx

theorem Universal.closed (h : Universal A) : RelClosedEmbedding P.M.pts A.pts A.mark := by
  rw [← h.src]
  exact A.closed

theorem Germ.matches {x : P.M} (h : Germ A.toCore B.toCore f x) :
    ∀ᶠ p in 𝓝[A.pts] (A.mark x), Match A B p (f p) :=
  h.comparison.matches.eventually h.comparison

theorem Germ.widen {U : Full P} {e : A → U} {x : P.M}
    (h : Germ A.toCore U.cut.toCore e x) : Germ A.toCore U.toCore e x :=
  (U.incl.germ h.right).comp h

variable {D : Side P.rev}

/-- Local model for joining A to the reverse of D along the seam:
identify them (by germs) with halves of some two-sided U. -/
inductive Model (A : Side P) (D : Side P.rev) (x : P.M) :
    (S : ST) → (A → S) → (D → S) → Prop
  | mk (U : Full P) {f g}
      (hf : Germ A.toCore U.cut.toCore f x)
      (hg : Germ D.toCore U.flip.cut.toCore g x) : Model A D x U.toST f g

theorem good_model {x} {f g} (m : Model A D x S f g) :
    ST.SeamModel A.toST D.rev 40 P.M.pts A.mark D.mark x S f g := by
  obtain @⟨U, f, g, hf, hg⟩ := m
  refine ⟨U.reg, hf.widen.piece, flip_germ hg.widen.piece,
    hf.marks.trans hg.marks.symm, ?_, ?_⟩
  · rw [nhdsWithin_prod_eq]
    refine (hf.matches.prod_mk hg.matches).mono ?_
    rintro z ⟨a, d⟩ eq
    obtain ⟨y, hy, ey⟩ : f z.1 ∈ U.seam := by
      rw [← U.inter_cut]
      exact ⟨a.right, eq.symm ▸ d.right⟩
    exact ⟨y, U.mem hy, (a.symm.label hy ey.symm).2.symm,
      (d.symm.label hy (ey.trans eq).symm).2.symm⟩
  · erw [U.nhds_split]
    refine sup_le_sup hf.openSide.onto ?_
    rw [hf.widen.eq, ← show g (D.mark x) = U.mark x from hg.eq]
    exact hg.openSide.onto

theorem models (hp : Ready P) (ha : Universal A) (hd : Universal D) :
    ST.SeamModels A.toST D.rev 40 P.M.pts A.mark D.mark (Model A D) where
  emb_left := ha.closed
  emb_right := hd.closed
  exists_model x hx := by
    obtain ⟨U, hu⟩ := hp.cover x hx
    obtain ⟨_, hf⟩ := A.germ U.cut (ha.mem hx) hu
    obtain ⟨_, hg⟩ := D.germ U.flip.cut (hd.mem hx) hu
    exact ⟨_, _, _, Model.mk U hf hg⟩
  good _ _ _ _ _ := good_model
  persists := by
    rintro x _ _ _ _ ⟨U, hf, hg⟩
    exact (hf.eventually.and hg.eventually).mono fun _ h => Model.mk U h.1 h.2
  compat := by
    rintro x _ _ _ _ _ _ _ ⟨U, hf, hg⟩ ⟨V, hf', hg'⟩
    obtain ⟨_, h⟩ := U.germ V U.op V.op hf.right hf'.right
    exact ⟨_, by rw [hf.widen.eq]; exact h.piece,
      (h.comp hf.widen).agree hf'.widen (A.round (A.pt hf.left)),
      (h.flip.comp hg.widen).agree hg'.widen (D.round (D.pt hg.left))⟩

theorem join (hp : Ready P) (ha : Universal A) (hd : Universal D) :
    ∃ U : Full P, Final U := by
  have hm := models hp ha hd
  obtain ⟨S, i, j, g⟩ := ST.glueSeam k1 A.reg D.reg.rev A.lc.locallyCompactSpace
    D.lc.locallyCompactSpace hm
  have r1 := g.regular.of_le k1
  have r2 := g.regular.of_le k2
  let m := i ∘ A.mark
  have prem : RelEmbedding P.M.pts S.pts m :=
    g.left.emb.relEmbedding.comp ha.closed.toRelEmbedding
  have eq x (hx : x ∈ P.M.pts) : m x = j (D.mark x) :=
    (g.overlap _ (A.pt (ha.mem hx)) _ (D.pt (hd.mem hx))).mpr ⟨x, hx, rfl, rfl⟩
  -- Along the seam there is no boundary: use the models.
  have seam x (hx : x ∈ P.M.pts) : S.Interior (m x) := by
    obtain ⟨_, _, _, model⟩ := hm.exists_model x hx
    obtain ⟨_, op, -⟩ := g.realize hx model
    obtain ⟨U, -⟩ := model
    exact (op.interior_iff g.regular U.reg k1 (prem.maps hx)).mp
      (U.int (op.reg.mem_pts (prem.maps hx)))
  have openS : S.Open := by
    rw [g.regular.good.open_iff, ← g.cover]
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · by_cases h : p ∈ A.seam
      · obtain ⟨x, hx, rfl⟩ := h
        exact seam x (A.mem hx)
      exact (g.left.isoAt hp).interior A.r1 r1 ((A.interior hp).mpr h)
    · by_cases h : p ∈ D.seam
      · obtain ⟨x, hx, rfl⟩ := h
        exact eq x (D.mem hx) ▸ seam x (D.mem hx)
      exact (g.right.isoAt hp).interior D.r1.rev r1 ((D.interior hp).mpr h)
  have vac : S.Vacuum P.Λ := by
    intro p hp
    rw [← g.cover] at hp
    rcases hp with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩
    · exact ((g.left.isoAt h).vacuum_iff A.r2 r2 h).mp (A.vac _ h)
    · exact ((g.right.isoAt h).vacuum_iff D.r2.rev r2 h).mp (D.vac _ h)
  -- The two seams have common image. Check Cauchy from the sides.
  have pj := flip_piece g.right.toPiece
  have si : i '' A.seam = m '' P.M.pts := by rw [Core.seam, ha.src, image_image]; rfl
  have sj : j '' D.seam = m '' P.M.pts := by
    rw [Core.seam, hd.src, image_image]
    exact (EqOn.image_eq (fun x hx => eq x hx)).symm
  have cauchy : S.Cauchy (m '' P.M.pts) := by
    refine ST.cauchy_of_sides r1 D.r1 A.r1 D.baseOk A.baseOk D.based A.based
      (pj.coneEmb D.r1 r1.rev) (g.left.coneEmb A.r1 r1)
      g.right.relClosed g.left.relClosed ((union_comm _ _).trans g.cover) ?_ sj si
    apply Subset.antisymm
    · rintro _ ⟨⟨y, hy, ey⟩, ⟨x, hx, rfl⟩⟩
      obtain ⟨z, hz, rfl, -⟩ := (g.overlap x hx y hy).mp ey.symm
      exact ⟨z, hz, rfl⟩
    · exact subset_inter (sj ▸ image_mono D.seam_sub) (si ▸ image_mono A.seam_sub)
  -- Conclude: result is a Full; both inclusions are Homs.
  let U : Full P :=
    { toST := S
      reg := g.regular
      vac := vac
      op := openS
      sc := g.sc A.sc D.sc
      mark := m
      src := P.M.pts
      srcOpen := relOpen_self
      emb := prem
      real := fun _ hx => (A.real (ha.mem hx)).post
        (g.left.pieceAt (A.pt (ha.mem hx))) A.reg g.regular
      cauchy := cauchy }
  have hi : Hom A.toCore U.toCore i := ⟨g.left.toPiece, A.srcOpen.1, fun _ _ => rfl⟩
  have hj : Hom D.toCore U.flip.toCore j :=
    ⟨pj, D.srcOpen.1, fun _ hx => (eq _ (D.mem hx)).symm⟩
  refine ⟨U, rfl, fun B => ?_, fun B => ?_⟩
  · obtain ⟨_, h⟩ := ha.hom B
    exact ⟨_, hi.comp h⟩
  · obtain ⟨_, h⟩ := hd.hom B
    exact ⟨_, hj.comp h⟩

/-- Universal development by gluing. -/
public theorem exists_final (hp : Ready P) : ∃ U : Full P, Final U := by
  have rev : Ready P.rev := by
    refine ⟨hp.ne, hp.sc, fun x hx => ?_⟩
    obtain ⟨U, hu⟩ := hp.cover x hx
    exact ⟨U.flip, hu⟩
  obtain ⟨_, ha⟩ := universal hp
  obtain ⟨_, hd⟩ := universal rev
  exact join hp ha hd

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBG

import OAI.Geometry.ExoticSphere.Diagram.LocalExchange
import OAI.Geometry.Skein.FramedCurve.Pushforward
import OAI.Geometry.Skein.PhaseLifting

/-!
Disjoint blue and red framed links carry an additive charge with the red components counted twice.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology FramedFamily TangleCategory EnhancedSewing
open Function hiding support
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

namespace FramedCurve

abbrev Charge (X : Manifold.Collars.OrientedManifold 3) := Hc X.X 2

abbrev pushCharge {X Y : Manifold.Collars.OrientedManifold 3}
    (f : Manifold.Collars.OrientedEmbedding X Y) :=
  push f.embedding 2

end FramedCurve

namespace PhasedTangle

variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Background h M}

def Background.Closed (i : Background h M) : Prop :=
  i.boundary.points = FramedPoints.empty _

abbrev DecoratedTangle.wt (a : DecoratedTangle i) : FramedCurve.Charge M.inside :=
  FramedCurve.cohomologyClass (Inner M) a.tangle.w

def Background.RealizedClosedWeight (i : Background h M) (u : FramedCurve.Charge M.inside) : Prop :=
  i.Closed ∧ ∃ a : DecoratedTangle i, a.wt = u

lemma DecoratedTangle.realizedClosedWeight (a : DecoratedTangle i) (h : i.Closed) :
    i.RealizedClosedWeight a.wt :=
  ⟨h, a, rfl⟩

lemma Background.RealizedClosedWeight.closed {u} (h : i.RealizedClosedWeight u) : i.Closed := h.1

lemma Background.RealizedClosedWeight.forget {u} (h : i.RealizedClosedWeight u) :
    i.forget.RealizedClosedWeight u :=
  ⟨h.1, h.2.choose.forget, h.2.choose_spec⟩

lemma nil_realizedClosedWeight (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) :
    (site (nil h M)).RealizedClosedWeight 0 :=
  ⟨rfl, decoratedTangle EnhancedSewing.emptyTangle, FramedCurve.cohomologyClass_zero _⟩

abbrev IdentityPlacement (i : Background h M) (p : Unary i i) : Prop :=
  (p.placements ()).f = id

variable {J : Type} {N : J → Manifold.Collars.CollaredPiece 2} {s : ∀ j, Background h (N j)}

def Insertion.SupportedOnImages (p : Insertion s i) : Prop :=
  ∀ a x, x ∉ ⋃ j, range (p.placements j).f → (p.insertRaw a).w x = 0

lemma Insertion.supportedOnImages_at (p : Insertion s i) (a)
    (e : ∀ x, x ∉ ⋃ j, range (p.placements j).f → (p.insertRaw a).w x = 0) :
    p.SupportedOnImages :=
  fun a' x hx => (p.insertRaw_eq_off a' a hx).trans (e x hx)

abbrev Insertion.wt [Fintype J] (p : Insertion s i) (u : ∀ j, FramedCurve.Charge (N j).inside) :=
  ∑ j, FramedCurve.pushCharge (p.placements j) (u j)

open FramedCurve

lemma Insertion.sep (p : Insertion s i) (a : ∀ j, Ribbon (Inner (N j))) :
    Ribbon.PairwiseDisjoint (fun j => (a j).place (p.placements j)) :=
  fun _ _ n => (p.disjoint_ranges n).mono (image_subset_range ..) (image_subset_range ..)

abbrev Insertion.fiber [Finite J] (p : Insertion s i) (a : ∀ j, Ribbon (Inner (N j))) :
    Ribbon (Inner M) :=
  Ribbon.many _ (p.sep a)

end PhasedTangle

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology FramedFamily
open Function hiding support

open TangleCategory OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

structure ColoredLink (M : OpenManifold 3) where
  blue : Frame M
  red : Frame M
  compactFramingBlue : CompactFraming M blue
  compactFramingRed : CompactFraming M red
  disjointSupports : Disjoint (support blue) (support red)

namespace ColoredLink

variable {M : OpenManifold 3}

abbrev s (m : ColoredLink M) := support m.blue ∪ support m.red

lemma ext {m n : ColoredLink M} (b : m.blue = n.blue) (r : m.red = n.red) :
    m = n := by cases m; cases n; congr

abbrev charge [T2Space M.X] (m : ColoredLink M) :=
  cohomologyClass M m.blue + (cohomologyClass M m.red + cohomologyClass M m.red)

def blueLink (w : Frame M) (t : CompactFraming M w) : ColoredLink M :=
  ⟨w, 0, t, CompactFraming.zero _, by simp [support]⟩

def redLink (w : Frame M) (t : CompactFraming M w) : ColoredLink M :=
  ⟨0, w, CompactFraming.zero _, t, by simp [support]⟩

abbrev empty (M : OpenManifold 3) := blueLink 0 (CompactFraming.zero M)

lemma blueLink_s (w : Frame M) (t) : (blueLink w t).s = support w := by simp [s, blueLink, support]

lemma redLink_s (w : Frame M) (t) : (redLink w t).s = support w := by simp [s, redLink, support]

lemma charge_blueLink [T2Space M.X] (w : Frame M) (t) :
    (blueLink w t).charge = cohomologyClass M w := by simp [ColoredLink.charge, blueLink, cohomologyClass_zero]

lemma charge_empty [T2Space M.X] : (ColoredLink.empty M).charge = 0 := by
  rw [ColoredLink.empty, charge_blueLink, cohomologyClass_zero]

variable {m n : ColoredLink M}

lemma sep_blue (d : Disjoint m.s n.s) : Disjoint (support m.blue) (support n.blue) :=
  d.mono subset_union_left subset_union_left

lemma sep_red (d : Disjoint m.s n.s) : Disjoint (support m.red) (support n.red) :=
  d.mono subset_union_right subset_union_right

def union (m n : ColoredLink M) (d : Disjoint m.s n.s) : ColoredLink M where
  blue := m.blue + n.blue
  red := m.red + n.red
  compactFramingBlue := m.compactFramingBlue.add n.compactFramingBlue (sep_blue d)
  compactFramingRed := m.compactFramingRed.add n.compactFramingRed (sep_red d)
  disjointSupports := by
    rw [supp_join (sep_blue d), supp_join (sep_red d)]
    exact (m.disjointSupports.union_right (d.mono subset_union_left subset_union_right)).union_left
      ((d.symm.mono subset_union_left subset_union_right).union_right n.disjointSupports)

lemma union_s (d : Disjoint m.s n.s) : (m.union n d).s = m.s ∪ n.s := by
  show support (m.blue + _) ∪ support (m.red + _) = _
  rw [supp_join (sep_blue d), supp_join (sep_red d)]
  exact union_union_union_comm ..

lemma charge_union [T2Space M.X] (d : Disjoint m.s n.s) :
    (m.union n d).charge = m.charge + n.charge := by
  simp only [ColoredLink.charge, union, m.compactFramingBlue.cohomologyClass_add
      n.compactFramingBlue (sep_blue d),
    m.compactFramingRed.cohomologyClass_add n.compactFramingRed (sep_red d)]
  abel

section Place
variable {X Y : Manifold.Collars.OrientedManifold 3}

def place (m : ColoredLink X.toOpenManifold) (f : Manifold.Collars.OrientedEmbedding X Y) :
    ColoredLink Y.toOpenManifold where
  blue := pushFrame f m.blue
  red := pushFrame f m.red
  compactFramingBlue := m.compactFramingBlue.pushesFrame f
  compactFramingRed := m.compactFramingRed.pushesFrame f
  disjointSupports := by
    rw [(PushesFrame.canonical ..).supp_eq, (PushesFrame.canonical ..).supp_eq]
    exact disjoint_image_of_injective f.inj m.disjointSupports

lemma place_s (m : ColoredLink X.toOpenManifold) (f : Manifold.Collars.OrientedEmbedding X Y) :
    (m.place f).s = f.f '' m.s := by
  simp only [s, place, (PushesFrame.canonical ..).supp_eq, image_union]

lemma charge_place (m : ColoredLink X.toOpenManifold) (f : Manifold.Collars.OrientedEmbedding X Y) :
    (m.place f).charge = push f.embedding 2 m.charge := by
  simp only [ColoredLink.charge, place, (PushesFrame.canonical ..).cohomologyClass_eq
      m.compactFramingBlue,
    (PushesFrame.canonical ..).cohomologyClass_eq m.compactFramingRed, map_add]

end Place

abbrev SmoothFamily (p : ℝ → ColoredLink M) :=
  CompactFamily R M seg (fun t => (p t).blue) ∧
  CompactFamily R M seg (fun t => (p t).red)

def Isotopic (m n : ColoredLink M) : Prop := ∃ p, p 0 = m ∧ p 1 = n ∧ SmoothFamily p

end ColoredLink

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology FramedFamily
open Function hiding support

open TangleCategory OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

namespace ColoredLink

variable {J : Type} {X : OpenManifold 3} [T2Space X.X]

abbrev Sep (m : J → ColoredLink X) := Pairwise fun i j => Disjoint (m i).s (m j).s

private lemma part (m : J → ColoredLink X) (d : Sep m) (t : Finset J) :
    ∃ n : ColoredLink X, n.blue = ∑ j ∈ t, (m j).blue ∧
      n.red = ∑ j ∈ t, (m j).red ∧
      n.s = ⋃ j ∈ t, (m j).s ∧
      n.charge = ∑ j ∈ t, (m j).charge := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨ColoredLink.empty X,by simp [ColoredLink.empty,blueLink],by simp [ColoredLink.empty,blueLink],
      by simp [ColoredLink.empty,blueLink_s,support],by simp [charge_empty]⟩
  | @insert i t ni ih =>
    obtain ⟨n, b, r, s, w⟩ := ih
    have dis : Disjoint (m i).s n.s := by
      simp only [s, disjoint_iUnion_right]
      intro j hj
      exact d (ne_of_mem_of_not_mem hj ni).symm
    refine ⟨(m i).union n dis, ?_⟩
    simp [charge_union, union_s, ni, s, w]
    exact ⟨congrArg ((m i).blue + ·) b, congrArg ((m i).red + ·) r⟩

variable [Fintype J]

/-- Disjoint union. -/
def many (m : J → ColoredLink X) (d : Sep m) : ColoredLink X :=
  (part m d Finset.univ).choose

variable {m : J → ColoredLink X}

lemma many_blue (d : Sep m) : (many m d).blue = ∑ j, (m j).blue :=
  (part _ d _).choose_spec.1

lemma many_red (d : Sep m) : (many m d).red = ∑ j, (m j).red :=
  (part _ d _).choose_spec.2.1

lemma many_charge (d : Sep m) : (many m d).charge = ∑ j, (m j).charge :=
  (part _ d _).choose_spec.2.2.2

variable {N : J → Manifold.Collars.OrientedManifold 3} {Y : Manifold.Collars.OrientedManifold 3}
  (f : ∀ j, Manifold.Collars.OrientedEmbedding (N j) Y)

abbrev DisjointRanges :=
  Pairwise fun i j => Disjoint (range (f i).f) (range (f j).f)

abbrev pack (d : DisjointRanges f) (m : ∀ j, ColoredLink (N j).toOpenManifold) :
    ColoredLink Y.toOpenManifold :=
  many (fun j => (m j).place (f j)) fun i j n => by
    simp only [place_s]
    exact (d n).mono (image_subset_range ..) (image_subset_range ..)

lemma charge_pack (d : DisjointRanges f) (m : ∀ j, ColoredLink (N j).toOpenManifold) :
    (pack f d m).charge = ∑ j, pushCharge (f j) (m j).charge := by
  simp [pack, many_charge, charge_place, pushCharge]

end ColoredLink

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology FramedFamily
open Function hiding support

open TangleCategory

variable {m n : ℕ} {M : OpenManifold m} {P : OpenManifold n} {s : Set P.X}
    {a b : P.X → Frame M}

lemma family_add (h : CompactFamily P M s a) (k : CompactFamily P M s b)
    (d : ∀ t ∈ s, Disjoint (support (a t)) (support (b t))) :
    CompactFamily P M s (a + b) := by
  constructor
  · intro z m
    by_cases e : z.2 ∈ support (a z.1)
    · apply (h.1 _ m).congr
      filter_upwards [(k.1 _ m).off m (disjoint_left.mp (d _ m) e)]
        with y n
      rw [Pi.add_apply, Pi.add_apply, zero_of_off n, add_zero]
    · apply (k.1 _ m).congr
      filter_upwards [(h.1 _ m).off m e] with y n
      rw [Pi.add_apply, Pi.add_apply, zero_of_off n, zero_add]
  · obtain ⟨K, c, a⟩ := h.2
    obtain ⟨L, g, b⟩ := k.2
    exact ⟨_, c.union g, fun t m => by
      rw [Pi.add_apply, supp_join (d _ m)]
      exact union_subset_union (a _ m) (b _ m)⟩

lemma family_const (s : Set P.X) {w} (tw : CompactFraming M w) :
    CompactFamily P M s (fun _ => w) :=
  ⟨fun _ _ => (tw.frameRegularity _).family, _, tw.compact, fun _ _ => subset_rfl⟩

lemma family_closed (h : RegularFamily P M s a) (cs : IsClosed s) :
    IsClosed (total s (support ∘ a)) := by
  refine isClosed_iff_frequently.mpr fun z f => ?_
  have t : z.1 ∈ s := isClosed_iff_frequently.mp (cs.preimage continuous_fst)
    z (f.mono fun _ => And.left)
  refine ⟨t, by_contradiction fun g => ?_⟩
  obtain ⟨x, ⟨m, n⟩, p⟩ := (f.and_eventually
    (eventually_nhdsWithin_iff.mp ((h _ t).off t g))).exists
  exact p m n

lemma family_total [T2Space P.X] (h : CompactFamily P M s a)
    (cs : IsCompact s) :
    IsCompact (total s (support ∘ a)) :=
  let ⟨_, c, i⟩ := h.2
  (cs.prod c).of_isClosed_subset (family_closed h.1 cs.isClosed)
    fun _ m => ⟨m.1, i _ m.1 m.2⟩

lemma family_mk (h : RegularFamily P M s a)
    (c : IsCompact (total s (support ∘ a))) :
    CompactFamily P M s a :=
  ⟨h, _, c.image continuous_snd, fun x m y n => ⟨(x, y), ⟨m, n⟩, rfl⟩⟩

lemma family_compactFraming (h : CompactFamily P M s a) {x} (m : x ∈ s) :
    CompactFraming M (a x) := by
  have n y := (h.1 (x, y) m).slice m
  obtain ⟨_, c, i⟩ := h.2
  refine ⟨n, c.of_isClosed_subset ?_ (i x m)⟩
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y k => ?_)
  exact (n y).off k

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology FramedFamily
open Function hiding support

open Manifold.TangentOrientation Manifold.Cutting TangleCategory OAI.Topology.HermitianLine
  OAI.Topology.HermitianLine.Hc
open scoped _root_.Manifold

variable {M : OpenManifold 3}

def Ribbon.LocalPrism (o : Orientation.Field M) (a b : Ribbon M) : Prop :=
  ∃ (k : ExoticSphere.Diagram.Prism) (f : ExoticSphere.Diagram.Solid → M.X),
    (∀ x ∈ k.block, Manifold.Orientation.PreservesOrientationAt
        ExoticSphere.Diagram.spaceOrientation o f x) ∧ InjOn f k.block ∧
    IsConnected (k.block ∩ (f ⁻¹' a.s)) ∧
    (∃ z, ∀ x ∈ k.block, f x ∈ a.s →
      x ∈ k.center ∧ x.2 = z ∧ ∃ r : ℝ, 0 < r ∧
        a.v (f x) = r • derivAt ExoticSphere.Diagram.ambientSpace M f x ExoticSphere.Diagram.vertical) ∧
    b.s = a.s \ (f '' k.block) ∧ EqOn a.v b.v b.s

open Skein Manifold.Surface

/-- Circle times meridian plane in normal order (z,−y) in x,y,z conventions. -/
abbrev SolidTorusChart := smoothCircle.prod (TangleCategory.Euclidean 2)

def solidTorusWindingNumber : Orientation.Field SolidTorusChart :=
  Manifold.Orientation.leftFirst Manifold.Orientation.circleOrientation
    (Manifold.Collars.euclidean 2).orientation

/-- Integer charging a single-strand framing twist from a to b. In a positive tube chart along
that strand, n = meridian winding increase. -/
def Ribbon.Twist (o : Orientation.Field M) (a b : Ribbon M) (n : ℤ) : Prop :=
  a.s = b.s ∧
  ∃ (f : SolidTorusChart.X → M.X),
    (∀ t, Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber o f (t, 0)) ∧
    Injective (fun t => f (t, 0)) ∧
    (∀ t, f (t, 0) ∈ a.s) ∧
    EqOn a.v b.v (range (fun t => f (t, 0)))ᶜ ∧
    ∃ (x y : Circle → ModelSpace SolidTorusChart),
      (∀ t, derivAt SolidTorusChart M f (t, 0) (x t) = a.v (f (t, 0))) ∧
      (∀ t, derivAt SolidTorusChart M f (t, 0) (y t) = b.v (f (t, 0))) ∧
      let xd := fun t => SeparatingCut.Phases.unitDirection (x t).2
      let yd := fun t => SeparatingCut.Phases.unitDirection (y t).2
      ∃ (c : Continuous xd) (d : Continuous yd), n = degreeMap yd d - degreeMap xd c

/-- Charted core frame of given sign. -/
structure ParallelFraming (f : SolidTorusChart.X → M.X) (v : Skein.Euclidean 2) (pos : Bool)
    (w : Frame M) :
    Prop where
  support : support w = range (fun t => f (t, v))
  first (t) (u : ModelSpace SolidTorusChart) : pullFrame SolidTorusChart f w (t,v) u 0 = (show Skein.Euclidean 2 from u.2) 0
  second (t) (u : ModelSpace SolidTorusChart) : pullFrame SolidTorusChart f w (t, v) u 1 =
    (if pos then (show Skein.Euclidean 2 from u.2) 1 else -(show Skein.Euclidean 2 from u.2) 1)

def ColoredLink.Cancel (o : Orientation.Field M) (m n : ColoredLink M) : Prop :=
  ∃ (f : SolidTorusChart.X → M.X),
    (∀ x, ‖x.2‖ < 1 → Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber o f x) ∧
    InjOn f {x | ‖x.2‖ < 1} ∧
    let p := (EuclideanSpace.single 1 (1/2) : Skein.Euclidean 2)
    ParallelFraming f (-p) false m.blue ∧ ParallelFraming f p true m.red ∧
    ParallelFraming f (-p) true n.blue ∧ n.red = 0

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology FramedFamily
open Function hiding support

open EnhancedSewing OAI.Topology.HermitianLine OAI.Topology.AffinePlot Manifold.Cutting
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Set E} {M : Manifold.Collars.CollaredPiece 2}

private lemma phaseSolution (hs : Cell s)
    {c : E → Background .lifted M} {a : ∀ t, DecoratedTangle (c t).forget}
    (hc : BackgroundFamilyOn (vec E) s c) (ha : DecoratedTangleFamilyOn (vec E) s a)
    (p : s) (w : DecoratedTangle (c p)) (e : w.forget = a p) :
    ∃ v, PhaseTail s (fun t => (c t).boundary.phase) v ∧
      (decoratedTangleLine (vec E) s c a).SectionOn v (Prod.fst ⁻¹' s) ∧ v ∘ Prod.mk p.val =
        w.phase := by
  let := locallyCompact_interior M.inside
  obtain ⟨f, hf⟩ := PhaseTail.exists (b := fun t => (c t).boundary.phase) (s := s)
    (hc.boundary.trivialAtInfinity.mono fun _ h t ts => congrArg Fiber.phase (h t ts).2)
  have tail : BundleAtInfinity (E := E) (decoratedTangleLine (vec E) s c a) f s :=
    BundleAtInfinity.of_tail (decoratedTangleLine_locallyTrivial hc ha) (decoratedTangleLine_tail hc ha hf)
  obtain ⟨v, o, t, y⟩ := tail.fill hs p (· = w.phase)
    (.inl ⟨_, decoratedTangleLine_start ha hf p.prop w e, rfl⟩)
  exact ⟨v, hf.congr t, o, y⟩

lemma DecoratedTangleFamily.lift_point (hs : Cell s)
    {c : s → Background .lifted M} {a : ∀ t, DecoratedTangle (c t).forget}
    (hc : BackgroundFamily (vec E) c) (ha : DecoratedTangleFamily (vec E) a)
    (p : s) (w : DecoratedTangle (c p)) (e : w.forget = a p) :
    ∃ l : ∀ t, DecoratedTangle (c t), DecoratedTangleFamily (vec E) l ∧ (∀ t, (l t).forget = a t) ∧
      l p = w := by
  obtain ⟨ρ, hρ⟩ := exists_retract hs.nonempty
  have H := hc ρ hρ
  have K := ha ρ hρ
  obtain ⟨w', e', u⟩ :
      ∃ w' : DecoratedTangle (c (ρ p)), w'.forget = a (ρ p) ∧ w'.phase = w.phase := by
    rw [hρ p]; exact ⟨w, e, rfl⟩
  obtain ⟨v, hv, o, y⟩ := phaseSolution hs H K p w' e'

  have solve (z : s) :
      ∃ l : DecoratedTangle (c z), l.forget = a z ∧ l.phase = v ∘ Prod.mk z.val := by
    have r := decoratedTangleLine_solution K hv o z.prop
    rwa [hρ z] at r
  choose l el g using solve
  have hw : DecoratedTangleFamilyOn (vec E) s (fun t => l (ρ t)) :=
    decoratedTangleLine_familyOn H K hv o (fun t => el _) (fun z zs => by rw [g, hρ.fix zs])
  refine ⟨l, ?_, el, ?_⟩
  · let good (b : s → s) := DecoratedTangleFamily (vec E) (fun t => l (b t))
    exact (congrArg good (show ρ ∘ Subtype.val = id from funext hρ)).mp hw.family
  · have eq :=
      congrArg (fun z : DecoratedTangle (c p).forget => z.field.frame) ((el p).trans e.symm)
    exact DecoratedTangle.ext (Field.ext eq ((g p).trans (y.trans u)))

end

end OAI.Geometry.Skein.PhasedTangle

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology FramedFamily
open Function hiding support

open EnhancedSewing OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc OAI.Topology.AffinePlot
  Manifold.Cutting TangleCategory Skein
open FramedCurve

variable {M : Manifold.Collars.CollaredPiece 2} {h : PhaseMode} {i : Background h M}
  {w : Frame (Inner M)}

lemma Background.Closed.zero (cl : i.Closed) : i.boundary.points.w = 0 :=
  congrArg FramedPoints.w cl

lemma eventually_zero (tw : CompactFraming (Inner M) w) : ∀ᶠ x in cocompact M.inside.X, w x = 0 :=
  mem_of_superset tw.compact.compl_mem_cocompact (fun _ n => not_not.mp n)

lemma Background.Closed.flat {i : Background .bare M} (cl : i.Closed) :
    ∃ a : DecoratedTangle i, a.tangle.w = 0 := by
  refine ⟨realize (a := makeField 0 1)
    (fun x => ⟨regularFrameAt_zero,fun _ => rfl, by simp⟩) (.of_forall fun _ => rfl) ?_,rfl⟩
  exact .of_forall fun _ => MatchesBoundary.sep.mpr
    ⟨by change pullFrame _ _ 0 _ = pullFrame _ _ i.boundary.points.w _; rw [cl.zero,pullFrame_zero,pullFrame_zero],
      (congrFun i.boundary.u_one _).symm⟩

lemma DecoratedTangle.compactSupport (a : DecoratedTangle i) (cl : i.Closed) :
    CompactFraming (Inner M) a.tangle.w := by
  obtain ⟨b, eb⟩ := Background.Closed.flat (i := i.forget) cl
  have q : ∀ᶠ x in cocompact M.inside.X, a.tangle.w x = 0 :=
    (a.forget.agree b).mono fun _ e => (congrArg Fiber.frame e).trans (congrFun eb _)
  obtain ⟨K, hK, h⟩ := mem_cocompact.mp q
  have t := regularFrameAt_tangle a.tangle
  exact ⟨t, hK.of_isClosed_subset (closed_of_regularFrameAt t)
      (fun _ m => by_contradiction fun n => m (h n))⟩

lemma Background.Closed.exists_tangle_with_framing {i : Background .bare M} (cl : i.Closed)
    (tw : CompactFraming (Inner M) w) : ∃ a : DecoratedTangle i, a.tangle.w = w := by
  obtain ⟨a, e⟩ := cl.flat
  refine ⟨realizeNear (a := makeField w 1)
    (fun x => ⟨tw.frameRegularity x,fun _ => rfl,by simp⟩) a ?_,rfl⟩
  exact (eventually_zero tw).mono fun x t =>
    Fiber.ext (t.trans (congrFun e x).symm) (congrFun a.phase_one x).symm

lemma DecoratedTangle.isSection {i : Background .lifted M} (a : DecoratedTangle i) :
    (PhasedTangle.line i.phases * phaseLine (Inner M) a.tangle.w).IsSection a.phase :=
  fun x => (a.compatible x).phased rfl

lemma Background.RealizedClosedWeight.unique {i : Background .lifted M} {u v}
    (p : i.RealizedClosedWeight u) (q : i.RealizedClosedWeight v) :
    u = v := by
  obtain ⟨cl, a, rfl⟩ := p
  obtain ⟨_, b, rfl⟩ := q
  apply sub_eq_zero.mp
  refine ((a.compactSupport cl).pic.div (b.compactSupport cl).pic).eq_zero.mpr ⟨a.phase/b.phase, ?_,
      ?_⟩
  · simpa only [mul_div_mul_left_eq_div] using a.isSection.div b.isSection
  · exact (a.agree b).mono fun _ e => div_eq_one.mpr (congrArg Fiber.phase e)

lemma Background.RealizedClosedWeight.exists_tangle_with_framing (tw : CompactFraming (Inner M) w)
    (p : i.RealizedClosedWeight (cohomologyClass (Inner M) w)) :
    ∃ a : DecoratedTangle i, a.tangle.w = w := by
  cases h
  · exact p.closed.exists_tangle_with_framing tw
  obtain ⟨cl, a, e⟩ := p
  have t := a.compactSupport cl
  obtain ⟨u, hu, h⟩ := (tw.pic.div t.pic).eq_zero.mp (sub_eq_zero.mpr e.symm)
  have z := hu.mul a.isSection
  rw [show phaseLine (Inner M) w / phaseLine (Inner M) a.tangle.w * _ = PhasedTangle.line i.phases *
      phaseLine (Inner M) w by
    rw [mul_comm (PhasedTangle.line i.phases), ← mul_assoc, div_mul_cancel, mul_comm]] at z
  refine ⟨realizeNear (a := makeField w (u * a.phase))
    (fun x => ⟨tw.frameRegularity x, by simp, fun _ => z x⟩) a ?_,rfl⟩
  filter_upwards [eventually_zero tw, eventually_zero t, h] with x b c d
  exact Fiber.ext (b.trans c.symm) (show u x * a.phase x =
      a.phase x by rw [d, Pi.one_apply, one_mul])

lemma Background.Closed.undecorated_family {k} {P : OpenManifold k} {s : Set P.X}
    {w : P.X → Frame (Inner M)} {i : Background .bare M} (cl : i.Closed)
    (h : CompactFamily P (Inner M) s w) :
    ∃ a : s → DecoratedTangle i, DecoratedTangleFamily P a ∧ ∀ t, (a t).tangle.w = w t := by
  choose a e using fun t : s => cl.exists_tangle_with_framing (family_compactFraming h t.prop)
  refine ⟨a, fun ρ hρ => ?_, e⟩
  have q : CompactFamily P (Inner M) s (fun x => (a (ρ x)).tangle.w) :=
    h.congr (fun _ hx => by rw [e, hρ.fix hx])
  obtain ⟨b, eb⟩ := cl.flat
  refine (DecoratedTangleFamilyOn.const b).of_near ?_ (fun z hz =>
    ⟨q.1 z hz, fun _ => congrFun (DecoratedTangle.phase_one _) _, by simp⟩)
  obtain ⟨K, hK, t⟩ := q.2
  exact mem_of_superset hK.compl_mem_cocompact fun x n _ hx =>
    Fiber.ext ((by_contradiction (fun m => n (t _ hx m)) : (a _).tangle.w x = 0).trans (congrFun eb x).symm)
      ((congrFun (DecoratedTangle.phase_one _) x).trans (congrFun b.phase_one x).symm)

lemma Background.Closed.family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (cl : i.Closed) (hs : Cell s)
    {w : E → Frame (Inner M)} (q : CompactFamily (vec E) (Inner M) s w)
    (p : s) (x : DecoratedTangle i) (e : x.tangle.w = w p) :
    ∃ a : s → DecoratedTangle i, DecoratedTangleFamily (vec E) a ∧ (∀ t, (a t).tangle.w = w t) ∧
      a p = x := by
  cases h
  · obtain ⟨a, f, t⟩ := cl.undecorated_family q
    exact ⟨a, f, t, DecoratedTangle.unphased_ext (tangle_ext ((t p).trans e.symm))⟩
  · obtain ⟨b, f, t⟩ := Background.Closed.undecorated_family (i := i.forget) cl q
    obtain ⟨a, g, m, n⟩ := f.lift_point hs (BackgroundFamily.const i) p x
      (DecoratedTangle.unphased_ext (tangle_ext (e.trans (t p).symm)))
    exact ⟨a, g, (fun z => by
      change (a z).forget.tangle.w = _
      rw [m, t]), n⟩

end

end OAI.Geometry.Skein.PhasedTangle

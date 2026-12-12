import OAI.Geometry.ExoticSphere.Diagram.CorrectionLinks
import OAI.Geometry.ExoticSphere.Disk.CrossingFactors
import OAI.Geometry.ExoticSphere.Disk.RegularRadii
import OAI.Geometry.ExoticSphere.Disk.StrandExchange
import OAI.Geometry.Skein.FramedCurve.Winding

/-!
Marked charts and decorated frames realize compatible boundary matchings and their reflections.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

structure MarkedMatching where
  marks : Type
  b : Coloring marks

abbrev markedMatching {I : Type} (b : Coloring I) : MarkedMatching := ⟨I, b⟩

abbrev MarkedMatching.Fits (a : MarkedMatching) (p : Ends) :=
  Finite a.marks ∧ a.b.Fits p

abbrev MarkedMatching.addCircle (a : MarkedMatching) := markedMatching a.b.addCircle

def MarkedMatching.Same (a b : MarkedMatching) : Prop :=
  ∃ e : a.marks ≃ b.marks, a.b.Similar (b.b.reindex e)

namespace MarkedMatching.Same

variable {a b c : MarkedMatching}

lemma refl (a : MarkedMatching) : a.Same a :=
  ⟨.refl _, .refl _⟩

lemma symm (h : a.Same b) : b.Same a := by
  obtain ⟨e, t⟩ := h
  refine ⟨e.symm, Coloring.Similar.trans ?_ (t.symm.reindex e.symm)⟩
  change b.b.Similar (b.b.reindex (e ∘ e.symm))
  rw [Equiv.self_comp_symm]; exact .refl _

lemma fits (h : a.Same b) {p} (f : a.Fits p) : b.Fits p :=
  letI := f.1; let ⟨e, t⟩ := h.symm
  ⟨Finite.of_equiv _ e.symm, (f.2.reindex _).similar t.symm⟩

end MarkedMatching.Same

inductive EquivalentMatching : MarkedMatching → MarkedMatching → Prop
  | same {a b} : a.Same b → EquivalentMatching a b
  | addCircle (a) : EquivalentMatching a a.addCircle
  | symm {a b} : EquivalentMatching a b → EquivalentMatching b a
  | trans {a b c} : EquivalentMatching a b → EquivalentMatching b c → EquivalentMatching a c

lemma EquivalentMatching.refl (a) : EquivalentMatching a a := .same (.refl _)

variable {M : OpenManifold 3} {o : Orientation.Field M} {I : Type}

structure MarkedChart {M : OpenManifold 3} (o : Orientation.Field M) where
  c : Chart o
  p : Ends
  a : MarkedMatching

structure DecoratedFrame {M : OpenManifold 3} (o : Orientation.Field M) where
  w : Frame M
  ix : Type
  slots : ix → MarkedChart o

abbrev decoratedFrame (w : Frame M) (s : I → MarkedChart o) : DecoratedFrame o :=
  ⟨w, I, s⟩

abbrev emptySlots (o : Orientation.Field M) (w : Frame M) : DecoratedFrame o :=
  decoratedFrame w Empty.elim

abbrev singleSlot (w : Frame M) (c : Chart o) (p : Ends) (a : MarkedMatching) : DecoratedFrame o :=
  decoratedFrame w fun _ : Unit => ⟨c, p, a⟩

abbrev chartPresentation (c : I → Chart o) (w : Frame M) : DecoratedFrame o :=
  decoratedFrame w fun i => ⟨c i, doubleEnds, markedMatching .capCup⟩

namespace DecoratedFrame

variable (s : DecoratedFrame o)

abbrev c := MarkedChart.c ∘ s.slots

abbrev p := MarkedChart.p ∘ s.slots

abbrev a := MarkedChart.a ∘ s.slots

structure Legal : Prop where
  finite : Finite s.ix
  tidy : CompactFraming M s.w
  fits_slot : DisjointSlots s.p s.c s.w
  fits (i) : (s.a i).Fits (s.p i)

def Match (t : DecoratedFrame o) : Prop :=
  ∃ e : s.ix ≃ t.ix, ∀ i,
    (s.c i).f =ᶠ[𝓝ˢ barrel] (t.c (e i)).f ∧
    s.p i = t.p (e i) ∧ EquivalentMatching (s.a i) (t.a (e i))

def Mirror (t : DecoratedFrame o) : Prop :=
  s.Match t ∧ EqOn s.w t.w (exterior s.c)

lemma Match.refl : s.Match s := ⟨.refl _, fun _ => ⟨.rfl, rfl, .refl _⟩⟩

lemma Mirror.refl : s.Mirror s := ⟨.refl _, fun _ _ => rfl⟩

end DecoratedFrame

lemma legal_chartPresentation [T2Space M.X] [Finite I]
    {m : ColoredLink M} {c : I → Chart o} {w}
    (h : CompletePresentation m c w) : (chartPresentation c w).Legal :=
  ⟨‹Finite I›, h.tidy, h.realizesFrame,
    fun _ => ⟨inferInstanceAs (Finite Unit), Coloring.capCup_fits rfl rfl rfl⟩⟩

lemma legal_singleSlot {w} {c : Chart o} {p a}
    (t : CompactFraming M w) (h : c.boundaryGerm p w) (k : MarkedMatching.Fits a p) :
    (singleSlot w c p a).Legal :=
  ⟨inferInstanceAs (Finite Unit), t,
    ⟨fun _ _ n => False.elim (n (Subsingleton.elim ..)), fun _ => h⟩, fun _ => k⟩

lemma legal_emptySlots (o : Orientation.Field M) {w} (t : CompactFraming M w) :
    (emptySlots o w).Legal :=
  ⟨inferInstanceAs (Finite Empty), t, ⟨fun i => Empty.elim i, fun i => Empty.elim i⟩,
      fun i => Empty.elim i⟩

lemma mirror_singleSlot {v w} {c : Chart o} {p a b}
    (e : EqOn v w c.slotᶜ) (f : EquivalentMatching a b) :
    (singleSlot v c p a).Mirror (singleSlot w c p b) :=
  ⟨⟨.refl _, fun _ => ⟨.rfl, rfl, f⟩⟩, fun _ m => e (exterior_iff.mp m ())⟩

end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

variable {J : Type} {p : J → Ends} {q : Ends} {c : J → Inset} {w : BarrelFrame}

abbrev plug (k : Barrel.Configuration p q c w) (a : J → MarkedMatching) : MarkedMatching :=
  markedMatching (k.matching (fun j => (a j).b))

/-- Given a case, to split it at an axial seam with through framing, *all* slots contained in
the left part. -/
def Bar (_ : Barrel.Configuration p q c w) (a : J → MarkedMatching)
    (g : CylinderReparam.OrderedPair) (m : Boundary) (b : MarkedMatching) : Prop :=
  Stacking q.l m q.r g w ∧
  Barrel.Tangle ⟨m, q.r⟩ ((rescale g.r).read w) ∧
  ∃ d : J → Inset, ∃ l : Barrel.Configuration p ⟨q.l, m⟩ d ((rescale g.l).read w),
    (∀ j, EqOn ((rescale g.l).f ∘ (d j).f) (c j).f bore) ∧
    l.Planar ∧ l.Vertical ∧ (plug l a).Same b

inductive Replacement (k : Barrel.Configuration p q c w) (a : J → MarkedMatching) :
    MarkedMatching → Degree → Prop
  | planar : k.Planar → k.Vertical → Replacement k a (plug k a) 0
  | flat [IsEmpty J] :
      Flat w → PositiveVertical w → Replacement k a (markedMatching k.toTangle.matching) 0
  | twist [IsEmpty J] (n) :
      q.l.signs = [true] → CrossingData w [] → WindingTurn w n →
      Replacement k a (markedMatching (.through 1)) (0, -n)
  | cross {g : CylinderReparam.OrderedPair} {m : Boundary} {s u v e} :
      Bar k a g m (markedMatching (.capCupThrough u v)) →
      m.signs = capCupThroughRow true s v →
      CrossingData ((rescale g.r).read w) (crossingOrder v e) →
      PositiveVertical ((rescale g.r).read w) →
      Replacement k a (markedMatching (.capCupThrough u (!v))) (writheShift (-Matching.sign (if s then e else !e)))
  | twistStrands {g : CylinderReparam.OrderedPair} {m : Boundary} {e} :
      Bar k a g m (markedMatching .capCup) →
      m.signs = [true, true] →
      CrossingData ((rescale g.r).read w) [(0, e), (0, e)] →
      WindingTurn ((rescale g.r).read w) (Matching.sign e) →
      Replacement k a (markedMatching .capCup) (writheShift (-2*Matching.sign e))

variable {M : OpenManifold 3} {o : Orientation.Field M} {I : Type}

def CanReplace (v : Frame M) (s : J → MarkedChart o)
    (d : Chart o) (q : Ends) (b : MarkedMatching) (n : Degree) : Prop :=
  ∃ e : J → Inset, ∃ k : Barrel.Configuration (MarkedChart.p ∘ s) q e (d.read v),
    (∀ j, EqOn (d.f ∘ (e j).f) (s j).c.f bore) ∧
    Replacement k (MarkedChart.a ∘ s) b n

abbrev plusOne (d : Chart o) (q : Ends) (b : MarkedMatching)
    (t : I → MarkedChart o) : Option I → MarkedChart o :=
  fun i => i.elim ⟨d, q, b⟩ t

inductive ChangePresentation : DecoratedFrame o → DecoratedFrame o → Degree → Prop
  | match_slots {s t} :
      s.Match t → s.w = t.w → ChangePresentation s t 0
  | group {J I : Type} {v} {s : J → MarkedChart o} {t : I → MarkedChart o} {d q b n} :
      CanReplace v s d q b n →
      (∀ i, Disjoint d.area (t i).c.area) →
      ChangePresentation (decoratedFrame v (Sum.elim s t)) (decoratedFrame v (plusOne d q b t)) n

  | peak {s s' t t' m n} :
      t.Legal → ChangePresentation s s' m → ChangePresentation t t' n →
      s'.Mirror t' → ChangePresentation s t (m - n)
  | trans {s t u m n} :
      ChangePresentation s t m → ChangePresentation t u n → ChangePresentation s u (m + n)

lemma ChangePresentation.trans_zero {s t u : DecoratedFrame o} {n} (h : ChangePresentation s t n)
    (k : ChangePresentation t u 0) :
    ChangePresentation s u n := by simpa using h.trans k

lemma ChangePresentation.zero_trans {s t u : DecoratedFrame o} {n} (h : ChangePresentation s t 0)
    (k : ChangePresentation t u n) :
    ChangePresentation s u n := by simpa using h.trans k

lemma ChangePresentation.equivalentMatching {v} {d : Chart o} {q} {a b : MarkedMatching}
    (h : EquivalentMatching a b) :
    ChangePresentation (singleSlot v d q a) (singleSlot v d q b) 0 :=
  .match_slots ⟨.refl _, fun _ => ⟨.rfl, rfl, h⟩⟩ rfl

lemma ChangePresentation.reindex {v} {s : J → MarkedChart o} {t : I → MarkedChart o}
    (e : J ≃ I) (r : ∀ j, s j = t (e j)) :
    ChangePresentation (decoratedFrame v s) (decoratedFrame v t) 0 :=
  .match_slots ⟨e, fun j => by
    change (s j).c.f =ᶠ[_] (t (e j)).c.f ∧ (s j).p = (t (e j)).p ∧ EquivalentMatching (s j).a
      (t (e j)).a
    rw [r]; exact ⟨.rfl, rfl, .refl _⟩⟩ rfl

lemma ChangePresentation.all {v} {s : J → MarkedChart o} {d q b n}
    (h : CanReplace v s d q b n) :
    ChangePresentation (decoratedFrame v s) (singleSlot v d q b) n := by
  refine zero_trans ?_ (trans_zero
    (group h (t := fun i : Empty => i.elim) (fun i => i.elim)) ?_)
  · exact reindex (.symm (.sumEmpty _ _)) (fun _ => rfl)
  · exact reindex ⟨fun _ => (), fun _ => none,
      fun | none => rfl | some i => i.elim, fun _ => rfl⟩
      (fun | none => rfl | some i => i.elim)

lemma ChangePresentation.replacement {v} {s : J → MarkedChart o} {d q b b' n} {e : J → Inset}
    (k : Barrel.Configuration (MarkedChart.p ∘ s) q e (d.read v))
    (r : ∀ j, EqOn (d.f ∘ (e j).f) (s j).c.f bore)
    (h : Replacement k (MarkedChart.a ∘ s) b' n)
    (f : EquivalentMatching b' b) :
    ChangePresentation (decoratedFrame v s) (singleSlot v d q b) n :=
  trans_zero (all ⟨_, k, r, h⟩) (equivalentMatching f)

/-- A useful case constructor for grouping. -/
lemma case_group {v : Frame M} {s : J → Chart o}
    {d : Chart o} {e : J → Inset}
    (t : CompactFraming M v) (l : DisjointSlots p s v)
    (h : d.boundaryGerm q v) (a : ∀ j, (e j).area ⊆ bore)
    (r : ∀ j, d.f ∘ (e j).f =ᶠ[𝓝ˢ barrel] (s j).f) :
    Barrel.Configuration p q e (d.read v) := by
  have k (j) : MapsTo d.f (e j).area (s j).area :=
    by
      rintro _ ⟨x, m, rfl⟩
      exact ⟨x, m, (subset_of_mem_nhdsSet (r j) m).symm⟩
  refine ⟨⟨?_, ?_⟩, d.tangle h (fun _ _ => t.frameRegularity _), a⟩
  · exact fun _ _ n => Set.disjoint_left.mpr fun _ i j =>
      Set.disjoint_left.mp (l.apart n) (k _ i) (k _ j)
  · exact fun j => (boundaryGerm_congr
      ((e j).read_compare (s j) d.f (r j)
        (fun _ i => d.pos _ (bore_subset (a j i))) .rfl)).mpr (l.hems j)

lemma empty_configuration {v : Frame M} {d : Chart o} {p : Empty → Ends}
    (h : Barrel.Tangle q (d.read v)) :
    Barrel.Configuration p q (Empty.elim) (d.read v) :=
  ⟨⟨fun i => i.elim, fun i => i.elim⟩, h, fun i => i.elim⟩

lemma ChangePresentation.flat {v : Frame M} {d : Chart o}
    (k : Barrel.Tangle q (d.read v)) (f : Flat (d.read v)) (s : PositiveVertical (d.read v)) :
    ChangePresentation (emptySlots o v) (singleSlot v d q (markedMatching k.matching)) 0 :=
  .all ⟨_, empty_configuration k, fun i => i.elim, .flat f s⟩

lemma ChangePresentation.twist {v : Frame M} {d : Chart o} {n}
    (k : Barrel.Tangle q (d.read v))
    (s : q.l.signs = [true]) (r : CrossingData (d.read v) []) (h : WindingTurn (d.read v) n) :
    ChangePresentation (emptySlots o v) (singleSlot v d q (markedMatching (.through 1))) (0, -n) :=
  .all ⟨_, empty_configuration k, fun i => i.elim, .twist _ s r h⟩

end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

def Realizability : Prop :=
  ∀ {I : Type} {b : Coloring I} {p : Ends}, b.Fits p → Nonempty p.DiskTangle

lemma realizability_of {F : TangleOperad} (Q : GradedRealization F) : Realizability :=
  fun h => let ⟨_, k⟩ := Q.exists_realizes h 0; k.way

end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

variable {M : OpenManifold 3} {o : Orientation.Field M}

inductive WritheRelation (o : Orientation.Field M) : ColoredLink M → ColoredLink M → ℤ → Prop
  | move {m n} : ColoredLink.Isotopic m n → WritheRelation o m n 0
  | replaceInChart (c : Chart o) {m n a b} :
      Outside c.slot m n → WritheCount c m a → WritheCount c n b →
      WritheRelation o m n (a - b)
  | strandExchange {f r t} {m n s : ColoredLink M} {d e} :
      StrandExchange o f r t m n s →
      WritheRelation o (m.union s d) (n.union s e) 0
  | refl (m) : WritheRelation o m m 0
  | symm {m n k} : WritheRelation o m n k → WritheRelation o n m (-k)
  | trans {m n l k j} : WritheRelation o m n k → WritheRelation o n l j → WritheRelation o m l (k + j)

inductive Presentation : ColoredLink M → DecoratedFrame o → Degree → Prop
  | ofCompletePresentation {m} {I : Type} [Finite I] {c : I → Chart o} {w} :
      CompletePresentation m c w → Presentation m (chartPresentation c w) 0
  | blueDegree (w : Frame M) (t : CompactFraming M w) :
      Presentation (.blueLink w t) (emptySlots o w) 0
  | regrade {m} {s t : DecoratedFrame o} {a b} :
      Presentation m s a → ChangePresentation s t b → Presentation m t (a + b)

lemma Presentation.regrade_of_equiv {m : ColoredLink M} {s t : DecoratedFrame o} {b}
    (h : Presentation m s 0) (k : ChangePresentation s t b) : Presentation m t b := by
  simpa only [zero_add] using h.regrade k

inductive GradedRelation (o : Orientation.Field M) : ColoredLink M → ColoredLink M → Degree → Prop
  | meet {m n} {s t : DecoratedFrame o} {a b} :
      Presentation m s a → Presentation n t b → s.Mirror t →
      GradedRelation o m n (a - b)
  | move {m n} : ColoredLink.Isotopic m n → GradedRelation o m n 0
  | refl (m) : GradedRelation o m m 0
  | symm {m n d} : GradedRelation o m n d → GradedRelation o n m (-d)
  | trans {m n l d e} : GradedRelation o m n d → GradedRelation o n l e → GradedRelation o m l (d + e)

def RelatedWrithe (o : Orientation.Field M) (m n : ColoredLink M) : Prop :=
  ∃ d : ℤ, WritheRelation o m n (2*d) ∧ GradedRelation o m n (writheShift (-d))

end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

variable {M : OpenManifold 3}

def Leaf (o : Orientation.Field M) (snip : Bool → Ribbon M) («over» : Ribbon M) : Prop :=
  ∃ (e : Bool) (w : Frame M) (t : CompactFraming M w)
    (c : Chart o) (p : Ends),
    over.CompatibleFrame w ∧
    p.l.signs = [true, true] ∧
    Barrel.Tangle p (c.read w) ∧ CrossingData (c.read w) [(0, e)] ∧ PositiveVertical (c.read w) ∧
    ∀ i, ∃ (m : ColoredLink M) (s : DecoratedFrame o),
      (snip i).CompatibleFrame m.blue ∧
      WritheRelation o (.blueLink w t) m (Matching.sign e) ∧
      Presentation m s 0 ∧
      s.Mirror (singleSlot w c p (markedMatching (.smoothing e i)))

def ExchangeLaw : Prop :=
  ∀ (X : Manifold.Collars.OrientedManifold 3) {f r t} {m n : ColoredLink X.toOpenManifold},
    StrandExchange X.orientation f r t m n (.empty _) →
    GradedRelation X.orientation m n 0

end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

variable {M : OpenManifold 3}

inductive EquivalentFrame (o : Orientation.Field M) : ColoredLink M → ColoredLink M → Prop
  | relatedWrithe {m n} : RelatedWrithe o m n → EquivalentFrame o m n
  | move {m n} : ColoredLink.Isotopic m n → EquivalentFrame o m n
  | symm {m n} : EquivalentFrame o m n → EquivalentFrame o n m
  | trans {m n l} : EquivalentFrame o m n → EquivalentFrame o n l → EquivalentFrame o m l
  | red {m n : ColoredLink M} :
      m.blue = n.blue → SameOrientation m.red n.red → EquivalentFrame o m n
  | retouch {m n m' n' : ColoredLink M} :
      m.blue = n.blue → m'.blue = n'.blue →
      SameOrientation m.blue m'.blue →
      SameOrientation m.red m'.red →
      SameOrientation n.red n'.red →
      EquivalentFrame o m' n' → EquivalentFrame o m n

def CoversRed {o : Orientation.Field M} (p : CubeEmbedding o) (m : ColoredLink M) :=
  ∀ x ∈ TangleCategory.support m.red, (connectedComponentIn (TangleCategory.support m.red) x ∩ p.area).Nonempty

structure DegreeLaws : Prop where
  /-- Single-component blue twist. -/
  blueDegree (X : Manifold.Collars.OrientedManifold 3) {w f} (t : CompactFraming X.toOpenManifold w) :
    OrientedLoop X.orientation w f → TangleCategory.support w = range f →
    ∃ v s, Reframing X.orientation f w v 1 ∧
      WritheRelation X.orientation (.blueLink v s) (.blueLink w t) 1 ∧
      GradedRelation X.orientation (.blueLink v s) (.blueLink w t) (0, -1)

  redDegree (X : Manifold.Collars.OrientedManifold 3) {w f} (t : CompactFraming X.toOpenManifold w) :
    OrientedLoop X.orientation w f → TangleCategory.support w = range f →
    ∃ v s, Reframing X.orientation f w v 1 ∧
      RelatedWrithe X.orientation (.redLink v s) (.redLink w t)
  planar (X : Manifold.Collars.OrientedManifold 3) (p : CubeEmbedding X.orientation) (m n : ColoredLink X.toOpenManifold)
      {l r : Set ℝ} :
    LocalSwitch p m n → l.Finite → r.Finite → l ⊆ sides.op → r ⊆ sides.op →
    PlanarRedSupport p m l r → PlanarRedSupport p n l r →
    m.blue = 0 → CoversRed p m → CoversRed p n → EquivalentFrame X.orientation m n
  switch (X : Manifold.Collars.OrientedManifold 3) (m n : ColoredLink X.toOpenManifold) :
    Switch X.orientation m n →
    IsConnected (TangleCategory.support m.red) → IsConnected (TangleCategory.support n.red) → IsConnected (TangleCategory.support m.blue) →
    EquivalentFrame X.orientation m n

end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

def addBubbles {I : Type} (b : Coloring I) (J : Type) : Coloring (I ⊕ J) where
  color := b.color × (J → Bool)
  west x := b.west x.1
  east x := b.east x.1
  mark i x := Sum.elim (fun k => b.mark k x.1) x.2 i

variable {I J : Type}

lemma EquivalentMatching.addBubbles (b : Coloring I) (J : Type) [Finite J] :
    EquivalentMatching (markedMatching b) (markedMatching (WritheRelations.addBubbles b J)) := by
  refine Finite.induction_empty_option (P := fun K => EquivalentMatching (markedMatching b)
      (markedMatching (WritheRelations.addBubbles b K)))
    ?_ ?_ ?_ J
  · intro K L e ih
    refine ih.trans (.same ⟨Equiv.sumCongr (.refl I) e, ⟨?_⟩⟩)
    refine ⟨Equiv.prodCongr (.refl b.color) (e.arrowCongr (.refl Bool)), fun _ => rfl, fun _ => rfl,
        ?_⟩
    rintro (i|k) x
    · rfl
    · exact congrArg x.2 (e.symm_apply_apply k)
  · refine .symm (.same ⟨Equiv.sumEmpty _ _, ⟨?_⟩⟩)
    exact ⟨Equiv.prodUnique _ _,fun _ => rfl,fun _ => rfl,by rintro (i|_) x; exact rfl; contradiction⟩
  · intro K _ ih
    let e : Option (I ⊕ K) ≃ I ⊕ Option K :=
      ⟨fun i => i.elim (.inr none) (Sum.map id some),
        Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr),
        by rintro (_|(_|_)) <;> rfl,by rintro (_|(_|_)) <;> rfl⟩
    let f : ((b.color × (K → Bool)) × Bool) ≃ (b.color × (Option K → Bool)) :=
      ⟨fun x => (x.1.1, fun k => k.elim x.2 x.1.2),
        fun y => ((y.1, fun k => y.2 (some k)), y.2 none),
        fun _ => rfl,fun _ => Prod.ext rfl (funext (by rintro (_|_) <;> rfl))⟩
    exact (ih.trans (.addCircle _)).trans (.same ⟨e, ⟨f, fun _ => rfl, fun _ => rfl,
      by rintro (_|(_|_)) x <;> rfl⟩⟩)

end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

import OAI.Geometry.ExoticSphere.PageResolution.GeometricStacking
import OAI.Geometry.ExoticSphere.Western.BalancedCap
import OAI.Geometry.ExoticSphere.Western.OrbitCharts
import OAI.Geometry.Skein.CylinderReflection
import OAI.Geometry.Skein.PerfectAction
import OAI.Geometry.Skein.TangleOperad.Laws

/-!
The western page charts give isotopic placements of framed links with the same components and
phases.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Links
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing Skein.PhasedTangle

open Function Set
open Manifold.Gluing

variable {M N L : Manifold.Collars.CollaredPiece 2}

abbrev Link (M : Manifold.Collars.CollaredPiece 2) := PhasedTangle (nil .lifted M)

abbrev raw (x : Link M) : Field M.inside.toOpenManifold :=
  fun p => ⟨x.tangle.w p, x.phase p⟩

lemma raw_injective : Injective (raw (M := M)) :=
  fun _ _ e => PhasedTangle.ext (congrArg Field.frame e) (congrArg Field.phase e)

structure PullsBack (f : M.inside.X → N.inside.X) (x : Link M) (y : Link N) : Prop where
  smooth_at (p) : Skein.FramedFamily.LocalDiffeoAt M.inside.toOpenManifold N.inside.toOpenManifold f p
  pull_eq : gaugePull _ f 1 (raw y) = raw x

variable {f : M.inside.X → N.inside.X} {x : Link M} {y : Link N}

lemma PullsBack.refl (x : Link M) : PullsBack id x x :=
  ⟨fun _ => Skein.FramedFamily.localDiffeoAt_id, gaugePull_id _⟩

lemma PullsBack.trans (h : PullsBack f x y) {g : N.inside.X → L.inside.X} {z : Link L}
    (h' : PullsBack g y z) : PullsBack (g ∘ f) x z where
  smooth_at p := (h'.smooth_at _).comp (h.smooth_at p)
  pull_eq := by
    rw [← h.pull_eq, ← h'.pull_eq]
    funext p
    rw [gaugePull_comp (h.smooth_at p).smoothAt (h'.smooth_at _).smoothAt,
      show (1 : N.inside.X → Circle) ∘ f = 1 from rfl, one_mul]

lemma PullsBack.agree (h : PullsBack f x y) {y'} (h' : PullsBack f x y') {q} (m : q ∈ range f) :
    raw y q = raw y' q := by
  obtain ⟨p, rfl⟩ := m
  exact (gaugePull_cancel (h.smooth_at p).bij.2).mp
    (congrFun (h.pull_eq.trans h'.pull_eq.symm) p)

lemma PullsBack.prev (h : PullsBack f x y) (p) (m : raw y (f p) ≠ 0) :
    raw x p ≠ 0 := by
  intro e
  exact m ((gaugePull_cancel (b := raw y) (c := 0) (g := 1) (h.smooth_at p).bij.2).mp (by rw [h.pull_eq, gaugePull_zero]; exact e))

/-- Placement, forgetting orientation sign. -/
structure PushesForward (f : M.inside.X → N.inside.X) (x : Link M) (y : Link N) : Prop
    extends PullsBack f x y where
  support : ∀ ⦃q⦄, raw y q ≠ 0 → q ∈ range f

lemma PushesForward.refl (x : Link M) : PushesForward id x x :=
  ⟨PullsBack.refl x, fun q _ => ⟨q, rfl⟩⟩

lemma PushesForward.trans (h : PushesForward f x y) {g : N.inside.X → L.inside.X} {z : Link L}
    (h' : PushesForward g y z) : PushesForward (g ∘ f) x z where
  toPullsBack := h.toPullsBack.trans h'.toPullsBack
  support := by
    intro q m
    obtain ⟨p, rfl⟩ := h'.support m
    obtain ⟨p', rfl⟩ := h.support (h'.prev p m)
    exact mem_range_self p'

lemma PushesForward.unique (h : PushesForward f x y) {y'} (h' : PushesForward f x y') : y = y' := by
  apply raw_injective
  funext q
  by_cases m : q ∈ range f
  · exact h.agree h'.toPullsBack m
  rw [not_not.mp (mt (h.support (q := q)) m), not_not.mp (mt (h'.support (q := q)) m)]

structure PairedPushforward (f : M.inside.X → L.inside.X) (g : N.inside.X → L.inside.X)
    (x : Link M) (y : Link N) (z : Link L) : Prop where
  left : PullsBack f x z
  right : PullsBack g y z
  support : ∀ ⦃q⦄, raw z q ≠ 0 → q ∈ range f ∪ range g

namespace PairedPushforward
variable {f : M.inside.X → L.inside.X} {g : N.inside.X → L.inside.X} {z : Link L}

lemma pre (h : PairedPushforward f g x y z) {M' N' : Manifold.Collars.CollaredPiece 2}
    {f' : M'.inside.X → M.inside.X} {g' : N'.inside.X → N.inside.X}
    {x' : Link M'} {y' : Link N'} (l : PushesForward f' x' x) (r : PushesForward g' y' y) :
    PairedPushforward (f ∘ f') (g ∘ g') x' y' z where
  left := l.toPullsBack.trans h.left
  right := r.toPullsBack.trans h.right
  support := by
    intro q m
    rcases h.support m with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · obtain ⟨p', rfl⟩ := l.support (h.left.prev p m)
      exact .inl (mem_range_self p')
    · obtain ⟨p', rfl⟩ := r.support (h.right.prev p m)
      exact .inr (mem_range_self p')

lemma post (h : PairedPushforward f g x y z) {K : Manifold.Collars.CollaredPiece 2}
    {j : L.inside.X → K.inside.X} {w : Link K}
    (k : PushesForward j z w) : PairedPushforward (j ∘ f) (j ∘ g) x y w where
  left := h.left.trans k.toPullsBack
  right := h.right.trans k.toPullsBack
  support := by
    intro q m
    obtain ⟨p, rfl⟩ := k.support m
    rcases h.support (k.prev p m) with ⟨p',rfl⟩ | ⟨p',rfl⟩
    · exact .inl (mem_range_self p')
    · exact .inr (mem_range_self p')

lemma unique (h : PairedPushforward f g x y z) {z'} (h' : PairedPushforward f g x y z') :
    z = z' := by
  apply raw_injective
  funext q
  by_cases m : q ∈ range f ∪ range g
  · exact m.elim (h.left.agree h'.left) (h.right.agree h'.right)
  rw [not_not.mp (mt (h.support (q := q)) m), not_not.mp (mt (h'.support (q := q)) m)]

end PairedPushforward

lemma pullsBack_place (p : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (e : Skein.TangleCategory.pullFrame _ p.f y.tangle.w = x.tangle.w)
    (b : y.phase ∘ p.f = x.phase) : PullsBack p.f x y :=
  ⟨p.preservesOrientation.regular, Field.ext e ((div_one _).trans b)⟩

lemma pullsBack_unary (u : UnaryOp (nil .lifted M) (nil .lifted N)) (x : Link M) :
    PullsBack u.embedding.f x (u.obj x) :=
  pullsBack_place _ (u.underlying.inner _) (u.over _)

private lemma support_of_disjoint {s : Set N.inside.X}
    (e : Skein.TangleCategory.support y.tangle.w ⊆ s) (b : mulSupport y.phase ⊆ s) :
    ∀ ⦃q⦄, raw y q ≠ 0 → q ∈ s := by
  intro q k
  by_contra m
  exact k (Fiber.ext (not_not.mp (fun n => m (e n))) (not_not.mp (fun n => m (b n))))

lemma pushesForward_unary (u : UnaryOp (nil .lifted M) (nil .lifted N)) (h : u.Supported)
    (x : Link M) :
    PushesForward u.embedding.f x (u.obj x) :=
  ⟨pullsBack_unary u x, support_of_disjoint (h.1 _) (h.2 _)⟩

lemma both_two (t : BinaryOp (nil .lifted M) (nil .lifted N) (nil .lifted L)) (h : t.Supported)
    (x : Link M) (y : Link N) :
    PairedPushforward t.leftEmbedding.f t.rightEmbedding.f x y (t.obj x y) where
  left := pullsBack_place _ (t.underlying.innerL _ _) (t.overL _ _)
  right := pullsBack_place _ (t.underlying.innerR _ _) (t.overR _ _)
  support := support_of_disjoint (h.1 _ _) (h.2 _ _)

variable (R : PhasedCategories)

abbrev send (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) (x : Link M) : Link N :=
  (R.emptyBoundaryOps.one .lifted M N p).obj x

lemma pushesForward_send (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) (x : Link M) :
    PushesForward p.f x (send R p x) := by
  obtain ⟨e, h⟩ := R.emptyBoundaryOps.unary_supported .lifted M N p
  simpa only [e] using pushesForward_unary _ h x

lemma pushesForward_minus (x : Link M) :
    PushesForward id x (M := M) (N := M.neg) x.minus where
  smooth_at _ := Skein.FramedFamily.localDiffeoAt_id
  pull_eq := gaugePull_id (raw x)
  support q _ := ⟨q, rfl⟩

abbrev restoreOrientation (x : Link M.neg) : Link M :=
  PhasedTangle.unminus (s := nil .lifted M) x

lemma pushesForward_restoreOrientation (x : Link M.neg) :
    PushesForward (N := M) (id : M.neg.inside.X → M.inside.X) x (restoreOrientation x) where
  smooth_at _ := Skein.FramedFamily.localDiffeoAt_id
  pull_eq := gaugePull_id (raw x)
  support q _ := ⟨q, rfl⟩

lemma send_self (x : Link M) : send R (Manifold.Collars.OrientedEmbedding.refl _) x = x :=
  (pushesForward_send R _ x).unique (PushesForward.refl x)

/-! ## Isomorphisms -/

private lemma comp_eq_id {I : Type} {A : Morita.IndexedCategory I} {i j} {a : A.cohomHom i j}
    {b : A.cohomHom j i}
    (ha : Morita.Homogeneous 0 a) (hb : Morita.Homogeneous 0 b)
    (e : (show A.op.cohomHom i j from b) ⋄ (show A.op.cohomHom j i from a) = A.op.one j) :
    a ⋄ b = A.one j := by
  have s := Pairing.braided_H (A.compPair _ _ _) ha hb
  rw [zero_koszulSign, one_smul] at s
  exact s.symm.trans e

private def orientationIso {I : Type} {A : Morita.IndexedCategory I} {i j}
    (p : Morita.CohomologyIso A.op i j) :
    Morita.CohomologyIso A i j where
  val := p.inv
  inv := p.val
  degree := p.inv_degree
  inv_degree := p.degree
  inverse_laws := ⟨comp_eq_id (A := A) p.inv_degree p.degree p.inverse_laws.1, comp_eq_id (A := A) p.degree p.inv_degree p.inverse_laws.2⟩

def Equivalent (x y : Link M) := (R.emptyBoundaryCategory .lifted M).bundled.Isomorphic x y

namespace Equivalent

variable {R} {x y z : Link M}

lemma symm (h : Equivalent R x y) : Equivalent R y x := Morita.BundledCategory.Isomorphic.symm h

lemma trans (h : Equivalent R x y) (k : Equivalent R y z) : Equivalent R x z :=
  Morita.BundledCategory.Isomorphic.trans h k

lemma minus (h : Equivalent R x y) : Equivalent R (M := M.neg) x.minus y.minus :=
  ⟨orientationIso (h.some.map (R.rev _))⟩

lemma restore_orientation {x y : Link M.neg} (h : Equivalent R x y) :
    Equivalent R (restoreOrientation x) (restoreOrientation y) :=
  ⟨orientationIso (h.some.map (R.unrev (nil .lifted M)))⟩

lemma send (h : Equivalent R x y) (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    Equivalent R (Links.send R p x) (Links.send R p y) :=
  ⟨h.some.map (R.unaryPlacementAction _ _ _ _)⟩

lemma two (h : Equivalent R x y) {x' y' : Link N} (h' : Equivalent R x' y')
    (t : BinaryOp (nil .lifted M) (nil .lifted N) (nil .lifted L)) :
    Equivalent R (t.obj x x') (t.obj y y') :=
  ⟨(h.some.tensor h'.some).map (R.binaryOp _)⟩

end Equivalent

variable {R} {H : Morita.PerfectHulls} {F : Skein.TangleOperad.PerfectAction H R}
  (P : F.action.OperadLaws)

include P in
lemma equivalent_of_isotopic {p q : Manifold.Collars.OrientedEmbedding M.inside N.inside}
    (h : PageFibration.IsotopicEmbedding p q) (x : Link M) :
    Equivalent R (send R p x) (send R q x) := by
  obtain ⟨k, rfl, rfl, g⟩ := h
  have hk : PlacesFamilyOn Skein.FramedFamily.R unitInterval k :=
    fun z _ => (Skein.FramedFamily.smoothAt_of_global g z).smoothGermWithin
  have ready :
      InsertionFamilyOn Skein.FramedFamily.R unitInterval (fun t => phasedUnary
          (R.emptyBoundaryOps.one .lifted M N (k t))) := by
    rw [emptyInsertions_unique R.emptyBoundaryOps emptyInsertions]
    exact emptyUnary_family _ hk
  let : T2Space Skein.FramedFamily.R.X := inferInstanceAs (T2Space ℝ)
  have wide :
      DecoratedTangleFamilyOn Skein.FramedFamily.R unitInterval (fun t => decoratedTangle
          (send R (k t) x)) :=
    ready.insert_familyOn SmoothChangeOn.refl (isCompact_Icc (a := (0 : ℝ))) (fun _ _ => decoratedTangle x) (fun _ => .const _)
  have like := P.compatible_paths (Skein.TangleOperad.Color.empty .lifted N) _ wide.family
  exact ⟨like.some.lift (H.hull (R.emptyBoundaryCategory .lifted N)).fullyFaithful⟩

include P in
lemma trim_equivalent {p : Manifold.Collars.OrientedEmbedding M.inside M.inside}
    (h : PageFibration.IsotopicEmbedding (.refl _) p) (x : Link M) :
    Equivalent R x (send R p x) := by
  simpa only [send_self] using equivalent_of_isotopic P h x

end Western.Links

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.Links
open Function
open Decomposition Skein.EnhancedSewing _root_.OAI.Geometry.ExoticSphere.Western.Cap PageFibration

/-! ## Reflected wire -/

variable {M : Manifold.Collars.CollaredPiece 2} {Y : Manifold.Collars.OrientedManifold 2}
  (b : CylinderOps)

abbrev reflect (x : Link Y.cylinder) : Link Y.cylinder :=
  b.bar (p := 0) (q := 0) x

lemma pushesForward_reflect (x : Link Y.cylinder) :
    PushesForward (Skein.Cylinder.flipBand Y) x (reflect b x) := by
  let u : UnaryOp (nil .lifted Y.cylinder) (nil .lifted Y.cylinder.neg) :=
    b.backtrack (Y := Y) 0 0
  have e : u.embedding.f = Skein.Cylinder.flipBand Y := b.bounce_map (h := .lifted) (Y := Y) 0 0
  have h : PushesForward (Skein.Cylinder.flipBand Y) x (u.obj x) :=
    ⟨e ▸ pullsBack_unary u x, fun _ _ => Skein.Cylinder.flipBand_involutive.surjective _⟩
  exact h.trans (pushesForward_restoreOrientation _)

def reverse (q : Manifold.Collars.OrientedEmbedding Y.cylinder.inside M.inside) :
    Manifold.Collars.OrientedEmbedding Y.cylinder.inside M.neg.inside :=
  (Skein.Cylinder.unflipPlacement Y).comp q.neg

lemma reverse_eq (R : PhasedCategories) (x : Link Y.cylinder)
    (q : Manifold.Collars.OrientedEmbedding Y.cylinder.inside M.inside) :
    send R (reverse q) x = (send R q (reflect b x)).minus :=
  (pushesForward_send R _ x).unique (((pushesForward_reflect b x).trans
        (pushesForward_send R q _)).trans
    (pushesForward_minus _))

lemma via_reverse {R : PhasedCategories} {x : Link Y.cylinder} (hx : Equivalent R (reflect b x) x)
    (q : Manifold.Collars.OrientedEmbedding Y.cylinder.inside M.inside) :
    Equivalent R (send R (reverse q) x) (send R q x).minus := by
  rw [reverse_eq b]
  exact (hx.send q).minus

/-! ## Two realizations -/

variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p} {a : WestPages o}
variable (R : PhasedCategories) (c : Gluing) (t : CompressedPages a) (e : DisjointArms a)
  (j : Manifold.Collars.OrientedEmbedding M.inside t.D.inside)

abbrev trimmedLink (x y : Link M) : Link o.interior.withoutBoundary :=
  glue R c t (send R t.i.inside (send R j x), send R t.j.inside (send R j y))

abbrev leftPlacement : Manifold.Collars.OrientedEmbedding M.inside (orientedPagePiece a .B).inside :=
  (j.comp t.i.inside).comp t.leftEmbedding.inside

abbrev rightPlacement :
    Manifold.Collars.OrientedEmbedding M.inside a.rightPrism.page.toCollaredPiece.inside :=
  (j.comp t.j.inside).comp t.rightEmbedding.inside

abbrev placedLink (x y : Link M) : Link o.interior.withoutBoundary :=
  disjointPair R e (send R (leftPlacement t j) x) (send R (rightPlacement t j) y).minus

lemma pushforward_trimmed (x y : Link M) :
    PairedPushforward (L := o.interior.withoutBoundary) (t.inclusion.f ∘ t.cut.left.f ∘
        t.i.inside.f ∘ j.f)
         (t.inclusion.f ∘ t.cut.right.f ∘ t.j.inside.f ∘ j.f)
      x y (trimmedLink R c t j x y) := by
  let u :
      BinaryOp (nil .lifted t.P.toPiece.neg) (nil .lifted t.Q.toPiece)
        (nil .lifted t.compressedBoundary.withoutBoundary) :=
    c.pair t.cut 0
  obtain ⟨g, k⟩ := c.embeddings_eq (h := .lifted) t.cut 0
  rw [← g, ← k]
  exact ((both_two u (Skein.PhasedTangle.binary_forget u (c.glue_empty t.cut .lifted)) _ _).pre
    (((pushesForward_send R j x).trans (pushesForward_send R t.i.inside _)).trans (pushesForward_minus _))
    ((pushesForward_send R j y).trans (pushesForward_send R t.j.inside _))).post
    (pushesForward_send (M := t.compressedBoundary.withoutBoundary) (N := o.interior.withoutBoundary) R t.inclusion _)

private abbrev pairedInsertion :=
  R.emptyBoundaryOps.binaryOp .lifted (orientedPagePiece a .B) (orientedPagePiece a .C) o.interior.withoutBoundary.neg
    ⟨a.leftToWest, a.rightToWest, e⟩

lemma pushforward_placed (x y : Link M) :
    PairedPushforward (L := o.interior.withoutBoundary) (a.leftToWest.f ∘ (leftPlacement t j).f)
      (a.rightToWest.f ∘ (rightPlacement t j).f)
      x y (placedLink R t e j x y) := by
  obtain ⟨g, k, h⟩ := R.emptyBoundaryOps.binary_supported .lifted (orientedPagePiece a .B) (orientedPagePiece a .C)
    o.interior.withoutBoundary.neg ⟨a.leftToWest, a.rightToWest, e⟩
  have d := (both_two (pairedInsertion R e) h _ _).pre (pushesForward_send R (leftPlacement t j) x)
    ((pushesForward_send R (rightPlacement t j) y).trans (pushesForward_minus _))
  rw [g, k] at d
  exact d.post (pushesForward_restoreOrientation _)

namespace Equivalent
variable {R}

lemma trimmedLink {x x' y y' : Link M} (l : Equivalent R x x') (r : Equivalent R y y') :
    Equivalent R (Links.trimmedLink R c t j x y) (Links.trimmedLink R c t j x' y') :=
  (((l.send j).send t.i.inside).minus.two ((r.send j).send t.j.inside)
    (c.pair t.cut 0)).send (N := o.interior.withoutBoundary) t.inclusion

lemma pair {x x' : Link (orientedPagePiece a .B)} {y y' : Link (orientedPagePiece a .C)}
    (l : Equivalent R x x') (r : Equivalent R y y') :
    Equivalent R (M := o.interior.withoutBoundary) (disjointPair R e x y)
      (disjointPair R e x' y') :=
  (l.two r (pairedInsertion R e)).restore_orientation

lemma carried {x x' y y' : Link M} (l : Equivalent R x x') (r : Equivalent R y y') :
    Equivalent R (placedLink R t e j x y) (placedLink R t e j x' y') :=
  (l.send (leftPlacement t j)).pair e (r.send (rightPlacement t j)).minus

end Equivalent

/-! ## Comparison -/

def Retrim : Prop :=
  ∃ k : Manifold.Collars.OrientedEmbedding M.inside M.inside, IsotopicEmbedding (.refl _) k ∧
    (t.inclusion.f ∘ t.cut.left.f ∘ t.i.inside.f ∘ j.f) ∘ k.f =
      (a.leftToWest.f ∘ (leftPlacement t j).f) ∘ k.f ∧
    (t.inclusion.f ∘ t.cut.right.f ∘ t.j.inside.f ∘ j.f) ∘ k.f =
      (a.rightToWest.f ∘ (rightPlacement t j).f) ∘ k.f

variable {R} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {F : Skein.TangleOperad.PerfectAction H R} (P : F.action.OperadLaws)
include P

lemma trimmed_equiv_placed (h : Retrim t j) (x y : Link M) :
    Equivalent R (trimmedLink R c t j x y) (placedLink R t e j x y) := by
  obtain ⟨k, w, g, g'⟩ := h
  have u := trim_equivalent P w x
  have v := trim_equivalent P w y
  have m :=
    (pushforward_trimmed R c t j _ _).pre (pushesForward_send R k x) (pushesForward_send R k y)
  have n :=
    (pushforward_placed R t e j _ _).pre (pushesForward_send R k x) (pushesForward_send R k y)
  rw [g, g'] at m
  have d := u.trimmedLink c t j v
  rw [m.unique n] at d
  exact d.trans (u.carried t e j v).symm

lemma trimmed_equiv_paired (j : Manifold.Collars.OrientedEmbedding Y.cylinder.inside t.D.inside)
    (h : Retrim t j)
    {b : CylinderOps} {x y : Link Y.cylinder} (hy : Equivalent R (reflect b y) y)
    {l : Manifold.Collars.OrientedEmbedding Y.cylinder.inside (orientedPagePiece a .B).inside}
      (hl : IsotopicEmbedding l (leftPlacement t j))
    {r : Manifold.Collars.OrientedEmbedding Y.cylinder.inside (orientedPagePiece a .C).inside}
      (hr : IsotopicEmbedding r (reverse (rightPlacement t j))) :
    Equivalent R (trimmedLink R c t j x y) (disjointPair R e (send R l x) (send R r y)) :=
  (trimmed_equiv_placed c t e j P h x y).trans
    ((equivalent_of_isotopic P hl x).pair e ((equivalent_of_isotopic P hr y).trans
          (via_reverse b hy (rightPlacement t j)))).symm

end Western.Links

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.Links
open Decomposition Skein.EnhancedSewing Pages.PlanarCurves PageFibration _root_.OAI.Geometry.ExoticSphere.Western.Cap PageResolution
open Decomposition.Western Decomposition.Compression PageCharts.Coordinates

variable {a : PagePresentation} (t : TrimDiagram a)

abbrev pageInclusion (a : PagePresentation) :
    Manifold.Collars.OrientedEmbedding (page 3).cylinder.inside (trimmedSeam a.width).inside :=
  spanTrimmedSurface a.width

lemma page_retrim : Retrim t.toCompressedPages (M := (page 3).cylinder) (pageInclusion a) := by
  obtain ⟨k, w, far⟩ := exists_prism_isotopy a.width
  exact ⟨k, w, funext (fun x => t.intoComplement_leftP _ (far x)),
      funext (fun x => t.intoComplement_rightQ _ (far x))⟩

lemma left_isotopy :
    IsotopicEmbedding (thickening a.orientedTransport false)
      (leftPlacement t.toCompressedPages (M := (page 3).cylinder) (pageInclusion a)) := by
  apply prism_isotopy _ _ _ (fun x => a.orientedTransport.filledInteriorMap false (a.width.center,
        x))
    (thickening_center a.orientedTransport false)
  intro x
  change a.orientedTransport.filledInteriorMap false (scaleAngle a.width 0,
      (trimmedChart.f x).val) = _
  rw [scaleAngle_zero]

lemma right_isotopy :
    IsotopicEmbedding (thickening a.orientedTransport true)
      (reverse (rightPlacement t.toCompressedPages (M := (page 3).cylinder)
            (pageInclusion a))) := by
  apply prism_isotopy _ _ _ (fun x => a.orientedTransport.filledInteriorMap true (a.width.center,
        x))
    (thickening_center a.orientedTransport true)
  intro x
  change a.orientedTransport.filledInteriorMap true (scaleAngle a.width (reverseBand 0),
      (trimmedChart.f x).val) = _
  rw [show reverseBand 0 = 0 from Subtype.ext (neg_zero : -(0 : ℝ) = 0), scaleAngle_zero]

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R}

def pageComparison (P : F.action.OperadLaws)
    {b : CylinderOps} (w : GeometricStacking R b 3)
    {c : Gluing} {g : BalancedPair R c t.toCompressedPages}
    {u : MulticurveLabel 3 → pageCategory H R 3}
    {d : (sheet u).CornerData}
    (s : PageComparison g d)
    (l : PageBounds (orientedPagePiece a.toWestPages .B) (sheet u))
    (r : PageBounds (orientedPagePiece a.toWestPages .C) (sheet u))
    (hem : s.annulusInclusion = pageInclusion a)
    (B : l.emb = thickening a.orientedTransport false)
    (C : r.emb = thickening a.orientedTransport true) :
    IdentifiedPair l r s := by
  refine ⟨a.apart, ?_⟩
  rintro ⟨i, j⟩
  change Equivalent R (trimmedLink R c t.toCompressedPages (M := (page 3).cylinder)
      s.annulusInclusion (generatorWire i) (generatorWire j))
    (disjointPair R a.apart
      (send R (M := (page 3).cylinder) l.emb (generatorWire i))
      (send R (M := (page 3).cylinder) r.emb (generatorWire j)))
  rw [hem, B, C]
  exact trimmed_equiv_paired c t.toCompressedPages a.apart P _ (page_retrim t) (b := b) (w.back j)
    (left_isotopy t) (right_isotopy t)

end Western.Links

end

end OAI.Geometry.ExoticSphere

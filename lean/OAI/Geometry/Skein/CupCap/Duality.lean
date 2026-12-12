import OAI.Geometry.Skein.CupCap.DoubledCup
import OAI.Geometry.Skein.CupCap.MovieComposition

/-!
Cup and cap movies give mutually inverse correspondences on morphisms by the snake identities. The
cup of a composite is represented by nested cups.
-/

namespace OAI.Geometry.Skein.CupCap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Skein OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open CylinderReparam

section

variable [HasMovieOperations] {K : BallOperations} {h : PhaseMode} {A : CylinderAlgebra h}

/-- `CylinderAlgebra` over the cylinder. -/
structure MovieRepresentation (K : BallOperations) (A : CylinderAlgebra h) where
  src : CylinderAlgebra h
  std : SkeinPresentation K src
  i : AlgebraMap anywhere src A

def MovieRepresentation.ofStandard (s : SkeinPresentation K A) : MovieRepresentation K A :=
  ⟨A, s, .id ..⟩

variable {Y : Manifold.Collars.OrientedManifold 2} {e d : Cylinder.Boundary h Y}

namespace MovieRepresentation
variable (c : MovieRepresentation K A)

section
variable {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {d : Background h N}
  {x y z : DecoratedTangle b}

def realize (f : Movie K x y) : A.Hom x y :=
  c.i.map trivial (c.std.movieClass f)

lemma grade (f : Movie K x y) : Morita.Homogeneous (CylinderMovie.degree f) (c.realize f) :=
  (c.i.map trivial).map_degree (c.std.gr f)

lemma motion {f g : Movie K x y} (r : MovieIsotopy f g) : c.realize f = c.realize g := by
  rw [MovieRepresentation.realize, MovieRepresentation.realize, c.std.respectsRelations.motion r]

lemma realize_castEndpoints {x' y' : DecoratedTangle b} (f : Movie K x y) (ex : x = x')
    (ey : y = y') :
    c.realize (castEndpoints f ex ey) = castHom ex ey (c.realize f) := by
  cases ex; cases ey; rfl

lemma realize_trace (j : ObjectPath x y) : c.realize (j.trace K) = A.trace j := by
  rw [MovieRepresentation.realize, c.std.trace, c.i.trace]

lemma realize_idle (x : DecoratedTangle b) : c.realize (idle K x) = A.one x := by
  rw [MovieRepresentation.realize, c.std.idle, c.i.one]

lemma realize_splice (f : Movie K y z) (g : Movie K x y) :
    c.realize (splice f g) = c.realize f ⋄ c.realize g := by
  rw [MovieRepresentation.realize, c.std.splice, c.i.mul]; rfl

lemma realize_pushforward (F : Unary b d) (f : Movie K x y) :
    c.realize (placeUnary F f) = A.send F (c.realize f) := by
  rw [MovieRepresentation.realize, c.std.placeUnary, c.i.send trivial]; rfl

end

variable [IntervalOperations]

lemma realize_concat {x y : DecoratedTangle e.signature} {x' y' : DecoratedTangle d.signature}
    (f : Movie K x y) (g : Movie K x' y') (ed : e.tgt = d.src) (p : OrderedPair) :
    c.realize (concatPathClass f g ed p) = A.span (c.realize f) (c.realize g) ed p := by
  rw [MovieRepresentation.realize, concatPathClass, c.std.pair]
  exact without_expected_type c.i.send₂ trivial trivial trivial
    (joinOp (e := e) (d := d) ed p) (c.std.movieClass f) (c.std.movieClass g)

def cupMap (a : DecoratedTangle e.signature) (p : OrderedPair) :
    A.Hom (constantDecoration e.src) (cupTarget a p) :=
  c.realize (cupMovie K a p)

def capMap (a : DecoratedTangle e.signature) (p : OrderedPair) :
    A.Hom (capSource a p) (constantDecoration e.tgt) :=
  c.realize (capMovie K a p)

lemma realize_cup (a : DecoratedTangle e.signature) (p : OrderedPair) :
    c.realize (cupMovie K a p) = c.cupMap a p := rfl

lemma realize_cap (a : DecoratedTangle e.signature) (p : OrderedPair) :
    c.realize (capMovie K a p) = c.capMap a p := rfl

lemma realize_cupSmoothCutoff (a : DecoratedTangle e.signature) (p : OrderedPair) {s : SmoothCutoff}
    (h : Covers s a.flat) :
    c.realize (cupSmoothCutoff K a p h) = c.cupMap a p :=
  c.motion (cupSmoothCutoff_motion h)

lemma realize_capSmoothCutoff (a : DecoratedTangle e.signature) (p : OrderedPair) {s : SmoothCutoff}
    (h : Covers s a.flat) :
    c.realize (capSmoothCutoff K a p h) = c.capMap a p :=
  c.motion (capSmoothCutoff_motion h)

lemma cupMap_constantDecoration (b : PhasedTangle.Boundary h Y.toOpenManifold) (p : OrderedPair) :
    castHom rfl (constantDecoration_target b p) (c.cupMap (constantDecoration b) p) = A.one _ := by
  rw [cupMap, ← realize_castEndpoints, cup_constantDecoration]
  exact c.realize_idle (constantDecoration b)

end MovieRepresentation

variable [IntervalOperations]

def nesting (c : MovieRepresentation K A) {r : PhasedTangle.Boundary h Y.toOpenManifold}
    {same : r.phases = e.tgt.phases}
    (a : DecoratedTangle e.signature) (b : DecoratedTangle (Boundary.mk e.tgt r same).signature) :
    A.Hom (constantDecoration e.src) (without_expected_type cupTarget
        (CylinderReparam.concat a b rfl .half) .half) :=
  castHom rfl (congrArg (fun t => CylinderReparam.concat (d := (e.seq ⟨e.tgt, r, same⟩ rfl).rev)
        (CylinderReparam.concat a b rfl .half) t rfl .half)
    (mirror_halves a b rfl).symm)
    (without_expected_type (A.link (CylinderReparam.concat a b rfl .half) b.mirror a.mirror rfl
          rfl).val ⋄
      (A.span (A.link a b b.mirror rfl rfl).inv (A.one a.mirror) rfl .half ⋄
        (A.span (A.span (A.one a) (c.cupMap b .half) rfl .half) (A.one a.mirror) rfl .half ⋄
          (A.span (A.rightUnit a).inv (A.one a.mirror) rfl .half ⋄ c.cupMap a .half))))

end

/-- Reflection on the `CylinderAlgebra` Hom. -/
abbrev reflect {h : PhaseMode} {A : CylinderAlgebra h} {Y : Manifold.Collars.OrientedManifold 2}
    {e : Cylinder.Boundary h Y}
    (g : Reflection A) {x y : DecoratedTangle e.signature} (f : A.Hom x y) :
    A.Hom y.mirror x.mirror :=
  A.send e.flip (x := y.opposite) (y := x.opposite) (g.map f)

structure AdjunctionLaws [HasMovieOperations] [IntervalOperations] : Prop where
  gr {K : BallOperations} {h : PhaseMode} {A : CylinderAlgebra h} (c : MovieRepresentation K A)
      {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (x : DecoratedTangle e.signature) (p : OrderedPair) :
    Morita.Homogeneous (0, degreeShift e) (c.cupMap x p)
  right {K : BallOperations} {h : PhaseMode} {A : CylinderAlgebra h} (c : MovieRepresentation K A)
      {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (x : DecoratedTangle e.signature) (y : DecoratedTangle e.rev.signature) (p : OrderedPair) :
    Bijective (fun f : A.Hom x.mirror y =>
      A.span (A.one x) f rfl p ⋄ c.cupMap x p)
  left {K : BallOperations} {h : PhaseMode} {A : CylinderAlgebra h} (c : MovieRepresentation K A)
      {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (x y : DecoratedTangle e.signature) (p : OrderedPair) :
    Bijective (fun f : A.Hom x y =>
      A.span f (A.one x.mirror) rfl p ⋄ c.cupMap x p)
  mate {K : BallOperations} (k : CylinderModels K) {h : PhaseMode}
      {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} {x y : DecoratedTangle e.signature} (f : (k.obj h).Hom x y) (p : OrderedPair) :
    (k.obj h).span f ((k.obj h).one x.mirror) rfl p ⋄
        (MovieRepresentation.ofStandard (k.skeinPresentation h)).cupMap x p =
      (k.obj h).span ((k.obj h).one y) (reflect (k.reflection h) f) rfl p ⋄
        (MovieRepresentation.ofStandard (k.skeinPresentation h)).cupMap y p
  quarter {K : BallOperations} {h : PhaseMode} {A : CylinderAlgebra h} (c : MovieRepresentation K A)
      {Y : Manifold.Collars.OrientedManifold 2} {e d : Cylinder.Boundary h Y} (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
      (ed : e.tgt = d.src) :
    c.cupMap (CylinderReparam.concat x y ed .half) .half =
      castHom (enclose_constantDecoration x ed) (enclose_target x y ed)
        (A.send (enclose x ed) (c.cupMap y .half)) ⋄ c.cupMap x outer
  nest {K : BallOperations} {h : PhaseMode} {A : CylinderAlgebra h} (c : MovieRepresentation K A)
      {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} {r : PhasedTangle.Boundary h Y.toOpenManifold} {same : r.phases = e.tgt.phases}
      (x : DecoratedTangle e.signature) (y : DecoratedTangle (Boundary.mk e.tgt r same).signature) :
    c.cupMap (CylinderReparam.concat x y rfl .half) .half = nesting c x y
  horizontal {K : BallOperations} {h : PhaseMode} {A : CylinderAlgebra h} (c : MovieRepresentation K A)
      {Y Z : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} {d : Cylinder.Boundary h Z}
      (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature) (p : OrderedPair)
      (F : Unary (Boundary.unit e.src).signature (Boundary.unit d.src).signature)
      (foot : Y.X → Z.X)
      (hf : (F.placements ()).f = Prod.map foot id)
      (hx : applyUnary F (constantDecoration e.src) = constantDecoration d.src)
      (hy : applyUnary F (cupTarget x p) = cupTarget y p) :
    castHom hx hy (A.send F (c.cupMap x p)) = c.cupMap y p
  squeeze {K : BallOperations} {h : PhaseMode} {A : CylinderAlgebra h} (c : MovieRepresentation K A)
      {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (x : DecoratedTangle e.signature) (g : Interval) (p : OrderedPair) :
    castHom rfl (cup_rescale x g p) (c.cupMap (rescale x g) p) = c.cupMap x (squeeze g p)
  phase {K : BallOperations} {h : PhaseMode} {A : CylinderAlgebra h} (c : MovieRepresentation K A)
      {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y} (x : DecoratedTangle e.signature) (p q : OrderedPair) :
    (A.phase x x.mirror rfl p q).val ⋄ c.cupMap x p = c.cupMap x q

end

end OAI.Geometry.Skein.CupCap

/-! ## Continuity in a `CylinderAlgebra` -/

namespace OAI.Geometry.Skein.CupCap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open LittleDisks CylinderReparam

variable {K : BallOperations} {h : PhaseMode} {A : CylinderAlgebra h}
  {Y : Manifold.Collars.OrientedManifold 2}

section Wide

variable {k : ℕ} {P : OpenManifold k} {t : Set P.X}
  {e : P.X → Cylinder.Boundary h Y} {a : ∀ p, DecoratedTangle (e p).signature}
    {g : P.X → OrderedPair}

lemma SmoothCutoff.Family.congr {s s' : P.X → SmoothCutoff} (hs : SmoothCutoff.Family P t s)
    (eq : EqOn s s' t) :
    SmoothCutoff.Family P t s' := by
  obtain ⟨c, hc, p⟩ := hs.tail
  refine ⟨fun z hz => (hs.smooth z hz).congr ?_, c, hc, fun z hz => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with v hv
    change (s v.1).f v.2 = (s' v.1).f v.2
    rw [eq hv]
  · rw [← eq hz]
    exact p z hz

lemma family_covers (ha : DecoratedTangleFamilyOn P t a) :
    ∃ s, SmoothCutoff.Family P t s ∧ ∀ p, Covers (s p) (a p).flat := by
  classical
  obtain ⟨s, hs⟩ := covers_family ha.flat
  refine ⟨fun p => if p ∈ t then s else (covers_some (a p).flat).choose,
    (SmoothCutoff.Family.const s).congr (fun _ h => (ite_eq_left h).symm),
    fun p => ?_⟩
  dsimp only
  split
  · exact hs p ‹_›
  · exact (covers_some (a p).flat).choose_spec

variable [T2Space P.X] [HasMovieOperations] [IntervalOperations]

lemma MovieRepresentation.homotopy_cupMap (c : MovieRepresentation K A)
    (ha : DecoratedTangleFamilyOn P t a)
    (hg : OrderedPair.Family P t g) (ht : IsCompact t) :
    ∃ m : ∀ p, Movie K (constantDecoration (e p).src) (cupTarget (a p) (g p)),
      PictureFamily P t m ∧ ∀ p, c.realize (m p) = c.cupMap (a p) (g p) :=
  let ⟨_, hs, q⟩ := family_covers ha
  ⟨_, cupSmoothCutoff_rolling ht ha hg hs q, fun _ => c.realize_cupSmoothCutoff ..⟩

lemma MovieRepresentation.homotopy_capMap (c : MovieRepresentation K A)
    (ha : DecoratedTangleFamilyOn P t a)
    (hg : OrderedPair.Family P t g) (ht : IsCompact t) :
    ∃ m : ∀ p, Movie K (capSource (a p) (g p)) (constantDecoration (e p).tgt),
      PictureFamily P t m ∧ ∀ p, c.realize (m p) = c.capMap (a p) (g p) :=
  let ⟨_, hs, q⟩ := family_covers ha
  ⟨_, capSmoothCutoff_rolling ht ha hg hs q, fun _ => c.realize_capSmoothCutoff ..⟩

end Wide

section Paths

variable {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : ℝ → DecoratedTangle b}

def objectPathOfFamily (hx : DecoratedTangleFamilyOn R unitIntervalSet x) : ObjectPath (x 0) (x 1) :=
  ⟨x, rfl, rfl, hx⟩

structure Along (f : ∀ t, A.Hom (x t) (y t)) : Prop where
  start : DecoratedTangleFamilyOn R unitIntervalSet x
  finish : DecoratedTangleFamilyOn R unitIntervalSet y
  eqn : A.trace (objectPathOfFamily finish) ⋄ f 0 = f 1 ⋄ A.trace (objectPathOfFamily start)

lemma Along.joinEq {f : ∀ t, A.Hom (x t) (y t)} (hf : Along f)
    {x' y' : ℝ → DecoratedTangle b} (ex : ∀ t, x t = x' t) (ey : ∀ t, y t = y' t) :
    Along (fun t => castHom (ex t) (ey t) (f t)) := by
  obtain rfl := funext ex
  obtain rfl := funext ey
  exact hf

lemma Along.agree {f g : ∀ t, A.Hom (x t) (y t)}
    (hf : Along f) (hg : Along g) (he : f 0 = g 0) :
    f 1 = g 1 := by
  have e := hf.eqn
  rw [he, hg.eqn] at e
  have p := congrArg (fun h => h ⋄ A.trace (objectPathOfFamily hf.start).reverse) e.symm
  simpa only [Morita.cohomComp_assoc, A.uncancels, Morita.cohomComp_id] using p

lemma Along.from_const {a : DecoratedTangle b} {f : ∀ t, A.Hom a (y t)}
    (hf : Along f) :
    A.trace (objectPathOfFamily hf.finish) ⋄ f 0 = f 1 := by
  rw [hf.eqn]
  change f 1 ⋄ A.trace (.constant a) = _
  rw [A.constant, Morita.cohomComp_id]

lemma Along.to_const {a : DecoratedTangle b} {f : ∀ t, A.Hom (x t) a}
    (hf : Along f) :
    f 0 = f 1 ⋄ A.trace (objectPathOfFamily hf.start) := by
  rw [← hf.eqn]
  change _ = A.trace (.constant a) ⋄ f 0
  rw [A.constant, Morita.id_cohomComp]

lemma Along.from_param {I : Type*} (i : ℝ → I) {y : I → DecoratedTangle b} {a : DecoratedTangle b}
    (f : ∀ t, A.Hom a (y t))
    (hf : Along (fun t => f (i t))) {l r} (el : i 0 = l) (er : i 1 = r)
    (j : ObjectPath (y l) (y r)) (e : j.curve = fun t => y (i t)) :
    A.trace j ⋄ f l = f r := by
  subst l r
  rw [A.agrees (j := j) (j' := objectPathOfFamily hf.finish) (fun _ _ => congrFun e _)]
  exact hf.from_const

lemma Along.to_param {I : Type*} (i : ℝ → I) {x : I → DecoratedTangle b} {a : DecoratedTangle b}
    (f : ∀ t, A.Hom (x t) a)
    (hf : Along (fun t => f (i t))) {l r} (el : i 0 = l) (er : i 1 = r)
    (j : ObjectPath (x l) (x r)) (e : j.curve = fun t => x (i t)) :
    f l = f r ⋄ A.trace j := by
  subst l r
  rw [A.agrees (j := j) (j' := objectPathOfFamily hf.start) (fun _ _ => congrFun e _)]
  exact hf.to_const

variable [HasMovieOperations]

structure HomotopyInvariance : Prop where
  along {K : BallOperations} {h : PhaseMode} {A : CylinderAlgebra h} (s : SkeinPresentation K A)
    {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : ℝ → DecoratedTangle b}
    (m : ∀ t, Movie K (x t) (y t)) (r : PictureFamily R unitIntervalSet m) :
    Along (fun t => s.movieClass (m t))

lemma MovieRepresentation.along (r : HomotopyInvariance) (c : MovieRepresentation K A)
    (m : ∀ t, Movie K (x t) (y t)) (hm : PictureFamily R unitIntervalSet m) :
    Along (fun t => c.realize (m t)) := by
  have e := congrArg (c.i.map trivial) (r.along c.std m hm).eqn
  rw [c.i.mul, c.i.mul, c.i.trace, c.i.trace] at e
  exact ⟨hm.start, hm.finish, e⟩

end Paths

variable [HasMovieOperations] [IntervalOperations] {e : Cylinder.Boundary h Y}
variable {a : ℝ → DecoratedTangle e.signature} {g : ℝ → OrderedPair}

namespace MovieRepresentation

lemma along_cupMap (r : HomotopyInvariance) (c : MovieRepresentation K A)
    (ha : DecoratedTangleFamilyOn R unitIntervalSet a) (hg : OrderedPair.Family R unitIntervalSet
        g) :
    Along (fun t => c.cupMap (a t) (g t)) := by
  obtain ⟨m, hm, e⟩ := c.homotopy_cupMap ha hg (show IsCompact unitIntervalSet from isCompact_Icc)
  erw [← funext e]
  exact c.along r m hm

lemma along_capMap (r : HomotopyInvariance) (c : MovieRepresentation K A)
    (ha : DecoratedTangleFamilyOn R unitIntervalSet a) (hg : OrderedPair.Family R unitIntervalSet
        g) :
    Along (fun t => c.capMap (a t) (g t)) := by
  obtain ⟨m, hm, e⟩ := c.homotopy_capMap ha hg (show IsCompact unitIntervalSet from isCompact_Icc)
  erw [← funext e]
  exact c.along r m hm

lemma phase_cupMap (r : HomotopyInvariance) (c : MovieRepresentation K A)
    (x : DecoratedTangle e.signature) (p q : OrderedPair) :
    (A.phase x x.mirror rfl p q).val ⋄ c.cupMap x p = c.cupMap x q :=
  Along.from_param (p.slide q) (c.cupMap x)
    (c.along_cupMap r (.const x) (p.slide_family q))
    (p.slide_zero q) (p.slide_one q) (concatPath x x.mirror rfl p q) rfl

lemma phase_capMap (r : HomotopyInvariance) (c : MovieRepresentation K A)
    (x : DecoratedTangle e.signature) (p q : OrderedPair) :
    c.capMap x p = c.capMap x q ⋄ (A.phase x.mirror x rfl p q).val :=
  Along.to_param (p.slide q) (c.capMap x)
    (c.along_capMap r (.const x) (p.slide_family q))
    (p.slide_zero q) (p.slide_one q) (concatPath x.mirror x rfl p q) rfl

lemma cupMap_eq (c : MovieRepresentation K A) {x y : DecoratedTangle e.signature}
    {p q : OrderedPair}
    (h : x = y) (eq : p = q) (hr : cupTarget x p = cupTarget y q) :
    castHom rfl hr (c.cupMap x p) = c.cupMap y q := by cases h; cases eq; rfl

private lemma squeeze_agree (r : HomotopyInvariance) (c : MovieRepresentation K A)
    (x : DecoratedTangle e.signature) {g : ℝ → Interval} (p : OrderedPair)
      (hg : HeightFamily R unitIntervalSet g) (h : g 0 = 1) :
    castHom rfl (cup_rescale x (g 1) p) (c.cupMap (rescale x (g 1)) p) =
      c.cupMap x (squeeze (g 1) p) := by
  have f := c.along_cupMap r
    (rescale_family (show IsCompact unitIntervalSet from isCompact_Icc) (.const x) hg)
    (.const p)
  have w : OrderedPair.Family R unitIntervalSet (fun t => squeeze (g t) p) :=
    ⟨HeightFamily.mul (.const p.l) hg, HeightFamily.mul (.const p.r) hg.flip⟩
  refine (f.joinEq (fun _ => rfl) (fun t => cup_rescale x (g t) p)).agree
    (c.along_cupMap r (.const x) w) ?_
  exact c.cupMap_eq (by rw [h, rescale_one]) (by rw [h, squeeze_one]) _

lemma squeeze_cupMap (r : HomotopyInvariance) (c : MovieRepresentation K A)
    (x : DecoratedTangle e.signature) (g : Interval) (p : OrderedPair) :
    castHom rfl (cup_rescale x g p) (c.cupMap (rescale x g) p) = c.cupMap x (squeeze g p) := by
  have e := squeeze_agree r c x p (Interval.slide_high 1 g) (Interval.slide_zero ..)
  rw [Interval.slide_one] at e
  exact e

end MovieRepresentation

end

end OAI.Geometry.Skein.CupCap

namespace OAI.Geometry.Skein.CupCap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Function Skein
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderMovie CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y}
  {p q r s : PhasedTangle.Boundary h Y.toOpenManifold}

namespace MovieRepresentation

open CompositionCategory

variable [HasMovieOperations] [IntervalOperations] {K : BallOperations} {A : CylinderAlgebra h}

lemma gr_cupMap (t : DegreeLaw) (c : MovieRepresentation K A) (x : DecoratedTangle e.signature)
    (w : OrderedPair) :
    Morita.Homogeneous (0, degreeShift e) (c.cupMap x w) := by
  rw [← t.cup K x w]
  exact c.grade _

lemma gr_capMap (t : DegreeLaw) (c : MovieRepresentation K A) (x : DecoratedTangle e.signature)
    (w : OrderedPair) :
    Morita.Homogeneous (0, -degreeShift e) (c.capMap x w) := by
  rw [← t.cap K x w]
  exact c.grade _

def coevaluation (c : MovieRepresentation K A) (x : DecoratedTangle e.signature) :
    CompositionCategory.Arrow A (empty e.src) (single x ×⋅ single x.mirror) :=
  Arrow.bind (Realization.empty _) ((Realization.single x).orderedPair
      (Realization.single x.mirror) .half) (c.cupMap x .half)

def evaluation (c : MovieRepresentation K A) (x : DecoratedTangle e.signature) :
    CompositionCategory.Arrow A (single x.mirror ×⋅ single x) (empty e.tgt) :=
  Arrow.bind ((Realization.single x.mirror).orderedPair (Realization.single x) .half)
    (Realization.empty _) (c.capMap x .half)

lemma represents_cupMap_half (c : MovieRepresentation K A) (x : DecoratedTangle e.signature) :
    Represents (c.coevaluation x) (Realization.empty _) ((Realization.single x).orderedPair
        (Realization.single x.mirror) .half)
      (c.cupMap x .half) :=
  Represents.bind ..

lemma represents_capMap_half (c : MovieRepresentation K A) (x : DecoratedTangle e.signature) :
    Represents (c.evaluation x) ((Realization.single x.mirror).orderedPair
        (Realization.single x) .half) (Realization.empty _)
      (c.capMap x .half) :=
  Represents.bind ..

lemma represents_cupMap (r : HomotopyInvariance) (c : MovieRepresentation K A)
    (x : DecoratedTangle e.signature) (w : OrderedPair) :
    Represents (c.coevaluation x) (Realization.empty _) ((Realization.single x).orderedPair
        (Realization.single x.mirror) w)
      (c.cupMap x w) :=
  ((c.represents_cupMap_half x).post
    (Represents.phase A (Realization.single x) (Realization.single x.mirror) .half w)).of_eq
      (c.phase_cupMap r x .half w)

def adjoint (t : DegreeLaw) (s : SnakeIsotopies) (c : MovieRepresentation K A)
    (x : DecoratedTangle e.signature) :
    Arrow.Adjoint A (single x) (single x.mirror) where
  u := c.coevaluation x
  v := c.evaluation x
  u_homogeneous := Arrow.homogeneous (Realization.empty _) ((Realization.single x).orderedPair (Realization.single x.mirror) .half)
    (n := degreeShift e) (by rw [(c.represents_cupMap_half x).eq]; exact c.gr_cupMap t ..)
  v_homogeneous := Arrow.homogeneous ((Realization.single x.mirror).orderedPair (Realization.single x) .half) (Realization.empty _)
    (n := -degreeShift e) (by erw [(c.represents_capMap_half x).eq]; exact c.gr_capMap t ..)
  zig := by
    let X := Realization.single x
    let M := Realization.single x.mirror
    have i := Represents.one A X
    have a := ((c.represents_cupMap_half x).tensor i .late).cast (X.empty_left .late) (X.thirds M X)
    have b := (i.tensor (c.represents_capMap_half x) .early).cast rfl (X.empty_right .early)
    have z := c.motion (s.zig_rescale K x .thirds)
    rw [zig, realize_splice, realize_castEndpoints, realize_castEndpoints, realize_concat,
        realize_concat,
      realize_idle, realize_cap, realize_cup, realize_trace] at z
    exact ((b.comp a).of_eq z).same (Represents.rescale A X OrderedPair.late.r OrderedPair.early.l)
  zag := by
    let X := Realization.single x
    let M := Realization.single x.mirror
    have i := Represents.one A M
    have a := (i.tensor (c.represents_cupMap_half x) .early).cast (M.empty_right .early) rfl
    have b := ((c.represents_capMap_half x).tensor i .late).cast (M.thirds X M) (M.empty_left .late)
    have z := c.motion (s.zag_rescale K x .thirds)
    rw [zag, realize_splice, realize_castEndpoints, realize_castEndpoints, realize_concat,
        realize_concat,
      realize_idle, realize_cap, realize_cup, realize_trace] at z
    exact ((b.comp a).of_eq z).same (Represents.rescale A M OrderedPair.early.l OrderedPair.late.r)

theorem bijective_left (r : HomotopyInvariance) (t : DegreeLaw) (s : SnakeIsotopies)
    (c : MovieRepresentation K A) (x y : DecoratedTangle e.signature) (w : OrderedPair) :
    Bijective (fun f : A.Hom x y =>
      A.span f (A.one x.mirror) rfl w ⋄ c.cupMap x w) := by
  rw [← (c.represents_cupMap r x w).eq]
  exact without_expected_type (c.adjoint t s x).left_eval
    (Realization.single x) (Realization.single x.mirror) (Realization.single y) w

theorem bijective_right (r : HomotopyInvariance) (t : DegreeLaw) (s : SnakeIsotopies)
    (c : MovieRepresentation K A) (x : DecoratedTangle e.signature)
      (y : DecoratedTangle e.rev.signature) (w : OrderedPair) :
    Bijective (fun f : A.Hom x.mirror y =>
      A.span (A.one x) f rfl w ⋄ c.cupMap x w) := by
  rw [← (c.represents_cupMap r x w).eq]
  exact without_expected_type (c.adjoint t s x).right_eval
    (Realization.single x) (Realization.single x.mirror) (Realization.single y) w

end MovieRepresentation

end

end OAI.Geometry.Skein.CupCap

namespace OAI.Geometry.Skein.CupCap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Function Skein
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderMovie CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y}
  {p q r s : PhasedTangle.Boundary h Y.toOpenManifold}

variable [IntervalOperations]

namespace CompositionCategory

variable {a : MarkSequence p q} {b : MarkSequence q r} {c : MarkSequence r s}

omit [IntervalOperations] in
private lemma scale_append (g : Interval) (t u : Intervals) :
    Intervals.scale g (t ++ u) = Intervals.scale g t ++ Intervals.scale g u :=
  List.map_append

lemma Realization.align {i j k l : OrderedPair} (h : Align i j k l)
    (x : Realization a) (y : Realization b) (z : Realization c) :
    (x.orderedPair y i).orderedPair z j = x.orderedPair (y.orderedPair z l) k := by
  apply Realization.eq
  simp only [Realization.orderedPair, Intervals.orderedPair, scale_append, Intervals.scale_scale,
      List.append_assoc,
    h.left, h.middle, h.right]

lemma Realization.outer (x : Realization a) (y : Realization b) :
    (x.orderedPair (Realization.empty q) .early).orderedPair y thick = x.orderedPair y outer := by
  apply Realization.eq
  change Intervals.orderedPair (Intervals.orderedPair _ [] _) _ _ =
    Intervals.orderedPair x.intervals y.intervals _
  rw [Intervals.orderedPair_nil_right, Intervals.orderedPair, Intervals.orderedPair,
      Intervals.scale_scale, quarter_first]
  rfl

def Realization.override (x : Realization a) {z : DecoratedTangle
      (Boundary.mk p q a.same).signature} (h : x.val = z) :
    Realization a :=
  ⟨z, x.intervals, h ▸ x.realizes⟩

end CompositionCategory

lemma enclose_arrow (A : CylinderAlgebra h) (x : DecoratedTangle e.signature) (eq : e.tgt = q)
    {u v : DecoratedTangle (Boundary.unit q).signature} (f : A.Hom u v) :
    A.send (enclose x eq) f =
      A.span (A.span (A.one x) f eq .early) (A.one x.mirror) eq.symm thick := by
  unfold enclose
  rw [A.nested, A.span_one, A.one_span]
  rfl

namespace MovieRepresentation
open CompositionCategory

variable [HasMovieOperations] {K : BallOperations} {A : CylinderAlgebra h}
  (c : MovieRepresentation K A)
    {same : r.phases = e.tgt.phases} (x : DecoratedTangle e.signature)
      (y : DecoratedTangle (Boundary.mk e.tgt r same).signature)

theorem nesting_eq (h : HomotopyInvariance) :
    nesting c x y =
      castHom (enclose_constantDecoration x rfl) (enclose_target x y rfl)
        (A.send (enclose x rfl) (c.cupMap y .half)) ⋄ c.cupMap x outer := by
  rw [enclose_arrow]

  let X := Realization.single x
  let M := Realization.single x.mirror
  let N := Realization.single y
  let P := Realization.single y.mirror
  let Z := (X.orderedPair N .half).orderedPair (P.orderedPair M .half) .half
  have eZ : Z.val = cupTarget (CylinderReparam.concat x y rfl .half) .half := by
    rw [cupTarget, mirror_halves]; rfl
  have eZ' : Z = Z.override eZ := Realization.eq rfl
  have i := Represents.one A X
  have j := Represents.one A M
  have u := c.represents_cupMap_half y

  have lhs :=
    let a := (c.represents_cupMap_half x).post ((Represents.rightUnit A X).back.ids j .half)
    let b := ((i.tensor u .half).tensor j .half).comp a
    let d := b.post ((Represents.link A X N P).back.ids j .half)
    (d.post (Represents.link A (X.orderedPair N .half) P M)).cast rfl eZ'

  have r : (X.orderedPair (N.orderedPair P .half) .early).orderedPair M thick = Z :=
    (congrArg (fun t => t.orderedPair M thick) (X.thirds N P).symm).trans
      (Realization.align quarterAlign (X.orderedPair N .half) P M)
  have rhs := (((i.tensor u .early).tensor j thick).cast
    (X.outer M) (r.trans eZ')).comp (c.represents_cupMap h x outer)
  unfold nesting
  have eq := lhs.unique rhs
  dsimp only [Z, X, M, P, N, Realization.empty, Realization.single, Realization.orderedPair,
      Realization.override] at eq
  exact eq

end MovieRepresentation

end

end OAI.Geometry.Skein.CupCap

namespace OAI.Geometry.Skein.CupCap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Function Skein
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderMovie CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y}
  {p q r s : PhasedTangle.Boundary h Y.toOpenManifold}

namespace MovieRepresentation

variable [HasMovieOperations] [IntervalOperations] {K : BallOperations} {A : CylinderAlgebra h}

theorem quarter (c : MovieRepresentation K A) {d : Cylinder.Boundary h Y}
    (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature) (ed : e.tgt = d.src) :
    c.cupMap (CylinderReparam.concat x y ed .half) .half =
      castHom (enclose_constantDecoration x ed) (enclose_target x y ed)
        (A.send (enclose x ed) (c.cupMap y .half)) ⋄ c.cupMap x outer := by
  obtain ⟨_, hx⟩ := covers_some x.flat
  obtain ⟨_, hy⟩ := covers_some y.flat
  obtain ⟨_, _, m⟩ := Doubled.movieIsotopy (K := K) ed hx hy
  have p := c.motion m
  rw [Doubled.nested, realize_splice, realize_castEndpoints, realize_concat, realize_concat,
    realize_idle, realize_idle, realize_cupSmoothCutoff, realize_cupSmoothCutoff, realize_cupSmoothCutoff] at p
  rw [enclose_arrow]
  exact p

theorem nest (h : HomotopyInvariance) (c : MovieRepresentation K A) {same : r.phases = e.tgt.phases}
    (x : DecoratedTangle e.signature) (y : DecoratedTangle (Boundary.mk e.tgt r same).signature) :
    c.cupMap (CylinderReparam.concat x y rfl .half) .half = nesting c x y :=
  (c.quarter x y rfl).trans (c.nesting_eq x y h).symm

end MovieRepresentation

end

end OAI.Geometry.Skein.CupCap

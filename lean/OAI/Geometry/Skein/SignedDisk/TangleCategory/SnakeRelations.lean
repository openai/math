import OAI.Geometry.Skein.CupCap.SnakeIsotopies
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Coherence

/-!
Undecorated movies give bends satisfying the snake relations in both tangle categories.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam
variable [HasMovieOperations] {p q r s i j : OrderedConfig}

def MoviePresentation.ofMovie {K : BallOperations} (x y : TanglePresentation p q)
    (m : CylinderMovie.Movie K x.unframed y.unframed) (h : m.val.labeledGerms = []) :
    MoviePresentation K x y :=
  (MoviePresentation.of_movie m h).choose

omit [HasMovieOperations] in
lemma MoviePresentation.movie_ofMovie {K : BallOperations} (x y : TanglePresentation p q)
    (m : CylinderMovie.Movie K x.unframed y.unframed) (h : m.val.labeledGerms = []) :
    (MoviePresentation.ofMovie x y m h).movie = m :=
  (MoviePresentation.of_movie m h).choose_spec

namespace DiskModel

variable (E : DiskModel)

def ofUnmarkedMovie (x y : TanglePresentation p q)
    (m : CylinderMovie.Movie E.coefficients x.unframed y.unframed) (h : m.val.labeledGerms = []) :
    E.Hom x y :=
  E.ofMovie (.ofMovie x y m h)

lemma ofUnmarkedMovie_eq (x y : TanglePresentation p q)
    (m : CylinderMovie.Movie E.coefficients x.unframed y.unframed) (h : m.val.labeledGerms = [])
    (d : MoviePresentation E.coefficients x y) (e : d.movie = m) :
    E.ofUnmarkedMovie x y m h = E.ofMovie d :=
  congrArg E.ofMovie (MoviePresentation.movie_injective
      ((MoviePresentation.movie_ofMovie x y m h).trans e.symm))

lemma ofUnmarkedMovie_graded (x y : TanglePresentation p q)
    (m : CylinderMovie.Movie E.coefficients x.unframed y.unframed) (h : m.val.labeledGerms = []) :
    E.categories.HasDegree (CylinderMovie.degree m) (E.ofUnmarkedMovie x y m h) := by
  have c := E.ofMovie_graded (.ofMovie x y m h)
  rw [MoviePresentation.movie_ofMovie] at c
  exact c

lemma ofUnmarkedMovie_representedByMovie (x y : TanglePresentation p q)
    (m : CylinderMovie.Movie E.coefficients x.unframed y.unframed) (h : m.val.labeledGerms = []) :
    E.categories.RepresentedByMovie (E.ofUnmarkedMovie x y m h) :=
  E.representedByMovie_run _

lemma ofUnmarkedMovie_idle (x : TanglePresentation p q) :
    E.ofUnmarkedMovie x x (idle E.coefficients _) rfl = E.one x :=
  (E.ofUnmarkedMovie_eq _ _ _ _ (.idle _ x) rfl).trans (E.run_idle x)

section
variable [IntervalOperations]

private lemma stack_movie (x y : TanglePresentation p q) (u v : TanglePresentation q r)
    (m : CylinderMovie.Movie E.coefficients x.unframed y.unframed)
      (n : CylinderMovie.Movie E.coefficients u.unframed v.unframed)
    (h : m.val.labeledGerms = []) (k : n.val.labeledGerms = []) {g : CylinderReparam.OrderedPair}
      (b : StackPlacement g) :
    ((MoviePresentation.ofMovie x y m h).stack (MoviePresentation.ofMovie u v n k) b).movie =
      concatPathClass m n rfl g :=
  congrArg₂ (fun l r => concatPathClass l r rfl g)
    (MoviePresentation.movie_ofMovie x y m h) (MoviePresentation.movie_ofMovie u v n k)

lemma pins_stack {x y : boundaryTangles p q} {u v : boundaryTangles q r}
    {m : CylinderMovie.Movie E.coefficients x y} {n : CylinderMovie.Movie E.coefficients u v}
    (h : m.val.labeledGerms = []) (k : n.val.labeledGerms = []) (g : CylinderReparam.OrderedPair) :
    (concatPathClass m n rfl g).val.labeledGerms = [] := by
  rw [← E.stack_movie (.ofUnframed x) (.ofUnframed y) (.ofUnframed u) (.ofUnframed v)
      m n h k (.flex g)]
  apply MoviePresentation.represents _ |>.pins

lemma ofUnmarkedMovie_stack [E.RespectsLayouts] (x y : TanglePresentation p q)
    (u v : TanglePresentation q r)
    (m : CylinderMovie.Movie E.coefficients x.unframed y.unframed)
      (n : CylinderMovie.Movie E.coefficients u.unframed v.unframed)
    (h : m.val.labeledGerms = []) (k : n.val.labeledGerms = []) :
    E.ofUnmarkedMovie (E.stack x u) (E.stack y v)
        (concatPathClass m n rfl .half) (E.pins_stack h k _) =
      E.stackMaps (E.ofUnmarkedMovie x y m h) (E.ofUnmarkedMovie u v n k) :=
  (E.ofUnmarkedMovie_eq _ _ _ _ _ (E.stack_movie x y u v m n h k E.stackPlacement)).trans
    (E.run_stack ..)

end

variable {x y z : boundaryTangles p q}

private abbrev presentMovie (m : CylinderMovie.Movie E.coefficients x y)
    (h : m.val.labeledGerms = []) :=
  MoviePresentation.ofMovie (.ofUnframed x) (.ofUnframed y) m h

private lemma splice_movie (m : CylinderMovie.Movie E.coefficients y z)
    (n : CylinderMovie.Movie E.coefficients x y)
    (h : m.val.labeledGerms = []) (k : n.val.labeledGerms = []) :
    ((E.presentMovie m h).splice (E.presentMovie n k)).movie = CylinderMovie.splice m n :=
  congrArg₂ CylinderMovie.splice
    (MoviePresentation.movie_ofMovie (.ofUnframed y) (.ofUnframed z) m h)
    (MoviePresentation.movie_ofMovie (.ofUnframed x) (.ofUnframed y) n k)

lemma pins_splice {m : CylinderMovie.Movie E.coefficients y z}
    {n : CylinderMovie.Movie E.coefficients x y}
    (h : m.val.labeledGerms = []) (k : n.val.labeledGerms = []) :
    (CylinderMovie.splice m n).val.labeledGerms = [] := by
  rw [← E.splice_movie m n h k]
  apply MoviePresentation.represents _ |>.pins

variable [E.HasTraces]

def pathModelMap (m : CylinderMovie.Movie E.coefficients x y) (h : m.val.labeledGerms = []) :
    (E.pathModel p q).Hom x y :=
  E.ofMovie (E.presentMovie m h)

lemma transportPair_ofUnmarkedMovie (x y : TanglePresentation p q)
    (m : CylinderMovie.Movie E.coefficients x.unframed y.unframed) (h : m.val.labeledGerms = []) :
    E.transportPair x y (E.ofUnmarkedMovie x y m h) = E.pathModelMap m h := by
  induction x using TanglePresentation.viaUnframed; induction y using TanglePresentation.viaUnframed
  rfl

omit [E.HasTraces] in
lemma pins_trace (j : ObjectPath x y) : (j.trace E.coefficients).val.labeledGerms = [] :=
  (MoviePresentation.track E.coefficients (.ofUnframed x) (.ofUnframed y) j).represents.pins

lemma pathModelMap_trace (j : ObjectPath x y) :
    E.pathModelMap (j.trace E.coefficients) (E.pins_trace j) = (E.pathModel p q).transport j :=
  E.ofUnmarkedMovie_eq (.ofUnframed x) (.ofUnframed y) _ _ (.track _ _ _ j) rfl

lemma pathModelMap_splice {m : CylinderMovie.Movie E.coefficients y z}
    {n : CylinderMovie.Movie E.coefficients x y}
    (h : m.val.labeledGerms = []) (k : n.val.labeledGerms = []) :
    E.pathModelMap (CylinderMovie.splice m n) (E.pins_splice h k) =
      (E.pathModel p q).mul (E.pathModelMap m h) (E.pathModelMap n k) :=
  (E.ofUnmarkedMovie_eq (.ofUnframed x) (.ofUnframed z) _ (E.pins_splice h k) _
    (E.splice_movie m n h k)).trans (E.run_splice ..)

lemma pathModelMap_motion {m n : CylinderMovie.Movie E.coefficients x y}
    (e : CylinderMovie.Isotopic m n) (h : m.val.labeledGerms = []) (k : n.val.labeledGerms = []) :
    E.pathModelMap m h = E.pathModelMap n k := by
  apply E.run_motion (E.presentMovie m h) (E.presentMovie n k)
  unfold presentMovie
  rw [MoviePresentation.movie_ofMovie, MoviePresentation.movie_ofMovie]
  exact e

def movieTrace [IntervalOperations] {u v : boundaryTangles q r}
    {m : CylinderMovie.Movie E.coefficients x y} {n : CylinderMovie.Movie E.coefficients u v}
    (h : m.val.labeledGerms = []) (k : n.val.labeledGerms = []) (g : CylinderReparam.OrderedPair) :=
  E.pathModelMap (concatPathClass m n rfl g) (E.pins_stack h k g)

lemma movieTrace_half [IntervalOperations] [E.RespectsLayouts] (x y : TanglePresentation p q)
    (u v : TanglePresentation q r)
    (m : CylinderMovie.Movie E.coefficients x.unframed y.unframed)
      (n : CylinderMovie.Movie E.coefficients u.unframed v.unframed)
    (h : m.val.labeledGerms = []) (k : n.val.labeledGerms = []) :
    E.transportPair _ _ (E.stackMaps (E.ofUnmarkedMovie x y m h) (E.ofUnmarkedMovie u v n k)) =
      E.movieTrace h k .half := by
  rw [← ofUnmarkedMovie_stack, transportPair_ofUnmarkedMovie]; rfl

lemma pathModelMap_rolling {X : Type} {l r : X → boundaryTangles p q}
    (m : ∀ a, CylinderMovie.Movie E.coefficients (l a) (r a))
    (t : ℝ → X) (hm : PictureFamily R unitIntervalSet (fun s => m (t s)))
    {a b : X} (ha : t 0 = a) (hb : t 1 = b)
    (j : ObjectPath (l a) (l b)) (k : ObjectPath (r a) (r b))
    (jl : j.curve = l ∘ t) (kr : k.curve = r ∘ t)
    (h : (m a).val.labeledGerms = []) (g : (m b).val.labeledGerms = []) :
    (E.pathModel p q).mul ((E.pathModel p q).transport k) (E.pathModelMap _ h) =
      (E.pathModel p q).mul (E.pathModelMap _ g) ((E.pathModel p q).transport j) := by
  subst a b

  rw [(E.pathModel p q).agrees (p := k) (q := hm.endPath) (fun s _ => congrFun kr s),
    (E.pathModel p q).agrees (p := j) (q := hm.startPath) (fun s _ => congrFun jl s),
    ← E.pathModelMap_trace, ← E.pathModelMap_trace, ← pathModelMap_splice, ← pathModelMap_splice]
  exact E.pathModelMap_motion hm.whisker _ _

lemma phase_movieTrace [IntervalOperations] {u v : boundaryTangles q r}
    {m : CylinderMovie.Movie E.coefficients x y} {n : CylinderMovie.Movie E.coefficients u v}
    (h : m.val.labeledGerms = []) (k : n.val.labeledGerms = [])
    (a b : CylinderReparam.OrderedPair) :
    (E.pathModel p r).mul ((E.pathModel p r).transport (concatPath y v rfl a b))
      (E.movieTrace h k a) =
      (E.pathModel p r).mul (E.movieTrace h k b) ((E.pathModel p r).transport
          (concatPath x u rfl a b)) := by
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)
  have hs : IsCompact unitIntervalSet := isCompact_Icc
  have hr :
      InsertionFamilyOn R unitIntervalSet (fun t => TangleCategory.vertical p q r (a.slide b t)) :=
    joinFamily (e := fun _ => unframedBoundary p q) (d := fun _ => unframedBoundary q r)
      (fun _ => rfl) hs (.of_signature (.const _)) (.of_signature (.const _)) (a.slide_family b)
  exact E.pathModelMap_rolling (concatPathClass m n rfl) (a.slide b)
    (PictureFamily.placeBinary (.const m) (.const n) hr hs)
    (a.slide_zero b) (a.slide_one b)
    (concatPath x u rfl a b) (concatPath y v rfl a b)
    rfl rfl (E.pins_stack h k _) (E.pins_stack h k _)

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

/-! Bends in both readings. Starting with aligned snakes at actual movies. -/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam
variable [HasMovieOperations] {p q r s i j : OrderedConfig}

namespace DiskModel
variable (E : DiskModel) [E.HasTraces]

private lemma duality {x y z w i j k : boundaryTangles p q}
    (m : CylinderMovie.Movie E.coefficients x y) (n : CylinderMovie.Movie E.coefficients z w)
    (hm : m.val.labeledGerms = []) (hn : n.val.labeledGerms = [])
    (a : x = i) (b : y = j) (c : z = j) (d : w = k)
    (r : ObjectPath i k) (s : ObjectPath x w)
    (e : r.curve = s.curve)
    (M : CylinderMovie.Isotopic (CylinderMovie.splice (CupCap.castEndpoints n c d)
          (CupCap.castEndpoints m a b)) (r.trace E.coefficients)) :
    (E.pathModel p q).mul (E.pathModelMap n hn)
      ((E.pathModel p q).mul ((E.pathModel p q).eqToHom (b.trans c.symm)) (E.pathModelMap m hm)) =
      (E.pathModel p q).transport s := by
  subst i j z k
  rw [show (E.pathModel p q).eqToHom (rfl : y = y) = (E.pathModel p q).id y from rfl,
      (E.pathModel p q).left, ← pathModelMap_splice, ← (E.pathModel p q).agrees (p := r) (q := s)
        (fun t _ => congrFun e t), ← E.pathModelMap_trace]
  exact E.pathModelMap_motion M _ _

variable [IntervalOperations]

omit [HasMovieOperations] [IntervalOperations] in
def reflected (x : TanglePresentation p q) : TanglePresentation q p := .ofUnframed x.unframed.mirror

section
omit [E.HasTraces]
variable (x : TanglePresentation p q)

abbrev cupMovie :
    CylinderMovie.Movie E.coefficients (E.unitTangle p).unframed
      (E.stack x (reflected x)).unframed :=
  CupCap.cupMovie E.coefficients x.unframed .half

abbrev capMovie :
    CylinderMovie.Movie E.coefficients (E.stack (reflected x) x).unframed
      (E.unitTangle q).unframed :=
  CupCap.capMovie E.coefficients x.unframed .half

def cup : E.Hom (E.unitTangle p) (E.stack x (reflected x)) :=
  E.ofUnmarkedMovie _ _ (E.cupMovie x) rfl

def cap : E.Hom (E.stack (reflected x) x) (E.unitTangle q) :=
  E.ofUnmarkedMovie _ _ (E.capMovie x) rfl

end

attribute [local instance] laws
variable [E.RespectsLayouts]

omit [E.HasTraces] [IntervalOperations] in
lemma inverse_trans {x y z : TanglePresentation p q} (a : E.Pairing x y) (b : E.Pairing y z) :
    E.inverse (E.trans a b) = E.mul (E.inverse a) (E.inverse b) := rfl

lemma zig (x : TanglePresentation p q) :
    E.mul (E.stackMaps (E.one x) (E.cap x))
        (E.mul (E.forward (E.assocPath x (reflected x) x))
          (E.stackMaps (E.cup x) (E.one x))) =
      E.mul (E.inverse (E.rightUnitPath x)) (E.forward (E.leftUnitPath x)) := by
  apply (E.transportPair _ _).injective
  simp only [transportPair_mul, assocPath, leftUnitPath, rightUnitPath, forward_trans,
      forward_pathIso, inverse_pathIso, transportPair_pathMap]
  rw [← ofUnmarkedMovie_idle, cap, cup, movieTrace_half, movieTrace_half]
  refine (E.pathModel p q).snake x.unframed x.unframed.mirror
    (E.movieTrace (m := E.cupMovie x) (n := idle E.coefficients x.unframed) rfl rfl)
    (E.movieTrace (m := idle E.coefficients x.unframed) (n := E.capMovie x) rfl rfl)
    (E.phase_movieTrace (m := E.cupMovie x) (n := idle E.coefficients x.unframed) rfl rfl)
    (E.phase_movieTrace (m := idle E.coefficients x.unframed) (n := E.capMovie x) rfl rfl) ?_

  exact E.duality
    (concatPathClass (E.cupMovie x) (idle E.coefficients x.unframed) rfl .late)
    (concatPathClass (idle E.coefficients x.unframed) (E.capMovie x) rfl .early)
    (E.pins_stack rfl rfl _) (E.pins_stack rfl rfl _)
    (constantDecoration_concat x.unframed .late)
    (thirds x.unframed x.unframed.mirror x.unframed rfl rfl)
    rfl
    (concat_constantDecoration x.unframed .early)
    (rescalePath x.unframed _ _) (switchUnit x.unframed .late .early) rfl
    (CupCap.snakeIsotopies.zig_rescale E.coefficients x.unframed .thirds)

lemma zag (x : TanglePresentation p q) :
    E.mul (E.stackMaps (E.cap x) (E.one (reflected x)))
        (E.mul (E.inverse (E.assocPath (reflected x) x (reflected x)))
          (E.stackMaps (E.one (reflected x)) (E.cup x))) =
      E.mul (E.inverse (E.leftUnitPath (reflected x)))
        (E.forward (E.rightUnitPath (reflected x))) := by
  apply (E.transportPair _ _).injective
  simp only [transportPair_mul, assocPath, leftUnitPath, rightUnitPath, inverse_trans,
      forward_pathIso, inverse_pathIso, transportPair_pathMap]
  rw [← ofUnmarkedMovie_idle, cap, cup, movieTrace_half, movieTrace_half]
  refine (E.pathModel q p).snakeBack (reflected x).unframed x.unframed
    (E.movieTrace (m := idle E.coefficients (reflected x).unframed) (n := E.cupMovie x) rfl rfl)
    (E.movieTrace (m := E.capMovie x) (n := idle E.coefficients (reflected x).unframed) rfl rfl)
    (E.phase_movieTrace (m := idle E.coefficients (reflected x).unframed) (n := E.cupMovie x) rfl rfl)
    (E.phase_movieTrace (m := E.capMovie x) (n := idle E.coefficients (reflected x).unframed) rfl rfl) ?_
  exact E.duality
    (concatPathClass (idle E.coefficients (reflected x).unframed) (E.cupMovie x) rfl .early)
    (concatPathClass (E.capMovie x) (idle E.coefficients (reflected x).unframed) rfl .late)
    (E.pins_stack rfl rfl _) (E.pins_stack rfl rfl _)
    (concat_constantDecoration (reflected x).unframed .early)
    rfl
    (thirds (reflected x).unframed x.unframed (reflected x).unframed rfl rfl)
    (constantDecoration_concat (reflected x).unframed .late)
    (rescalePath (reflected x).unframed _ _) (switchUnitBack (reflected x).unframed .late .early) rfl
    (CupCap.snakeIsotopies.zag_rescale E.coefficients x.unframed .thirds)

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

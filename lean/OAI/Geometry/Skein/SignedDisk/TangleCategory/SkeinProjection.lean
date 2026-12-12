import OAI.Geometry.Skein.CylinderMovie.SkeinPresentation
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Isotopy

/-!
The projection to skein classes on chosen tangle representatives respects both products.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open CylinderReparam OAI.Algebra.BigradedComplex

variable [HasMovieOperations] {K : BallOperations} {k : CylinderModels K}
variable {p q r s i j : OrderedConfig}

omit [HasMovieOperations] in
lemma TanglePresentation.cast_eq (x : TanglePresentation p q) :
    castAct x.way = x.unframed :=
  DecoratedTangle.unphased_ext x.unframed_eq.symm

namespace Count
variable {F : TangleCategory.FilmComposition K} {P : Placements K}
  (c : BareComparison k F P) {J : Juxtaposition P.toTangleOperations}

local notation "A" => (k.obj EnhancedSewing.PhaseMode.bare)

def read (x y : TanglePresentation p q) :
    Hom K x.way y.way ≃ₗ[ℂ] (A).Hom x.unframed y.unframed :=
  x.cast_eq ▸ y.cast_eq ▸ c.read

lemma read_id (x : TanglePresentation p q) :
    read c x x (F.id _) = (A).one x.unframed := by
  induction x using TanglePresentation.viaWay; exact c.id _

lemma read_comp (x y z : TanglePresentation p q)
    (a : Hom K y.way z.way) (b : Hom K x.way y.way) :
    read c x z (F.comp a b) = read c y z a ⋄ read c x y b := by
  induction x using TanglePresentation.viaWay
  induction y using TanglePresentation.viaWay
  induction z using TanglePresentation.viaWay
  exact c.comp ..

lemma homogeneous_iff_read (g) (x y : TanglePresentation p q) (a : Hom K x.way y.way) :
    Homogeneous g a ↔ CategoryTheory.BigradedDG.Morita.Homogeneous g (read c x y a) := by
  induction x using TanglePresentation.viaWay
  induction y using TanglePresentation.viaWay
  exact c.homogeneous_iff_read ..

lemma read_moviePresentation {x y : TanglePresentation p q} (d : MoviePresentation K x y) :
    read c x y (mkClass d.clearFilm.val) = (k.skeinPresentation .bare).movieClass d.movie ∧
      TangleCategory.degree d.clearFilm.val = CylinderMovie.degree d.movie := by
  induction x using TanglePresentation.viaWay
  induction y using TanglePresentation.viaWay
  exact c.post _ _ ⟨d.clear_frame.symm,
    by rw [d.represents.pins,d.clearFilm.property]; rfl⟩

lemma read_agrees (x y : TanglePresentation p q) (a : Hom K x.way y.way) :
    (A).Agrees (read c x y a) (c.read a) := by
  induction x using TanglePresentation.viaWay
  induction y using TanglePresentation.viaWay
  exact .refl _

lemma read_agrees_binary (m : Composition J p q r s i j) (U : LineOp p q r s i j)
    (l : (U.placements false).f = m.actual.l.f) (h : (U.placements true).f = m.actual.r.f)
    (x x' : TanglePresentation p q) (y y' : TanglePresentation r s)
    (sample : applyBinary U x.unframed y'.unframed = castAct (m.act x.way y'.way))
    (a : Hom K x.way x'.way) (b : Hom K y.way y'.way) :
    (A).Agrees (c.read (P.two m.actual a b))
      ((A).send₂ U (read c x x' a) (read c y y' b)) := by
  induction x using TanglePresentation.viaWay
  induction x' using TanglePresentation.viaWay
  induction y using TanglePresentation.viaWay
  induction y' using TanglePresentation.viaWay
  rename_i x _ _ y'
  rw [c.binary, (A).send₂_eq, (A).send₂_eq]
  exact CylinderAlgebra.Agrees.mul
    ((A).agrees_send _ _ _ l.symm (castAct x) sample.symm)
    ((A).agrees_send _ _ _ h.symm (castAct y') sample.symm)

lemma read_join (w : SidePlacement J p q r s i j)
    (x x' : TanglePresentation p q) (y y' : TanglePresentation r s)
    (a : Hom K x.way x'.way) (b : Hom K y.way y'.way) :
    read c (w.join x y) (w.join x' y') (P.two w.move.actual a b) =
      (A).send₂ w.op (read c x x' a) (read c y y' b) :=
  eq_of_heq ((read_agrees c _ _ _).trans
    (read_agrees_binary c w.move w.op rfl rfl x x' y y'
      (w.join x y').cast_eq.symm a b)).heq

lemma read_stack [IntervalOperations]
    (x x' : TanglePresentation p q) (y y' : TanglePresentation q r)
    (a : Hom K x.way x'.way) (b : Hom K y.way y'.way) :
    read c ((StackPlacement.half P.toTangleOperations).stack x y)
      ((StackPlacement.half P.toTangleOperations).stack x' y')
        (P.two (Composition.stack (J := J) p q r).actual a b) =
      (A).send₂ (TangleCategory.vertical p q r .half) (read c x x' a) (read c y y' b) := by
  obtain ⟨l, h, -⟩ := P.stack_eq p.config q.config r.config
  rw [← Cylinder.half_l_endpoint] at l
  rw [← Cylinder.half_r_endpoint] at h
  have spec := joinSpec (e := unframedBoundary p q) (d := unframedBoundary q r) rfl OrderedPair.half
  exact eq_of_heq ((read_agrees c _ _ _).trans
    (read_agrees_binary c (Composition.stack (J := J) p q r) (TangleCategory.vertical p q r .half)
      (spec.placeL.trans l.symm) (spec.placeR.trans h.symm)
      x x' y y' ((StackPlacement.half P.toTangleOperations).stack x y').cast_eq.symm a b)).heq

end Count

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

import OAI.Geometry.ExoticSphere.AnnularWords.AnnulusModel
import OAI.Geometry.ExoticSphere.Sweep.FrickeRelations

/-!
Torus sweep operators slide across placements and act on the zero-width subcategory.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita
namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords
  OAI.Geometry.Manifold.Gluing

namespace Geometry.Skein.EnhancedSewing.CylinderOps
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

def unit (b : CylinderOps) (p : SurfacePoints h Y) : b.cylinderTangle p p :=
  letI := p.decidableEqZero
  if e : p = 0 then e.symm ▸ (emptyTangle : b.cylinderTangle (Y := Y) (h := h) 0 0)
    else b.straight p

end Geometry.Skein.EnhancedSewing.CylinderOps

/-- Transport endomorphisms on object equality. -/
def CategoryTheory.BigradedDG.Morita.castEnd {I : Type} {A : Morita.IndexedCategory I} {i j : I}
    (e : i = j) :
    Morita.CohomologyMap (A.homComplex i i) (A.homComplex j j) := by
  subst j
  exact Morita.CohomologyMap.id _

def CategoryTheory.BigradedDG.Morita.denominatorDegree (i : ℤ) : Degree := (2*i, -2*i)

namespace Geometry.ExoticSphere.Sweep
set_option genInjectivity false

abbrev MarkedTorus (M : Models) := SurfacePoints .lifted M.torus

def width {B : OpenManifold 2} {h} (p : PhasedPoints h B) : ℕ := p.points.sites.card

structure SweepSystem (R : PhasedCategories) (b : CylinderOps) (M : Models) where
  mode (p : MarkedTorus M) (i : ℤ) : (b.cylinderCategory R p p).cohomHom (b.unit p) (b.unit p)
  gr p i : Morita.Homogeneous (Morita.denominatorDegree i) (mode p i)
  natural (p q : MarkedTorus M) (x y : b.cylinderTangle p q)
    (f : (b.cylinderCategory R p q).cohomHom ((b.stack p p q).obj (b.unit p) x)
      ((b.stack p q q).obj y (b.unit q))) (i : ℤ) :
    f ⋄ (b.mul R p p q).mapCohomology₂ (mode p i) ((b.cylinderCategory R p q).one x)
      = (b.mul R p q q).mapCohomology₂ ((b.cylinderCategory R p q).one y) (mode q i) ⋄ f

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {K : Skein.BallOperations} {Q : FilmEvaluation K R}

structure SweepLaws (H : TorusModel Q D) (T : SweepSystem R b D.models) : Prop where
  bound p (i : ℤ) : width p < i → T.mode p i = 0
  chart p q (e : UnaryOp (b.atQ p p) (b.atQ q q)) (u : e.obj (b.unit p) = b.unit q)
    (f : D.models.torus.X → D.models.torus.X) (g : Band → Band)
    (data : e.embedding.f = Prod.map f g ∧ Function.Bijective e.embedding.f) (i) :
    Morita.castEnd u ((R.one e).mapCohomology (T.mode p i)) = T.mode q i
  turn p (u : b.bar (b.unit p) = b.unit p) (i) :
    Morita.castEnd (A := (b.cylinderCategory R p p).op) u
      ((b.mirror R p p).mapCohomology (T.mode p i)) = T.mode p i
  vac : T.mode 0 0 = H.pin.val

variable {s : PhasedSite .lifted} {M : Models}

abbrev TorusCollar (M : Models) (s : PhasedSite .lifted) :=
  Manifold.Collars.OrientedEmbedding M.torus.cylinder.inside s.piece.inside

structure Slice (b : CylinderOps) (e : TorusCollar M s) (x : PhasedTangle s) where
  p : MarkedTorus M
  placement : UnaryOp (b.atQ p p) s
  site : placement.embedding = e
  image_unit : placement.obj (b.unit p) = x

namespace Slice
variable {e : TorusCollar M s} {x : PhasedTangle s}

def mapEnd (a : Slice b e x) (R : PhasedCategories) :
    Morita.CohomologyMap ((b.cylinderCategory R a.p a.p).homComplex (b.unit a.p) (b.unit a.p))
      ((R.C s).homComplex x x) :=
  ((R.one a.placement).toEnd _ _ a.image_unit).mapCohomology (i := ()) (i' := ())

abbrev operator (a : Slice b e x) (T : SweepSystem R b M) (i : ℤ) : (R.C s).cohomHom x x :=
  a.mapEnd R (T.mode a.p i)

def FactorsThroughSmallerWidth (a : Slice b e x) (y : PhasedTangle s) : Prop :=
  ∃ q : MarkedTorus M, width q < width a.p ∧
    ∃ r v, y = a.placement.obj ((b.stack a.p q a.p).obj r v)

end Slice

def WidthBound (T : SweepSystem R b M) : Prop :=
  ∀ {s} {e : TorusCollar M s} {x} (a : Slice b e x) (N : Morita.RightModule (R.C s)),
    0 < width a.p →
    (∀ y, a.FactorsThroughSmallerWidth y → Subsingleton (N.cohomology () y)) →
    Function.Bijective (N.rightEndAction () (a.operator T (width a.p)))

def SlidingLaw (T : SweepSystem R b M) : Prop :=
  ∀ {s} {e : TorusCollar M s} {x y} (a : Slice b e x) (v : Slice b e y) i,
    (R.C s).LocallyNilpotentCommutator (a.operator T i) (v.operator T i)

end Geometry.ExoticSphere.Sweep

end

end OAI

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Sweep
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing AnnularWords

section
variable {I : Type} {R : PhasedCategories} {b : CylinderOps} {M : Models}
variable {s : PhasedSite .lifted}

structure SlicedWire (b : CylinderOps) (e : I → TorusCollar M s) : Type where
  x : PhasedTangle s
  slice (i : I) : Slice b (e i) x

abbrev ZeroWidth (b : CylinderOps) (e : I → TorusCollar M s) :=
  {a : SlicedWire b e // ∀ i, width (a.slice i).p = 0}

abbrev underlyingWire (b : CylinderOps) (e : I → TorusCollar M s) (a : ZeroWidth b e) :
    PhasedTangle s :=
  a.1.x

abbrev ZeroWidthSubcategory (R : PhasedCategories) (b : CylinderOps) (e : I → TorusCollar M s) :=
  (R.C s).restrict (underlyingWire b e)

def NilpotentPositiveModes (T : SweepSystem R b M) (e : I → TorusCollar M s)
    (P : Morita.RightModule (R.C s)) :
    Prop :=
  ∀ (a : SlicedWire b e) (i : I) (n : ℤ) (_ : 0 < n),
    Morita.LocallyNilpotent (P.rightEndAction () ((a.slice i).operator T n))

variable [Fintype I]

def SlicedWire.width {e : I → TorusCollar M s} (a : SlicedWire b e) : ℕ :=
  ∑ i, Sweep.width (a.slice i).p

structure WidthReduction (R : PhasedCategories) (b : CylinderOps) (e : I → TorusCollar M s) :
    Prop where
  exists_sliced (x : PhasedTangle s) :
    ∃ a : SlicedWire b e, Nonempty (Morita.CohomologyIso (R.C s) x a.x)
  decrease (a : SlicedWire b e) i x :
    (a.slice i).FactorsThroughSmallerWidth x →
      ∃ z : SlicedWire b e, z.width < a.width ∧ Nonempty (Morita.CohomologyIso (R.C s) x z.x)

variable {D : AnnularModel R b} {K : Skein.BallOperations} {Q : FilmEvaluation K R}
variable {H : TorusModel Q D} {T : SweepSystem R b D.models} {e : I → TorusCollar D.models s}

theorem clear {P : Morita.RightModule (R.C s)} (sea : SweepLaws H T) (high : WidthBound T)
    (slide : SlidingLaw T)
    (ch : WidthReduction R b e) (dry : NilpotentPositiveModes T e P) :
    Morita.DetectsSupportedKernel (underlyingWire b e) P := by
  intro N surv
  have across (n : ℕ) : ∀ a : SlicedWire b e, a.width = n → Subsingleton (N.cohomology () a.x) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a an
      by_cases empty : ∀ i, width (a.slice i).p = 0
      · exact surv.vanishes_on_image ⟨a, empty⟩
      push Not at empty
      obtain ⟨i, pos⟩ := empty
      let k := a.slice i
      let m : ℤ := width k.p
      have pos : 0 < width k.p := Nat.pos_of_ne_zero pos
      have pm : 0 < m := Int.natCast_pos.mpr pos
      have near (z : ZeroWidth b e) : (R.C s).LocallyNilpotentCommutator (k.operator T m)
          (0 : (R.C s).cohomHom (underlyingWire b e z) (underlyingWire b e z)) := by
        have ze : (z.val.slice i).operator T m = 0 := by
          rw [Slice.operator, sea.bound _ m (by rw [z.property i]; exact pm), map_zero]
        exact ze ▸ slide k (z.val.slice i) m
      have nil := surv.inherits_nilpotence _ (dry a i m pm) near
      have low (y) (hy : k.FactorsThroughSmallerWidth y) : Subsingleton (N.cohomology () y) := by
        obtain ⟨z, lt, ⟨u⟩⟩ := ch.decrease a i y hy
        exact u.subsingleton_of_iso N (ih z.width (lt.trans_eq an) z rfl)
      exact nil.vanishes (N.rightEndAction_zero ..) (high k N pos low).injective
  intro x
  obtain ⟨a, ⟨u⟩⟩ := ch.exists_sliced x
  exact u.subsingleton_of_iso N (across a.width a rfl)

end

variable {I : Type} {M : Models} {N : Manifold.Collars.CollaredPiece 2}

def emptySlice (R : PhasedCategories) (b : CylinderOps) (w : TorusCollar M (nil .lifted N)) :
    Slice b w emptyTangle where
  p := 0
  placement := R.emptyBoundaryOps.one _ M.torus.cylinder N w
  site := (R.emptyBoundaryOps.unary_supported ..).1
  image_unit := R.emptyBoundaryOps.unary_empty ..

def emptyThinWire (R : PhasedCategories) (b : CylinderOps) (e : I → TorusCollar M (nil .lifted N)) :
    ZeroWidth b e :=
  ⟨⟨emptyTangle, fun i => emptySlice R b (e i)⟩, fun _ => rfl⟩

end Sweep

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Sweep
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Incidence

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}

abbrev Mode := BoundaryLoop × ℤ

abbrev CentralModes (A : Morita.IndexedCategory I) :=
  ∀ a : Mode, Morita.EvenCentralFamily A (Morita.denominatorDegree a.2)

/-- Supply scalar values at one actual index. -/
structure FrickeAction (v : CentralModes A) (P : Morita.RightModule A)
    (i : I) extends Morita.ScalarRealization v P i where
  coefficients : CoefficientMap R
  relations : SatisfiesFricke coefficients
  invert : InvertsDenominators coefficients
  difference_locallyNilpotent (s : BoundaryLoop) (n) : Morita.LocallyNilpotent (action (coefficients (tauX s n) - scalar (s, n)))

def Matches (v : CentralModes A) (Q : Morita.Bimodule A B) (j : J) : Prop :=
  ∀ s t, capIndex s = capIndex t →
  ∀ n i (x : Q.cohomology i j),
    (v (s, n)).val i ▷ x = (v (t, n)).val i ▷ x

theorem positive_vanish (stone : PositiveModeVanishing) (strip : Morita.BarNilpotenceCriterion)
    (v : CentralModes A) (P : Morita.RightModule A) (Q : Morita.Bimodule A B) (j)
    (roar : ∀ i, FrickeAction v P i)
    (tie : Matches v Q j)
    (z : BoundaryLoop) (n : ℤ) (pos : 0 < n)
    (u : B.cohomHom j j)
    (gr : Morita.Homogeneous (Morita.denominatorDegree n) u)
    (hears : ∀ i (x : Q.cohomology i j), (v (z, n)).val i ▷ x = x ◁ u) :
    Morita.LocallyNilpotent ((P ⊚ Q).rightEndAction () u) := by
  apply strip v P Q j (z, n) u gr hears
  intro i
  let r := roar i
  refine ⟨r.toScalarRealization, ?_⟩
  intro k _ _ χ kills matchUp
  have eq (s m) : χ (r.coefficients (tauX s m)) = χ (r.scalar (s, m)) := by
    have h := kills _ (r.difference_locallyNilpotent s m)
    rwa [map_sub, sub_eq_zero] at h
  have tied s t (e : capIndex s = capIndex t) m :
      χ (r.coefficients (tauX s m)) = χ (r.coefficients (tauX t m)) := by
    rw [eq, eq]
    exact matchUp _ _ rfl (tie s t e m)
  exact (eq z n).symm.trans (stone _ _ r.relations r.invert tied z n pos)

end Sweep

end

end OAI.Geometry.ExoticSphere

import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.ExoticSphere.Charge.MatchingNaturality
import OAI.Geometry.ExoticSphere.Charge.VacuumReflection
import OAI.Geometry.ExoticSphere.TorusCollar.Slices

/-!
We describe the slot algebra, its central parameter and their transport through reflection.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000
namespace Charge.Diagonal
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing Decomposition
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass Skein.VacuumPlacement
open ExteriorAction Collar Sweep TorusCollar Manifold.Gluing Manifold.Cutting

abbrev slotCylinder := AnnularWords.models.torus.cylinder

abbrev SlotAlgebra (R : PhasedCategories) := vacuumAlgebra R slotCylinder

variable {R : PhasedCategories}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {tap : Morita.DegreeZeroClass (SlotAlgebra R)
    ()}
variable (w : AnnularAction H b tap)

abbrev Parameter : Morita.AlgebraCohomology (SlotAlgebra R) :=
  w.slot.endEval emptyTangle (MvPolynomial.X ())

abbrev CentralParameter := Morita.TensorFractions.CentralDegreeZero (Parameter w)

def localization (s : CentralParameter w) : ParameterLocalization (SlotAlgebra R) w.algebra where
  evaluate := w.slot.endEval emptyTangle
  w := w.slot.endMap emptyTangle
  central := s
  localization := w.slot.endMap_isLocalization emptyTangle

lemma dry_pin (s : CentralParameter w) : (localization w s).t₀.val = tap.val := w.pinned

lemma reflect_neg :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation.neg reverseBand := by
  have h :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation.neg Neg.neg :=
    Manifold.Orientation.negative_real contDiff_id.neg (by
      intro x
      simpa only [deriv_neg, deriv_id'', neg_lt_zero] using (zero_lt_one' ℝ))
  exact Manifold.Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp h)

def reflection : Embedding slotCylinder slotCylinder.neg where
  f := Prod.map _root_.id reverseBand
  inj := (into_into AnnularWords.models).injective
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation _ slotCylinder.inside.orientation.neg _
    unfold slotCylinder
    rw [Manifold.Collars.cylinder_orientation, ← Manifold.Orientation.rightFirst_neg_right]
    exact (Manifold.Orientation.PreservesOrientation.identity _).prod reflect_neg

variable (R) {A : Manifold.Collars.CollaredPiece 2}

def socket (b : CylinderOps) (p : Embedding slotCylinder A) :
    Slice (s := nil .lifted A) (M := AnnularWords.models) b p emptyTangle where
  p := 0
  placement := R.emptyBoundaryOps.one _ _ _ p
  site := (R.emptyBoundaryOps.unary_supported _ _ _ p).1
  image_unit := R.emptyBoundaryOps.unary_empty _ _ _ p

def isVacuumHit (b : CylinderOps) (p : Embedding slotCylinder A) :
    UnitSlice (s := nil .lifted A) AnnularWords.models b emptyTangle :=
  UnitSlice.ofSlice (socket R b p)

lemma isVacuum_f (b : CylinderOps) (p : Embedding slotCylinder A) :
    (isVacuumHit R b p).f = p.f :=
  UnitSlice.ofSlice_f _

def reflectionMap : Morita.AlgebraMorphismClass (SlotAlgebra R) (SlotAlgebra R).op :=
  pushforward R Diagonal.reflection ≫ₜ oppositeIdentification R slotCylinder

variable {R} {E : Morita.DGAlgebra} {T : SweepSystem R b AnnularWords.models}
variable {m : ParameterLocalization (SlotAlgebra R) E}

def ParameterEq (T : SweepSystem R b AnnularWords.models)
    (m : ParameterLocalization (SlotAlgebra R) E) :
    Prop :=
  T.mode 0 0 = m.t₀.val

lemma parameterEq_place (h : ParameterEq T m) (p : Embedding slotCylinder A) :
    ((pushforward R p).algebraMap m.t₀).val =
    (isVacuumHit R b p).mode T 0 := by
  rw [algebraMap_cls, ← h, isVacuumHit, UnitSlice.ofSlice_operator]
  rfl

private lemma toEnd_apply {I J : Type} {A' : Morita.IndexedCategory I}
    {B' : Morita.IndexedCategory J} {f : I → J}
    (F : Morita.QuasiFunctor A' B' f) (i : I) (x : A'.cohomHom i i) :
    (F.toEnd i (f i) rfl).mapCohomology (i := ()) (i' := ()) x = F.mapCohomology x :=
  rfl

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

lemma oppositeIdentification_h (A : Manifold.Collars.CollaredPiece 2)
    (x : (R.emptyBoundaryCategory .lifted A.neg).cohomHom emptyTangle emptyTangle) :
    (oppositeIdentification R A).onCohomology x =
      (R.unrev (nil .lifted A)).mapCohomology
        (i := (emptyTangle : PhasedTangle (nil .lifted A.neg)))
        (i' := (emptyTangle : PhasedTangle (nil .lifted A.neg))) x := by
  rw [oppositeIdentification, ofMorphism_onCohomology, invVac]
  exact toEnd_apply (R.unrev (nil .lifted A)) _ x

attribute [local irreducible] pushforward oppositeIdentification

lemma reflectionMap_parameter (h : ParameterEq T m) (sym : ReflectionInvariant T) :
    (reflectionMap R).algebraMap m.t₀ = (oppositeLocalization m).t₀ := by
  have k :
      isVacuumHit R b Diagonal.reflection = reflectBandUnitSlice b (M := AnnularWords.models) 0 :=
    UnitSlice.unique _ _ ((isVacuum_f ..).trans (b.bounce_map _ _).symm)
  rw [reflectionMap, comp_algebraMap]
  change (oppositeIdentification _ _).onCohomology ((pushforward R Diagonal.reflection).algebraMap
      m.t₀).val = m.t₀.val
  rw [parameterEq_place h, k, ← h]
  rw [oppositeIdentification_h]
  exact sym.reflect_back 0 0

def reflectMatchedIso (S : AlgebraAction R .lifted) (o : ReflectionNaturality R)
    (h : ParameterEq T m) (sym : ReflectionInvariant T) : MatchedIso m
      (oppositeLocalization m) where
  raw := reflectionMap R
  pinned := reflectionMap_parameter h sym
  iso := (pushforward_cover S Diagonal.reflection (into_into AnnularWords.models).surjective).comp (o.iso _)

def reversePlacement (p : Embedding slotCylinder A) : Embedding slotCylinder A.neg :=
  Diagonal.reflection.comp p.neg

lemma pushforward_reverse (S : AlgebraAction R .lifted) (o : ReflectionNaturality R)
    (p : Embedding slotCylinder A) :
    pushforward R (reversePlacement p) ≫ₜ oppositeIdentification R A =
      reflectionMap R ≫ₜ (pushforward R p).opposite := by
  rw [reflectionMap, assoc, ← o.square, ← assoc, pushforward_seq S]; rfl

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere

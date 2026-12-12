import OAI.Geometry.ExoticSphere.Excision.FlankingEmbeddings
import OAI.Geometry.ExoticSphere.Holonomy.Stacking

/-!
Rescaling halves and thirds of an interval compares the chamber maps for ordinary and reversed
stacking.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open Skein.EnhancedSewing Skein.VacuumPlacement OAI.CategoryTheory.BigradedDG.Morita.Pointed
  Manifold.Collars.InteriorCuts Set Function Skein.TangleCategory

/-- An affine shortening on the band. -/
structure IntervalRescaling where
  m : ℝ
  b : ℝ
  pos : 0 < m
  lo : -1 ≤ m * -1 + b
  hi : m * 1 + b ≤ 1

namespace IntervalRescaling
variable (c : IntervalRescaling) (P : Manifold.Collars.OrientedManifold 2)

abbrev profile := Manifold.Collars.IncreasingDiffeo.affine c.m c.b c.pos

def isotopy : Isotopy (slab P).toOpenManifold :=
  (Isotopy.constant P.toOpenManifold).prod (ProfileIsotopy.band c.profile c.lo c.hi)

def slabRescaling : Manifold.Collars.OrientedEmbedding (slab P) (slab P) :=
  (c.isotopy P).place 1

lemma first (z) : ((c.slabRescaling P).f z).1 = z.1 := rfl

lemma value (z) : ((c.slabRescaling P).f z).2.val = c.m * z.2.val + c.b :=
  ProfileIsotopy.finish c.profile _

lemma placementMap {R : PhasedCategories} {h : PhaseMode} (D : CategoryAction R h) :
    pushforward R h P.cylinder P.cylinder (c.slabRescaling P) = PointedFunctor.unit _ :=
  (pushforward_isotopic D _ _ (isotopic_of_ambientIsotopy (c.isotopy P))).symm.trans
    (pushforward_id D _)

def left : IntervalRescaling := ⟨1/2, -(1/2), by norm_num, by norm_num, by norm_num⟩

def right : IntervalRescaling := ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num⟩

def leftTwoThirds : IntervalRescaling := ⟨2/3, -(1/3), by norm_num, by norm_num, by norm_num⟩

def rightTwoThirds : IntervalRescaling := ⟨2/3, 1/3, by norm_num, by norm_num, by norm_num⟩

end IntervalRescaling

variable (P : Manifold.Collars.OrientedManifold 2)

def halves : SplitPlace (slab P) (slab P) (slab P) where
  l := IntervalRescaling.left.slabRescaling P
  r := IntervalRescaling.right.slabRescaling P
  disjointRanges := disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    have h := congrArg (fun z => z.2.val) e
    dsimp only at h
    rw [IntervalRescaling.value, IntervalRescaling.value] at h
    dsimp [IntervalRescaling.left, IntervalRescaling.right] at h
    linarith [x.2.prop.right, y.2.prop.left])

lemma halves_left : (halves P).l.f = Prod.map id leftHalf := by
  funext z
  refine Prod.ext rfl (Subtype.ext (((IntervalRescaling.value ..).trans ?_)))
  change 1/2 * z.2.val + -(1/2) = (z.2.val-1)/2
  ring

lemma halves_right : (halves P).r.f = Prod.map id rightHalf := by
  funext z
  refine Prod.ext rfl (Subtype.ext (((IntervalRescaling.value ..).trans ?_)))
  change 1/2 * z.2.val + 1/2 = (z.2.val+1)/2
  ring

abbrev slabCategory (R : PhasedCategories) (h : PhaseMode)
    (P : Manifold.Collars.OrientedManifold 2) :=
  pointedCategory R h P.cylinder

def stack (R : PhasedCategories) (h : PhaseMode) (P : Manifold.Collars.OrientedManifold 2) :
    PointedFunctor ((slabCategory R h P).tensor (slabCategory R h P)) (slabCategory R h P) :=
  binaryPushforward R h P.cylinder P.cylinder P.cylinder (halves P)

def slabMap (R : PhasedCategories) (h : PhaseMode) {P Q : Manifold.Collars.OrientedManifold 2}
    (p : Manifold.Collars.OrientedEmbedding P Q) :
    PointedFunctor (slabCategory R h P) (slabCategory R h Q) :=
  pushforward R h P.cylinder Q.cylinder p.onCylinder

variable {P} {R : PhasedCategories} {h : PhaseMode}
variable (D : CategoryAction R h)

lemma thirds_pair (k : SplitPlace (slab P) (slab P) (slab P))
    (p : Manifold.Collars.OrientedEmbedding P P) (s : Thirds k.l k.r p) :
    k = prepose (IntervalRescaling.leftTwoThirds.slabRescaling P)
      (p.onCylinder.comp (IntervalRescaling.rightTwoThirds.slabRescaling P)) (halves P) := by
  apply pair_eq <;> apply Manifold.Collars.OrientedEmbedding.ext_fun <;> funext z
  · change k.l.f z = (IntervalRescaling.left.slabRescaling P).f
      ((IntervalRescaling.leftTwoThirds.slabRescaling P).f z)
    exact Prod.ext (s.left z).1 (Subtype.ext (by
      rw [(s.left z).2, IntervalRescaling.value, IntervalRescaling.value]
      dsimp [IntervalRescaling.left, IntervalRescaling.leftTwoThirds]
      ring))
  · change k.r.f z = (IntervalRescaling.right.slabRescaling P).f
      ((IntervalRescaling.rightTwoThirds.slabRescaling P).f (p.onCylinder.f z))
    exact Prod.ext (s.right z).1 (Subtype.ext (by
      rw [(s.right z).2, IntervalRescaling.value, IntervalRescaling.value]
      dsimp [IntervalRescaling.right, IntervalRescaling.rightTwoThirds,
          Manifold.Collars.OrientedEmbedding.onCylinder]
      ring))

include D

lemma slabMap_id :
    slabMap R h (Manifold.Collars.OrientedEmbedding.refl P) = PointedFunctor.unit _ :=
  pushforward_id D _

lemma thirds_stack (k : SplitPlace (slab P) (slab P) (slab P))
    (p : Manifold.Collars.OrientedEmbedding P P) (s : Thirds k.l k.r p) :
    binaryPushforward R h P.cylinder P.cylinder P.cylinder k =
      (PointedFunctor.unit _).tensor (slabMap R h p) ≫ᵥ stack R h P := by
  erw [thirds_pair k p s, binaryPushforward_pre D _ _ _ P.cylinder P.cylinder,
       pushforward_comp D _ P.cylinder, IntervalRescaling.placementMap _ _ D, IntervalRescaling.placementMap _ _ D, PointedFunctor.compose_unit]
  rfl

lemma thirds_straight (k : SplitPlace (slab P) (slab P) (slab P))
    (s : Thirds k.l k.r (.refl _)) :
    binaryPushforward R h P.cylinder P.cylinder P.cylinder k = stack R h P := by
  rw [thirds_stack D k _ s, slabMap_id D, ← PointedFunctor.unit_tensor, PointedFunctor.unit_compose]

lemma stack_snd (P : Manifold.Collars.OrientedManifold 2) :
    PointedFunctor.snd _ _ ≫ᵥ stack R h P = PointedFunctor.unit _ :=
  (binaryPushforward_snd D _ _ _ _).trans (IntervalRescaling.right.placementMap P D)

section

variable {M : Manifold.Collars.OrientedManifold 3} (L : CylinderCover P M)

def cylinderPairPushforward (R : PhasedCategories) (h : PhaseMode) (L : CylinderCover P M) :
    PointedFunctor ((slabCategory R h P).tensor (slabCategory R h P))
      (pointedCategory R h L.X.withoutBoundary) :=
  binaryPushforward R h P.cylinder P.cylinder L.X.withoutBoundary ⟨L.ax, L.bx, L.disj⟩

lemma cylinderPairPushforward_isEquivalence : (cylinderPairPushforward R h L).IsEquivalence :=
  binaryPushforward_cover D _ _ _ _ L.cover

lemma cylinderPairPushforward_stack :
    cylinderPairPushforward R h L ≫ᵥ pushforward R h L.X.withoutBoundary P.cylinder L.xu =
      stack R h P := by
  rw [cylinderPairPushforward, ← binaryPushforward_post D]
  exact thirds_straight D _ L.uthirds

end

def reversedStack (R : PhasedCategories) (h : PhaseMode)
    (p : Manifold.Collars.OrientedEmbedding P P) :
    PointedFunctor ((slabCategory R h P).tensor (slabCategory R h P)) (slabCategory R h P) :=
  PointedFunctor.braid _ _ ≫ᵥ (PointedFunctor.unit _).tensor (slabMap R h p) ≫ᵥ stack R h P

lemma thirds_reversedStack (k : SplitPlace (slab P) (slab P) (slab P))
    (p : Manifold.Collars.OrientedEmbedding P P) (s : Thirds k.r k.l p) :
    binaryPushforward R h P.cylinder P.cylinder P.cylinder k = reversedStack R h p := by
  rw [show k = transpose (transpose k) from rfl, binaryPushforward_transpose D,
    thirds_stack D (transpose k) p s]
  rfl

lemma cylinderPairPushforward_reversedStack {M : Manifold.Collars.OrientedManifold 3} (L : CylinderCover P M) :
    cylinderPairPushforward R h L ≫ᵥ pushforward R h L.X.withoutBoundary P.cylinder L.xz =
      reversedStack R h L.monodromy := by
  rw [cylinderPairPushforward, ← binaryPushforward_post D]
  exact thirds_reversedStack D _ _ L.zthirds

lemma stacking_comparison (wet : OverlapLaws R h) (M : Manifold.Collars.CollaredPiece 2)
    (L : CylinderCover P M.inside) :
    (pushforward R h P.cylinder M L.zm).kernel ≫ᶜ (pushforward R h P.cylinder M L.um).rightAdjoint =
      (reversedStack R h L.monodromy).rightAdjoint ≫ᶜ (stack R h P).kernel := by
  rw [← cylinderPairPushforward_stack D L, ← cylinderPairPushforward_reversedStack D L, ← wet.cylinderCover_baseChange _ _ L, PointedFunctor.rightAdjoint_compose,
      PointedFunctor.kernel_compose, KernelClass.assoc, ← KernelClass.assoc (cylinderPairPushforward R h L).rightAdjoint,
      (cylinderPairPushforward_isEquivalence D L).morita.rightAdjoint_kernel, KernelClass.unit_compose]

end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Excision.ChamberOverlap
open Skein.EnhancedSewing OAI.CategoryTheory.BigradedDG.Morita.Pointed

variable (R : PhasedCategories) (b : CylinderOps) (h : PhaseMode)
  (P : Manifold.Collars.OrientedManifold 2)

lemma pair_halves :
    AnnularWords.stackingOperation b P h = R.emptyBoundaryOps.binaryOp h P.cylinder P.cylinder
      P.cylinder (halves P) :=
  Holonomy.pair_split _ _ _ _ _ (halves_left P) (halves_right P)

private lemma stack_eq_aux
    (t : BinaryOp (nil h P.cylinder) (nil h P.cylinder) (nil h P.cylinder))
    (e : t.obj emptyTangle emptyTangle = emptyTangle)
    (s : t = R.emptyBoundaryOps.binaryOp h P.cylinder P.cylinder P.cylinder (halves P)) :
    stack R h P = PointedFunctor.of _ _ (R.binaryOp t) e := by
  subst t
  rfl

lemma stack_pair :
    stack R h P = PointedFunctor.of _ _ (R.binaryOp (AnnularWords.stackingOperation b P h))
      (Holonomy.pair_vacuum ..) :=
  stack_eq_aux _ _ _ _ _ (pair_halves ..)

lemma stack_sends (x y) :
    (stack R h P).Represents (x, y) ((AnnularWords.stackingOperation b P h).obj x y) := by
  rw [stack_pair _ b]
  exact PointedFunctor.represents_of ..

end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

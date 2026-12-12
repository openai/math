import OAI.CategoryTheory.BigradedDG.Morita.PairingComparison
import OAI.CategoryTheory.BigradedDG.Morita.SplitKernels

/-!
The vacuum marks the pairing used to glue two pieces. Restriction to a full subcategory of labels
identifies the glued diagonal and its vacuum value.
-/

/-!
## Double as a pointed object

Take a `DoubleModule`, put a vacuum point via its `doubleMap`.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

section

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
  {i i' : I} {j j' : J} {k k' : K}

def CategoryTheory.BigradedDG.Morita.Bimodule.transportH (M : Morita.Bimodule A B) (u : i = i')
    (v : j = j') :
    M.cohomology i j → M.cohomology i' j' := by subst i' j'; exact id

lemma CategoryTheory.BigradedDG.Morita.Homogeneous.cast {M : Morita.Bimodule A B}
    {t : M.cohomology i j} {d : Degree} (g : Morita.Homogeneous d t)
    (u : i = i') (v : j = j') : Morita.Homogeneous d (M.transportH u v t) := by
  subst i' j'
  exact g

def CategoryTheory.BigradedDG.Morita.PointedBimodule.cast (P : Morita.PointedBimodule A B i j)
    (u : i = i') (v : j = j') :
    Morita.PointedBimodule A B i' j' :=
  ⟨P.bimodule, P.bimodule.transportH u v P.point, P.point_degree.cast u v⟩

lemma CategoryTheory.BigradedDG.Morita.QuasiFunctor.atEq_comp_transport {f : I → J}
    (a : Morita.QuasiFunctor A B f)
    (e : f i = j) (P : Morita.PointedBimodule B C (f i) k) :
    (a.pointedOfEq _ _ e).comp (P.cast e rfl) = (a.pointedAt i).comp P := by
  subst j; rfl

namespace CategoryTheory.BigradedDG.Morita.ShiftedRepresentable

variable {t : ℤ}

private def zeroShiftMap (P : Morita.Bimodule A B) (h : t = 0) :
    BimoduleMap P (P.shiftQ t) where
  underlying := {
    f := fun j i => {
      map := LinearMap.id
      comm _ := rfl
      preservesDegree := by
        intro d x hx
        change x ∈ (P.c i j).G (d - (0, t))
        rw [h, show ((0, 0) : Degree) = 0 from rfl, sub_zero]
        exact hx
    }
    left_natural := by intros; rfl
    right_natural := by intros; rfl
  }

private lemma zeroShiftMap_apply (P : Morita.Bimodule A B) (h : t = 0) (x : P.cohomology i j) :
    (zeroShiftMap P h).mapCohomology x = P.shiftQClass t x := by
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj x
  rfl

def zeroShiftEquiv (P : Morita.Bimodule A B) (h : t = 0) :
    DerivedEquivalence P (P.shiftQ t) :=
  (zeroShiftMap P h).toDerivedIso (by
    intro i j
    rw [quasi_iff_total]
    change Function.Bijective ((zeroShiftMap P h).mapCohomology (i := i) (j := j))
    rw [funext (zeroShiftMap_apply P h)]
    exact Function.bijective_id)

lemma zeroShiftEquiv_apply (P : Morita.Bimodule A B) (h : t = 0) (x : P.cohomology i j) :
    (zeroShiftEquiv P h).cohomMap x = P.shiftQClass t x :=
  (BimoduleMap.toDerivedIso_h ..).trans (zeroShiftMap_apply ..)

variable {g : I × J → K} {f : I → J}
  (a : QuasiFunctor (A ⊠ B) C g)
  (H : Morita.LeftModule C)
  (z : QuasiFunctor A B.op f)
  (e : DerivedEquivalence (z.bimodule.shiftQ t) (a.pullbackBimodule H))
  (h : t = 0)

open PairingComparison

private def pointedRestriction (i : I) :
    PointedLeftModule C (g (i, f i)) where
  bimodule := H
  point := comparison a H z e i (f i) (B.one (f i))
  point_degree := by
    have l := comparison_degree a H z e (B.one_degree (f i))
    rwa [show (0 : Degree) + (0, t) = 0 by rw [h, zero_add]; rfl] at l

private lemma restrict_id (i : I) :
    a.intoPullback H (comparison a H z e i (f i) (B.one (f i))) =
    e.cohomMap (z.bimodule.shiftQClass t (z.mark i)) := by
  have m : z.column i (f i) (B.one (f i)) = z.mark i := rightAction_one _
  rw [comparison_def, QuasiFunctor.intoPullback_evalPullback, m]

private lemma nonempty_pointedEquiv (i : I) :
    Nonempty (PointedEquivalence (z.pointedAt i) (PointedBimodule.split
      ((a.pointedAt (i,f i)).comp (pointedRestriction a H z e h i)))) := by
  have m : ((zeroShiftEquiv z.bimodule h).trans e).cohomMap (z.mark i) =
      a.intoPullback H (comparison a H z e i (f i) (B.one (f i))) := by
    rw [Zigzag.trans_cohomMap, zeroShiftEquiv_apply, restrict_id]
  exact ⟨⟨(zeroShiftEquiv z.bimodule h).trans e, m⟩⟩

end CategoryTheory.BigradedDG.Morita.ShiftedRepresentable
end

namespace Geometry.Skein.EnhancedSewing

open TangleCategory Manifold.Gluing Manifold.Cutting
  OAI.CategoryTheory.BigradedDG.Morita.ShiftedRepresentable

variable {b : OpenManifold 2} {Y : Manifold.Collars.OrientedManifold 3}
  {M : Manifold.Collars.OrientedBody b} {h : PhaseMode}
  {R : PhasedCategories} {c : Gluing} {w : Manifold.Collars.OrientedCut Y M.neg M}

namespace DoubleModule

private lemma no_boundaryShift : -boundaryShift M (0 : PhasedPoints h b) = 0 := by
  simp [boundaryShift, positiveCount, show (0 : PhasedPoints h b).points.sites = ∅ from rfl]

attribute [local irreducible] PhasedCategories.unrev

variable (D : DoubleModule R c w h)

def gluedVacuumModule :
    Morita.PointedLeftModule (R.closedCategory h Y) (c.join w 0 EnhancedSewing.emptyTangle
        EnhancedSewing.emptyTangle) where
  bimodule := D.prism
  point := D.doubleMap EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle ((R.C (endAt M 0)).one EnhancedSewing.emptyTangle)
  point_degree := by
    have k :=
      D.gr_doubleMap (p := 0) (i := EnhancedSewing.emptyTangle)
        ((R.C (endAt M 0)).one_degree EnhancedSewing.emptyTangle)
    rwa [no_boundaryShift, zero_add] at k

def vacuumModule : Morita.PointedLeftModule (R.closedCategory h Y) emptyTangle :=
  D.gluedVacuumModule.cast (c.glue_empty w h) rfl

lemma gluedVacuumModule_pointedEquivalence :
    Nonempty (Morita.PointedEquivalence ((R.unrev (h := h) (endAt M 0)).pointedAt
          EnhancedSewing.emptyTangle)
      (Morita.PointedBimodule.split (((c.gluingFunctor R w (h := h) 0).pointedAt (EnhancedSewing.emptyTangle, EnhancedSewing.emptyTangle)).comp D.gluedVacuumModule))) :=
  nonempty_pointedEquiv (c.gluingFunctor R w (h := h) 0) D.prism (R.unrev (endAt M 0))
    (D.eqv 0) no_boundaryShift EnhancedSewing.emptyTangle

lemma vacuumModule_gluing_equivalence :
    Nonempty (Morita.PointedEquivalence ((R.unrev (h := h) (endAt M 0)).pointedAt
          EnhancedSewing.emptyTangle)
      (Morita.PointedBimodule.split (((c.gluingFunctor R w (h:=h) 0).pointedOfEq (EnhancedSewing.emptyTangle,EnhancedSewing.emptyTangle) _ (c.glue_empty w h)).comp D.vacuumModule))) := by
  have u := Morita.QuasiFunctor.atEq_comp_transport (c.gluingFunctor R w (h := h) 0)
      (i := (EnhancedSewing.emptyTangle, EnhancedSewing.emptyTangle)) (c.glue_empty w h) D.gluedVacuumModule
  rw [vacuumModule, u]
  exact D.gluedVacuumModule_pointedEquivalence

end DoubleModule

lemma PhasedCategories.unrev_isFF (R : PhasedCategories) (s : PhasedSite h) :
    (R.unrev s).FullyFaithful := by
  let F := fun d =>
    Morita.QuasiFunctor (R.C s.minus) (R.C (s.minus.orient d)).op (PhasedTangle.orient d)
  have H {d d'} (e : d = d') (a : F d) (p : a.FullyFaithful) :
      (Eq.mp (congrArg F e) a : F d').FullyFaithful := by cases e; exact p
  exact H s.piece.cell.orientation.neg_neg (R.rev s.minus) (R.revFF s.minus)

end Geometry.Skein.EnhancedSewing

end

/-! Work entirely within vacuum-pointed enhancements. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Geometry.ExoticSphere.EnhancedSewing.Corner

open Skein.EnhancedSewing OAI.CategoryTheory.BigradedDG.Morita.Pointed
open scoped OAI.CategoryTheory.BigradedDG.Morita
open Manifold.Gluing Manifold.Cutting

variable {b : OpenManifold 2}

abbrev pieceCategory (R : PhasedCategories) (h : PhaseMode) (M : Manifold.Collars.OrientedBody b) :=
  atObject (R.C (endAt M (h := h) 0)) emptyTangle

abbrev ambientCategory (R : PhasedCategories) (h : PhaseMode)
    (Y : Manifold.Collars.OrientedManifold 3) :=
  atObject (R.closedCategory h Y) emptyTangle

section

variable (R : PhasedCategories) (h : PhaseMode) {Y : Manifold.Collars.OrientedManifold 3}
  {L M : Manifold.Collars.OrientedBody b} (c : Gluing)

abbrev glue (s : Manifold.Collars.OrientedCut Y L M) :
    PointedFunctor ((pieceCategory R h L).tensor (pieceCategory R h M)) (ambientCategory R h Y) :=
  .of _ _ (c.gluingFunctor R s (h := h) 0) (c.glue_empty s h)

lemma glue_obj (s : Manifold.Collars.OrientedCut Y L M) (x : pieceCategory R h L)
    (y : pieceCategory R h M) :
    (glue R h c s).Represents (x, y) (c.join s (h := h) 0 x y) :=
  PointedFunctor.represents_of (X := (pieceCategory R h L).tensor (pieceCategory R h M))
    (Y := ambientCategory R h Y)
    (c.gluingFunctor R s (h := h) 0) (c.glue_empty s h) (x, y)

abbrev reflect (M : Manifold.Collars.OrientedBody b) :
    PointedFunctor (pieceCategory R h M.neg) (pieceCategory R h M).op :=
  (R.unrev (endAt M (h := h) 0)).pointed emptyTangle

lemma reflect_obj (M : Manifold.Collars.OrientedBody b) (x : pieceCategory R h M) :
    (reflect R h M).Represents x.minus x :=
  PointedFunctor.represents_pointedFunctor (R.unrev (endAt M (h := h) 0)) emptyTangle x.minus

lemma reflect_iso (M : Manifold.Collars.OrientedBody b) : (reflect R h M).IsEquivalence where
  fullyFaithful := (PointedFunctor.fullyFaithful_pointedFunctor ..).mpr (R.unrev_isFF _)
  essentiallySurjective y := ⟨_, reflect_obj R h M y⟩

end

/-- Labelled domain for the entry on one side. No `FullyFaithful`/generation assumed here. -/
structure PieceLabels (R : PhasedCategories) (h : PhaseMode) (M : Manifold.Collars.OrientedBody b)
    (A : PointedCategory) where
  inclusion : PointedFunctor A (pieceCategory R h M)
  obj : A → pieceCategory R h M
  inclusion_obj (i : A) : inclusion.Represents i (obj i)
  obj_vacuum : obj A.basepoint = emptyTangle

variable {Y : Manifold.Collars.OrientedManifold 3} {L M : Manifold.Collars.OrientedBody b}
  {R : PhasedCategories} {h : PhaseMode}
  {A E : PointedCategory}

namespace PieceLabels

abbrev allLabels (R : PhasedCategories) (h : PhaseMode) (M : Manifold.Collars.OrientedBody b) :
    PieceLabels R h M (pieceCategory R h M) :=
  ⟨.unit _, id, PointedFunctor.represents_unit _, rfl⟩

def oppositeInclusion (P : PieceLabels R h L A) :
    PointedFunctor A.op (pieceCategory R h L.neg) :=
  P.inclusion.op ≫ᵥ (reflect_iso R h L).inv

lemma oppositeInclusion_obj (P : PieceLabels R h L A) (i : A) :
    P.oppositeInclusion.Represents i (PhasedTangle.minus (P.obj i)) :=
  PointedFunctor.represents_compose ((P.inclusion.represents_op ..).mpr (P.inclusion_obj i))
    ((reflect_iso R h L).represents_inv.mpr (reflect_obj ..))

lemma oppositeInclusion_morita (P : PieceLabels R h L A) (p : P.inclusion.IsMoritaEquivalence) :
    P.oppositeInclusion.IsMoritaEquivalence :=
  p.opp.compose (reflect_iso R h L).iso_inv.morita

lemma oppositeInclusion_reflect (P : PieceLabels R h L A) :
    P.oppositeInclusion ≫ᵥ reflect R h L = P.inclusion.op := by
  rw [oppositeInclusion, PointedFunctor.assoc, PointedFunctor.IsEquivalence.inv_compose,
      PointedFunctor.compose_unit]

end PieceLabels

variable (c : Gluing) (s : Manifold.Collars.OrientedCut Y L.neg M)
  (P : PieceLabels R h L A) (Q : PieceLabels R h M E)

abbrev gluedLabel (x : A × E) : ambientCategory R h Y :=
  c.join s (h := h) 0 (PhasedTangle.minus (P.obj x.1)) (Q.obj x.2)

lemma gluedLabel_vacuum : gluedLabel c s P Q (A.basepoint, E.basepoint) = emptyTangle := by
  simp only [gluedLabel, P.obj_vacuum, Q.obj_vacuum]
  exact c.glue_empty s h

abbrev gluedInclusion : PointedFunctor (A.op.tensor E) (ambientCategory R h Y) :=
  P.oppositeInclusion.tensor Q.inclusion ≫ᵥ glue R h c s

lemma gluedInclusion_obj (x : A × E) :
    (gluedInclusion c s P Q).Represents x (gluedLabel c s P Q x) :=
  PointedFunctor.represents_compose (PointedFunctor.represents_tensor (P.oppositeInclusion_obj x.1)
      (Q.inclusion_obj x.2))
    (glue_obj ..)

/-- Presentation of the pair corner. -/
structure Presentation (c : Gluing) (s : Manifold.Collars.OrientedCut Y L.neg M)
    (P : PieceLabels R h L A) (Q : PieceLabels R h M E) where
  category : CategoryTheory.BigradedDG.Morita.IndexedCategory (A × E)
  inclusion : PointedFunctor (atObject category (A.basepoint, E.basepoint)) (ambientCategory R h Y)
  fullyFaithful : inclusion.FullyFaithful
  inclusion_obj (x) : inclusion.Represents x (gluedLabel c s P Q x)

namespace Presentation

private lemma fullyFaithful_sub {I J : Type} (N : CategoryTheory.BigradedDG.Morita.IndexedCategory
      J) (f : I → J) :
    (N.inclusion f).FullyFaithful := by
  intro i j
  have e : ((N.inclusion f).mapCohomology (i := i) (i' := j) : _ → _) = id :=
    funext (N.inclusion_apply f)
  rw [e]
  exact Function.bijective_id

def fullSubcategory : Presentation c s P Q where
  category := (R.closedCategory h Y).restrict (gluedLabel c s P Q)
  inclusion := .of _ _ ((R.closedCategory h Y).inclusion (gluedLabel c s P Q)) (gluedLabel_vacuum c s P Q)
  fullyFaithful := (PointedFunctor.fullyFaithful_of ..).mpr (fullyFaithful_sub _ _)
  inclusion_obj := PointedFunctor.represents_of _ _

variable {c s P Q} (S : Presentation c s P Q)

private lemma exists_factorization :
    ∃ F : CategoryTheory.BigradedDG.Morita.QuasiFunctor (A.op.tensor E).A S.category id,
      F.pointed (A.basepoint, E.basepoint) ≫ᵥ S.inclusion = gluedInclusion c s P Q :=
  S.fullyFaithful.arrowLift (gluedInclusion c s P Q) (f := id) rfl
    (fun x => ⟨_, S.inclusion_obj x, gluedInclusion_obj c s P Q x⟩)

/-- Pair domain arrow, with reflection built in. -/
def pairing : CategoryTheory.BigradedDG.Morita.QuasiFunctor (A.op.tensor E).A S.category id :=
  S.exists_factorization.choose

lemma pairing_comp_inclusion :
    S.pairing.pointed (A.basepoint, E.basepoint) ≫ᵥ S.inclusion =
    P.oppositeInclusion.tensor Q.inclusion ≫ᵥ glue R h c s :=
  S.exists_factorization.choose_spec

/-- Restrict to pair corner. -/
def restrict (H : CategoryTheory.BigradedDG.Morita.PointedLeftModule (R.closedCategory h Y)
      emptyTangle) :
    CategoryTheory.BigradedDG.Morita.PointedLeftModule S.category (A.basepoint, E.basepoint) :=
  (S.inclusion.kernel ≫ᶜ H.kernelClass).rep

lemma restrict_class (H : CategoryTheory.BigradedDG.Morita.PointedLeftModule
      (R.closedCategory h Y) emptyTangle) :
    (S.restrict H).kernelClass = S.inclusion.kernel ≫ᶜ H.kernelClass :=
  KernelClass.rep_eq _

abbrev pullPairing (D : CategoryTheory.BigradedDG.Morita.PointedLeftModule S.category
      (A.basepoint, E.basepoint)) :
    CategoryTheory.BigradedDG.Morita.PointedBimodule A.op.A E.op.A A.basepoint E.basepoint :=
  ((S.pairing.pointedAt (A.basepoint, E.basepoint)).comp D).split

lemma pullPairing_restrict (H : CategoryTheory.BigradedDG.Morita.PointedLeftModule
      (R.closedCategory h Y) emptyTangle) :
    (S.pullPairing (S.restrict H)).kernelClass =
      P.oppositeInclusion.kernel ≫ᶜ ((glue R h c s).kernel ≫ᶜ H.kernelClass).split ≫ᶜ
        Q.inclusion.kernel.transpose := by
  rw [pullPairing, KernelClass.split_eq (X := A.op) (Y := E), KernelClass.comp_eq,
    ← PointedFunctor.kernel_pointedFunctor, restrict_class, ← KernelClass.assoc, ← PointedFunctor.kernel_compose, S.pairing_comp_inclusion,
    PointedFunctor.kernel_compose, PointedFunctor.kernel_tensor, KernelClass.assoc, KernelClass.split_mix]

lemma builds_gluedLabel (p : P.inclusion.Generates) (q : Q.inclusion.Generates)
    (x : pieceCategory R h L.neg) (y : pieceCategory R h M) :
    (ambientCategory R h Y).category.BuiltFrom S.inclusion.Range (c.join s (h := h) 0 x y) := by
  have g : P.oppositeInclusion.Generates :=
    ((P.inclusion.generates_op).mpr p).compose (reflect_iso R h L).iso_inv.morita.generates
  refine (glue R h c s).build (glue_obj R h c s x y) (g.tensor q (x, y)) ?_
  rintro z ⟨u, i⟩ w j
  have step := PointedFunctor.represents_compose i j
  rw [← S.pairing_comp_inclusion] at step
  obtain ⟨v, p⟩ := (S.pairing.pointed (A.basepoint, E.basepoint)).representable u
  exact .of ⟨v, p.compose_iff.mp step⟩

end Presentation

variable {c} {t : Manifold.Collars.OrientedCut Y L.neg L} {P : PieceLabels R h L A}

lemma split_vacuum (D : DoubleModule R c t h) :
    ((glue R h c t).kernel ≫ᶜ D.vacuumModule.kernelClass).split = (reflect R h L).kernel := by
  rw [glue, PointedFunctor.kernel_atEq, ← KernelClass.comp_eq, ← KernelClass.split_eq, reflect,
      PointedFunctor.kernel_pointedFunctor]
  exact (KernelClass.eq_iff.mpr D.vacuumModule_gluing_equivalence).symm

namespace Presentation

abbrev diagonal (S : Presentation c t P P) (D : DoubleModule R c t h) :
    CategoryTheory.BigradedDG.Morita.PointedLeftModule S.category (A.basepoint, A.basepoint) :=
  S.restrict D.vacuumModule

lemma split_diagonal (S : Presentation c t P P) (p : P.inclusion.FullyFaithful)
    (D : DoubleModule R c t h) :
    Nonempty (CategoryTheory.BigradedDG.Morita.PointedEquivalence (S.pullPairing (S.diagonal D))
        (A.op.A.identity.pointedAt A.basepoint)) := by
  rw [← KernelClass.eq_iff, diagonal, pullPairing_restrict, split_vacuum,
    ← KernelClass.assoc, ← PointedFunctor.kernel_compose, P.oppositeInclusion_reflect,
    PointedFunctor.kernel_op, ← KernelClass.transpose_compose, p.kernel_rightAdjoint, KernelClass.transpose_unit]
  rfl

end Presentation

end Geometry.ExoticSphere.EnhancedSewing.Corner

end

end OAI

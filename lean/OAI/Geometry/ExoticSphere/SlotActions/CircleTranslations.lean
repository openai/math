import OAI.Geometry.ExoticSphere.Holonomy.Stacking
import OAI.Geometry.ExoticSphere.SlotActions.PerfectHullActions
import OAI.Geometry.ExoticSphere.VertexCharge.Models
import OAI.Geometry.Skein.TorusSlopes.SlopeLinks

/-!
Equivariant placements transport the classes of circle translations from slots to vertices.
-/

/-! ## Translations -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Decomposition Skein.EnhancedSewing Charge.Collar Incidence Manifold.TorusGluing Manifold.Gluing

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

set_option backward.isDefEq.respectTransparency false

open Manifold.Cutting Manifold.Surface

/-- A loop of self placements based at the identity. -/
structure TranslationLoop (Y : Manifold.Collars.OrientedManifold 3) where
  path (z : Circle) : Manifold.Collars.OrientedEmbedding Y Y
  one (x) : (path 1).f x = x
  smooth : (smoothCircle.prod Y.toOpenManifold).atlas.SmoothMap Y.atlas (fun zx => (path zx.1).f zx.2)

variable {r : HeightSplitting} {P : SeamDecomposition r}

namespace TranslationLoop
open Skein.TorusSlopes

variable {Y Y' : Manifold.Collars.OrientedManifold 3}

def go (s : TranslationLoop Y) (z) := (s.path z).f

def Couples (s : TranslationLoop Y) (t : TranslationLoop Y')
    (p : Manifold.Collars.OrientedEmbedding Y Y') :
    Prop :=
  ∀ z x, p.f (s.go z x) = t.go z (p.f x)

/-- Slot translation in a direction. -/
def slot (M : AnnularWords.Models) (v : TorusLabel) : TranslationLoop M.torus.cylinder.inside where
  path z := {
    f := Prod.map (fun p : Circle × Circle => slopeMap v z * p) id
    preservesOrientation := by
      rw [Manifold.Collars.cylinder_orientation, M.torus_dir]
      exact ((Manifold.Orientation.positive_rotation _).prod
          (Manifold.Orientation.positive_rotation _)).prod
        (Manifold.Orientation.PreservesOrientation.identity _)
    inj := (mul_right_injective (slopeMap v z)).prodMap Function.injective_id }
  one x := Prod.ext (by change slopeMap v 1 * (show Circle × Circle from x.1) = x.1; rw [slopeMap_one, one_mul]) rfl
  smooth := by
    have a :
        (smoothCircle.prod M.torus.cylinder.inside.toOpenManifold).atlas.SmoothMap smoothTorus.atlas
        (fun zx => slopeMap v zx.1) :=
      ContMDiff.comp (smooth_slopeMap v) contMDiff_fst
    exact ContMDiff.prodMk (ContMDiff.prodMk
      (a.fst.mul contMDiff_snd.fst.fst) (a.snd.mul contMDiff_snd.fst.snd)) contMDiff_snd.snd

lemma slot_go (M : AnnularWords.Models) (v : TorusLabel) (z p) :
    (slot M v).go z p = (slopeMap v z * (show Circle × Circle from p.1), p.2) := rfl

lemma slot_zero (M : AnnularWords.Models) (z p) : (slot M 0).go z p = p := by
  rw [slot_go, slopeMap_zero, one_mul]; rfl

lemma slot_add (M : AnnularWords.Models) (v w z p) :
    (slot M (v+w)).go z p = (slot M v).go z ((slot M w).go z p) := by
  simp only [slot_go, slopeMap_add, mul_assoc]

lemma slot_ex (M : AnnularWords.Models) (z p) :
    (slot M firstSlope).go z p = ((z * p.1.1, p.1.2), p.2) := by
  rw [slot_go, slopeMap_firstSlope]
  exact Prod.ext (Prod.ext rfl (one_mul _)) rfl

def vertex {i} (T : VertexCharge.SeamModel P i) : TranslationLoop (negativePortPiece P i).inside where
  path := T.rotation
  one := T.spin_one
  smooth := T.smooth_spin

end TranslationLoop

namespace PlacementData
variable {M : AnnularWords.Models} (m : PlacementData M P)

lemma equivariant_turn (l v) :
    (TranslationLoop.slot M v).Couples (TranslationLoop.slot M (transform l v)) (m.turn l) := by
  rintro z ⟨y, h⟩
  rw [TranslationLoop.slot_go, TranslationLoop.slot_go]
  refine Prod.ext ((m.chart ..).1.trans ?_) (Subtype.ext
    ((m.chart ..).2.trans (m.chart l y h).2.symm))
  rw [Skein.TorusSlopes.slopeMap_move, (m.chart ..).1]
  exact Skein.TorusSlopes.send_mul ..

structure Equivariant (T : ∀ i, VertexCharge.SeamModel P i) : Prop where
  left {i} (d : IncidentSlots i) : (TranslationLoop.vertex (T i)).Couples (TranslationLoop.vertex (T i)) (m.split d).l
  right {i} (d : IncidentSlots i) :
    (TranslationLoop.slot M Skein.TorusSlopes.firstSlope).Couples (TranslationLoop.vertex (T i)) (m.split d).r

end PlacementData

end SlotActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace SlotActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Decomposition Skein.EnhancedSewing Charge.Collar Incidence Manifold.TorusGluing Manifold.Gluing

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

structure PreservesTranslations {p q : SlotSystem} (t : TranslationAction p)
    (u : TranslationAction q)
    (j : ActionMap p.toSlotCategories q.toSlotCategories) : Prop where
  slot (v x) : (u.slot v).cls (j.slots.obj x) = j.slots.mapCohomology ((t.slot v).cls x)
  vertex (i x) : (u.vertex i).cls ((j.vertices i).obj x) = (j.vertices i).mapCohomology ((t.vertex i).cls x)

variable {H : Morita.PerfectHulls}

section
variable {p : SlotSystem} {a : ActionLocalization H p} {E : SlotOperations (p.full H)}

structure LocalizedTranslations (w : PerfectLocalization a E) where
  raw : TranslationAction p
  perfectHull : TranslationAction w.perfectHull
  localizedHull : TranslationAction a.localizedHull
  includePerfect : PreservesTranslations raw perfectHull (p.includePerfect H)
  localizeHull : PreservesTranslations perfectHull localizedHull a.localizeHull

namespace LocalizedTranslations
variable {w : PerfectLocalization a E} (d : LocalizedTranslations w)

lemma inlay : PreservesTranslations d.raw d.localizedHull a.localizationMap where
  slot v x := by
    have z := a.localizedInclusion.slots.conjugateMaps ((d.raw.slot v).cls x)
    change Morita.IsConjugate ((a.localizeHull.slots.after (p.includePerfect H).slots).mapCohomology
        _) _ at z
    rw [QuasiFunctor.after_h, ← d.includePerfect.slot, ← d.localizeHull.slot] at z
    exact z.symm.eq.symm
  vertex i x := by
    have z := (a.localizedInclusion.vertices i).conjugateMaps ((d.raw.vertex i).cls x)
    change Morita.IsConjugate (((a.localizeHull.vertices i).after
          ((p.includePerfect H).vertices i)).mapCohomology _) _ at z
    rw [QuasiFunctor.after_h, ← d.includePerfect.vertex, ← d.localizeHull.vertex] at z
    exact z.symm.eq.symm

end LocalizedTranslations
end

variable {R : PhasedCategories} {F : Skein.TangleOperad.PerfectAction H R}

abbrev TranslationClasses.Site (H : Morita.PerfectHulls) (R : PhasedCategories)
    (Y : Manifold.Collars.CollaredPiece 2) :=
  (H.hull (R.emptyBoundaryCategory .bare Y)).category

abbrev translationClassesOp (K : F.action.OperadLaws) {X Y : Manifold.Collars.CollaredPiece 2}
    (p : Manifold.Collars.OrientedEmbedding X.inside Y.inside) :
    TranslationClasses.Site H R X ⥤ₕ TranslationClasses.Site H R Y :=
  K.inducedFunctorOne (R.emptyBoundaryOps.one .bare X Y p)

structure TranslationClasses (K : F.action.OperadLaws) where
  translationClass (X : Manifold.Collars.CollaredPiece 2) (s : TranslationLoop X.inside) : (TranslationClasses.Site H R X).Center
  trivial (X : Manifold.Collars.CollaredPiece 2) (s : TranslationLoop X.inside) : (∀ z x, s.go z x = x) → translationClass X s = 1
  mul (X : Manifold.Collars.CollaredPiece 2) (s t u : TranslationLoop X.inside) : (∀ z x, s.go z x = t.go z (u.go z x)) → translationClass X s = translationClass X t * translationClass X u
  unit (X : Manifold.Collars.CollaredPiece 2) (s : TranslationLoop X.inside) : IsUnit (translationClass X s)
  vac (X : Manifold.Collars.CollaredPiece 2) (s : TranslationLoop X.inside) : (translationClass X s).cls ((H.hull (R.emptyBoundaryCategory .bare X)).includeObj emptyTangle) = (TranslationClasses.Site H R X).one _
  unary {X Y : Manifold.Collars.CollaredPiece 2} {s : TranslationLoop X.inside} {t : TranslationLoop Y.inside} {p}
      (e : s.Couples t p) (x) :
    (translationClass Y t).cls ((translationClassesOp K p).obj x) = (translationClassesOp K p).mapCohomology ((translationClass X s).cls x)
  binary {X Y Z : Manifold.Collars.CollaredPiece 2} {s : TranslationLoop X.inside} {t : TranslationLoop Y.inside} {u : TranslationLoop Z.inside}
      {p : BinaryOp (nil .bare X) (nil .bare Y) (nil .bare Z)} (d : p.obj emptyTangle emptyTangle = emptyTangle)
      (l : s.Couples u p.leftEmbedding) (r : t.Couples u p.rightEmbedding) (x y) :
    (translationClass Z u).cls ((K.inducedFunctorTwo p).obj₂ x y) =
      (K.inducedFunctorTwo p).mapCohomology₂ ((translationClass X s).cls x) ((translationClass Y t).cls y)

variable {K : F.action.OperadLaws}
variable {r : HeightSplitting} {M : AnnularWords.Models} {P : SeamDecomposition r}
  {m : PlacementData M P} {b : CylinderOps}
variable {a : GeometricActions H R b m .bare}

namespace TranslationClasses

set_option backward.isDefEq.respectTransparency false

def translationAction (B : TranslationClasses K) (w : a.PerfectComparison K) {T}
    (h : m.Equivariant T) :
    TranslationAction w.perfectHull where
  slot v := B.translationClass M.torus.cylinder (.slot M v)
  vertex i := B.translationClass (negativePortPiece P i) (.vertex (T i))
  zero := B.trivial _ _ (TranslationLoop.slot_zero M)
  add v w := B.mul _ _ _ _ (TranslationLoop.slot_add M v w)
  vertex_unit _ := B.unit ..
  slot_vac _ := B.vac ..
  vertex_vac _ := B.vac ..
  stack v x y := by
    let s := TranslationLoop.slot M v
    let p := AnnularWords.stackingOperation b M.torus .bare
    have l : s.Couples s p.leftEmbedding := by
      intro z t
      have f : p.leftEmbedding.f = Prod.map id Skein.TangleCategory.leftHalf := (b.stack_maps ..).1
      rw [f]
      rfl
    have r : s.Couples s p.rightEmbedding := by
      intro z t
      have f : p.rightEmbedding.f = Prod.map id Skein.TangleCategory.rightHalf :=
        (b.stack_maps ..).2
      rw [f]
      rfl
    exact B.binary (Holonomy.pair_vacuum ..) l r x y
  leg {i} d x y := by
    let s := TranslationLoop.vertex (T i)
    have l : s.Couples s (m.lay R .bare d).leftEmbedding := by
      rw [m.left]
      exact h.left d
    have r :
        (TranslationLoop.slot M Skein.TorusSlopes.firstSlope).Couples s
          (m.lay R .bare d).rightEmbedding := by
      rw [m.right]
      exact h.right d
    exact B.binary (R.emptyBoundaryOps.binary_empty ..) l r x y
  turn l v x := B.unary (m.equivariant_turn l v) x

end TranslationClasses

structure GeometricTranslations (w : a.PerfectComparison K)
    (T : ∀ i, VertexCharge.SeamModel P i) where
  translationClasses : TranslationClasses K
  equivariant : m.Equivariant T
  raw : TranslationAction a.raw
  localizedHull : TranslationAction a.actionLocalization.localizedHull
  includePerfect : PreservesTranslations raw (translationClasses.translationAction w equivariant) (a.raw.includePerfect H)
  localizeHull : PreservesTranslations (translationClasses.translationAction w equivariant) localizedHull a.actionLocalization.localizeHull

abbrev GeometricTranslations.localizedTranslations {w : a.PerfectComparison K} {T}
    (s : GeometricTranslations w T) :
    LocalizedTranslations w :=
  ⟨s.raw, _, s.localizedHull, s.includePerfect, s.localizeHull⟩

end SlotActions

end

end OAI.Geometry.ExoticSphere

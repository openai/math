import OAI.Geometry.ExoticSphere.Excision.ChamberOverlap
import OAI.Geometry.ExoticSphere.Excision.RestrictedSquares

/-!
The Beck–Chevalley property for a change of seam gives the corresponding overlap comparisons for
chamber embeddings.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap.ChamberDiagram
open Manifold.Collars.InteriorCuts Skein.VacuumPlacement OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DGCat _root_.CategoryTheory

variable {F : ChamberDiagram}

namespace MonoidalExtension
variable (P : F.MonoidalExtension)

private lemma along {A X : ChamberFamily} (f : Placement A X) :
    TwoSidedBeckChevalley (P.move (.id A)) (P.move f) (P.move f) (P.move (.id X)) :=
  TwoSidedBeckChevalley.morita_horiz ⟨by rw [P.seq, P.seq]; rfl⟩
    (P.cover _ (Placement.surjective_id _)) (P.cover _ (Placement.surjective_id _))

lemma independent {A X B Y : ChamberFamily} (f : Placement A X) (g : Placement B Y) :
    TwoSidedBeckChevalley (P.move ((Placement.id A).pair g))
      (P.move (f.pair (.id B))) (P.move (f.pair (.id Y)))
      (P.move ((Placement.id X).pair g)) := by
  have h := (P.along f).tensor (P.along g).swap
  refine (TwoSidedBeckChevalley.morita_iff ⟨?_⟩ h.sq
    (P.break_we A B) (P.break_we A Y)
    (P.break_we X B) (P.break_we X Y)
    (P.break_nat ..) (P.break_nat ..)
    (P.break_nat ..) (P.break_nat ..)).mpr h
  rw [P.seq, P.seq]
  exact congrArg P.move (Placement.ext (by rintro (a | b) <;> rfl))

abbrev onOpenEmbedding {M N : Manifold.Collars.OrientedManifold 3}
    (j : Manifold.Collars.OrientedEmbedding M N) :=
  P.move (one j)

lemma onOpenEmbedding_comp {M N W : Manifold.Collars.OrientedManifold 3}
    (j : Manifold.Collars.OrientedEmbedding M N) (k : Manifold.Collars.OrientedEmbedding N W) :
    P.onOpenEmbedding j ≫ P.onOpenEmbedding k = P.onOpenEmbedding (j.comp k) :=
  P.seq _ _

private lemma move_sides {Y : Manifold.Collars.OrientedManifold 2}
    {M U V N U' V' : Manifold.Collars.OrientedManifold 3}
    {s : SeparatingCut Y M U V} {t : SeparatingCut Y N U' V'}
    {f : Manifold.Collars.OrientedEmbedding U U'} {g : Manifold.Collars.OrientedEmbedding V V'}
      {j : Manifold.Collars.OrientedEmbedding M N}
    (h : s.Covers t j f g) :
    P.move ((one f).pair (one g)) ≫ P.move (sides t) =
      P.move (sides s) ≫ P.onOpenEmbedding (mapComplement h.band) := by
  rw [onOpenEmbedding, P.seq, P.seq, sides_nat h]

lemma unaryComparison_bibc {X U Z M : Manifold.Collars.OrientedManifold 3}
    {a : Manifold.Collars.OrientedEmbedding X U} {b : Manifold.Collars.OrientedEmbedding X Z}
      {c : Manifold.Collars.OrientedEmbedding U M} {d : Manifold.Collars.OrientedEmbedding Z M}
    (e : a.comp c = b.comp d)
    (w : TwoSidedBeckChevalley (P.onOpenEmbedding a) (P.onOpenEmbedding b) (P.onOpenEmbedding c) (P.onOpenEmbedding d)) :
    TwoSidedBeckChevalley (F.placementMapWithoutBoundary a) (F.placementMapWithoutBoundary b) (F.placementMapWithoutBoundary c) (F.placementMapWithoutBoundary d) :=
  (TwoSidedBeckChevalley.morita_iff (F.square X.withoutBoundary U.withoutBoundary Z.withoutBoundary
        M.withoutBoundary e) w.sq
    (P.unaryComparison_we _) (P.unaryComparison_we _) (P.unaryComparison_we _)
      (P.unaryComparison_we _)
    (P.unaryComparison_nat ..) (P.unaryComparison_nat ..)
    (P.unaryComparison_nat ..) (P.unaryComparison_nat ..)).mpr w

include P in
/-- On the apart square, the two changes are on the two separate factors. -/
lemma biBC_complements {X U Z M : Manifold.Collars.OrientedManifold 3}
    {a : Manifold.Collars.OrientedEmbedding X U} {b : Manifold.Collars.OrientedEmbedding X Z}
      {c : Manifold.Collars.OrientedEmbedding U M} {d : Manifold.Collars.OrientedEmbedding Z M}
    (L : CutSquare a b c d) (e : a.comp c = b.comp d) :
    TwoSidedBeckChevalley (F.placementMapWithoutBoundary (mapComplement L.via_xu.band))
      (F.placementMapWithoutBoundary (mapComplement L.via_xz.band))
      (F.placementMapWithoutBoundary (mapComplement L.via_um.band))
      (F.placementMapWithoutBoundary (mapComplement L.via_zm.band)) := by
  apply P.unaryComparison_bibc (ladder_mapComplement L e)
  have h := P.independent (one L.ad) (one L.bc)
  refine (TwoSidedBeckChevalley.morita_iff h.sq ⟨?_⟩
    (P.cover _ (sides_cover L.x))
    (P.cover _ (sides_cover L.u))
    (P.cover _ (sides_cover L.z))
    (P.cover _ (sides_cover L.m))
    (P.move_sides L.via_xu) (P.move_sides L.via_xz)
    (P.move_sides L.via_um) (P.move_sides L.via_zm)).mp h
  rw [onOpenEmbedding_comp, onOpenEmbedding_comp, ladder_mapComplement L e]

end MonoidalExtension

lemma interiorInclusion_we (F : ChamberDiagram) (M : Manifold.Collars.CollaredPiece 2) :
    MoritaEquivalence (F.interiorInclusion M) := WeakEq.iso (F.interiorInclusion M)

lemma lift_bibc (F : ChamberDiagram) (X U Z M : Manifold.Collars.CollaredPiece 2)
    {a : Manifold.Collars.OrientedEmbedding X.inside U.inside}
      {b : Manifold.Collars.OrientedEmbedding X.inside Z.inside}
    {c : Manifold.Collars.OrientedEmbedding U.inside M.inside}
      {d : Manifold.Collars.OrientedEmbedding Z.inside M.inside}
    (e : a.comp c = b.comp d)
    (w : TwoSidedBeckChevalley (F.placementMapWithoutBoundary a) (F.placementMapWithoutBoundary b) (F.placementMapWithoutBoundary c) (F.placementMapWithoutBoundary d)) :
    TwoSidedBeckChevalley (F.placementMap X U a) (F.placementMap X Z b) (F.placementMap U M c)
      (F.placementMap Z M d) :=
  (TwoSidedBeckChevalley.morita_iff (F.square _ _ _ _ e) w.sq
    (F.interiorInclusion_we X) (F.interiorInclusion_we U) (F.interiorInclusion_we Z)
      (F.interiorInclusion_we M)
    (F.interiorInclusion_nat ..) (F.interiorInclusion_nat ..) (F.interiorInclusion_nat ..) (F.interiorInclusion_nat ..)).mpr w

lemma lift_restrictedBC (F : ChamberDiagram) (X U Z M : Manifold.Collars.CollaredPiece 2)
    {a : Manifold.Collars.OrientedEmbedding X.inside U.inside}
      {b : Manifold.Collars.OrientedEmbedding X.inside Z.inside}
    {c : Manifold.Collars.OrientedEmbedding U.inside M.inside}
      {d : Manifold.Collars.OrientedEmbedding Z.inside M.inside}
    (e : a.comp c = b.comp d)
    (w : RestrictedBC (F.placementMapWithoutBoundary a) (F.placementMapWithoutBoundary b) (F.placementMapWithoutBoundary c) (F.placementMapWithoutBoundary d)) :
    RestrictedBC (F.placementMap X U a) (F.placementMap X Z b) (F.placementMap U M c)
      (F.placementMap Z M d) :=
  (RestrictedBC.morita_iff (F.square _ _ _ _ e) w.sq
    (F.interiorInclusion_we X) (F.interiorInclusion_we U) (F.interiorInclusion_we Z)
      (F.interiorInclusion_we M)
    (F.interiorInclusion_nat ..) (F.interiorInclusion_nat ..) (F.interiorInclusion_nat ..) (F.interiorInclusion_nat ..)).mpr w

lemma cast_comp (F : ChamberDiagram) {M N Z : Manifold.Collars.OrientedManifold 3}
    (j : Manifold.Collars.OrientedEmbedding M N) (k : Manifold.Collars.OrientedEmbedding N Z) :
    F.placementMapWithoutBoundary j ≫ F.placementMapWithoutBoundary k = F.placementMapWithoutBoundary (j.comp k) :=
  F.comp ..

lemma InvertsCompressions.west {Y : Manifold.Collars.OrientedManifold 2}
    {M U V : Manifold.Collars.OrientedManifold 3} (H : F.InvertsCompressions)
    (s : SeparatingCut Y M U V) (h : s.west.Compresses) :
    SplitGenerates (F.placementMapWithoutBoundary s.join) := by
  apply SplitGenerates.of_comp (f := F.placementMapWithoutBoundary (leftInclusion s))
  rw [cast_comp]
  exact (H U.withoutBoundary M.withoutBoundary s.west h).2

lemma InvertsCompressions.east {Y : Manifold.Collars.OrientedManifold 2}
    {M U V : Manifold.Collars.OrientedManifold 3} (H : F.InvertsCompressions)
    (s : SeparatingCut Y M U V) (h : s.east.Compresses) :
    SplitGenerates (F.placementMapWithoutBoundary s.join) := by
  apply SplitGenerates.of_comp (f := F.placementMapWithoutBoundary (rightInclusion s))
  rw [cast_comp]
  exact (H V.withoutBoundary M.withoutBoundary s.east h).2

def PreservesSeams (F : ChamberDiagram) : Prop :=
  ∀ {Y : Manifold.Collars.OrientedManifold 2} {M N : Manifold.Collars.OrientedManifold 3}
    {s : OrientedBicollar Y M} {t : OrientedBicollar Y N}
    {j : Manifold.Collars.OrientedEmbedding M N} (h : s.Carries t j),
    RestrictedBC (F.placementMapWithoutBoundary s.join) (F.placementMapWithoutBoundary (mapComplement h))
      (F.placementMapWithoutBoundary j) (F.placementMapWithoutBoundary t.join)

structure ExcisionLaws (F : ChamberDiagram) : Prop where
  invertsCompressions : F.InvertsCompressions
  monoidalExtension : Nonempty F.MonoidalExtension
  through : F.PreservesSeams

namespace ExcisionLaws
variable (R : F.ExcisionLaws)
include R

lemma biBC_flanking (X U Z M : Manifold.Collars.CollaredPiece 2)
    {a : Manifold.Collars.OrientedEmbedding X.inside U.inside}
      {b : Manifold.Collars.OrientedEmbedding X.inside Z.inside}
    {c : Manifold.Collars.OrientedEmbedding U.inside M.inside}
      {d : Manifold.Collars.OrientedEmbedding Z.inside M.inside}
    (L : CutSquare a b c d) (e : a.comp c = b.comp d) :
    TwoSidedBeckChevalley (F.placementMap X U a) (F.placementMap X Z b) (F.placementMap U M c)
      (F.placementMap Z M d) := by
  apply F.lift_bibc X U Z M e
  obtain ⟨P⟩ := R.monoidalExtension
  refine RestrictedBC.biBC_of_restrictedBC ?_ (P.biBC_complements L e)
    (R.through L.via_xz.band)
    (R.through L.via_um.band) ?_ ?_
    (R.invertsCompressions.west L.x L.westX_compresses)
    (R.invertsCompressions.east L.u L.eastU_compresses)
    (R.invertsCompressions.west L.z L.westZ_compresses)
  · constructor; rw [cast_comp, cast_comp, e]
  · rw [cast_comp, cast_comp, mapComplement_join]
  · rw [cast_comp, cast_comp, mapComplement_join]

lemma restrictedBC_flanking (X Y Z W : Manifold.Collars.CollaredPiece 2)
    {a : Manifold.Collars.OrientedEmbedding X.inside Y.inside}
      {b : Manifold.Collars.OrientedEmbedding X.inside Z.inside}
    {c : Manifold.Collars.OrientedEmbedding Y.inside W.inside}
      {d : Manifold.Collars.OrientedEmbedding Z.inside W.inside}
    (N : ComplementCompression a c d) (e : a.comp c = b.comp d) :
    RestrictedBC (F.placementMap X Y a) (F.placementMap X Z b) (F.placementMap Y W c)
      (F.placementMap Z W d) := by
  apply F.lift_restrictedBC X Y Z W e
  have r := R.through N.band
  have x : MoritaEquivalence (F.placementMapWithoutBoundary N.x) := R.invertsCompressions _ _ _ N.left_compresses
  have z : MoritaEquivalence (F.placementMapWithoutBoundary N.z) := R.invertsCompressions _ _ _ N.right_compresses
  refine (RestrictedBC.morita_iff ⟨?_⟩ r.sq x (x := 𝟙 _)
      (WeakEq.id (F.body Y.inside.withoutBoundary)) z
    (z := 𝟙 _) (WeakEq.id (F.body W.inside.withoutBoundary)) ?_ ?_ ?_ ?_).mpr r
  · rw [cast_comp, cast_comp, e]
  · rw [Category.comp_id, cast_comp, N.left_eq]
  · rw [cast_comp, cast_comp, notch_mapComplement N e]
  · rw [Category.comp_id, Category.id_comp]
  · rw [Category.comp_id, cast_comp, N.right_eq]

lemma middle (X Y U Z W M : Manifold.Collars.CollaredPiece 2)
    {a : Manifold.Collars.OrientedEmbedding X.inside Y.inside}
      {b : Manifold.Collars.OrientedEmbedding X.inside Z.inside}
    {c : Manifold.Collars.OrientedEmbedding Y.inside W.inside}
      {d : Manifold.Collars.OrientedEmbedding Z.inside W.inside}
    {i : Manifold.Collars.OrientedEmbedding Y.inside U.inside}
      {j : Manifold.Collars.OrientedEmbedding U.inside M.inside}
    {k : Manifold.Collars.OrientedEmbedding W.inside M.inside}
    (N : ComplementCompression a c d) (e : a.comp c = b.comp d)
    (L : CutSquare (a.comp i) b j (d.comp k)) (q : i.comp j = c.comp k) :
    TwoSidedBeckChevalley (incl (F.placementMap X Y a) ≫ F.placementMap Y U i)
      (imageMap (F.square X Y Z W e).w) (F.placementMap U M j)
      (incl (F.placementMap Z W d) ≫ F.placementMap W M k) := by
  apply (R.restrictedBC_flanking X Y Z W N e).middle (F.square Y U W M q)
  rw [F.comp, F.comp]
  exact R.biBC_flanking X U Z M L
    ((congrArg (a.comp ·) q).trans (congrArg (·.comp k) e))

end ExcisionLaws
end Excision.ChamberOverlap.ChamberDiagram

end

end OAI.Geometry.ExoticSphere

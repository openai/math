import OAI.Geometry.ExoticSphere.Charge.SlotParameters
import OAI.Geometry.ExoticSphere.Width.EquatorialStrips

/-!
Shortening the collar intervals aligns the three handle coordinates with the page charts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 30000

namespace Charge.Handle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Decomposition Sweep
  Skein.EnhancedSewing Skein.VacuumPlacement ExteriorAction Diagonal
open Manifold.Gluing Manifold.Cutting Incidence Function

def order : Bars.HandleMatchIndex ≃ Loop where
  toFun := ![.a, .b, .d]
  invFun
    | .a => 0
    | .b => 1
    | .d => 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro l; cases l <;> rfl

def matchIndex : Fin 9 ≃ BoundaryLoop :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (.refl Sweep.Handle) order)

lemma matchingIndex_eq_handle (i) : matchingIndex (matchIndex i) = handleMatch i := by
  fin_cases i <;> rfl

lemma matchIndex_b (i) :
    (matchIndex i).2 = .b ↔ i.val % 3 = 1 := by
  fin_cases i <;> constructor <;> intro h
    <;> first | rfl | cases h

abbrev page := Bars.handlePage.toCollaredPiece

abbrev pages : Sweep.Handle → Manifold.Collars.CollaredPiece 2 := fun _ => page

def pageUnion := Manifold.Collars.DisjointUnion.collaredPiece pages

def pageInclusions : Manifold.Collars.CollaredDecomposition pages pageUnion :=
  Manifold.Collars.DisjointUnion.collaredDecomposition _

def pageInclusion (k : Sweep.Handle) : Embedding page pageUnion :=
  Width.PageSeries.restrictPage pageInclusions k

def unionPlacement : Placement (.ofFamily pages) (.one pageUnion) :=
  Placement.many _ _ pageInclusion (Width.PageSeries.restrictPage_disjoint pageInclusions)

lemma unionPlacement_cover : unionPlacement.Surjective := by
  rintro ⟨⟨⟩, z⟩
  obtain ⟨k, x, rfl⟩ := pageInclusions.core.cover z
  exact ⟨⟨k, x⟩, rfl⟩

def sweepFamily : Width.PageSeries.DisjointPages pageUnion where
  embeddings := pageInclusion
  disjoint := Width.PageSeries.restrictPage_disjoint pageInclusions
  noncompactComponents := Width.PageSeries.restrictPage_vented pageInclusions (fun _ => Width.PageSeries.noncompactComponents_handle)

def slotInclusion (l : Loop) : Embedding slotCylinder page where
  f := Width.PageSeries.annularChart l
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation
      AnnularWords.models.torus.cylinder.inside.orientation
      (Manifold.Orientation.leftFirst (m := 1) (n := 2) Manifold.Orientation.circleOrientation Bars.surface.cell.orientation) _
    rw [Manifold.Collars.cylinder_orientation, AnnularWords.models.torus_dir,
        Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_yes _ (by decide)]
    exact (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
        Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation).comp
      ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod (Width.PageSeries.annulus l).pos)
  inj := (injective_id.prodMap (Width.PageSeries.annulus l).inj).comp
    (Equiv.prodAssoc ..).injective

lemma slotInclusion_dis :
    Disjoint (Set.range (slotInclusion .a).f) (Set.range (slotInclusion .d).f) :=
  Set.disjoint_left.mpr (by
    rintro _ ⟨⟨y, w⟩, rfl⟩ ⟨⟨x, t⟩, k⟩
    exact Bars.generator_outside_collar false y w
      ⟨_, (Bars.onPage_d x t).symm.trans (congrArg page.interiorInclusion k)⟩)

def ribbon (t : BoundaryLoop) : Embedding slotCylinder pageUnion :=
  (slotInclusion t.2).comp (pageInclusion t.1)

abbrev PairedPages := ChamberFamily.pair (.one pageUnion.neg) (.one pageUnion)

def top (t : BoundaryLoop) : Component slotCylinder PairedPages := ⟨.inr (), ribbon t⟩

def bottom (t : BoundaryLoop) : Component slotCylinder PairedPages :=
  ⟨.inl (), reversePlacement (ribbon t)⟩

def pageInclusionLeg (i : Fin 9) : Component slotCylinder PairedPages :=
  if i.val % 3 = 1 then bottom (matchIndex i) else top (matchIndex i)

private lemma ribbon_tag {t u : BoundaryLoop} {x y}
    (h : (t.2 = .b ↔ u.2 = .b))
    (k : (ribbon t).f x = (ribbon u).f y) :
    t = u := by
  rcases t with ⟨i, l⟩
  rcases u with ⟨j, l'⟩
  have e : i = j := pageInclusions.core.tag k
  subst j
  have p : (slotInclusion l).f x = (slotInclusion l').f y := (pageInclusion i).inj k
  cases l <;> cases l'
  all_goals try (first | rfl | cases h.mp rfl | cases h.mpr rfl)
  · exact False.elim (Set.disjoint_left.mp slotInclusion_dis ⟨x, p⟩ ⟨y, rfl⟩)
  · exact False.elim (Set.disjoint_left.mp slotInclusion_dis ⟨y, p.symm⟩ ⟨x, rfl⟩)

private lemma pageInclusionLeg_tag {i j : Fin 9} {x y}
    (h : (pageInclusionLeg i).pt x = (pageInclusionLeg j).pt y) :
    i = j := by
  apply matchIndex.injective
  unfold pageInclusionLeg at h
  split at h <;> split at h
  · refine ribbon_tag (x := Diagonal.reflection.f x) (y := Diagonal.reflection.f y) ?_ ?_
    · rw [matchIndex_b, matchIndex_b]; exact iff_of_true ‹_› ‹_›
    · have := sigma_mk_injective h
      exact this
  · exact False.elim (Sum.inl_ne_inr (congrArg Sigma.fst h))
  · exact False.elim (Sum.inr_ne_inl (congrArg Sigma.fst h))
  · refine ribbon_tag (x := x) (y := y) ?_ ?_
    · rw [matchIndex_b, matchIndex_b]; exact iff_of_false ‹_› ‹_›
    · have := sigma_mk_injective h
      exact this

abbrev SlotFamily := ChamberFamily.ofFamily (fun _ : Fin 9 => slotCylinder)

def jointPlacement : Placement SlotFamily PairedPages where
  component := pageInclusionLeg
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    cases pageInclusionLeg_tag h
    cases (pageInclusionLeg i).injective h
    rfl

end Charge.Handle

end

end OAI.Geometry.ExoticSphere

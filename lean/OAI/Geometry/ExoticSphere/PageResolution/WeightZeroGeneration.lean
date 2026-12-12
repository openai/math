import OAI.Geometry.ExoticSphere.Holonomy.DiskIsotopies
import OAI.Geometry.ExoticSphere.PageResolution.InnermostCircles

/-!
Weight-zero words generate the phased category on the one-hole page.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace PageResolution
open Set Function Skein.EnhancedSewing Pages.PlanarCurves Manifold.PlanarMulticurve
  Annulus.BandDuality AnnularWords

namespace BalancedWords

section
open Manifold.TangentOrientation Skein
open Holonomy Manifold.Gluing Manifold.Gluing.Rounding

def annulusToPage : Manifold.Collars.OrientedEmbedding annulusInterior (slab 1).inside where
  f p := (liftBelt whole (p.1.1⁻¹, bandEquiv p.2), p.1.2)
  inj _ _ h :=
    have k := whole.inj (congrArg Subtype.val (congrArg Prod.fst h))
    Prod.ext (Prod.ext (inv_injective (congrArg Prod.fst k)) (without_expected_type congrArg Prod.snd h))
      (bandEquiv.injective (congrArg Prod.snd k))
  preservesOrientation := by
    let u :=
      Manifold.Orientation.rightFirst Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation
    let v := Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation u
    let w :=
      Manifold.Orientation.rightFirst (Manifold.Orientation.rightFirst
          Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation)
        Manifold.Orientation.bandOrientation
    let j := Equiv.prodAssoc Circle Manifold.Gluing.Band Manifold.Gluing.Band
    have a : Manifold.Orientation.PreservesOrientation w v j :=
      Manifold.Orientation.positive_assoc ..
    have p : Manifold.Orientation.PreservesOrientation u u.neg Prod.swap :=
      Manifold.Orientation.positive_swap ..
    have k : Manifold.Orientation.PreservesOrientation v v (Prod.map Inv.inv Prod.swap) := by
      have m := Manifold.Orientation.negative_reflect_circ.prod p
      rwa [Manifold.Orientation.rightFirst_neg_left, Manifold.Orientation.rightFirst_neg_right,
          AtlasOrientation.neg_neg] at m
    unfold annulusInterior annulusSlab slab
    rw [Manifold.Collars.cylinder_orientation, Manifold.Collars.cylinder_orientation]
    exact (((a.comp k).comp
      (a.inverse j.left_inv j.surjective)).comp
      ((((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod positive_WIDE).comp (liftB_pos whole)).prod (.identity Manifold.Orientation.bandOrientation)))

lemma annulusToPage_surj : Surjective annulusToPage.f := by
  rintro ⟨⟨x, h⟩, z⟩
  change x ∈ puncturedPlane 1 at h
  rw [← whole_range] at h
  obtain ⟨⟨θ, r⟩, e⟩ := h
  refine ⟨((θ⁻¹, z), bandEquiv.symm r), Prod.ext (Subtype.ext ?_) rfl⟩
  change whole (θ⁻¹⁻¹, bandEquiv (bandEquiv.symm r)) = _
  rwa [inv_inv, bandEquiv.apply_symm_apply]

def annulusPageEquiv := Equiv.ofBijective annulusToPage.f ⟨annulusToPage.inj, annulusToPage_surj⟩

def pageToAnnulus : Manifold.Collars.OrientedEmbedding (slab 1).inside annulusInterior :=
  ⟨annulusPageEquiv.symm, annulusToPage.preservesOrientation.inverse annulusPageEquiv.left_inv
      annulusToPage_surj, annulusPageEquiv.symm.injective⟩

lemma pageToAnnulus_annulusToPage : LeftInverse pageToAnnulus.f annulusToPage.f :=
  annulusPageEquiv.left_inv

def diskEmbedding : DirectEmbedding Holonomy.disk disk := .straight Holonomy.disk Holonomy.disk {
  f := Prod.map thin (bandEquiv.symm ∘ Subtype.val)
  preservesOrientation := thin_pos.prod (Manifold.Orientation.positive_band_val.comp
      positive_WIDE_symm)
  inj := thin_inj.prodMap (bandEquiv.symm.injective.comp Subtype.val_injective) }

lemma pageToAnnulus_ribbon : pageToAnnulus.f ∘ (ribbon whole).f = diskEmbedding.toCylinderPlacement.f := by
  funext x
  obtain ⟨x, rfl⟩ := Holonomy.disk.surjective x
  rw [DirectEmbedding.toCylinderPlacement, into_frame, comp_apply]
  refine Eq.trans (congrArg pageToAnnulus.f ?_) (pageToAnnulus_annulusToPage _)
  refine Prod.ext (Subtype.ext ?_) rfl
  change whole (x.1⁻¹, x.2.2.val) = whole (x.1⁻¹, bandEquiv (bandEquiv.symm x.2.2.val))
  rw [bandEquiv.apply_symm_apply]

end

def annularChart : DisjointAnnuli 1 Unit where
  annularChart _ := whole
  sep := fun _ _ ne => (ne rfl).elim
  essentialClass _ := whole_essentialClass
  inj := fun _ _ _ => rfl
  preferred _ := whole_preferred

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R}
variable (P : F.action.OperadLaws)

abbrev pull : pageCategory H R 1 ⥤ₕ annulusCategory H R .lifted :=
  P.one (phasedPageColor 1) (annulusBoundaryColor .lifted)
    ((DisjointPlacements.single pageToAnnulus).op _)

open Holonomy in
lemma pull_annularChart (x : Unit → annulusCategory H R .lifted) :
    (annulusCategory H R .lifted).Isomorphic ((pull P).obj
        ((harness annularChart).on F.action .lifted x)) (x ()) := by
  let v : DisjointPlacements (fun _ : Unit => slab 1) annulusSlab := .single pageToAnnulus
  have r : Skein.PhasedTangle.InputPartition (fun (_ _ : Unit) => ()) :=
    ⟨by rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩ h; rfl,
     fun _ => ⟨⟨(), ()⟩, rfl⟩⟩
  refine (v.on_subst (L := fun _ => annulusSlab) (h := .lifted) r
    (fun _ => harness annularChart) P x).symm.trans ?_
  rw [v.subst_eq (L := fun _ => annulusSlab) r (fun _ => harness annularChart)
      (.single diskEmbedding.toCylinderPlacement) (fun _ _ => pageToAnnulus_ribbon)]
  obtain ⟨w, k, l, h⟩ := directEmbedding_smoothFamilyOn diskEmbedding (DirectEmbedding.refl disk)
  rw [← k]
  refine (DisjointPlacements.invariant_of_isotopy (h := .lifted) P (fun t => .single (w t).toCylinderPlacement)
    (fun ρ hρ _ => (h ρ hρ).smoothPlacement) x).trans ?_
  rw [l]
  exact DisjointPlacements.on_unit (M := fun _ => annulusSlab) (h := .lifted) P ()
    (.single (DirectEmbedding.refl disk).toCylinderPlacement) (congrArg Manifold.Collars.OrientedEmbedding.f (into_refl disk)) x

variable [BoundaryClassification]

lemma spans (a : MulticurveLabel 1) : Spans annularChart a.multiplicities :=
  fun _ h => ⟨(), whole_curveClass.trans (a.genuine.essentialClass h).one.symm⟩

lemma zero_weight (a : MulticurveLabel 1) :
    (PageResolution.strip annularChart a ()).weight = 0 := by
  obtain ⟨x, hx⟩ := whole_essentialClass.enclosedPunctures_nonempty
  have p := a.vanishes_at_punctures x (enclosedPunctures_sub _ _ hx)
  have e :
      a.multiplicities = Finsupp.single whole.curveClass (a.multiplicities whole.curveClass) := by
    rw [whole_curveClass]
    exact a.genuine.single_one
  rw [e, classParity_single, ite_eq_left hx] at p
  exact (alternatingWord_weight ..).trans (ite_eq_left p)

def word (a : MulticurveLabel 1) : Word .lifted :=
  ⟨(PageResolution.strip annularChart a ()).toSigns, fun _ => zero_weight a⟩

lemma pull_generator (p : DiagramData F) (a : MulticurveLabel 1)
    (w : PhasedTangle (annulusBoundary .lifted)) (c : RealizesRow (word a).toSigns w.tangle.w) :
    (annulusCategory H R .lifted).Isomorphic ((pull p.operations).obj (generator H R a))
      (F.action.objectOfBasedTangle w) :=
  ((p.lit annularChart a oneToThree_one (spans a) (fun _ => w) (fun _ => c)).map
      (pull p.operations)).trans
    (pull_annularChart p.operations _)

lemma lit_generator (p : DiagramData F) (x : Word .lifted → PhasedTangle (annulusBoundary .lifted))
    (c : ∀ w, RealizesRow w.toSigns (x w).tangle.w) :
    (annulusCategory H R .lifted).Generates (fun w => F.action.objectOfBasedTangle (x w)) := by
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.generates_iff.mpr
    (fun z => CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic ?_
    (pull_annularChart p.operations (fun _ => z)))
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.map _
    ((p.generator oneToThree_one).builtFrom _) ?_
  rintro _ ⟨a, rfl⟩
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic (.of ⟨word a, rfl⟩)
    (pull_generator p a _ (c _)).symm

end BalancedWords

lemma unbag {J : Type} {S : CategoryTheory.BigradedDG.Morita.BundledCategory}
    (T : CategoryTheory.BigradedDG.Morita.PerfectHull S.underlying) (x : J → S)
    (g : T.category.Generates (fun j => T.includeObj (x j))) :
    S.Generates x := by
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.generates_iff.mpr (fun z =>
    (CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.map_iff T.inclusionFunctor T.fullyFaithful).mp ((g.builtFrom _).mono ?_))
  rintro _ ⟨j, rfl⟩
  exact ⟨_, ⟨j, rfl⟩, rfl⟩

lemma lit_generator [BoundaryClassification] {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
    {R : PhasedCategories} {F : Skein.TangleOperad.PerfectAction H R}
    (p : DiagramData F) (c : WordRealization .lifted models.annulus)
      (s : HasStraightRows models c) :
    (SurfaceCategory R .lifted models.annulus).Generates c.obj :=
  unbag (S := SurfaceCategory R .lifted models.annulus) (annulusHull H R .lifted) c.obj
    (BalancedWords.lit_generator p c.obj (RealizesRow.straight s))

end PageResolution

end

end OAI.Geometry.ExoticSphere

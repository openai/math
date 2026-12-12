import OAI.Geometry.ExoticSphere.CapCut
import OAI.Geometry.ExoticSphere.Decomposition.HeightAndSeams
import OAI.Geometry.Manifold.Collars.CornerFaces
import OAI.Geometry.Manifold.Collars.SupportedReparametrization

/-!
A reordering of the gluing identifies the eastern and western pieces at each height in the separator
collar. The identifications preserve the orientation of the four-manifold.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.HeightCuts
open Manifold.Gluing Manifold.Cutting
open ExoticSphere
open Skein Decomposition
open Cap WesternCollar

abbrev separatorManifold := Manifold.Orientation.planeAtlas 3 Boundary

def separatorAtlas : boundary.atlas.Diffeo separatorManifold.atlas where
  toEquiv := .refl _
  contMDiff_toFun := WesternCollar.changeModel.contMDiff
  contMDiff_invFun := by
    have e : (WesternCollar.changeModel.symm : Boundary → Boundary) = id :=
      funext fun y => WesternCollar.changeModel.apply_symm_apply y
    simpa only [e] using!  WesternCollar.changeModel.symm.contMDiff

abbrev sphereManifold := Manifold.Orientation.planeAtlas 4 CappedManifold

theorem sphere_loc : ambient.atlas.LocalDiffeo sphereManifold.atlas id := fun x =>
  (capGluing.isLocalDiffeomorph_id x).comp _ _ (Cap.changeModel.isLocalDiffeomorph _)

def sphereAtlas : ambient.atlas.Diffeo sphereManifold.atlas where
  toEquiv := .refl _
  contMDiff_toFun := sphere_loc.contMDiff
  contMDiff_invFun := by
    let d := IsLocalDiffeomorph.diffeomorphOfBijective sphere_loc Function.bijective_id
    have e : (d.symm : CappedManifold → CappedManifold) = id := funext fun y => d.apply_symm_apply y
    simpa only [e] using!  d.symm.contMDiff

abbrev manifoldOrientation : Orientation.Field sphereManifold :=
  Manifold.Orientation.ofOrientedChart Orientation.induced

def sphereOrientation : Orientation.Field ambient :=
  Manifold.Orientation.pullOrientation sphere_loc manifoldOrientation

theorem positive_sphere :
    Manifold.Orientation.PreservesOrientation sphereOrientation manifoldOrientation id :=
  Manifold.Orientation.positive_pullOrientation sphere_loc manifoldOrientation

theorem sphereOrientation_anchor :
    Manifold.Orientation.PreservesOrientationAt sphereOrientation
      (Manifold.Orientation.euclideanOrientation 4) (Orientation.baseChart Orientation.basepoint)
      (Orientation.embedding Orientation.basepoint) :=
  (positive_sphere.pointwise _).comp
    ((Manifold.Orientation.positive_iff Orientation.induced _ _
          (Orientation.mem_baseChart_source _)).1 Orientation.positive_at_basepoint)

end Decomposition.HeightCuts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Decomposition.HeightCuts
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Function Set _root_.Topology TopologicalSpace Filter
open ExoticSphere
open PrismRotation
open _root_.OAI.Geometry.ExoticSphere.WesternCollar hiding gluingRim

set_option synthInstance.maxSize 16384
open EasternCut CapCut

def cut : ProperCut barRegion capRegion sewnRegion barPiece frontPiece rightBlue where
  left := barCut
  right := crownCut
  M := sewnRegion.X
  secondCountable := sewnRegion.overBoundary.secondCountable
  Z := Boundary
  gluing := easternGluing
  gluedEquiv := {
    homeomorph := Homeomorph.refl _
    boundaryMap := boundaryDiffeo
    preservesGerm := by
      constructor
      · exact .of_forall fun _ _ => rfl
      exact ⟨Diffeomorph.refl .., fun _ => rfl⟩ }

abbrev east : RegionOver boundary := sewnRegion.overBoundary

abbrev west : RegionOver boundary where
  X := Lattice.West.Space
  secondCountable := by
    have := capGluing.atlas.secondCountable
    exact isClosedEmbedding_inclusion.isEmbedding.isInducing.secondCountableTopology
  manifold := westernPiece

abbrev regluedSphere : OpenManifold 4 := ⟨_, rotatedPrism.atlas⟩

def initialCut : ClosedCut west east regluedSphere :=
  ⟨rotatedPrism.capGluing.swap, rotatedPrism.smooth_capGluing.flip⟩

set_option maxHeartbeats 600000 in
theorem exists_change_fixed_near {k : Set CappedManifold} (hc : IsClosed k)
    (hk : ∀ v, cappedPrism.junction v ∉ k) :
    ∃ u, ∃ hu : 0 < u, ∀ x ∈ k, (rotationEquiv u hu) =ᶠ[𝓝 x] cappedPrism.rotate rotatedPrism := by
  obtain ⟨s, hs, hks, hcl⟩ := normal_exists_closure_subset hc
    cappedPrism.closed_junction.isClosed_range.isOpen_compl (by
      rintro _ h ⟨v, rfl⟩; exact hk v h)
  obtain ⟨u, hu, sub⟩ := cappedPrism.exists_tube_subset _ isClosed_closure.isOpen_compl
    (fun v hv => hcl hv (mem_range_self v))
  refine ⟨u, hu, fun x hx => ?_⟩
  filter_upwards [hs.mem_nhds (hks hx)] with y hy
  let f := IsLocalDiffeomorph.diffeomorphOfBijective isLocalDiffeomorph_atlas bijective_id
  have E : f.symm y = y := f.symm_apply_apply y
  change cappedPrism.rotationDiffeo rotatedPrism seamPoint u hu (f.symm y) = _
  rw [E]
  exact cappedPrism.rotationDiffeo_off_tube rotatedPrism seamPoint u hu
    (fun h => sub h (subset_closure hy))

abbrev quarter : OpenUnit := ⟨1/4, by norm_num⟩

def fixedSet : Set CappedManifold :=
  WesternInset.core quarter ∪ {Orientation.embedding Orientation.basepoint}

structure SmoothingRadius where
  radius : ℝ
  pos : 0 < radius
  agrees_near_fixedSet : ∀ x ∈ fixedSet, rotationEquiv radius pos =ᶠ[𝓝 x] cappedPrism.rotate rotatedPrism

open _root_.OAI.Geometry.ExoticSphere.Lattice

lemma exists_smoothingRadius : Nonempty SmoothingRadius := by
  have hc : IsClosed fixedSet := (WesternInset.isClosed_core _).union isClosed_singleton
  have pegged v : ∃ y, inclusion (westernPiece.collar.boundary y) = cappedPrism.junction v := by
    change ∃ y, inclusion (westernPiece.collar.boundary y) =
      inclusion (West.corner.red.boundary (AttachingRegions.body.collar.boundary v))
    rw [WestCorner.attaching_boundary]
    exact ⟨_, rfl⟩
  obtain ⟨u, hu, far⟩ := exists_change_fixed_near hc (by
    intro v
    obtain ⟨y, hy⟩ := pegged v
    rw [← hy]
    rintro (⟨x,h,e⟩ | e)
    · have he : x = westernPiece.collar.boundary y := isClosedEmbedding_inclusion.injective e
      exact h (he ▸ (WesternInset.mem_collarStrip_iff _ _ 0).mpr quarter.prop.1)
    · exact westernPiece.inner_not_boundary (Orientation.intoWest Orientation.basepoint)
        ⟨y, isClosedEmbedding_inclusion.injective (show _ = Orientation.embedding Orientation.basepoint from e)⟩)
  exact ⟨⟨u, hu, far⟩⟩

def smoothingRadius : SmoothingRadius := Classical.choice exists_smoothingRadius

def regluing : ambient.atlas.Diffeo regluedSphere.atlas :=
  rotationEquiv smoothingRadius.radius smoothingRadius.pos

lemma regluing_germ {x : West.Space} (h : inclusion x ∈ fixedSet) :
    ∀ᶠ y in 𝓝 x, regluing (inclusion y) = initialCut.gluing.i y := by
  filter_upwards [isClosedEmbedding_inclusion.continuous.continuousAt.eventually
    (smoothingRadius.agrees_near_fixedSet _ h)] with y hy
  exact hy.trans (cappedPrism.rotate_left rotatedPrism y)

lemma regluing_west {x : West.Space} (h : x ∉ WesternInset.collarStrip quarter) :
    regluing (inclusion x) = initialCut.gluing.i x :=
  (regluing_germ (Or.inl ⟨_, h, rfl⟩)).self_of_nhds

lemma regluing_anchor :
    ∀ᶠ y in 𝓝 Orientation.basepoint, regluing (Orientation.embedding y) =
      initialCut.gluing.i (westernPiece.inner.f (Orientation.intoWest y)) := by
  have loft :
      Orientation.baseAtlas.LocalDiffeo westernPiece.inner.domain.atlas Orientation.intoWest :=
    West.attachment.seamAtlas.local_left
  have h : ContinuousAt (westernPiece.inner.f ∘ Orientation.intoWest) Orientation.basepoint :=
    westernPiece.inner.open_emb.continuous.continuousAt.comp
      (loft Orientation.basepoint).contMDiffAt.continuousAt
  exact h.eventually (regluing_germ (.inr rfl))

lemma compactRegluedSphere : CompactSpace regluedSphere.X :=
  Homeomorph.compactSpace regluing.toHomeomorph

lemma compactWest : CompactSpace west.X :=
  letI := compactRegluedSphere
  initialCut.gluing.pushout.closed_left.compactSpace

lemma compactEast : CompactSpace east.X :=
  letI := compactRegluedSphere
  initialCut.gluing.pushout.closed_right.compactSpace

lemma compactSeparator : CompactSpace boundary.X :=
  Manifold.Collars.CompactPiece.boundaryCompact west compactWest

variable (o : Orientation.Field ambient)

def inducedOrientation : Orientation.Field regluedSphere :=
  Manifold.Orientation.pullOrientation regluing.symm.isLocalDiffeomorph o

lemma inverse_positive :
    Manifold.Orientation.PreservesOrientation (inducedOrientation o) o regluing.symm :=
  Manifold.Orientation.positive_pullOrientation _ _

lemma regluing_pos : Manifold.Orientation.PreservesOrientation o (inducedOrientation o) regluing :=
  (inverse_positive o).inverse regluing.apply_symm_apply regluing.symm.surjective

def halves : Halves where
  west := ⟨west, compactWest, Orientation.fromLeft initialCut (inducedOrientation o)⟩
  east := ⟨east, compactEast, Orientation.fromRight initialCut (inducedOrientation o)⟩
  opposite := Orientation.opposite _ _
  closed := compactSeparator
  orientation := o

lemma west_pos :
    Manifold.Orientation.PreservesOrientation (halves o).west.orientation (inducedOrientation o)
    (initialCut.gluing.i ∘ westernPiece.inner.f) :=
  Manifold.Orientation.positive_pullOrientation initialCut.smooth.red _

lemma east_pos :
    Manifold.Orientation.PreservesOrientation (halves o).east.orientation (inducedOrientation o)
    (initialCut.gluing.j ∘ east.manifold.inner.f) :=
  Manifold.Orientation.positive_pullOrientation initialCut.smooth.blue _

def eastCut : Manifold.Collars.CornerCut (halves o).eastPiece :=
  .ofCut HeightCuts.cut Rounding.Reflection.flip_standard Rounding.Reflection.flip_standard

abbrev separatorCut :
    ClosedCut frontPiece rightBlue boundary :=
  ⟨WestCorner.split West.attachment, WestCorner.compatibleAtlas West.attachment⟩

lemma vertexEmbedding_positive :
    Manifold.Orientation.PreservesOrientation (eastCut o).leftExterior.orientation
      (halves o).west.outward.neg
      (separatorCut.gluing.i ∘ frontPiece.manifold.inner.f) := by
  rw [← (halves o).opposite]
  exact (eastCut o).edgeL_pos

lemma slotEmbedding_positive :
    Manifold.Orientation.PreservesOrientation (eastCut o).rightExterior.orientation
      (halves o).west.outward.neg
      (separatorCut.gluing.j ∘ rightBlue.manifold.inner.f) := by
  rw [← (halves o).opposite]
  exact (eastCut o).edgeR_pos

end Decomposition.HeightCuts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Decomposition.HeightCuts
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Function Set _root_.Topology TopologicalSpace Filter
open ExoticSphere
open PrismRotation
open _root_.OAI.Geometry.ExoticSphere.WesternCollar hiding gluingRim

set_option synthInstance.maxSize 16384

namespace Transport

variable {n : ℕ} {K : OpenManifold n} {a b : RegionOver K}
variable {U V : OpenManifold (n+1)} (r : ClosedCut a b U)
  (e : U.atlas.Diffeo V.atlas)

def slit : CollarGluing a.manifold.collar b.manifold.collar V.X where
  i := e ∘ r.gluing.i
  j := e ∘ r.gluing.j
  pushout := {
    closed_left := e.toHomeomorph.isClosedEmbedding.comp r.gluing.pushout.closed_left
    closed_right := e.toHomeomorph.isClosedEmbedding.comp r.gluing.pushout.closed_right
    onto := by
      intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      rcases r.gluing.pushout.onto x with ⟨u,rfl⟩ | ⟨u,rfl⟩
      · exact .inl ⟨u, rfl⟩
      exact .inr ⟨u, rfl⟩
    eq_iff := fun x y => e.injective.eq_iff.trans (r.gluing.pushout.eq_iff x y) }

lemma bicollar : (slit r e).tube = e ∘ r.gluing.tube := by
  funext ⟨x, t⟩
  rcases Band.pos_or_neg t with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · rw [CollarGluing.tube_pos, comp_apply, CollarGluing.tube_pos]; rfl
  rw [CollarGluing.tube_neg, comp_apply, CollarGluing.tube_neg]; rfl

def cut : ClosedCut a b V where
  gluing := slit r e
  smooth := {
    red := r.smooth.red.comp e.isLocalDiffeomorph
    blue := r.smooth.blue.comp e.isLocalDiffeomorph
    tube_local := by rw [Transport.bicollar]; exact r.smooth.tube_local.comp e.isLocalDiffeomorph }

end Transport

namespace CutImages

/-- Pure connected-space step. -/
lemma connectedSides {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {A B s : Set X} {f : X → ℝ} {z : ℝ}
    (a : IsClosed A) (b : IsClosed B) (c : Continuous f)
    (cover : ∀ x, x ∈ A ∨ x ∈ B)
    (joint : ∀ x, x ∈ A → x ∈ B → f x = z)
    (full : ∀ x, f x = z → x ∈ s)
    (op : IsOpen s) (ne : s.Nonempty)
    (strip : ∀ x ∈ s, (f x ≤ z → x ∈ A) ∧ (z ≤ f x → x ∈ B)) :
    A = {x | f x ≤ z} ∧ B = {x | z ≤ f x} := by
  let good := A ∩ {x | f x ≤ z} ∪ B ∩ {x | z ≤ f x}
  let bad := sᶜ ∩ (A ∩ {x | z ≤ f x} ∪ B ∩ {x | f x ≤ z})
  have sg : s ⊆ good := by
    intro x hx
    rcases le_total (f x) z with h|h
    · exact .inl ⟨(strip x hx).1 h, h⟩
    exact .inr ⟨(strip x hx).2 h, h⟩
  have bad_eq : bad = goodᶜ := by
    ext x
    simp only [bad, good, mem_inter_iff, mem_compl_iff, mem_union, mem_ofPred]
    specialize strip x
    specialize cover x; specialize joint x; specialize full x
    rcases lt_trichotomy (f x) z with l | e | g <;> grind
  have lower := isClosed_le c (continuous_const (y := z))
  have upper := isClosed_le (continuous_const (y := z)) c
  have cl : IsClopen good := by
    have cbad : IsClosed bad :=
      op.isClosed_compl.inter ((a.inter upper).union (b.inter lower))
    rw [bad_eq, isClosed_compl_iff] at cbad
    exact ⟨(a.inter lower).union (b.inter upper), cbad⟩
  have all_good := cl.eq_univ (ne.mono sg)
  constructor <;> {
    ext x
    have hg : x ∈ good := by rw [all_good]; exact mem_univ _
    simp only [good, mem_inter_iff, mem_union, mem_ofPred] at hg ⊢
    specialize strip x; specialize joint x; specialize full x
    grind }

open scoped _root_.Manifold WesternCollar Cap in
lemma sides {r : ClosedCut west east ambient} {c : HeightRange}
    (clock : ∀ v y, r.gluing.tube (y, shift c v) = parametrize (v.val, y)) :
    range r.gluing.i = {x | height x ≤ c.val} ∧
    range r.gluing.j = {x | c.val ≤ height x} := by
  have self : shift c c = 0 := Subtype.ext (by change (c.val-c.val)/10 = 0; ring)
  refine connectedSides r.gluing.pushout.closed_left.isClosed_range
    r.gluing.pushout.closed_right.isClosed_range
    continuous_height r.gluing.pushout.onto ?_ ?_ (s := height ⁻¹' (Set.Ioo (-2 : ℝ) 2))
    (isOpen_Ioo.preimage continuous_height) ?_ ?_
  · rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    obtain ⟨v, l, _⟩ := (r.gluing.pushout.eq_iff x y).mp e.symm
    change west.manifold.collar.boundary v = x at l
    rw [← l, ← r.gluing.tube_zero v, ← self, clock]
    exact height_parametrize _ c.prop
  · intro x h
    exact show height x ∈ Set.Ioo (-2:ℝ) 2 by rw [h]; exact c.prop
  · exact ⟨parametrize (c.val, Classical.ofNonempty), show height _ ∈ Set.Ioo (-2 : ℝ) 2 by
      rw [height_parametrize (c.val, _) c.prop]; exact c.prop⟩
  intro x hx
  let v : HeightRange := ⟨(coordinates x).1, collar.map_target hx⟩
  let y := (coordinates x).2
  have e : parametrize (v.val, y) = x := collar.right_inv hx
  have hv : height x = v.val := (congrArg height e.symm).trans (height_parametrize _ v.prop)
  have bounds := (shift c v).prop
  constructor
  · intro h
    let t : Half := ⟨-(shift c v).val,
      by change 0 ≤ -((v.val-c.val)/10); linarith, by linarith [bounds.1]⟩
    have et : shift c v = Band.neg t := Subtype.ext (neg_neg _).symm
    rw [← e, ← clock, et, CollarGluing.tube_neg]
    exact mem_range_self _
  intro h
  let t : Half := ⟨(shift c v).val,
    by change 0 ≤ (v.val-c.val)/10; linarith, bounds.2⟩
  have et : shift c v = Band.pos t := rfl
  rw [← e, ← clock, et, CollarGluing.tube_pos]
  exact mem_range_self _

end CutImages

def initialHeight (v : HeightRange) : Band :=
  ⟨-1/2 + v.val/10, by obtain ⟨_, _⟩ := v.prop; constructor <;> linarith⟩

lemma initialHeight_eq (v : HeightRange) (y : Boundary) :
    regluing (parametrize (v.val, y)) = initialCut.gluing.tube (y, initialHeight v) := by
  obtain ⟨t, e⟩ : ∃ t : OpenUnit, parametrize (v.val, y) = openCollar (y, t) := ⟨_, rfl⟩
  have h := height_parametrize (v.val, y) v.prop
  rw [e] at h
  change height _ = v.val at h
  have h' := height_eq_affineHeight (y, t) (by rw [h]; exact v.prop)
  rw [h] at h'
  change v.val = 5 - 10*t.val at h'
  have q : initialHeight v = Band.neg (toHalf t) :=
    Subtype.ext (by change -1/2 + v.val/10 = - t.val; linarith)
  rw [e, q, CollarGluing.tube_neg]
  apply regluing_west
  rw [WesternInset.mem_collarStrip_iff]
  change ¬ t.val < 1/4
  linarith [v.prop.2]

lemma exists_heightShift (c : HeightRange) :
    ∃ p : Manifold.Collars.SupportedReparametrization, ∀ x ∈ Icc (-7/10 : ℝ) (-3/10), p x = x +
      (1/2 - c.val/10) := by
  apply Manifold.Collars.SupportedReparametrization.exists_agree
    (Manifold.Collars.IncreasingDiffeo.translate (1/2 - c.val/10))
    (by norm_num) (by norm_num) (by norm_num)
  · change -1 < -7/10 + (1/2 - c.val/10); linarith [c.prop.2]
  change -3/10 + (1/2 - c.val/10) < 1; linarith [c.prop.1]

def heightShift (c : HeightRange) := (exists_heightShift c).choose

lemma heightShift_real (c : HeightRange) (x : ℝ) (hx : x ∈ Icc (-7/10 : ℝ) (-3/10)) :
    heightShift c x = x + (1/2 - c.val/10) :=
  (exists_heightShift c).choose_spec x hx

lemma heightShift_apply (c v : HeightRange) :
    (heightShift c).onBand (initialHeight v) = shift c v := by
  obtain ⟨_, _⟩ := v.prop
  apply Subtype.ext
  change heightShift c (-1/2 + v.val/10) = (v.val-c.val)/10
  rw [heightShift_real]
  · ring
  constructor <;> linarith

abbrev bicollar := initialCut.gluing.tube

lemma bicollar_proper :
    Manifold.Collars.SupportedReparametrization.ProperBand boundary regluedSphere bicollar := by
  have : T2Space regluedSphere.X :=
    regluing.toHomeomorph.symm.isEmbedding.t2Space
  have := compactSeparator
  exact Manifold.Collars.SupportedReparametrization.properBand initialCut.smooth.tube_local
    initialCut.gluing.isOpenEmbedding_tube.injective

def regluingAt (c : HeightRange) : ambient.atlas.Diffeo regluedSphere.atlas :=
  regluing.trans ((heightShift c).diffeo bicollar_proper)

lemma regluingAt_pos (c : HeightRange) (o : Orientation.Field ambient) :
    Manifold.Orientation.PreservesOrientation o (inducedOrientation o) (regluingAt c) :=
  (regluing_pos o).comp ((heightShift c).positive bicollar_proper _)

lemma regluingAt_strip (c v : HeightRange) (y : Boundary) :
    regluingAt c (parametrize (v.val, y)) = bicollar (y, shift c v) := by
  change (heightShift c).act bicollar (regluing _) = _
  rw [initialHeight_eq, Manifold.Collars.SupportedReparametrization.in_act _ _ bicollar_proper.inj,
      heightShift_apply]

def cutAt (c : HeightRange) : ClosedCut west east ambient :=
  Transport.cut initialCut (regluingAt c).symm

lemma cutAt_bicollar (c : HeightRange) : (cutAt c).gluing.tube = (regluingAt c).symm ∘ bicollar :=
  Transport.bicollar _ _

lemma cutAt_height (c v : HeightRange) (y : Boundary) :
    (cutAt c).gluing.tube (y, shift c v) = parametrize (v.val, y) := by
  rw [cutAt_bicollar, comp_apply, ← regluingAt_strip, Diffeomorph.symm_apply_apply]

def orientedCutAt (o : Orientation.Field ambient) (c : HeightRange) : HeightCut (halves o) c :=
  have h := (regluingAt_pos c o).inverse (regluingAt c).symm_apply_apply (regluingAt c).surjective
  have sides := CutImages.sides (r := cutAt c) (cutAt_height c)
  { cutAt c with
    west := (west_pos o).comp h
    east := (east_pos o).comp h
    lower := sides.1
    upper := sides.2
    collar_eq := cutAt_height c }

def splitting (o : Orientation.Field ambient) : HeightSplitting :=
  { halves o with cutAt := orientedCutAt o, polygon := eastCut o }

def heightTransition (c d : HeightRange) := (heightShift c).symm.trans (heightShift d)

lemma heightTransition_regluingAt (c d : HeightRange) (x : CappedManifold) :
    (heightTransition c d).act bicollar (regluingAt c x) = regluingAt d x := by
  change (heightTransition c d).act bicollar ((heightShift c).act bicollar (regluing x)) =
    (heightShift d).act bicollar (regluing x)
  rw [heightTransition, Manifold.Collars.SupportedReparametrization.act_trans _ _ _
      bicollar_proper.inj, comp_apply,
    Manifold.Collars.SupportedReparametrization.left_act _ _ bicollar_proper.inj]

lemma regluingAt_transition (c d : HeightRange) (x : regluedSphere.X) :
    regluingAt d ((regluingAt c).symm x) = (heightTransition c d).act bicollar x := by
  rw [← heightTransition_regluingAt c, Diffeomorph.apply_symm_apply]

lemma heightTransition_shift (c d v : HeightRange) :
    (heightTransition c d).onBand (shift c v) = shift d v := by
  rw [← heightShift_apply, ← heightShift_apply]
  apply Subtype.ext
  exact congrArg (heightShift d) ((heightShift c).left _)

lemma bicollar_compare (c d : HeightRange) (y : Boundary) (t : Band) :
    (cutAt c).gluing.tube (y, t) =
      (cutAt d).gluing.tube (y, (heightTransition c d).onBand t) := by
  apply (show Injective (regluingAt d) from (regluingAt d).injective)
  rw [cutAt_bicollar, cutAt_bicollar, comp_apply, comp_apply, regluingAt_transition,
    Manifold.Collars.SupportedReparametrization.in_act _ _ bicollar_proper.inj, Diffeomorph.apply_symm_apply]

lemma regluingAt_off (c d : HeightRange) (x : regluedSphere.X) (h : x ∉ range bicollar) :
    (regluingAt c).symm x = (regluingAt d).symm x := by
  apply (show Injective (regluingAt d) from (regluingAt d).injective)
  rw [regluingAt_transition, Manifold.Collars.SupportedReparametrization.off_act _ _ h,
      Diffeomorph.apply_symm_apply]

lemma west_off (c d : HeightRange) (x : west.X) (h : x ∉ range west.manifold.collar.map) :
    (cutAt c).gluing.i x = (cutAt d).gluing.i x :=
  regluingAt_off c d _ (mt (initialCut.gluing.mem_tube_left x).mp h)

lemma east_off (c d : HeightRange) (x : east.X) (h : x ∉ range east.manifold.collar.map) :
    (cutAt c).gluing.j x = (cutAt d).gluing.j x := by
  apply regluingAt_off
  change initialCut.gluing.swap.i x ∉ range initialCut.gluing.tube
  rw [← initialCut.gluing.range_tube_swap, CollarGluing.mem_tube_left]
  exact h

end Decomposition.HeightCuts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Decomposition
open Decomposition

def heightSplitting : HeightSplitting := HeightCuts.splitting HeightCuts.sphereOrientation

namespace HeightCuts
open Manifold.Gluing Manifold.Cutting
open Function Set _root_.Topology Filter
open ExoticSphere
open WesternCollar
open scoped Cap

abbrev latticeInterior : OpenManifold 4 := ⟨Orientation.BaseInterior, Orientation.baseAtlas⟩

lemma latticeChart_localDiffeo :
    latticeInterior.atlas.LocalDiffeo (Skein.TangleCategory.Euclidean 4).atlas
      (Orientation.realCoordinates ∘ Orientation.complexCoordinates) :=
  Orientation.isLocalDiffeomorphAt_realCoordinates

def latticeOrientation : Orientation.Field latticeInterior :=
  Manifold.Orientation.pullOrientation latticeChart_localDiffeo
    (Manifold.Orientation.euclideanOrientation 4)

lemma anchor_positive :
    Manifold.Orientation.PreservesOrientationAt latticeOrientation heightSplitting.west.orientation
      Orientation.intoWest Orientation.basepoint := by
  have hl :
      latticeInterior.atlas.LocalDiffeo heightSplitting.west.manifold.inner.domain.atlas
        Orientation.intoWest :=
    Lattice.West.attachment.seamAtlas.local_left
  have hf : latticeInterior.atlas.LocalDiffeo ambient.atlas Orientation.embedding :=
    SmoothStructure.LocalDiffeo.comp (B := sphereManifold.atlas) (f := Orientation.embedding) (g := sphereAtlas.symm)
      Orientation.isLocalDiffeomorph_embedding sphereAtlas.symm.isLocalDiffeomorph
  have hp :
      Manifold.Orientation.PreservesOrientationAt latticeOrientation sphereOrientation
        Orientation.embedding Orientation.basepoint :=
    sphereOrientation_anchor.of_comp_left_regular (hf _) <|
      ((Manifold.Orientation.positive_pullOrientation latticeChart_localDiffeo (Manifold.Orientation.euclideanOrientation 4)).pointwise _).germ (Orientation.baseChart_germ _).symm
  exact ((west_pos sphereOrientation).pointwise _).of_comp_left_regular (hl _) <|
    (hp.comp ((regluing_pos sphereOrientation).pointwise _)).germ regluing_anchor

lemma positive_height_bicollar (r : HeightSplitting) (c : HeightRange) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand r.boundaryOrientation)
      r.orientation (r.cutAt c).gluing.tube :=
  Manifold.Orientation.positive_run (r.cutAt c).toClosedCut (r.cutAt c).west

lemma positive_strip (r : HeightSplitting) (v : HeightRange) (y : boundary.X) :
    Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.withReal
        r.boundaryOrientation) r.orientation (fun p => parametrize (p.2, p.1)) (y, v.val) := by
  let g : Band → ℝ := fun t => 10*t.val + v.val
  have pg :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand
          r.boundaryOrientation) (Manifold.Orientation.withReal r.boundaryOrientation)
        (Prod.map id g) := by
    rw [Manifold.Orientation.withBand_eq, Manifold.Orientation.withReal_eq]
    exact (Manifold.Orientation.PreservesOrientation.identity _).prod
      (Manifold.Orientation.positive_band_val.comp (Manifold.Collars.IncreasingDiffeo.affine 10 v.val (by norm_num)).positive)
  have e : g 0 = v.val := by change 10 * (0:ℝ) + _ = _; ring
  have n : ∀ᶠ p : boundary.X × Band in 𝓝 (y, 0), g p.2 ∈ Ioo (-2 : ℝ) 2 :=
    (show ContinuousAt (fun p => g p.2) (y, 0) from
      pg.regular.contMDiff.continuous.snd.continuousAt)
      (isOpen_Ioo.mem_nhds (show g 0 ∈ _ from e.symm ▸ v.prop))
  rw [← e]
  apply (pg.pointwise (y, 0)).of_comp_right
  apply ((positive_height_bicollar r v).pointwise _).germ
  filter_upwards [n] with ⟨x, t⟩ h
  have z := (r.cutAt v).collar_eq ⟨g t, h⟩ x
  have eq : shift v ⟨g t, h⟩ = t :=
    Subtype.ext (by change (10*t.val + v.val - v.val)/10 = t.val; ring)
  rwa [eq] at z

end HeightCuts
end Decomposition

end

end OAI.Geometry.ExoticSphere

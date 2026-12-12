import OAI.Geometry.ExoticSphere.Decomposition.SeamOrientations
import OAI.Geometry.ExoticSphere.VertexTruncation
import OAI.Geometry.Manifold.Surface.PantsCharts

/-!
The chart across a cable filling agrees with the unfilled piece on the collar and extends the circle
action to the solid torus.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Seams

open Decomposition Manifold.Gluing Manifold.Surface Manifold.Cutting Manifold.TorusGluing
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice
open Set Function Filter _root_.Topology

namespace FillingChart
open Lattice.SolidTorus
open scoped ComplexConjugate

def radius (d : ℝ) := Real.exp (CollarWidth.thickness.width * (d-1))

lemma radius_pos (d) : 0 < radius d := Real.exp_pos _

lemma radius_mono : StrictMono radius := by
  intro x y h
  exact Real.exp_lt_exp.mpr <| mul_lt_mul_of_pos_left (by linarith) CollarWidth.thickness.positive

lemma radius_one : radius 1 = 1 := by simp [radius]

lemma radius_lt {d} (h : d < 1) : radius d < 1 := (radius_mono h).trans_eq radius_one

lemma radius_mul (d) : radius d = radius 0 * Real.exp (CollarWidth.thickness.width * d) := by
  unfold radius
  rw [← Real.exp_add]
  congr 1
  ring

lemma radius_deriv (x) : 0 < deriv radius x := by
  unfold radius
  rw [((((hasDerivAt_id' x).sub_const 1).const_mul CollarWidth.thickness.width).exp).deriv]
  have := CollarWidth.thickness.positive
  positivity

lemma radius_positive :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation radius :=
  Manifold.Orientation.positive_real (by unfold radius; fun_prop) radius_deriv

/-- Scaling and conjugation of closed disk. -/
def conjugateScale (z : ℂ) := radius 0 • conj z

lemma conjugateScale_inj : Injective conjugateScale := by
  intro z w h
  have e := smul_right_injective ℂ (radius_pos 0).ne' h
  simpa using congrArg (conj : ℂ → ℂ) e

lemma conjugateScale_onto : Surjective conjugateScale := by
  intro z
  refine ⟨conj ((radius 0)⁻¹ • z), ?_⟩
  rw [conjugateScale, starRingEnd_self_apply, smul_inv_smul₀ (radius_pos 0).ne']

lemma conjugateScale_norm (z) : ‖conjugateScale z‖ = radius 0 * ‖z‖ := by
  simp [conjugateScale, abs_of_pos (radius_pos 0)]

lemma conjugateScale_negative :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
      Manifold.Orientation.complexOrientation.neg conjugateScale := by
  apply Manifold.Orientation.negative_complex_conj.comp
  exact (Manifold.Orientation.positive_complex_mul (a := (radius 0 : ℂ))
      (by exact_mod_cast (radius_pos 0).ne')).neg

def discMap (z : closedUnitDisk) : VertexCharge.orientedOpenDisk.X :=
  ⟨conjugateScale z, by
    change ‖conjugateScale z‖ < 1
    rw [conjugateScale_norm]
    exact (mul_le_of_le_one_right (radius_pos 0).le
      ((mem_closedUnitDisk _).mp z.property)).trans_lt (radius_lt zero_lt_one)⟩

def capModel (x : SolidTorus.Space) : VertexCharge.diskBundle.X := (x.1, discMap x.2)

lemma capModel_inj : Injective capModel :=
  injective_id.prodMap (fun _ _ e => Subtype.ext (conjugateScale_inj (congrArg Subtype.val e)))

lemma capModel_range (p : VertexCharge.diskBundle.X) (hp : ‖p.2.val‖ ≤ radius 0) :
    p ∈ range capModel := by
  obtain ⟨z, hz⟩ := conjugateScale_onto p.2.val
  rw [← hz, conjugateScale_norm] at hp
  refine ⟨(p.1, ⟨z, (mem_closedUnitDisk z).mpr ?_⟩), Prod.ext rfl (Subtype.ext hz)⟩
  exact (mul_le_mul_iff_right₀ (radius_pos 0)).mp (by rwa [mul_one])

lemma capModel_lt (x : SolidTorus.Space) : ‖(capModel x).2.val‖ < radius 0 ↔
    x ∈ range solid.inner.f := by
  change ‖conjugateScale _‖ < _ ↔ _
  rw [conjugateScale_norm, mul_lt_iff_lt_one_right (radius_pos 0), solid.mem_inner_iff]
  constructor
  · rintro h ⟨a, rfl⟩
    rw [show (solid.collar.boundary a).2.val = a.2 from CollarWidth.thickness.foot_body a.2,
        Circle.norm_coe] at h
    exact lt_irrefl _ h
  intro h
  apply lt_of_le_of_ne ((mem_closedUnitDisk _).mp x.2.property)
  intro e
  let m : Circle := ⟨x.2.val, mem_sphere_zero_iff_norm.mpr e⟩
  exact h ⟨(x.1, m), Prod.ext rfl (Subtype.ext (CollarWidth.thickness.foot_body m))⟩

abbrev capInterior : Manifold.Collars.OrientedManifold 3 where
  toOpenManifold := solid.inner.domain
  orientation := solidTorusOrientation.neg
  hausdorff := solid.inner.open_emb.isEmbedding.t2Space
  secondCountable := solid.inner.open_emb.isEmbedding.secondCountableTopology

def modelInterior : Manifold.Collars.OrientedEmbedding capInterior VertexCharge.diskBundle where
  f := capModel ∘ solid.inner.f
  inj := capModel_inj.comp solid.inner.open_emb.injective
  preservesOrientation := by
    have h :
        Manifold.Orientation.PreservesOrientation (Manifold.Orientation.Surface.discOrientation
            CollarWidth.thickness) VertexCharge.orientedOpenDisk.orientation.neg (discMap ∘
            CollarWidth.thickness.collaredDisk.inner.f) :=
      VertexCharge.positive_disk.neg.of_comp_left Subtype.val_injective
        ((Manifold.Orientation.Surface.positive_disc CollarWidth.thickness).comp conjugateScale_negative)
    have k :=
      (Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.circleOrientation).prod h
    rw [Manifold.Orientation.rightFirst_neg_right] at k
    change Manifold.Orientation.PreservesOrientation solidTorusOrientation.neg _ _
    rw [solidTorusOrientation, Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_yes _
        (by decide)]
    exact k.negL

lemma modelInterior_range (p : VertexCharge.diskBundle.X) :
    p ∈ range modelInterior.f ↔ ‖p.2.val‖ < radius 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (capModel_lt _).mpr ⟨x, rfl⟩
  intro hp
  obtain ⟨x, rfl⟩ := capModel_range p hp.le
  obtain ⟨x, rfl⟩ := (capModel_lt x).mp hp
  exact ⟨x, rfl⟩

def annularCoord (p : VertexCharge.AnnulusBand) : VertexCharge.orientedOpenDisk.X :=
  ⟨radius p.2.val • (↑(p.1⁻¹) : ℂ), by
    change ‖radius p.2.val • (↑(p.1⁻¹) : ℂ)‖ < 1
    simpa [abs_of_pos (radius_pos _)] using radius_lt p.2.property.2⟩

lemma annularCoord_norm (p : VertexCharge.AnnulusBand) :
    ‖(annularCoord p).val‖ = radius p.2.val := by
  simp [annularCoord, abs_of_pos (radius_pos _)]

lemma annularCoord_eq :
    Subtype.val ∘ annularCoord = conjugateScale ∘ CollarWidth.thickness.outward := by
  funext p
  change radius p.2.val • (↑(p.1⁻¹) : ℂ) =
    conjugateScale (Real.exp (CollarWidth.thickness.width * p.2.val) • (p.1 : ℂ))
  rw [conjugateScale, radius_mul p.2.val, Circle.coe_inv_eq_conj, mul_smul]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]

lemma annularCoord_inj : Injective annularCoord := by
  intro p q h
  have e : (Subtype.val ∘ annularCoord) p = (Subtype.val ∘ annularCoord) q := congrArg Subtype.val h
  rw [annularCoord_eq] at e
  exact CollarWidth.thickness.injective_outward (conjugateScale_inj e)

lemma annularCoord_neg :
    Manifold.Orientation.PreservesOrientation VertexCharge.oriAnnulusBand
      VertexCharge.orientedOpenDisk.orientation.neg annularCoord := by
  apply VertexCharge.positive_disk.neg.of_comp_left Subtype.val_injective
  rw [annularCoord_eq]
  exact (Manifold.Orientation.Surface.positive_slab CollarWidth.thickness).comp
    conjugateScale_negative

def modelCollar :
    Manifold.Collars.OrientedEmbedding VertexCharge.torusBandModel.neg VertexCharge.diskBundle where
  f := VertexCharge.productChart annularCoord
  inj := by
    rintro ⟨⟨a, m⟩, w⟩ ⟨⟨b, n⟩, u⟩ e
    obtain ⟨rfl, h⟩ := Prod.mk.inj e
    cases annularCoord_inj h
    rfl
  preservesOrientation := by
    have p :=
      (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
          Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation).comp
      ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod annularCoord_neg)
    rw [Manifold.Orientation.rightFirst_neg_right] at p
    exact p.negL

lemma modelCollar_norm (z : VertexCharge.TorusBand) : ‖(modelCollar.f z).2.val‖ = radius z.2.val :=
  annularCoord_norm _

lemma capModel_cap_bicollar (a : Angles) (t : Half) :
    capModel (solid.collar.map (a, t)) = modelCollar.f (a, Band.neg t) :=
  Prod.ext rfl (Subtype.ext (congrFun annularCoord_eq (a.2, Band.neg t)).symm)

lemma capModel_cover (p : VertexCharge.diskBundle.X) :
    p ∈ range modelInterior.f ∨ p ∈ range modelCollar.f := by
  rw [modelInterior_range]
  rcases lt_or_ge ‖p.2.val‖ (radius 0) with h|h
  · exact .inl h
  right
  have hn : p.2 ≠ VertexCharge.diskCenter := by
    intro hp
    rw [hp, show VertexCharge.diskCenter.val = 0 from rfl, norm_zero] at h
    exact (radius_pos 0).not_ge h
  obtain ⟨⟨_, hi⟩, θ, hθ⟩ := VertexCharge.radial hn
  obtain ⟨d, hd, e⟩ := intermediate_value_Ioo
    (by norm_num : (-1 : ℝ) ≤ 1) (f := radius) (by unfold radius; fun_prop)
    ⟨(radius_mono (by norm_num : (-1 : ℝ) < 0)).trans_le h, radius_one.symm ▸ hi⟩
  refine ⟨((p.1, θ⁻¹), ⟨d, hd⟩), Prod.ext rfl (Subtype.ext ?_)⟩
  change radius d • (↑(θ⁻¹⁻¹) : ℂ) = p.2.val
  rw [e, inv_inv]
  exact hθ.symm

abbrev cableInterior (b : Bool) := (VertexCharge.piece decomposition (cableVertex b)).inside

variable (b : Bool)

def capEmbedding : Manifold.Collars.OrientedEmbedding capInterior (cableInterior b) :=
  ⟨(fill b).cap.inside, (positive_cap b).neg, (fill b).cap.inj⟩

def collarEmbedding :
    Manifold.Collars.OrientedEmbedding VertexCharge.torusBandModel.neg (cableInterior b) where
  f := (fill b).bicollar
  preservesOrientation := by
    have h := (positive_fillingCollar b).neg
    change Manifold.Orientation.PreservesOrientation VertexCharge.oriTorusBand.neg _ _
    rw [VertexCharge.oriTorusBand, VertexCharge.tail_angles,
        Manifold.Orientation.rightFirst_neg_left]
    exact h
  inj := (fill b).emb_bicollar.injective

abbrev includeInterior (b : Bool) := (vertexPiece (cableVertex b)).body.inner.f

lemma base_avoids_cap (x) :
    includeInterior b ((fill b).base.inside x) ∉ range (fill b).cap.point := by
  rintro ⟨y, e⟩
  obtain ⟨t, ht, -⟩ := ((fill b).weld ..).mp
    (((fill b).base.formula x).symm.trans e.symm)
  exact (baseBody (cableVertex b)).inner_not_boundary _ ⟨_, ht⟩

lemma cap_avoids_base (x) :
    includeInterior b ((fill b).cap.inside x) ∉ range (fill b).base.point := by
  rintro ⟨y, e⟩
  obtain ⟨t, -, ht⟩ := ((fill b).weld ..).mp
    (e.trans ((fill b).cap.formula x))
  exact solid.inner_not_boundary _ ⟨_, ht⟩

lemma charts_agree :
    Manifold.Collars.CompatibleOverlap modelInterior modelCollar (capEmbedding b)
      (collarEmbedding b) := by
  refine ⟨capModel_cover, ?_⟩
  rintro x ⟨a, w⟩
  rcases lt_or_ge w.val 0 with h|h
  · let t : OpenUnit := ⟨-w.val, by constructor <;> linarith [w.property.1]⟩
    rw [show w = Band.neg (toHalf t) from Subtype.ext (neg_neg _).symm]
    apply Manifold.Collars.CompatibleOverlap.iff_of_pair (z := solid.innerCollar (a, t))
    · change capModel (solid.inner.f (solid.innerCollar _)) = _
      rw [solid.map_innerCollar]
      exact capModel_cap_bicollar ..
    · exact ((fill b).bicollar_under ..).symm
  apply Manifold.Collars.CompatibleOverlap.iff_of_neither
  · rw [modelInterior_range, modelCollar_norm]
    exact (radius_mono.monotone h).not_gt
  rintro ⟨x, e⟩
  let t : Half := ⟨w.val, h, w.property.2⟩
  exact cap_avoids_base b x ⟨_, ((congrArg (includeInterior b) e).trans
    ((fill b).base_bicollar a t)).symm⟩

/-- Tube reaching through cap and entire raw cone collar. -/
def chart : Manifold.Collars.OrientedEmbedding VertexCharge.diskBundle (cableInterior b) :=
  (charts_agree b).place

lemma chart_bicollar (z : VertexCharge.TorusBand) :
    (chart b).f (modelCollar.f z) = (fill b).bicollar z :=
  (charts_agree b).right z

lemma chart_cap (x : SolidTorus.Space) :
    includeInterior b ((chart b).f (capModel x)) = (fill b).cap.point x := by
  rcases solid.inner_or_boundary x with ⟨x,rfl⟩|⟨a,rfl⟩
  · exact (congrArg (includeInterior b) ((charts_agree b).left x)).trans ((fill b).cap.formula x)
  change includeInterior b ((chart b).f (capModel (solid.collar.map (a, 0)))) = _
  rw [capModel_cap_bicollar, chart_bicollar]
  exact (fill b).cap_bicollar a 0

lemma chart_unfilled (p : VertexCharge.diskBundle.X) (hp : ‖p.2.val‖ ≤ radius 0) :
    (chart b).f p ∉ range (fill b).base.inside := by
  obtain ⟨x, rfl⟩ := capModel_range p hp
  rintro ⟨y, e⟩
  exact base_avoids_cap b y ⟨x, by rw [e, chart_cap]⟩

lemma capModel_fill_cover (y : (cableInterior b).X) :
    y ∈ range (fill b).base.inside ∨ y ∈ range ((chart b).f ∘ capModel) := by
  have inj := (vertexPiece (cableVertex b)).body.inner.open_emb.injective
  rcases (fill b).cover (includeInterior b y) with ⟨p,e⟩ | ⟨p,e⟩
  · rcases (baseBody (cableVertex b)).inner_or_boundary p with ⟨p,rfl⟩ | ⟨a,rfl⟩
    · exact .inl ⟨p, inj (((fill b).base.formula p).trans e)⟩
    obtain ⟨j, z, rfl⟩ := (twistedCharts (cableVertex b)).chart_cover a
    rcases holes (cableVertex b) j with ⟨d,rfl⟩|⟨b',h,rfl⟩
    · exfalso
      apply (vertexPiece (cableVertex b)).body.inner_not_boundary y
      have r := boundaryCharts_collar (cableVertex b) d z 0
      rw [raw_fill] at r
      exact ⟨_, r.trans e⟩
    obtain rfl : b' = b := cableVertex_inj h
    have : (twistedCharts (cableVertex b')).chart (filledLeg b') z ∈ range (filledLeg_map b') := by
      obtain ⟨u, hu⟩ := fillingMatrix.diffeomorph.surjective
        ((TorusMatrix.shear (twistNumbers (cableVertex b') (filledLeg b'))).act z)
      exact ⟨u, congrArg ((CircleProduct.parametrization 3).chart (filledLeg b')) hu⟩
    obtain ⟨t, ht⟩ := this
    rw [← ht] at e
    exact .inr ⟨solid.collar.boundary t, inj ((chart_cap b' _).trans
      ((((fill b').weld ..).mpr ⟨t, rfl, rfl⟩).symm.trans e))⟩
  · exact .inr ⟨p, inj ((chart_cap b p).trans e)⟩

lemma chart_cover (y : (cableInterior b).X) :
    y ∈ range (fill b).base.inside ∨ y ∈ range (chart b).f :=
  (capModel_fill_cover b y).imp_right (fun h => range_comp_subset_range _ _ h)

lemma chart_neck (a m : Circle) (d : OpenUnit) (z : VertexCharge.orientedOpenDisk.X)
    (hz : z.val = radius d.val • (m : ℂ)) :
    (chart b).f (a, z) = (fill b).base.inside
      ((baseBody (cableVertex b)).innerCollar
        ((CircleProduct.parametrization 3).chart (filledLeg b) (m⁻¹,(a*m^2)⁻¹),d)) := by
  have e : (a, z) = modelCollar.f ((a, m⁻¹), posBand d) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change z.val = radius d.val • (↑(m⁻¹⁻¹) : ℂ)
    rw [inv_inv, hz]
  rw [e, chart_bicollar]
  have h := (fill b).bicollar_upper (a, m⁻¹) d
  have k : fillingMatrix.act (a, m⁻¹) = (m⁻¹, (a*m^2)⁻¹) := by
    simp [TorusMatrix.act, fillingMatrix]
    exact mul_comm ..
  rw [← k]
  exact h

end FillingChart
end Decomposition.Seams

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Seams

open Decomposition Manifold.Gluing Manifold.Surface Manifold.Cutting Manifold.TorusGluing
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice
open Set Function Filter _root_.Topology

open FillingChart

lemma cableVertex_iff : ∀ i, VertexCharge.cable i = true ↔ ∃ b, i = cableVertex b := by decide

lemma isPantsVertex : ∀ i, VertexCharge.cable i = false ↔ (i ≠ 6 ∧ i ≠ 7) := by decide

lemma isCableVertex : ∀ b, VertexCharge.cable (cableVertex b) = true := by decide

def legLabels (i : Seam) : Fin 3 ≃ VertexCharge.Label where
  toFun :=
    if i = 6 then ![some 0, none, some 1]
    else if i = 7 then ![none, some 0, some 1]
    else ![some 0, some 1, none]
  invFun :=
    if i = 6 then fun j => j.elim 1 ![0, 2]
    else if i = 7 then fun j => j.elim 0 ![1, 2]
    else fun j => j.elim 2 ![0, 1]
  left_inv := by revert i; unfold LeftInverse; decide
  right_inv := by revert i; unfold RightInverse LeftInverse; decide

lemma legLabels_filledLeg : ∀ b, legLabels (cableVertex b) (filledLeg b) = none := by decide

def labelIndex (j : VertexCharge.Label) := j.elim 2 Fin.val

lemma labelIndex_spec :
    ∀ i (j : VertexCharge.Free (VertexCharge.cable i)), labelIndex j.val <
      (Seams.incidentSlots i).length :=
  by decide

lemma mark_legIndex :
    ∀ i d, legLabels i (boundaryIndex i d) = none → VertexCharge.cable i = false := by
  decide

def routes (i : Seam) : IncidentSlots i ≃ VertexCharge.Free (VertexCharge.cable i) where
  toFun d := ⟨_, mark_legIndex i d⟩
  invFun j := (legIndex i).symm ⟨_, labelIndex_spec i j⟩
  left_inv := by revert i; unfold LeftInverse; decide
  right_inv := by revert i; unfold RightInverse LeftInverse; decide

variable (i : Seam)

/-- Page to actual orbit pants with reversed sign. -/
def pantsParam :
    Manifold.Collars.OrientedEmbedding (Pages.PlanarCurves.page 2) (PantsCharts.pantsInterior
        (pants i)).neg :=
  (PantsCharts.punctureCharts_neg (by decide) _ (smooth_pants i) (legLabels i)).choose

lemma pantsParam_surj : Surjective (pantsParam i).f :=
  (PantsCharts.punctureCharts_neg (by decide) _ (smooth_pants i) (legLabels i)).choose_spec.1

lemma pantsParam_boundaryCharts (j : Fin 3) (y : Circle) (d : OpenUnit) :
    (pantsParam i).f (Pages.PlanarCurves.cuff (legLabels i j) (y, d.val)) =
      (pants i).collaredSurface.innerCollar ((j, y⁻¹), d) :=
  (PantsCharts.punctureCharts_neg (by decide) _ (smooth_pants i) (legLabels i)).choose_spec.2 ..

abbrev vertexInterior := (VertexCharge.piece decomposition i).inside

def unfilledEmbedding :
    Manifold.Collars.OrientedEmbedding VertexCharge.pantsBundle (vertexInterior i) where
  f := (unfilledPart i).inside ∘ Prod.map id (pantsParam i).f
  inj := (unfilledPart i).inj.comp (injective_id.prodMap (pantsParam i).inj)
  preservesOrientation := by
    have h :=
      (Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.circleOrientation).prod (pantsParam i).preservesOrientation
    change Manifold.Orientation.PreservesOrientation _ (Manifold.Orientation.rightFirst _
        (Manifold.Orientation.Surface.puncturedSphereOrientation _).neg) _ at h
    rw [Manifold.Orientation.rightFirst_neg_right] at h
    have k := (positive_unfilledPart i).neg
    rw [bundleOrientation, Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_yes _
        (by decide)] at k
    exact h.comp k

lemma unfilledEmbedding_range : range (unfilledEmbedding i).f = range (unfilledPart i).inside :=
  (surjective_id.prodMap (pantsParam_surj i)).range_comp _

lemma unfilledEmbedding_pants (j : Fin 3) (x y : Circle) (d : OpenUnit) :
    (unfilledEmbedding i).f (x, Pages.PlanarCurves.cuff (legLabels i j) (y, d.val)) =
      (unfilledPart i).inside ((baseBody i).innerCollar ((CircleProduct.parametrization 3).chart j
            (x, y⁻¹), d)) := by
  change (unfilledPart i).inside (x, (pantsParam i).f _) = _
  rw [pantsParam_boundaryCharts]
  congr 1
  exact congrFun (Manifold.Orientation.Products.productBody_rise (A := smoothCircle)
      (Manifold.Orientation.Surface.puncturedSphereBody (pants i))).symm ((x, (j, y⁻¹)), d)

lemma unfilledEmbedding_boundaryCharts (j : IncidentSlots i) (x y : Circle) (d : OpenUnit) :
    (vertexPiece i).body.innerCollar ((boundaryCharts i).chart j (x, y), d) =
      (unfilledEmbedding i).f (x*y^twistNumbers i (boundaryIndex i j),
        Pages.PlanarCurves.cuff (routes i j).val (y⁻¹,d.val)) := by
  rw [boundaryCharts_collar_rise, show (routes i j).val = legLabels i (boundaryIndex i j) from rfl,
    unfilledEmbedding_pants, inv_inv]
  change (unfilledPart i).inside ((baseBody i).innerCollar ((CircleProduct.parametrization 3).chart
        (boundaryIndex i j)
    ((TorusMatrix.shear (twistNumbers i (boundaryIndex i j))).act (x, y)), d)) = _
  rw [TorusMatrix.shear_act]

namespace FillingChart

open Skein.FramedFamily
open scoped ContDiff

private lemma trim_exists :
    ∃ q : Pages.PlanarCurves.EndProfile, ∀ x ∈ Icc (0 : ℝ) 1, q x = radius x / 4 := by
  obtain ⟨p, hp⟩ := Manifold.Collars.IncreasingDiffeo.extend_interval (by norm_num : (0 : ℝ) ≤ 1)
    (fun x _ => LocalDiffeoAt.smoothAt (radius_positive.pointwise x).regular)
    (fun x _ => radius_deriv x)
  let f := p.trans (.affine (1/4) 0 (by norm_num))
  have h (x) (hx : x ∈ Icc (0 : ℝ) 1) : f x = radius x / 4 := by
    change 1/4 * p x + 0 = _
    rw [(hp x hx).eq_of_nhds]
    ring
  obtain ⟨q, L, R⟩ := f.splice' .refl (by norm_num : (1 : ℝ) < 4)
    (by change f 1 < 4; rw [h 1 ⟨zero_le_one, le_rfl⟩, radius_one]; norm_num)
  have eq (x) (hx : x ∈ Icc (0 : ℝ) 1) := (L x hx.2).trans (h x hx)
  exact ⟨⟨q, by rw [eq 0 ⟨le_rfl, zero_le_one⟩]; linarith [radius_pos 0], R⟩, eq⟩

def trimProfile : Pages.PlanarCurves.EndProfile := trim_exists.choose

lemma trimProfile_eq {x} (hx : x ∈ Icc (0 : ℝ) 1) : trimProfile x = radius x / 4 :=
  trim_exists.choose_spec x hx

lemma trimProfile_depth (d : OpenUnit) : 4 * trimProfile d.val = radius d.val := by
  rw [trimProfile_eq ⟨d.property.1.le, d.property.2.le⟩]
  ring

def fillingModel (b : Bool) : VertexCharge.TruncatedVertex (vertexInterior (cableVertex b)) where
  pantsEmbedding := unfilledEmbedding (cableVertex b)
  tube := chart b
  cover y := by rw [unfilledEmbedding_range,raw_fill]; exact chart_cover b y
  q := trimProfile
  endpt := by rw [trimProfile_eq ⟨zero_le_one,le_rfl⟩,radius_one]
  tube_core_avoids_pants p hp := by
    rw [unfilledEmbedding_range, raw_fill]
    rw [trimProfile_eq ⟨le_rfl, zero_le_one⟩] at hp
    exact chart_unfilled b p (by linarith)
  neck a m d z hz := by
    rw [← legLabels_filledLeg b, unfilledEmbedding_pants, raw_fill]
    exact chart_neck b a m d z (by rwa [← trimProfile_depth d])

end FillingChart

def endProfiles : Pages.PlanarCurves.EndProfiles 2 :=
  if VertexCharge.cable i then VertexCharge.boundaryDepth trimProfile else fun _ => .id

def pantsReparam := (endProfiles i).place (by decide)

lemma pantsReparam_bulk (h : VertexCharge.cable i = false) (p) :
    (pantsReparam i).f p = p := by
  rw [pantsReparam, endProfiles, h]
  exact Pages.PlanarCurves.EndProfiles.place_id ..

lemma endProfiles_legIndex (j : VertexCharge.Free (VertexCharge.cable i)) :
    endProfiles i j.val = .id := by
  unfold endProfiles
  split
  next h =>
    rcases j with ⟨_|_,hj⟩
    · rw [hj rfl] at h
      contradiction
    rfl
  rfl

lemma pantsReparam_legIndex (j : VertexCharge.Free (VertexCharge.cable i)) (y : Circle) {d : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 8) :
    (pantsReparam i).f (Pages.PlanarCurves.cuff j.val (y, d)) = Pages.PlanarCurves.cuff j.val
      (y, d) := by
  rw [pantsReparam, Pages.PlanarCurves.EndProfiles.place_cuff _ _ _ _ hd, endProfiles_legIndex]
  rfl

private def productModel (h : VertexCharge.cable i = false) :
    VertexCharge.VertexModel (vertexInterior i) (VertexCharge.cable i) where
  base := unfilledEmbedding i
  tube k := False.elim (Bool.false_ne_true (h.symm.trans k))
  bypass k := False.elim (Bool.false_ne_true (h.symm.trans k))
  overlap k := False.elim (Bool.false_ne_true (h.symm.trans k))
  cover y := .inl (by
    rw [unfilledEmbedding_range]
    exact (raw_all i ((isPantsVertex i).mp h)).2 y)

private def fiberModel :
    (i : Seam) → VertexCharge.VertexModel (vertexInterior i) (VertexCharge.cable i)
  | 0 => productModel 0 rfl
  | 1 => productModel 1 rfl
  | 2 => productModel 2 rfl
  | 3 => productModel 3 rfl
  | 4 => productModel 4 rfl
  | 5 => productModel 5 rfl
  | 6 => (fillingModel false).vertexModel _ rfl
  | 7 => (fillingModel true).vertexModel _ rfl

private lemma fiberModel_isCableVertex (b) :
    fiberModel (cableVertex b) = (fillingModel b).vertexModel _ (isCableVertex b) := by cases b <;> rfl

private lemma fiberModel_unfilledEmbedding (x q) :
    (fiberModel i).base.f (x, (pantsReparam i).f q) = (unfilledEmbedding i).f (x, q) := by
  rcases (show VertexCharge.cable i = false ∨ VertexCharge.cable i = true by simp) with h|h
  · rw [pantsReparam_bulk i h]
    fin_cases i <;> first | rfl | contradiction
  obtain ⟨b, rfl⟩ := (cableVertex_iff i).mp h
  rw [fiberModel_isCableVertex, pantsReparam, endProfiles, ite_eq_left (isCableVertex b)]
  exact (fillingModel b).base_pantsEmbedding (x, q)

/-- Two-chart presentation of each open vertex interior, Y sign. -/
def vertexModel : VertexCharge.SeamModel decomposition i where
  toVertexModel := fiberModel i
  freeBoundaries := routes i
  height j := twistNumbers i (boundaryIndex i j)
  cuff j x y d := by
    change (vertexPiece i).body.innerCollar ((boundaryCharts i).chart j (x, y), d) = _
    rw [unfilledEmbedding_boundaryCharts, ← fiberModel_unfilledEmbedding,
        pantsReparam_legIndex i _ _
      ⟨d.property.1,d.property.2.le.trans (by norm_num)⟩]

lemma vertexModel_unfilledEmbedding (x q) :
    (vertexModel i).base.f (x, (pantsReparam i).f q) = (unfilledEmbedding i).f (x, q) :=
  fiberModel_unfilledEmbedding ..

lemma vertexModel_tube (b) :
    (vertexModel (cableVertex b)).tube (isCableVertex b) = FillingChart.chart b := by
  cases b <;> rfl

end Decomposition.Seams

end

end OAI.Geometry.ExoticSphere

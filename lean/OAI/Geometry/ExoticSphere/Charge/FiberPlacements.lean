import OAI.Geometry.ExoticSphere.VertexCharge.SlotBasis
import OAI.Geometry.ExoticSphere.VertexTruncation
import OAI.Geometry.Skein.SolidTorus.OrientedCores

/-!
Collar and fiber placements in the pants product and the attached solid torus give the two parts of
the discriminant calculation.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.VerticalFiber
open Decomposition Skein.TorusSlopes
  Skein.EnhancedSewing Holonomy SlotActions
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}

abbrev pantsProductChart : ProductChart :=
  ⟨Pages.PlanarCurves.page 2, VertexCharge.pantsBundle.withoutBoundary, .refl _, surjective_id⟩

structure RadialInterval where
  lower : ℝ
  upper : ℝ
  bounds_valid : 0 ≤ lower ∧ lower < upper ∧ upper ≤ 8

namespace RadialInterval

variable (g : RadialInterval)

def level (w : Band) := g.lower + (g.upper - g.lower) * Skein.SolidTorus.level w

lemma bounds (w) : g.level w ∈ Ioo g.lower g.upper := by
  unfold level
  have d : 0 < g.upper - g.lower := sub_pos.mpr g.bounds_valid.2.1
  exact ⟨by linarith [mul_pos d (Skein.SolidTorus.level_pos w)],
    by linarith [mul_lt_of_lt_one_right d (Skein.SolidTorus.level_lt w)]⟩

lemma range₈ (w : Band) : g.level w ∈ Ioc 0 8 :=
  ⟨g.bounds_valid.1.trans_lt (g.bounds w).1, (g.bounds w).2.le.trans g.bounds_valid.2.2⟩

lemma strict : StrictMono g.level :=
  fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_left (Skein.SolidTorus.level_strict h) (sub_pos.mpr g.bounds_valid.2.1)) _

def annularEmbedding (j : VertexCharge.Label) :
    Manifold.Collars.OrientedEmbedding AnnularWords.models.annulus (Pages.PlanarCurves.page 2) where
  f q := Pages.PlanarCurves.cuff j (q.1, g.level q.2)
  preservesOrientation := by
    have s :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
          Manifold.Orientation.realOrientation g.level :=
      Skein.SolidTorus.level_positive.comp (Manifold.Orientation.positive_real (f := fun w => g.lower + (g.upper - g.lower) * w)
        (by fun_prop) (by
          intro x
          rw [(((hasDerivAt_id' x).const_mul _).const_add _).deriv, mul_one]
          exact sub_pos.mpr g.bounds_valid.2.1))
    rw [AnnularWords.models.annulus_dir]
    exact Manifold.Orientation.positive_of
      fun p => (((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.circleOrientation).prod s).pointwise p).comp
      (Pages.PlanarCurves.positiveAt_cuff (by decide) _ (g.range₈ _))
  inj p q e :=
    have r := Prod.mk.inj (Pages.PlanarCurves.cuff_inj (by decide) (g.range₈ _) (g.range₈ _) e).2
    Prod.ext r.1 (g.strict.injective r.2)

end RadialInterval

structure CuffRegion where
  label : VertexCharge.Label
  shear : ℤ
  interval : RadialInterval

namespace CuffRegion
variable (p : CuffRegion)

def coordinateTurn : TorusMatrix := ⟨1, p.shear, 0, -1, by simp⟩

def level (w) := p.interval.level (signedHeight p.coordinateTurn w)

lemma coordinateTurn_negates (w) : (signedHeight p.coordinateTurn w).val = -w.val := by
  rw [signedHeight_val]
  simp [coordinateTurn, TorusMatrix.det]

lemma level_mem (w) : p.level w ∈ Ioo p.interval.lower p.interval.upper :=
  p.interval.bounds _

lemma reach (w) : p.level w ∈ Ioc 0 8 := p.interval.range₈ _

def slide : Manifold.Collars.OrientedEmbedding thickenedTorus VertexCharge.pantsBundle :=
  (turn p.coordinateTurn).comp (VertexCharge.collarBundle (p.interval.annularEmbedding p.label))

lemma slide_apply (x y : Circle) (w) :
    p.slide.f ((x, y), w) =
      (x*y^p.shear, Pages.PlanarCurves.cuff p.label (y⁻¹, p.level w)) := by
  change (VertexCharge.collarBundle _).f ((turn p.coordinateTurn).f _) = _
  rw [turn_apply, show p.coordinateTurn.act (x, y) = (x*y^p.shear,
        y⁻¹) by simp [coordinateTurn, TorusMatrix.act]]
  rfl

def run : DirectEmbedding torus pantsProductChart where
  flip := false
  base q := Pages.PlanarCurves.cuff p.label (q.1⁻¹, p.level q.2)
  place := torus.chart.comp p.slide
  base_eq x q := by
    change (p.slide.f ((x, q.1), q.2)).2 = _
    rw [slide_apply]
  equivariant x z q := by
    change (p.slide.f ((x*z, q.1), q.2)).1 = x * (p.slide.f ((z, q.1), q.2)).1
    rw [slide_apply, slide_apply]
    exact mul_assoc ..
  direct := rfl

lemma placement_eq_slide : p.run.toCylinderPlacement = p.slide := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext z
  obtain ⟨z, rfl⟩ := torus.surjective z
  rw [DirectEmbedding.toCylinderPlacement, into_frame]
  rfl

lemma regs {s : OrderedSlopes} (z : VertexCharge.vertical s) :
    ∃ R : VertexCharge.DirectedPoints (Pages.PlanarCurves.page 2),
      s.link.place p.run.toCylinderPlacement = R.ribbon ∧ R.card = s.framedSlopes.length := by
  rw [placement_eq_slide]
  apply VertexCharge.collarBundle_directedPoints
  have e : Collar.transform p.coordinateTurn firstSlope = firstSlope := by simp [coordinateTurn,Collar.transform,firstSlope]
  intro a ha
  rcases z a ha with u|u
  · left; rw [u, e]
  · right; rw [u, move_neg, e]

lemma disjoint_of_separated {p q : CuffRegion} (h : p.label = q.label → q.interval.upper ≤
      p.interval.lower) :
    Disjoint (range p.run.base) (range q.run.base) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  have z := Pages.PlanarCurves.cuff_inj (by decide) (p.reach x.2) (q.reach y.2) e.symm
  exact ((h z.1).trans_lt (p.level_mem x.2).1).not_ge
    ((Prod.mk.inj z.2).2.le.trans (q.level_mem y.2).2.le)

end CuffRegion

def cableSleeve : CuffRegion :=
  ⟨none, 0, 3/16, 1/4, by norm_num⟩

def productSleeve : CuffRegion :=
  ⟨none, 0, 2, 3, by norm_num⟩

def sleeve (i : Seam) : CuffRegion := if VertexCharge.cable i then cableSleeve else productSleeve

def innerCuff : CuffRegion :=
  ⟨none, 0, 3/32, 1/8, by norm_num⟩

variable (T : VertexCharge.SeamModel P i)

def freeCuff (d : IncidentSlots i) : CuffRegion :=
  ⟨(T.freeBoundaries d).val, T.height d, 0, 1/2, by norm_num⟩

def legRegion (j : VertexCharge.Label) : CuffRegion :=
  if hj : j = none → VertexCharge.cable i = false then freeCuff T (T.freeBoundaries.symm ⟨j, hj⟩)
  else innerCuff

lemma legRegion_free (d : IncidentSlots i) :
    legRegion T (T.freeBoundaries d).val = freeCuff T d := by
  rw [legRegion, dite_eq_left (T.freeBoundaries d).prop]
  simp

lemma legRegion_innerCuff (h : VertexCharge.cable i = true) : legRegion T none = innerCuff := by
  simp [legRegion, h]

@[elab_as_elim]
lemma ports {motive : VertexCharge.Label → Prop} (j : VertexCharge.Label)
    (free : ∀ d : IncidentSlots i, motive (T.freeBoundaries d).val)
    (cone : VertexCharge.cable i = true → motive none) : motive j := by
  by_cases hj : j = none → VertexCharge.cable i = false
  · simpa using free (T.freeBoundaries.symm ⟨j, hj⟩)
  push Not at hj
  obtain ⟨rfl, h⟩ := hj
  exact cone (by simpa using h)

lemma legRegion_label (j : VertexCharge.Label) : (legRegion T j).label = j := by
  induction j using ports T with
  | free => rw [legRegion_free]; rfl
  | cone h => rw [legRegion_innerCuff T h]; rfl

lemma sleeve_label : (sleeve i).label = none := by unfold sleeve; split <;> rfl

def pairedPlacement (j : VertexCharge.Label) : SplitDirectEmbedding torus torus pantsProductChart where
  l := (sleeve i).run
  r := (legRegion T j).run
  disjointImages := by
    refine CuffRegion.disjoint_of_separated ?_
    rw [sleeve_label, legRegion_label]
    induction j using ports T with
    | free d =>
      intro e
      rw [legRegion_free, sleeve, (T.freeBoundaries d).prop e.symm]
      norm_num [freeCuff, productSleeve]
    | cone h =>
      rw [legRegion_innerCuff T h, sleeve, ite_eq_left h]
      norm_num [cableSleeve, innerCuff]

private lemma trim_exists :
    ∃ t : Pages.PlanarCurves.EndProfile, t 0 = 1/32 ∧ ∀ x ≥ 1/16, t x = x := by
  obtain ⟨p, L, R⟩ :=
    Manifold.Collars.IncreasingDiffeo.splice' (.translate (1/32)) .refl (a := 0) (b := 1/16)
    (by norm_num) (by change 0+1/32 < (1 : ℝ)/16; norm_num)
  have e : p 0 = 1/32 := (L 0 le_rfl).trans (zero_add _)
  exact ⟨⟨p, by rw [e]; norm_num, fun x h => R x (by linarith)⟩, e, R⟩

private def pantsTrim (i : Seam) : Pages.PlanarCurves.EndProfiles 2 :=
  fun j => if j = none ∧ VertexCharge.cable i then trim_exists.choose else .id

private def trimPlacement (i : Seam) :
    Manifold.Collars.OrientedEmbedding VertexCharge.pantsBundle VertexCharge.pantsBundle where
  f := Prod.map id ((pantsTrim i).place (by decide)).f
  preservesOrientation := (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod ((pantsTrim i).place (by decide)).preservesOrientation
  inj := injective_id.prodMap ((pantsTrim i).place (by decide)).inj

def intoVertex :
    Manifold.Collars.OrientedEmbedding pantsProductChart.cylinder.inside (VertexCharge.piece P i).inside :=
  (trimPlacement i).comp T.base

lemma bridge_depth (h : VertexCharge.cable i = true) (x) :
    ∃ q : VertexCharge.pantsBundle.X, (intoVertex T).f x = T.base.f q ∧
      1/32 < Pages.PlanarCurves.depth (n := 2) none q.2.val := by
  refine ⟨(trimPlacement i).f x, rfl, ?_⟩
  have z := ((pantsTrim i).range_place (by decide) ((trimPlacement i).f x).2).mp ⟨x.2, rfl⟩ none
  rwa [pantsTrim, ite_eq_left ⟨rfl, h⟩, trim_exists.choose_spec.1] at z

private lemma bridge_fixed (p : CuffRegion)
    (k : p.label = none → VertexCharge.cable i = true → 1/16 ≤ p.interval.lower) :
    p.run.toCylinderPlacement.comp (intoVertex T) = p.slide.comp T.base := by
  rw [p.placement_eq_slide]
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨⟨x, y⟩, w⟩
  apply congrArg T.base.f
  rw [p.slide_apply]
  have e : pantsTrim i p.label (p.level w) = p.level w := by
    unfold pantsTrim; split
    · next h => exact trim_exists.choose_spec.2 _ ((k h.1 h.2).trans (p.level_mem w).1.le)
    rfl
  exact Prod.ext rfl
    (((pantsTrim i).place_cuff (by decide) p.label y⁻¹ (p.reach w)).trans
      (by rw [e]))

lemma sleeve_bridge :
    (sleeve i).run.toCylinderPlacement.comp (intoVertex T) = (sleeve i).slide.comp T.base :=
  bridge_fixed T _ (by
    intro _ h; rw [sleeve, ite_eq_left h]; norm_num [cableSleeve])

lemma innerCuff_bridge :
    innerCuff.run.toCylinderPlacement.comp (intoVertex T) = innerCuff.slide.comp T.base :=
  bridge_fixed T _ (by norm_num [innerCuff])

lemma freeCuff_bridge (m : PlacementData AnnularWords.models P) (d : IncidentSlots i) :
    (freeCuff T d).run.toCylinderPlacement.comp (intoVertex T) = (m.split d).r := by
  rw [bridge_fixed T _ (fun h k => by rw [(T.freeBoundaries d).prop h] at k; cases k)]
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨⟨x, y⟩, w⟩
  have z : (freeCuff T d).level w = (VertexCharge.SeamModel.shallow w).val := by
    rw [CuffRegion.level, RadialInterval.level, Skein.SolidTorus.level,
        CuffRegion.coordinateTurn_negates]
    change 0 + (1/2-0) * ((-w.val+1)/2) = (1-w.val)/4
    ring
  change T.base.f ((freeCuff T d).slide.f _) = _
  rw [CuffRegion.slide_apply, z, VertexCharge.SeamModel.weft_edge, VertexCharge.SeamModel.leg,
      T.cuff]
  rfl

lemma sleeve_clear {d : IncidentSlots i} {f} (h : VertexCharge.SeamModel.SupportedInCollar d f)
    (q) :
    let y := (intoVertex T).f ((sleeve i).run.toCylinderPlacement.f q)
    f.f y = y := by
  apply h
  rintro ⟨x, y⟩ b hb e
  rw [T.cuff] at e
  change ((sleeve i).run.toCylinderPlacement.comp (intoVertex T)).f _ = _ at e
  rw [sleeve_bridge] at e
  obtain ⟨⟨a, z⟩, w⟩ := q
  change T.base.f ((sleeve i).slide.f _) = _ at e
  rw [CuffRegion.slide_apply] at e
  obtain ⟨u, l⟩ := Pages.PlanarCurves.cuff_inj (by decide) ((sleeve i).reach w)
    ⟨b.prop.1, hb.le.trans (by norm_num)⟩ (Prod.mk.inj (T.base.inj e)).2
  rw [sleeve_label] at u
  have n := (sleeve i).level_mem w
  rw [(Prod.mk.inj l).2, sleeve, (T.freeBoundaries d).prop u.symm] at n
  linarith [show (2 : ℝ) < b.val from n.1]

end Charge.VerticalFiber

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.VerticalFiber
open Decomposition Skein.TorusSlopes
  Skein.EnhancedSewing Holonomy SlotActions
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}

open Skein.SolidTorus
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

private local instance : T2Space annulusCylinder.inside.X := annulusCylinder.inside.hausdorff

def halfRadius :
    Manifold.Collars.OrientedEmbedding VertexCharge.diskBundle VertexCharge.diskBundle where
  f := Prod.map id (fun q =>
    ⟨(1/2 : ℝ) • q.val, by
      change ‖(1/2 : ℝ) • q.val‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [show ‖q.val‖ < 1 from q.prop]⟩)
  preservesOrientation :=
    (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod (VertexCharge.positive_disk.of_comp_left Subtype.val_injective
      (VertexCharge.positive_disk.comp (Manifold.Orientation.positive_complex_mul
        (show ((1/2:ℝ):ℂ) ≠ 0 by norm_num))))
  inj := injective_id.prodMap (fun _ _ h => Subtype.ext (smul_right_injective ℂ
    (show (1/2:ℝ) ≠ 0 by norm_num) (congrArg Subtype.val h)))

lemma halfRadius_radius (q) :
    radius (halfRadius.f q) = radius q/2 := by
  simp [halfRadius, radius, div_eq_mul_inv, mul_comm]

open Skein.TangleCategory

lemma halfRadius_push (u) : push halfRadius.embedding 2 u = u := by
  have r (x y : Circle) (w : Band) :
      VertexCharge.diskCollar ((x, y), leftHalf w) = halfRadius.f (VertexCharge.diskCollar ((x, y), w)) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change VertexCharge.radius (leftHalf w) • (y : ℂ) = (1/2 : ℝ) • VertexCharge.radius w • (y : ℂ)
    rw [smul_smul]; congr 1; unfold VertexCharge.radius leftHalf; dsimp; ring
  let e : VertexCharge.OrientedBandEmbedding leftHalf 1 := VertexCharge.orientedBandEmbedding_pos (by unfold leftHalf; fun_prop)
    (fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right (show (_ : Band).val < _ from h) _) (by norm_num))
  let v := VertexCharge.torusBandChargeClass.symm (VertexCharge.diskBundleChargeClass u, 0)
  have hx : u = push VertexCharge.diskCollar_open 2 v :=
    VertexCharge.diskBundleChargeClass.injective (by rw [VertexCharge.diskBundleChargeClass_diskCollar, VertexCharge.torusBandChargeClass.apply_symm_apply])
  rw [hx, ← push_comp VertexCharge.diskCollar_open halfRadius.embedding]
  rw [VertexCharge.push_comp_eq (.prodMap .id e.emb) VertexCharge.diskCollar_open (by funext ⟨⟨x, y⟩, w⟩; exact (r x y w).symm),
      VertexCharge.band_push e, one_smul]

def innerTube : Manifold.Collars.OrientedEmbedding annulusCylinder.inside annulusCylinder.inside :=
  inverseCylinderEquiv.comp (halfRadius.comp cylinderEquiv)

lemma innerTube_weight (u) : push innerTube.embedding 2 u = u := by
  rw [VertexCharge.push_comp_eq inverseCylinderEquiv.embedding
      (cylinderEquiv.embedding.comp halfRadius.embedding) rfl,
      push_comp halfRadius.embedding cylinderEquiv.embedding, halfRadius_push]
  exact push_cylinderEquiv_back u

private def radialMap := rightHalf ∘ rightHalf

private lemma radialMap_mono : StrictMono radialMap :=
  have q : StrictMono rightHalf := fun _ _ h =>
    div_lt_div_of_pos_right (add_lt_add_left (show (_ : Band).val < _ from h) _) (by norm_num)
  q.comp q

private def radialEmbedding : Manifold.Collars.OrientedEmbedding thickenedTorus thickenedTorus where
  f := Prod.map id radialMap
  preservesOrientation := by rw [Manifold.Collars.cylinder_orientation]; exact (Manifold.Orientation.PreservesOrientation.identity _).prod (txR_pos.comp txR_pos)
  inj := injective_id.prodMap radialMap_mono.injective

private lemma radialEmbedding_push (u) : push radialEmbedding.embedding 2 u = u :=
  (VertexCharge.band_push (X := Circle × Circle) (VertexCharge.orientedBandEmbedding_pos (by unfold radialMap rightHalf; fun_prop) radialMap_mono) u).trans (one_smul ..)

private def cableTurn : TorusMatrix := ⟨2, -1, -1, 0, rfl⟩

private def outerPlacement : Manifold.Collars.OrientedEmbedding thickenedTorus VertexCharge.diskBundle :=
  (turn cableTurn).comp (radialEmbedding.comp radial)

def outerTube : Manifold.Collars.OrientedEmbedding thickenedTorus annulusCylinder.inside :=
  outerPlacement.comp cylinderEquiv

lemma outerTube_weight :
    push outerTube.embedding 2 (VertexCharge.torusBandChargeClass.symm firstSlope) =
      chargeIso.symm 2 := by
  rw [VertexCharge.push_comp_eq outerPlacement.embedding cylinderEquiv.embedding rfl]
  apply chargeIso.eq_symm_apply.mpr
  erw [chargeIso_cylinderEquiv]
  rw [VertexCharge.push_comp_eq (turn cableTurn).embedding
      (VertexCharge.diskCollar_open.comp radialEmbedding.embedding) rfl,
      push_comp radialEmbedding.embedding VertexCharge.diskCollar_open, radialEmbedding_push]
  erw [VertexCharge.diskBundleChargeClass_diskCollar, VertexCharge.torusBandChargeClass_turn_drum,
      VertexCharge.torusBandChargeClass.apply_symm_apply]
  rfl

lemma outerTube_layer {a : FramedSlope} (ha : a.slope = firstSlope) :
    ∃ p : FramedSlope, p.slope = (2, -1) ∧
      (OrderedSlopes.one a).link.place outerTube = (layers (OrderedSlopes.one p)).place
        cylinderEquiv := by
  rw [outerTube, Skein.FramedCurve.Ribbon.place_then, outerPlacement,
      Skein.FramedCurve.Ribbon.place_then, Skein.FramedCurve.Ribbon.place_then,
      OrderedSlopes.link_one]
  rw [show a.link.place (turn cableTurn) = (a.twisted cableTurn).link from a.turn_link cableTurn]
  let c :=
    TorusReparametrization.level radialMap radialMap_mono
      (fun x => ((txR_pos.comp txR_pos).pointwise x).regular)
  let u := a.twisted cableTurn
  refine ⟨c.framedSlope u, ?_, ?_⟩
  · change Collar.transform 1 (Collar.transform cableTurn a.slope) = _
    rw [move_one, ha]; rfl
  rw [layers, OrderedSlopes.link_one]
  suffices u.link.place radialEmbedding = (c.framedSlope u).link by rw [this]
  have e : radialEmbedding.f = c.fn := TorusReparametrization.level_fn.symm
  exact (show ∀ (b : Manifold.Collars.OrientedEmbedding thickenedTorus thickenedTorus),
      b.f = c.fn → u.link.place b = (c.framedSlope u).link by
    rintro ⟨f, _⟩ (h : f = c.fn)
    subst f
    exact c.framedSlope_link u) _ e

private lemma outerPlacement_f (x y : Circle) (w : Band) :
    outerPlacement.f ((x, y), w) =
      (x^2 * y⁻¹, polar (x⁻¹, radialMap (signedHeight cableTurn w))) := by
  change (radial.f (Prod.map id radialMap ((turn cableTurn).f ((x, y), w)))) = _
  rw [turn_apply,
      show cableTurn.act (x,y) = (x^2 * y⁻¹,x⁻¹) by simp [cableTurn,TorusMatrix.act]]
  rfl

private lemma outerPlacement_level (w) :
    level (radialMap (signedHeight cableTurn w)) = 4 * cableSleeve.level w := by
  simp [radialMap, rightHalf, level, CuffRegion.level, RadialInterval.level,
    signedHeight_val, cableSleeve, CuffRegion.coordinateTurn, cableTurn, TorusMatrix.det]
  ring

private lemma outerPlacement_r (x y : Circle) (w) :
    1/2 < radius (outerPlacement.f ((x, y), w)) := by
  rw [outerPlacement_f, radius]
  have e := (polar_norm (x⁻¹, radialMap (signedHeight cableTurn w))).trans (outerPlacement_level w)
  exact (show 1/2 < 4 * cableSleeve.level w by
    linarith [show 3/16 < cableSleeve.level w from (cableSleeve.level_mem w).1]).trans_eq e.symm

def nestedPlacement : SplitPlace thickenedTorus annulusCylinder.inside annulusCylinder.inside where
  l := outerTube
  r := innerTube
  disjointRanges := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨⟨x, y⟩, w⟩, rfl⟩ ⟨p, e⟩
    change cylinderEquiv.f (halfRadius.f (inverseCylinderEquiv.f p)) = cylinderEquiv.f
      (outerPlacement.f _) at e
    have z := outerPlacement_r x y w
    rw [← cylinderEquiv.inj e, halfRadius_radius] at z
    linarith [show radius (inverseCylinderEquiv.f p) < 1 from (inverseCylinderEquiv.f p).2.prop]

variable (T : VertexCharge.SeamModel P i) (h : VertexCharge.cable i = true)

def fillingEmbedding :
    Manifold.Collars.OrientedEmbedding annulusCylinder.inside (VertexCharge.piece P i).inside :=
  inverseCylinderEquiv.comp (T.tube h)

def core :
    Manifold.Collars.OrientedEmbedding annulusCylinder.inside (VertexCharge.piece P i).inside :=
  innerTube.comp (innerTube.comp (innerTube.comp (fillingEmbedding T h)))

lemma fillingEmbedding_outerTube :
    outerTube.comp (fillingEmbedding T h) = (sleeve i).run.toCylinderPlacement.comp (intoVertex T) := by
  rw [sleeve_bridge, sleeve, ite_eq_left h]
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨⟨x, y⟩, w⟩
  change (T.tube h).f (inverseCylinderEquiv.f (cylinderEquiv.f (outerPlacement.f _))) =
    T.base.f (cableSleeve.slide.f _)
  rw [leftInverse_cylinderEquiv _, outerPlacement_f, CuffRegion.slide_apply,
      T.overlap h _ _ x⁻¹ _ (level_pos _) rfl, outerPlacement_level]
  rw [show x^2*y⁻¹*(x⁻¹)^2 = y⁻¹ by rw [mul_right_comm, inv_pow, mul_inv_cancel, one_mul]]
  simp [cableSleeve]

lemma fillingEmbedding_innerTube_outerTube :
    outerTube.comp (innerTube.comp (fillingEmbedding T h)) = innerCuff.run.toCylinderPlacement.comp
      (intoVertex T) := by
  rw [innerCuff_bridge]
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨⟨x, y⟩, w⟩
  change (T.tube h).f
    (inverseCylinderEquiv.f (cylinderEquiv.f (halfRadius.f (inverseCylinderEquiv.f (cylinderEquiv.f (outerPlacement.f _)))))) =
    T.base.f (innerCuff.slide.f _)
  rw [leftInverse_cylinderEquiv _, leftInverse_cylinderEquiv _, outerPlacement_f,
      CuffRegion.slide_apply]
  let z := (halfRadius.f (x^2*y⁻¹, polar (x⁻¹, radialMap (signedHeight cableTurn w)))).2
  have ez : z.val = (4*innerCuff.level w) • (↑(x⁻¹) : ℂ) := by
    change (1/2 : ℝ) • level (radialMap (signedHeight cableTurn w)) • _ = _
    rw [outerPlacement_level, smul_smul]
    congr 1
    dsimp [CuffRegion.coordinateTurn, cableSleeve, innerCuff, CuffRegion.level,
        RadialInterval.level]
    ring
  change (T.tube h).f (x^2*y⁻¹, z) = _
  rw [T.overlap h _ z _ _ (mul_pos (by norm_num) (innerCuff.reach w).1) ez,
      show x^2*y⁻¹*(x⁻¹)^2 = y⁻¹ by rw [mul_right_comm, inv_pow, mul_inv_cancel, one_mul]]
  simp [innerCuff]

/-- Pants and small tube together. -/
def joined :
    SplitPlace pantsProductChart.cylinder.inside annulusCylinder.inside
      (VertexCharge.piece P i).inside where
  l := intoVertex T
  r := core T h
  disjointRanges := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨p, e⟩
    obtain ⟨q, a, b⟩ := bridge_depth T h x
    let z := inverseCylinderEquiv.f (innerTube.f (innerTube.f (innerTube.f p)))
    rw [T.depth_overlap h z q (e.trans a)] at b
    have dampen (t) :
        radius (inverseCylinderEquiv.f (innerTube.f t)) = radius (inverseCylinderEquiv.f t)/2 := by
      change radius (inverseCylinderEquiv.f (cylinderEquiv.f (halfRadius.f _))) = _
      rw [leftInverse_cylinderEquiv _, halfRadius_radius]
    change 1/32 < radius (inverseCylinderEquiv.f (innerTube.f (innerTube.f (innerTube.f p))))/4 at b
    rw [dampen, dampen, dampen] at b
    linarith [show radius (inverseCylinderEquiv.f p) < 1 from (inverseCylinderEquiv.f p).2.prop]

lemma core_clear {d : IncidentSlots i} {f} (u : VertexCharge.SeamModel.SupportedInCollar d f) (p) :
    f.f ((core T h).f p) = (core T h).f p := by
  apply u
  rintro ⟨x, y⟩ b hb e
  rw [T.cuff] at e
  apply T.free_collar_avoids_tube (T.freeBoundaries d) h _ _ ⟨_, e⟩
  rw [Pages.PlanarCurves.depth_cuff (by decide) _ ⟨b.prop.1, hb.le.trans (by norm_num)⟩]
  exact hb.le.trans (by norm_num)

end Charge.VerticalFiber

end

end OAI.Geometry.ExoticSphere

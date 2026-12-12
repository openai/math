import OAI.Geometry.ExoticSphere.Decomposition.AnnularCoordinates
import OAI.Geometry.ExoticSphere.Decomposition.HoleMotion

/-!
Transport along the dividing curve and transport from the outer cuffs are compared on a common
corridor of the base.
-/

/-! ## Page travel in the cut slab -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.Transport
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

open PlanarSection

def centralCurve (v : ClosedBand) := bicollar (v, 0)

lemma centralCurve_con : Continuous centralCurve :=
  bicollar_con.comp (continuous_id'.prodMk continuous_const)

lemma centralCurve_zero : centralCurve midV = project middle :=
  baseCoord_closedEmbedding.injective ((bicollar_zero _).trans
      (dividingCurve_zero.trans day_middle.symm))

variable {n : ℕ} {S : OpenManifold n} {o : S.X} {z : S.X → ℂ}
variable {v : S.X → ClosedBand} {x : S.X → Band}

abbrev SmoothBandAt {n} (S : OpenManifold n) :=
  fun x : S.X → Band => ContMDiffAt S.atlas.I openBand.atlas.I ∞ x

lemma bicollar_smooth (hv : SmoothHeightAt S v o) (hx : SmoothBandAt S x o) :
    SmoothComplexAt S (baseCoord ∘ fun y => bicollar (v y, x y)) o := by
  rw [show baseCoord ∘ (fun y => bicollar (v y, x y)) =
      curveChart ∘ (fun y => ((v y).val, scaledWidth (x y))) from funext fun _ => bicollar_pantsCoords _]
  exact (IsLocalDiffeomorphAt.contMDiffAt
    (width.regular _ (v o).prop (x o)).pos.regular).comp o
    (hv.prodMk ((IsLocalDiffeomorphAt.contMDiffAt (scaledWidth_pos.regular _)).comp o hx))

lemma centralCurve_smooth (hv : SmoothHeightAt S v o) :
    SmoothComplexAt S (baseCoord ∘ centralCurve ∘ v) o :=
  bicollar_smooth hv contMDiffAt_const

abbrev endpoint (b) := intervalCollar b 0

lemma centralCurve_sure (b) :
    ∀ᶠ z in 𝓝 (endpoint b, endpoint b), TransportsPage (centralCurve z.1)
      (centralCurve z.2) id := by
  have h : ∀ᶠ v in 𝓝 (endpoint b),
      ∃ t, centralCurve v = baseCollar A (endAngle b (scaledWidth 0)) t := by
    unfold endpoint
    rw [← (intervalCollar_emb b).map_nhds_eq]
    exact eventually_map.mpr
      (((continuous_id'.prodMk continuous_const).continuousAt.eventually
        (bicollar_tip b 0)).mono fun t e => ⟨t, e⟩)
  filter_upwards [continuousAt_fst.eventually h, continuousAt_snd.eventually h]
    with z h k
  obtain ⟨s, h⟩ := h
  obtain ⟨t, k⟩ := k
  rw [h, k]
  exact (sameCenters_baseCollar ..).transportsPage

lemma end_flattening (b) :
    ∃ u : Flattening (1, endpoint b),
      u.height (1, midV) = midV ∧
      u.height (1, endpoint (!b)) = endpoint (!b) ∧
      ∀ v, TransportsPage (centralCurve (u.height (1, v))) (centralCurve v) id := by
  obtain ⟨u, h⟩ := flattening (1, endpoint b)
    (fun w s => w.2 ≠ midV ∧ w.2 ≠ endpoint (!b) ∧ TransportsPage (centralCurve s) (centralCurve w.2) id)
    (by
      have n : endpoint b ≠ midV := by
        intro e
        have eq := (intervalCollar_zero b).symm.trans (congrArg Subtype.val e)
        cases b <;> norm_num [sideSign, midV] at eq
      have m : endpoint b ≠ endpoint (!b) := by
        intro e
        have eq := (intervalCollar_zero b).symm.trans
          ((congrArg Subtype.val e).trans (intervalCollar_zero _))
        cases b <;> norm_num [sideSign] at eq
      exact (continuousAt_fst.snd.eventually (eventually_ne_nhds n)).and
        ((continuousAt_fst.snd.eventually (eventually_ne_nhds m)).and
          (((continuous_snd.prodMk continuous_fst.snd).continuousAt (x := (((1 : Circle), endpoint b), endpoint b))).eventually (centralCurve_sure b))))
  refine ⟨u, (h _).resolve_right (fun a => a.1 rfl),
    (h _).resolve_right (fun a => a.2.1 rfl), fun v => ?_⟩
  rcases h (1,v) with e|k
  · rw [e]
    exact (SameCenters.refl _).transportsPage
  exact k.2.2

def endFlattening (b) := (end_flattening b).choose

def flattenEnds (v : ClosedBand) :=
  (endFlattening false).height (1, (endFlattening true).height (1, v))

lemma flattenEnds_con : Continuous flattenEnds :=
  (endFlattening _).con.comp
    (continuous_const.prodMk ((endFlattening _).con.comp (continuous_const.prodMk continuous_id')))

lemma flattenEnds_smooth (hv : SmoothHeightAt S v o) :
    SmoothHeightAt S (flattenEnds ∘ v) o :=
  (endFlattening _).smooth contMDiffAt_const ((endFlattening _).smooth contMDiffAt_const hv)

lemma flattenEnds_zero : flattenEnds midV = midV := by
  rw [flattenEnds, endFlattening, endFlattening, (end_flattening true).choose_spec.1,
      (end_flattening false).choose_spec.1]

lemma flattenEnds_transportsPage (v) :
    TransportsPage (centralCurve (flattenEnds v)) (centralCurve v) id :=
  ((end_flattening true).choose_spec.2.2 v).comp ((end_flattening false).choose_spec.2.2 _)

lemma flattenEnds_lift (b) : ∀ᶠ v in 𝓝 (endpoint b), flattenEnds v = endpoint b := by
  cases b
  · have h : Tendsto (fun v => ((1 : Circle), (endFlattening true).height (1, v)))
        (𝓝 (endpoint false)) (𝓝 (1, endpoint false)) := by
      have c : Continuous (fun v => ((1 : Circle), (endFlattening true).height (1, v))) :=
        continuous_const.prodMk ((endFlattening true).con.comp (continuous_const.prodMk continuous_id'))
      have t := (c.continuousAt (x := endpoint false)).tendsto
      rw [show (endFlattening true).height (1, endpoint false) =
          endpoint false from (end_flattening true).choose_spec.2.1] at t
      exact t
    exact h.eventually (endFlattening false).constant_near
  · filter_upwards [(continuous_const.prodMk continuous_id').continuousAt.eventually
      (endFlattening true).constant_near] with v e
    change (endFlattening true).height (1, v) = endpoint true at e
    rw [flattenEnds, e]
    exact (end_flattening false).choose_spec.2.1

def centralPath (t : unitInterval) (v : ClosedBand) := centralCurve (interpolate t midV v)

def centralTransport : PathTransport centralPath 0 1 :=
  pathTransport (centralCurve_con.comp (interpolate_con continuous_fst continuous_const
        continuous_snd))

def transportAlongCurve (v : ClosedBand) := centralTransport.map (flattenEnds v)

lemma transportAlongCurve_zero : transportAlongCurve midV = id := by
  rw [transportAlongCurve, flattenEnds_zero]
  apply centralTransport.map_eq_id_of_sameCenters
  intro s t
  rw [centralPath, centralPath, interpolate_diag, interpolate_diag]
  exact .refl _

lemma transportAlongCurve_transportsPage (v) :
    TransportsPage (project middle) (centralCurve v) (transportAlongCurve v) := by
  have h := centralTransport.transportsPage (flattenEnds v)
  rw [centralPath, centralPath, interpolate_left, interpolate_right, centralCurve_zero] at h
  exact (flattenEnds_transportsPage v).comp h

lemma transportAlongCurve_con {X : Type*} [TopologicalSpace X] {v : X → ClosedBand} {z : X → ℂ}
    (hv : Continuous v) (hz : Continuous z) :
    Continuous (fun y => transportAlongCurve (v y) (z y)) :=
  centralTransport.eval_con (flattenEnds_con.comp hv) hz

lemma transportAlongCurve_smooth (hv : SmoothHeightAt S v o) (hz : SmoothComplexAt S z o) :
    SmoothComplexAt S (fun y => transportAlongCurve (v y) (z y)) o :=
  centralTransport.smooth o (flattenEnds ∘ v) z
    (fun _ => centralCurve_smooth (interpolate_smooth contMDiffAt_const contMDiffAt_const
      (flattenEnds_smooth hv))) hz

def transportAcrossCurve (w : ClosedBand × Band) :=
  localTransport (centralCurve w.1) (bicollar w) ∘ transportAlongCurve w.1

lemma transportAcrossCurve_con {X : Type*} [TopologicalSpace X] {w : X → ClosedBand × Band}
    {z : X → ℂ}
    (hw : Continuous w) (hz : Continuous z) :
    Continuous (fun y => transportAcrossCurve (w y) (z y)) :=
  localTransport_con (centralCurve_con.comp hw.fst) (bicollar_con.comp hw)
    (transportAlongCurve_con hw.fst hz)

lemma transportAcrossCurve_smooth (hv : SmoothHeightAt S v o) (hx : SmoothBandAt S x o)
    (hz : SmoothComplexAt S z o) :
    SmoothComplexAt S (fun y => transportAcrossCurve (v y, x y) (z y)) o :=
  localTransport_smooth (centralCurve_smooth hv) (bicollar_smooth hv hx)
    (transportAlongCurve_smooth hv hz)

lemma transportAcrossCurve_transportsPage :
    ∀ᶠ x in 𝓝 (0 : Band), ∀ v ∈ (univ : Set ClosedBand),
      TransportsPage (project middle) (bicollar (v, x)) (transportAcrossCurve (v, x)) := by
  have c : Continuous (fun w : Band × ClosedBand => (centralCurve w.2, bicollar w.swap)) :=
    (centralCurve_con.comp continuous_snd).prodMk (bicollar_con.comp continuous_swap)
  refine isCompact_univ.eventually_forall_of_forall_eventually fun v _ =>
    ((c.continuousAt (x := (0, v))).eventually (hasLocalTransport_near (centralCurve v))).mono
      fun w h => TransportsPage.comp h (transportAlongCurve_transportsPage _)

lemma bicollar_sameCenters (b x) :
    ∀ᶠ z in 𝓝 (0, x), SameCenters (bicollar (intervalCollar b z.1, z.2))
      (bicollar (endpoint b, z.2)) := by
  filter_upwards [bicollar_tip b x] with z h
  have k := (bicollar_tip b z.2).self_of_nhds
  unfold endpoint
  dsimp only at k
  rw [h, k]
  exact sameCenters_baseCollar ..

lemma transportAcrossCurve_lift (b x) :
    ∀ᶠ z in 𝓝 (0, x), transportAcrossCurve (intervalCollar b z.1, z.2) = transportAcrossCurve
      (endpoint b, z.2) := by
  filter_upwards [bicollar_sameCenters b x,
    ((continuous_fst.prodMk continuous_const).continuousAt (x := ((0 : Half), x))).eventually
      (bicollar_sameCenters b 0),
    (((intervalCollar_emb b).continuous.comp continuous_fst).continuousAt
      (x := ((0 : Half), x))).eventually (flattenEnds_lift b)]
    with z h k e
  change SameCenters (centralCurve (intervalCollar b z.1)) (centralCurve (endpoint b)) at k
  change flattenEnds (intervalCollar b z.1) = endpoint b at e
  dsimp only [transportAcrossCurve, transportAlongCurve]
  rw [sameCenters_move k h, e, (flattenEnds_lift b).self_of_nhds]

end Decomposition.Western.Transport

end

end OAI.Geometry.ExoticSphere

/-! ## Smoothing latitude -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.Transport
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

open PlanarSection Manifold.Surface.AnnulusParametrization Skein.FramedFamily

abbrev lowerEnd := ClosedBand.left 0

abbrev upperEnd := ClosedBand.right 0

lemma lowerEnd_val : lowerEnd.val = -1 := by
  change 0 - 1 = (-1 : ℝ)
  ring

lemma upperEnd_val : upperEnd.val = 1 := by
  unfold upperEnd
  rw [ClosedBand.right_apply]
  exact sub_zero _

def ExtendsSmoothly (c : Bool) (z : ClosedCylinder) : Prop :=
  ∃ g, LocalDiffeoAt openCylinder smoothPlane g (includeClosed z) ∧ baseCoord ∘
    annulusMap c =ᶠ[𝓝 z] g ∘ includeClosed

lemma ExtendsSmoothly.near {c z} (h : ExtendsSmoothly c z) : ∀ᶠ u in 𝓝 z, ExtendsSmoothly c u := by
  obtain ⟨g, h, e⟩ := h
  exact ((includeClosed_cont.continuousAt.eventually h.near).and e.eventually_nhds).mono
    fun _ k => ⟨_, k⟩

lemma ExtendsSmoothly.smooth {n} {S : OpenManifold n} {θ : S.X → Circle} {r : S.X → ClosedBand}
    {x} {c} (h : ExtendsSmoothly c (θ x, r x))
    (hθ : SmoothAngleAt S θ x) (hr : SmoothHeightAt S r x) :
    SmoothComplexAt S (baseCoord ∘ annulusMap c ∘ fun y => (θ y, r y)) x := by
  obtain ⟨g, d, e⟩ := h
  exact (d.smoothAt.atPoint.comp x (hθ.prodMk hr)).congr_of_eventuallyEq
    (e.comp_tendsto (hθ.continuousAt.prodMk (smoothHeightAt_con hr)))

lemma extendsSmoothly_open (c) (z : ClosedCylinder) (h : z.2.val < 1) : ExtendsSmoothly c z := by
  rcases le_or_gt z.2.val lowerHeight with l|l
  · exact ⟨_, (innerCoords_pos c).regular _, annulusMap_lowerRegion_germ c z l⟩
  have d :=
    (annulusData c).parametrizes.loc (includeClosed z)
      ⟨(show -1 < lowerHeight by norm_num [lowerHeight]).trans l, h⟩
  have e (w) : inversion c (baseCoord (annulusMap c w)) = (annulusData c).chart (includeClosed w) :=
    (annulusData c).homeo_read _
  have k := leftInverse_invFun (inversion_inj c)
  have m :
      LocalDiffeoAt smoothPlane smoothPlane (invFun (inversion c))
        ((annulusData c).chart (includeClosed z)) := by
    rw [← e z]
    exact (inversion_halfCoords c (annulusHomeo c z)).of_left (Eventually.of_forall k)
  exact ⟨invFun (PlanarSection.inversion c) ∘ (annulusData c).chart, m.comp d,
      Eventually.of_forall fun w =>
    ((congrArg _ (e w).symm).trans (k _)).symm⟩

lemma extendsSmoothly_high (c) : ExtendsSmoothly c (centralAngle c, upperEnd) := by
  have l : lowerHeight ≤ upperEnd.val := by rw [upperEnd_val]; norm_num [lowerHeight]
  exact ⟨_, polarChart_loc c upperEnd.val ⟨l, upperEnd.prop.2⟩,
    ((annulusData c).ray_read _ l).mono fun _ e => inversion_inj c e⟩

/-- Near the ray. -/
lemma extendsSmoothly_near (c) : ∀ᶠ θ in 𝓝 (centralAngle c), ExtendsSmoothly c (θ, upperEnd) :=
  (continuous_id'.prodMk continuous_const).continuousAt.eventually
    (extendsSmoothly_high c).near

lemma interpolate_le_end (t r) : (interpolate t lowerEnd r).val ≤ r.val :=
  PunctureCenters.blend_upper t.prop ((lowerEnd_val).trans_le r.prop.1) le_rfl

lemma ExtendsSmoothly.interpolate {c θ r} (h : ExtendsSmoothly c (θ, r)) (t) :
    ExtendsSmoothly c (θ, interpolate t lowerEnd r) := by
  rcases (interpolate_le_end t r).lt_or_eq with l|e
  · exact extendsSmoothly_open _ _ (l.trans_le r.prop.2)
  rwa [Subtype.ext e]

lemma annulusMap_low (c θ) :
    annulusMap c (θ, lowerEnd) = baseCollar (cusp c) θ 0 :=
  annulusMap_left c θ 0 (by norm_num : (0 : ℝ) ≤ 3/8)

lemma annulusMap_sameCenters (c θ) {r s : ClosedBand} (hr : r.val ≤ lowerHeight)
    (hs : s.val ≤ lowerHeight) :
    SameCenters (annulusMap c (θ, r)) (annulusMap c (θ, s)) := by
  have k (w : ClosedBand) (h : w.val ≤ lowerHeight) : ∃ t,
      annulusMap c (θ, w) = baseCollar (cusp c) θ t := by
    unfold lowerHeight at h
    let t : Half := ⟨w.val+1, by linarith [w.prop.1], by linarith⟩
    have e : ClosedBand.left t = w := Subtype.ext (add_sub_cancel_right _ _)
    rw [← e]
    exact ⟨t, annulusMap_left _ _ _ (by change w.val+1 ≤ _; linarith)⟩
  obtain ⟨_, e⟩ := k r hr
  obtain ⟨_, f⟩ := k s hs
  rw [e, f]
  exact sameCenters_baseCollar ..

lemma annulusMap_positiveReal (c r) : PositiveReal (annulusMap c (centralAngle c, r)) := by
  rw [PositiveReal, annulusMap_centralAngle]
  exact ⟨rfl, (axisPoint_range c r.prop.2).1⟩

end Decomposition.Western.Transport

end

end OAI.Geometry.ExoticSphere

/-! ## Radial page transport -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.Transport
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

open PlanarSection Manifold.Surface.AnnulusParametrization

abbrev baseCuff (c : Bool) (θ : Circle) := baseCollar (cusp c) θ 0

def radialPath (c : Bool) (t : unitInterval) (z : ClosedCylinder) :=
  annulusMap c (z.1, interpolate t lowerEnd z.2)

def radialTransport (c : Bool) : PathTransport (radialPath c) 0 1 :=
  pathTransport ((annulusMap_emb c).continuous.comp (continuous_snd.fst.prodMk
    (interpolate_con continuous_fst continuous_const continuous_snd.snd)))

lemma radialTransport_transportsPage (c) (z : ClosedCylinder) :
    TransportsPage (baseCuff c z.1) (annulusMap c z) ((radialTransport c).map z) := by
  have h := (radialTransport c).transportsPage z
  rw [radialPath, radialPath, interpolate_left, interpolate_right, annulusMap_low] at h
  exact h

structure RadialCutoff (c : Bool) extends Flattening (centralAngle c, upperEnd) where
  early (z : ClosedCylinder) : z.2.val ≤ lowerHeight → height z = z.2
  step (z : ClosedCylinder) : HasLocalTransport (annulusMap c (z.1, height z)) (annulusMap c z)
  preserves_extension (z : ClosedCylinder) : ExtendsSmoothly c z → ExtendsSmoothly c (z.1, height z)

lemma radialCutoff_exists (c) : Nonempty (RadialCutoff c) := by
  let u : ClosedCylinder := (centralAngle c, upperEnd)
  have n : Tendsto (fun x : ClosedCylinder × ClosedBand => (x.1.1, x.2)) (𝓝 (u, u.2)) (𝓝 u) :=
    continuousAt_fst.fst.prodMk continuousAt_snd
  have f : Tendsto Prod.fst (𝓝 (u, u.2)) (𝓝 u) := continuousAt_fst
  have k := (annulusMap_emb c).continuous.continuousAt (x := u)
  obtain ⟨q, h⟩ := flattening u
    (fun w s => lowerHeight < w.2.val ∧ ExtendsSmoothly c (w.1, s) ∧ HasLocalTransport (annulusMap c (w.1, s)) (annulusMap c w))
    (((continuous_fst.snd.subtype_val.continuousAt (x := (u, u.2))).eventually
       (eventually_gt_nhds (show lowerHeight < upperEnd.val by rw [upperEnd_val]; norm_num [lowerHeight]))).and
       ((n.eventually (extendsSmoothly_high c).near).and
         (((k.tendsto.comp n).prodMk_nhds (k.tendsto.comp f)).eventually
           (hasLocalTransport_near (annulusMap c u)))))
  refine ⟨⟨q, fun z h' => (h z).resolve_right (fun d => d.1.not_ge h'), ?_, ?_⟩⟩
  · intro z
    rcases h z with e|g
    · rw [e]
      exact hasLocalTransport_self _
    exact g.2.2
  · intro z hz
    rcases h z with e|g
    · rwa [e]
    exact g.2.1

def radialCutoff (c) := (radialCutoff_exists c).some

def cutoffPoint (c : Bool) (z : ClosedCylinder) : ClosedCylinder := (z.1, (radialCutoff c).height z)

lemma stop_con (c) : Continuous (cutoffPoint c) :=
  continuous_fst.prodMk (radialCutoff c).con

/-- Carry the post's page out to the annular point. -/
def transportFromCuff (c : Bool) (z : ClosedCylinder) :=
  localTransport (annulusMap c (cutoffPoint c z)) (annulusMap c z) ∘ (radialTransport c).map
    (cutoffPoint c z)

lemma transportFromCuff_transportsPage (c) (z : ClosedCylinder) :
    TransportsPage (baseCuff c z.1) (annulusMap c z) (transportFromCuff c z) :=
  TransportsPage.comp ((radialCutoff c).step z) (radialTransport_transportsPage c (cutoffPoint c z))

lemma transportFromCuff_con {X : Type*} [TopologicalSpace X] (c) {w : X → ClosedCylinder}
    {z : X → ℂ}
    (hw : Continuous w) (hz : Continuous z) :
    Continuous (fun y => transportFromCuff c (w y) (z y)) :=
  localTransport_con
    ((annulusMap_emb c).continuous.comp ((stop_con c).comp hw))
    ((annulusMap_emb c).continuous.comp hw)
    ((radialTransport c).eval_con ((stop_con c).comp hw) hz)

lemma transportFromCuff_smooth {n} {S : OpenManifold n} {θ : S.X → Circle} {r : S.X → ClosedBand}
    {z : S.X → ℂ}
    {x} (c) (h : ExtendsSmoothly c (θ x, r x))
    (hθ : SmoothAngleAt S θ x) (hr : SmoothHeightAt S r x) (hz : SmoothComplexAt S z x) :
    SmoothComplexAt S (fun y => transportFromCuff c (θ y, r y) (z y)) x := by
  have d := (radialCutoff c).smooth hθ hr
  have k := (radialCutoff c).preserves_extension _ h
  exact localTransport_smooth (k.smooth hθ d) (h.smooth hθ hr)
    ((radialTransport c).smooth x (fun y => cutoffPoint c (θ y, r y)) z
      (fun t => (k.interpolate t).smooth hθ
        (interpolate_smooth contMDiffAt_const contMDiffAt_const d)) hz)

lemma transportFromCuff_map (c) (z : ClosedCylinder) (h : (radialCutoff c).height z = z.2) :
    transportFromCuff c z = (radialTransport c).map z := by
  rw [transportFromCuff, show cutoffPoint c z = z from Prod.ext rfl h, localTransport_diag, id_comp]

lemma transportFromCuff_early (c) (z : ClosedCylinder) (h : z.2.val ≤ lowerHeight) :
    transportFromCuff c z = id := by
  rw [transportFromCuff_map c z ((radialCutoff c).early z h)]
  exact (radialTransport c).map_eq_id_of_sameCenters z fun s t =>
    annulusMap_sameCenters c _ ((interpolate_le_end s _).trans h) ((interpolate_le_end t _).trans h)

lemma transportFromCuff_ray (c r z) : (transportFromCuff c (centralAngle c, r) z).im = z.im :=
  (localTransport_im (annulusMap_positiveReal c _) (annulusMap_positiveReal c r) _).trans
    ((radialTransport c).im (cutoffPoint c (centralAngle c, r))
        (fun _ => annulusMap_positiveReal c _) z)

lemma transportFromCuff_end (c) :
    ∀ᶠ z in 𝓝 (centralAngle c, upperEnd), transportFromCuff c z =
      localTransport (annulusMap c (z.1, upperEnd)) (annulusMap c z) ∘ transportFromCuff c
        (z.1, upperEnd) := by
  filter_upwards [(radialCutoff c).constant_near] with z e
  rw [transportFromCuff_map c (z.1, upperEnd) ((radialCutoff c).fixes_height z.1),
    transportFromCuff, show cutoffPoint c z = (z.1, upperEnd) from Prod.ext rfl e]

end Decomposition.Western.Transport

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.Transport
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

open PlanarSection
open Lattice.PunctureCenters (coverCenter)

def orderedLifts (f : ℂ → ℂ) (w : PageParameter) :=
  (f (coverCenter (otherLift w))).re < (f (coverCenter w)).re

lemma order_middle : orderedLifts id middle := by
  have h (x : ℂ) (e : Squaring.square x = 1/2) : PunctureCenters.doubleCenter x = x := by
    rw [PunctureCenters.doubleCenter_middle (by rw [e]; norm_num) (by rw [e]; norm_num), e,
      PunctureCenters.cutoffC_zero (by rw [show (1:ℂ)/2-1= -(1/2) by norm_num]; norm_num),PunctureCenters.blend_zero]
  unfold orderedLifts PunctureCenters.coverCenter
  rw [liftCoord_otherLift, liftCoord_middle, h (-middleCoord)
      (by rw [Squaring.square_neg, middleCoord_sq]), h _ middleCoord_sq]
  simp only [id_eq, middleCoord, Complex.neg_re, Complex.ofReal_re]
  exact neg_lt_self (by positivity)

lemma order_lift (c) : orderedLifts id (liftedParameter c 0) := by
  unfold orderedLifts
  cases c
  · rw [liftedParameter_B', liftedParameter, PunctureCenters.coverCenter_B,
        PunctureCenters.coverCenter_B]
    change (PunctureCenters.radiusB • ((-unitTurn (0/2) : Circle) : ℂ)).re <
      (PunctureCenters.radiusB • (unitTurn (0/2) : ℂ)).re
    norm_num [PunctureCenters.radiusB, unitTurn]
  · rw [liftedParameter_C', liftedParameter, PunctureCenters.coverCenter_neg,
        PunctureCenters.coverCenter_pos]
    have h := Complex.abs_re_le_norm (baseAngle true 0 : ℂ)
    rw [Circle.norm_coe, abs_le] at h
    simp [PunctureCenters.radiusC]
    linarith [h.1]

lemma ordered_lift {w v} (h : orderedLifts id w) (k : orderedLifts id v)
    (e : project v = project w) : v = w := by
  rcases lift_eq_or_otherLift _ _ e with d|rfl
  · exact d
  · rw [orderedLifts, otherLift_invol] at k
    exact (k.not_ge h.le).elim

lemma MovesHoles.ordered {f w v} (p : MovesHoles w v f) (h : orderedLifts f w) :
    orderedLifts id v := by
  rw [orderedLifts, p.otherLift.liftCenter, p.liftCenter] at h
  exact h

lemma align {w v p q f g} (cf : TransportsPage (project w) p f)
    (cg : TransportsPage (project v) q g)
    (e : q = p)
    (h : orderedLifts f w) (k : orderedLifts g v) :
    MovesHoles w v (invFun g ∘ f) := by
  obtain ⟨a, rfl, A⟩ := cf.follow w rfl
  obtain ⟨b, rfl, B⟩ := cg.follow v rfl
  obtain rfl := ordered_lift (A.ordered h) (B.ordered k) e
  exact B.inverse.comp A

lemma MovesHoles.on_line {w v f} (p : MovesHoles w v f) (line : ∀ z, (f z).im = z.im) :
    StrictMono (fun x : ℝ => (f (x : ℂ)).re) := by
  have c : Continuous (fun x : ℝ => (f (x : ℂ)).re) :=
    Complex.continuous_re.comp
      ((IsLocalDiffeomorph.contMDiff p.pos.regular).continuous.comp Complex.continuous_ofReal)
  refine (c.strictMono_of_inj ?_).resolve_right fun n => ?_
  swap
  · have t := n (show (7 : ℝ) < 8 by norm_num)
    change (f _).re < (f _).re at t
    rw [p.fixed, p.fixed] at t
    · norm_num at t
    · norm_num
    · norm_num
  · intro x y h
    exact Complex.ofReal_injective (p.bij.1 (Complex.ext h (by rw [line, line]; simp)))

lemma TransportsPage.on_line_order {p q f} (g : TransportsPage p q f) (line : ∀ z, (f z).im = z.im)
    {w} (hw : project w = p) (s : PositiveReal p)
    (h : orderedLifts id w) : orderedLifts f w := by
  obtain ⟨_, _, P⟩ := g.follow w hw
  have a := P.on_line line h
  have k (v) (e : project v = p) :
      (((coverCenter v).re : ℝ) : ℂ) = coverCenter v :=
    Complex.ext rfl (liftCenter_positiveReal v (e.symm ▸ s)).symm
  dsimp only [id_eq] at a
  rwa [k w hw, k _ ((liftFlip_otherLift w).trans hw)] at a

lemma lift_con (c) : Continuous (liftedParameter c) := by
  have h := fourHoledSphere.collaredSurface.collar.emb.continuous
  cases c
  · exact h.comp ((continuous_const.prodMk
      ((IsLocalDiffeomorph.contMDiff unitTurn_positive.regular).continuous.comp
        (continuous_id'.div_const 2))).prodMk continuous_const)
  exact h.comp ((continuous_const.prodMk
    (IsLocalDiffeomorph.contMDiff negative_baseAngle.regular).continuous).prodMk continuous_const)

abbrev middleTransport (v : Band) := transportAlongCurve (ClosedBand.into v)

abbrev outerTransport (c) (v : Band) := transportFromCuff c (angleChart c v, upperEnd)

lemma middleTransport_zero : middleTransport 0 = id := transportAlongCurve_zero

lemma middleTransport_order : ∀ᶠ v in 𝓝 (0 : Band), orderedLifts (middleTransport v) middle := by
  have c (w) : Continuous (fun v => (middleTransport v (coverCenter w)).re) :=
    Complex.continuous_re.comp (transportAlongCurve_con ClosedBand.isOpenEmbedding_into.continuous continuous_const)
  have h : orderedLifts (middleTransport 0) middle := by rw [middleTransport_zero]; exact order_middle
  exact (isOpen_lt (c _) (c _)).mem_nhds h

lemma route_con (c) : Continuous (angleChart c) :=
  continuous_iff_continuousAt.mpr fun _ => (angleChart_here c _).continuous

lemma outerTransport_order (c) :
    ∀ᶠ v in 𝓝 (0 : Band), orderedLifts (outerTransport c v) (liftedParameter c v.val) := by
  have g : PositiveReal (baseCuff c (centralAngle c)) := by
    rw [baseCuff, ← annulusMap_low]
    exact annulusMap_positiveReal ..
  have h : orderedLifts (outerTransport c 0) (liftedParameter c (0 : Band).val) :=
    (transportFromCuff_transportsPage c _).on_line_order (transportFromCuff_ray c _) (liftedParameter_base ..) g (order_lift c)
  have t := (lift_con c).comp (show Continuous (Subtype.val : Band → ℝ) from continuous_subtype_val)
  have k {w : Band → PageParameter} (hw : Continuous w) :
      Continuous (fun v => (outerTransport c v (coverCenter (w v))).re) :=
    Complex.continuous_re.comp (transportFromCuff_con c ((route_con c).prodMk continuous_const)
      (PunctureCenters.continuous_coverCenter.comp hw))
  exact (isOpen_lt (k (otherLift_con.comp t)) (k t)).mem_nhds h

def comparison (c) (v : Band) := invFun (outerTransport c v) ∘ middleTransport v

lemma outerTransport_comparison (c v z) :
    outerTransport c v (comparison c v z) = middleTransport v z :=
  rightInverse_invFun (transportFromCuff_transportsPage c _).bij.2 _

lemma comparison_axis (c z) : (comparison c 0 z).im = z.im :=
  (transportFromCuff_ray c upperEnd _).symm.trans
    (congrArg Complex.im ((outerTransport_comparison c 0 z).trans
          (congrFun middleTransport_zero z)))

lemma ray_annulusMap (c) :
    ∀ᶠ v in 𝓝 (0 : Band), annulusMap c (angleChart c v, upperEnd) = centralCurve
      (ClosedBand.into v) := by
  filter_upwards [(continuous_id'.prodMk continuous_const).continuousAt.eventually
    (annulusMap_right_germ c)] with v h
  rw [Manifold.Collars.Rounding.toward_zero] at h
  exact h

lemma comparison_movesHoles (c) :
    ∀ᶠ v in 𝓝 (0 : Band), MovesHoles middle (liftedParameter c v.val) (comparison c v) := by
  filter_upwards [middleTransport_order, outerTransport_order c, ray_annulusMap c] with v l d e
  exact align (transportAlongCurve_transportsPage (ClosedBand.into v))
    (by rw [liftedParameter_base]; exact transportFromCuff_transportsPage c (angleChart c v, upperEnd)) e l d

structure TransportAt (c : Bool) (v : Band) : Prop where
  extendsSmoothly : ExtendsSmoothly c (angleChart c v, upperEnd)
  clear : ∀ r x t, annulusMap c (angleChart c v, r) ≠ baseCollar A x t
  movesHoles : MovesHoles middle (liftedParameter c v.val) (comparison c v)
  line : annulusMap c (angleChart c v, upperEnd) = centralCurve (ClosedBand.into v)
  radial_collar_germ :
    ∀ᶠ z in 𝓝 (v, (0 : Half)),
      annulusMap c (angleChart c z.1, ClosedBand.right z.2) = bicollar (ClosedBand.into z.1, Manifold.Collars.Rounding.toward c z.2) ∧
      transportFromCuff c (angleChart c z.1, ClosedBand.right z.2) ∘ comparison c z.1 =
        transportAcrossCurve (ClosedBand.into z.1, Manifold.Collars.Rounding.toward c z.2)

lemma transportAt_near (c) : ∀ᶠ v in 𝓝 (0 : Band), TransportAt c v := by
  have ch :
      ∀ᶠ z in 𝓝 ((0 : Band), (0 : Half)),
        annulusMap c (angleChart c z.1, ClosedBand.right z.2) = bicollar (ClosedBand.into z.1, Manifold.Collars.Rounding.toward c z.2) ∧
        transportFromCuff c (angleChart c z.1, ClosedBand.right z.2) ∘ comparison c z.1 =
          transportAcrossCurve (ClosedBand.into z.1, Manifold.Collars.Rounding.toward c z.2) := by
    have t := ((route_con c).prodMap ClosedBand.isOpenEmbedding_right.continuous).continuousAt
      (x := ((0 : Band), (0 : Half)))
    filter_upwards [annulusMap_right_germ c, t.eventually (transportFromCuff_end c),
      continuousAt_fst.eventually (ray_annulusMap c)] with z e m k
    refine ⟨e, ?_⟩
    funext w
    dsimp only [Prod.map] at m
    rw [m, e, k]
    exact congrArg (fun x => localTransport _ _ x) (outerTransport_comparison c z.1 w)
  filter_upwards [
    ((route_con c).continuousAt (x := 0)).eventually (extendsSmoothly_near c),
    annulusMap_clear c, comparison_movesHoles c, ray_annulusMap c,
    (continuous_id'.prodMk continuous_const).continuousAt.eventually ch.eventually_nhds]
    with v g k p l m
  exact ⟨g, k, p, l, m⟩

end Decomposition.Western.Transport

end

end OAI.Geometry.ExoticSphere

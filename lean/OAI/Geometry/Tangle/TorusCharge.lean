import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.ExoticSphere.VertexCharge.MarkedPoints
import OAI.Geometry.ExoticSphere.VertexCharge.TorusClasses

/-!
The product chart reverses the torus orientation. Comparing the planar and torus indices shows that
the charge of a phased torus configuration vanishes.
-/

namespace OAI.Geometry.Tangle.FramedPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter _root_.Topology
open scoped unitInterval _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation Manifold.Surface
open Skein Skein.TangleCategory Skein.FramedFamily Skein.FramedCurve Skein.EnhancedSewing
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

theorem chargeClass_eq_zero {Y : Manifold.Collars.OrientedManifold 2}
    (p : SurfacePoints .lifted Y) :
    cohomologyClass _ p.points.w = 0 := by
  refine (ExoticSphere.VertexCharge.tidy_spots p.points).pic.eq_zero.mpr ⟨p.phase,
      Line.on_univ.mp ?_, ?_⟩
  · exact (compatiblePhase_lit_iff (fun _ _ _ => regularFrameAt_spot p.points _)).mp
      p.compatiblePhase
  · filter_upwards [p.compactSupport.compl_mem_cocompact] with x hx
    exact not_not.mp (fun h => hx (subset_closure h))

lemma exists_pullback {X Y : Manifold.Collars.OrientedManifold 2}
    (e : Manifold.Collars.OrientedEmbedding X Y) (q : Configuration Y)
    (cover : (q.sites : Set Y.X) ⊆ range e.f) :
    ∃ p : Configuration X, PushesFrame e p.w q.w ∧ charge p = charge q := by
  classical
  let s := q.sites.preimage e.f e.inj.injOn
  have m {x} : x ∈ s ↔ e.f x ∈ q.sites := Finset.mem_preimage
  let p : Configuration X := ⟨s, fun x hx =>
    (AtlasOrientation.derivativeEquiv (e.preservesOrientation.regular x)).trans (q.atSite (e.f x) (m.mp hx))⟩
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · funext x
    rw [pullFrame_eq, FramedPoints.w, FramedPoints.w]
    by_cases h : x ∈ p.sites
    · rw [dite_eq_left (m.mp h), dite_eq_left h]; rfl
    · rw [dite_eq_right (mt m.mpr h), dite_eq_right h]; rfl
  · intro y hy
    rw [FramedPoints.w, dite_eq_right (fun (h : y ∈ q.sites) => hy (cover h))]
  · refine Finset.sum_bij (fun x _ => e.f x) (fun _ hx => m.mp hx)
      (fun _ _ _ _ h => e.inj h) ?_ ?_
    · intro y hy
      obtain ⟨x, rfl⟩ := cover hy
      exact ⟨x, m.mpr hy, rfl⟩
    intro x hx
    have eq : positiveAt p x = positiveAt q (e.f x) := by
      apply Bool.eq_iff_iff.mpr
      rw [positiveAt, positiveAt, decide_eq_true_eq, decide_eq_true_eq]
      have d : map (p.atSite x hx) 2 (X.orientation.field x) =
          map (q.atSite (e.f x) (m.mp hx)) 2 (Y.orientation.field (e.f x)) := by
        change map ((AtlasOrientation.derivativeEquiv _).trans _) _ _ = _
        rw [← map_trans, e.preservesOrientation.preserves x]
      exact ⟨fun ⟨_, h⟩ => ⟨m.mp hx, d.symm.trans h⟩,
        fun ⟨_, h⟩ => ⟨hx, d.trans h⟩⟩
    rw [eq]

private abbrev orientedPlane : Manifold.Collars.OrientedManifold 2 :=
  @Manifold.Collars.OrientedManifold.mk _ _ ExoticSphere.VertexCharge.xy
    (inferInstanceAs (T2Space (ℝ × ℝ)))
    (inferInstanceAs (SecondCountableTopology (ℝ × ℝ)))
private local instance : T2Space orientedPlane.X := orientedPlane.hausdorff
private abbrev torus := Circle × Circle
private local instance : T2Space ExoticSphere.AnnularWords.models.torus.X := ExoticSphere.AnnularWords.models.torus.hausdorff

private lemma planeIndex_eq_charge (p : Configuration orientedPlane) :
    index (cohomologyClass _ p.w) = charge p :=
  let e : Manifold.Collars.OrientedEmbedding orientedPlane ExoticSphere.VertexCharge.complexPlane :=
    ⟨_, Manifold.Orientation.positive_complex, Complex.equivRealProdCLM.symm.injective⟩
  (ExoticSphere.VertexCharge.planeDegree_xy e.preservesOrientation (ef := e.embedding) _).symm.trans
    (ExoticSphere.VertexCharge.spots_degree e p)

private lemma positive_arc :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation arc := by
  have hp :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation angle :=
    Manifold.Orientation.positive_real (show ContDiff ℝ ∞ angle from contDiff_const.mul Real.contDiff_arctan)
      fun t => by
        unfold angle
        rw [((Real.hasDerivAt_arctan t).const_mul _).deriv]
        positivity
  exact hp.comp Manifold.Orientation.positive_circ

private lemma torusIndex_arc (x : Hc (ℝ × ℝ) 2) :
    ExoticSphere.VertexCharge.torusChargeClass (push (arc_open.prodMap arc_open) 2 x) =
      index x := by
  obtain ⟨y, rfl⟩ := (suspend (by decide)).surjective x
  have e :
      ExoticSphere.VertexCharge.torusChargeClass (angular (by decide) (push arc_open 1 y, 0)) =
        Hc.degree y := by
    rw [ExoticSphere.VertexCharge.torusChargeClass, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    exact winding_push y
  rw [angular_apply, map_zero, add_zero, suspend_push (by decide) arc_open,
    ← push_comp] at e
  rw [index, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact e

private lemma translation_push (t : torus) (x : Hc torus 2) :
    push (Homeomorph.mulLeft t).isOpenEmbedding 2 x = x := by
  let γ := PathConnectedSpace.somePath t⁻¹ (1 : torus)
  have h : Continuous (fun z : I × torus => γ z.1 * z.2) :=
    (γ.continuous.comp continuous_fst).mul continuous_snd
  rw [← tr_eq_push, tr_eq_pull,
    pull_homotopy (hq := isProperMap_id) h.isProperMap, pull_id]
  · funext y
    exact congrArg (· * y) γ.source
  · funext y
    exact (congrArg (· * y) γ.target).trans (one_mul y)

private def torusChart (M : ExoticSphere.AnnularWords.Models) (t : torus) :
    Manifold.Collars.OrientedEmbedding orientedPlane M.torus where
  f z := t * (arc z.2, arc z.1)
  preservesOrientation := by
    rw [M.torus_dir]
    exact (Manifold.Orientation.positive_swap_head_tail Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation).comp
      ((positive_arc.comp (Manifold.Orientation.positive_rotation t.1)).prod (positive_arc.comp (Manifold.Orientation.positive_rotation t.2)))
  inj :=
    ((Homeomorph.mulLeft t).isOpenEmbedding.comp
      ((arc_open.prodMap arc_open).comp (Homeomorph.prodComm ..).isOpenEmbedding)).injective

private lemma exists_torusChart_cover (M : ExoticSphere.AnnularWords.Models) (s : Set M.torus.X)
    (hs : s.Finite) :
    ∃ t, s ⊆ range (torusChart M t).f := by
  have pick (f : M.torus.X → Circle) :
      ∃ a : Circle, ∀ z ∈ s, ∃ x, a * arc x = f z := by
    have r : (range arc).Infinite := infinite_range_of_injective arc_open.injective
    have h : ¬range arc ⊆ f '' s := fun e => r ((hs.image f).subset e)
    obtain ⟨b, _, hb⟩ := not_subset.mp h
    let a := b / antipode
    refine ⟨a, fun z hz => ?_⟩
    have m : a⁻¹ * f z ∈ range arc := by
      rw [range_arc]
      intro e
      have : f z = a * antipode := inv_mul_eq_iff_eq_mul.mp e
      exact hb ⟨z, hz, this.trans (div_mul_cancel ..)⟩
    obtain ⟨x, hx⟩ := m
    exact ⟨x, by rw [hx, mul_inv_cancel_left]⟩
  obtain ⟨a, ha⟩ := pick Prod.fst
  obtain ⟨b, hb⟩ := pick Prod.snd
  refine ⟨(a, b), fun z hz => ?_⟩
  obtain ⟨y, ey⟩ := ha z hz
  obtain ⟨x, ex⟩ := hb z hz
  exact ⟨(x, y), Prod.ext ey ex⟩

theorem torusIndex_eq_neg_charge (M : ExoticSphere.AnnularWords.Models)
    (q : Configuration M.torus) :
    ExoticSphere.VertexCharge.torusChargeClass (cohomologyClass _ q.w) = -charge q := by
  obtain ⟨t, h⟩ := exists_torusChart_cover M _ q.sites.finite_toSet
  obtain ⟨p, c, k⟩ := exists_pullback _ q h
  let a := (Homeomorph.prodComm ℝ ℝ).isOpenEmbedding
  let b := arc_open.prodMap arc_open
  let d := (Homeomorph.mulLeft t).isOpenEmbedding
  have f (x : Hc (ℝ × ℝ) 2) :
      ExoticSphere.VertexCharge.torusChargeClass (push (d.comp (b.comp a)) 2 x) = -index x := by
    rw [push_comp (b.comp a) d, translation_push, push_comp a b, torusIndex_arc,
      ExoticSphere.VertexCharge.plane_swap, _root_.map_neg]
  rw [c.cohomologyClass_eq (ExoticSphere.VertexCharge.tidy_spots p), ← k, ← planeIndex_eq_charge]
  exact f _

theorem torus_charge_eq_zero (M : ExoticSphere.AnnularWords.Models)
    (b : SurfacePoints .lifted M.torus) :
    charge b.points = 0 :=
  neg_eq_zero.mp ((torusIndex_eq_neg_charge M b.points).symm.trans
      (by rw [chargeClass_eq_zero b, map_zero]))

end

end OAI.Geometry.Tangle.FramedPoints

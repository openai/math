module

public import OAI.DifferentialTopology.Handles.TowerModel.Ends

/-!
Compatibility between a framed attaching circle and the parametrization of its solid torus.
-/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.TowerModel
open GeometricTopology (CircleHomeomorphism SquareBoundary CompactGraph Plane)
open GeometricTopology.TorusSubdivision
open GeometricTopology.TorusEmbedding (circleEquiv squareHomeomorph radialPoint TorusParametrization UnitCircle circleCoord polarPoint)
open GeometricTopology.TorusCompression (AdmitsAngularControl HasPlugs Cut attachingImage)
open GeometricTopology.TorusInsertion
open scoped ContDiff
open GeometricTopology.SmoothEmbedding (SmoothHomeomorph RegularEmbedding)
open GeometricTopology.TorusEmbedding (InvariantCondition ReplacementSupport SupportedEmbedding)

abbrev scaleNormal (z : ℝ) : complexTwoSpace → complexTwoSpace := fun p => (p.1, z • p.2)
lemma scaleNormal_mul (b a) : scaleNormal a ∘ scaleNormal b = scaleNormal
    (a*b) := by ext <;>simp[scaleNormal, mul_assoc]
@[simp] lemma scaleNormal_c (x) (r) : scaleNormal r (circleInPlane x) = circleInPlane x := by simp[scaleNormal, circleInPlane]
lemma rescale_fixed_on_circle {x} (u : x ∈ attachingCircle) (r) :
    scaleNormal r x = x := by obtain ⟨_, rfl⟩ := u; exact scaleNormal_c ..
@[fun_prop] lemma continuous_rescale : Continuous (uncurry scaleNormal) := by unfold uncurry scaleNormal; fun_prop

def paddedPattern (d : List StageType) :=.uncapped::.uncapped::d ++
    [.partiallyCapped,.partiallyCapped]

def AgreesOnCollar (p:TorusParametrization)(f:ambientSelfMap) :=
    ∃δ>0,(p:ambientSelfMap)=ᶠ[𝓝ˢ attachingCircle](f ∘ scaleNormal δ)
variable {p : TorusParametrization} {x y : ambientSelfMap}

lemma AgreesOnCollar.transfer (u : AgreesOnCollar p x) (h : SameBoundaryGerm y x) :
    AgreesOnCollar p y := by
 obtain ⟨r, i, m⟩ := u
 exact ⟨_, i, m.trans (eventually_nhdsSet_iff_forall.mpr fun a d =>
      (h.symm.compactOpenNhds d).comp_tendsto (
         show Tendsto (scaleNormal r) _ _ from by
           refine Tendsto.mono_right
            ((continuous_rescale.comp (continuous_const.prodMk continuous_id)).tendsto a) ?_
           change 𝓝 (scaleNormal r a) ≤ _
           rw[rescale_fixed_on_circle d]
           )),⟩

def SupportsTower : InvariantCondition where
  condition p U := ∃ z : Tower, z.Admissible ∧ z.interiorSupport ⊆ U ∧ AgreesOnCollar p z.attachingBoundary.chart ∧ ∃ d, z.HasLevels (paddedPattern d)
  invariant := by
    rintro p U ⟨z, v, b, ⟨r, n, f⟩, l, g⟩ h
    have a : IsDiffeomorphism h := ⟨fun _ => (DiffeoOn.flat.mpr (h.regularEmbedding univ)).localDiffeoAt _ trivial, h.homeomorph.bijective⟩
    refine ⟨z.map a, v.admissible_image a, z.map_interiorSupport a ▸ image_mono b,
      ⟨r, n,?_⟩, l, Tower.hasLevels_map g a⟩
    rw[z.map_attachingBoundary]
    exact f.mono fun _ v => congrArg h v

abbrev collarFootprint := GeometricTopology.TorusEmbedding.solidTorus 1
lemma isCompact_collarFootprint : IsCompact collarFootprint :=
    GeometricTopology.TorusEmbedding.solidTorus_closed 1

lemma collar_subset_cap {z : complexTwoSpace} (h : z ∈ attachingCircle) :
    z ∈ GeometricTopology.TorusEmbedding.openFiberTorus := by
 obtain ⟨x, rfl⟩ := h
 exact ⟨x.prop, mem_ball_zero_iff.mpr (by norm_num[circleInPlane])⟩
lemma rescale_zero {z} (h : z ∈ collarFootprint) : scaleNormal 0 z ∈ attachingCircle :=
   attachingCircle_iff.mpr ⟨mem_unitCircleSet.mp h.1, zero_smul ..⟩

lemma eventually_of_collar :
    ∀{Q: complexTwoSpace→Prop}, (∀ᶠa in 𝓝ˢ attachingCircle,Q a) →
       ∀ᶠr in 𝓝 0, ∀ᶠa in 𝓝ˢ collarFootprint,Q (scaleNormal r a):=fun {_} k=>
    isCompact_collarFootprint.eventually_uniform_on_nhdsSet fun _ u => continuous_rescale.continuousAt.eventually
      (k.filter_mono (nhds_le_nhdsSet (rescale_zero u)))

theorem exists_matching_scale (a:AgreesOnCollar p x){P:ℝ→Prop}(v:∀ᶠδ in 𝓝[>] 0,P δ):
  ∀ᶠs in 𝓝[>] 0,∃(h:0<s)(u:s≤1)(δ:ℝ),0<δ∧CollarAgreement (p.scale s h u) x δ∧P δ:= by
 obtain ⟨r, d, t⟩ := a
 have f : Tendsto (r * ·) (𝓝[>] 0) (𝓝[>] 0) := by
   refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using
    ((show Continuous (fun x => r*x) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi _)),?_⟩
   filter_upwards[self_mem_nhdsWithin] with x (u : 0<x) using mul_pos d u
 filter_upwards[eventually_of_collar t |>.filter_mono nhdsWithin_le_nhds, Ioc_mem_nhdsGT (by norm_num : 0<(1 : ℝ)), f.eventually v]
   with s l z b
 refine ⟨z.1, z.2, _, mul_pos d z.1, l.mono (fun _ k =>?_ ), b⟩
 exact k.trans (congrArg x (congrFun (scaleNormal_mul s r) _))

lemma CollarAgreement.agreesOnCollar {δ} (h : CollarAgreement p x δ) (u : 0<δ) :
    AgreesOnCollar p x := ⟨_, u,
   h.filter_mono (nhdsSet_mono (fun _ d => GeometricTopology.TorusEmbedding.cap_in (collar_subset_cap d)))⟩

lemma AgreesOnCollar.scale (u : AgreesOnCollar p x) {s : ℝ} (d : 0<s) (t : s ≤ 1) :
    AgreesOnCollar (p.scale s d t) x := by
 obtain ⟨r, i, w⟩ := u
 refine ⟨r*s, mul_pos i d, eventually_nhdsSet_iff_forall.mpr fun z l =>?_⟩

 filter_upwards[((continuous_rescale.comp (continuous_const.prodMk continuous_id) :
   Continuous (scaleNormal s)).tendsto z).eventually
       (w.filter_mono (nhds_le_nhdsSet (show scaleNormal s z ∈ attachingCircle from (rescale_fixed_on_circle l s).symm ▸ l)))]
   with t e using e.trans (congrArg x (congrFun (scaleNormal_mul s r) t))

variable {U : Set complexTwoSpace} {g : FramedCircle}

lemma AgreesOnCollar.enters (u : AgreesOnCollar p g.chart) (v : p.AdmissibleRegion U) :
      InwardBoundary g U := by
 obtain ⟨r, d, w⟩ := u
 intro z l
 have h : scaleNormal r⁻¹ z ∈ attachingCircle := by rwa[rescale_fixed_on_circle l]
 let m := ((continuous_rescale.comp (continuous_const.prodMk continuous_id) :
     Continuous (scaleNormal r⁻¹)).tendsto z)
 filter_upwards[m.eventually (w.filter_mono (nhds_le_nhdsSet h)), m.eventually (v.near_inner _ (collar_subset_cap h))]
    with y e t
 have e': p (scaleNormal r⁻¹ y) = g.chart y := by
    refine Eq.trans e (congrArg g.chart ?_)
    exact Prod.ext rfl (smul_inv_smul₀ d.ne' _)
 rw[←e']; exact t.trans (GeometricTopology.TorusEmbedding.mem_openDiskCylinder _)

/-- The parametrization fits inside U near the attaching collar. -/
def CollarFits (p : TorusParametrization) (U : Set complexTwoSpace) : Prop :=
  ∀ᶠy in 𝓝ˢ collarFootprint,p y∈U ↔ ‖y.1‖<1
lemma admissibleRegion_of_collarFits (o : IsOpen U) (h : CollarFits p U) : p.AdmissibleRegion U := by
 refine ⟨o, fun x b =>?_⟩
 simp_rw[GeometricTopology.TorusEmbedding.mem_openDiskCylinder]
 exact h.filter_mono (nhds_le_nhdsSet (GeometricTopology.TorusEmbedding.cap_in b))

lemma smooth_rescaling {r : ℝ} (v : 0<r) : RegularEmbedding (scaleNormal r) collarFootprint :=
   RegularEmbedding.id.prodMap (RegularEmbedding.equiv (ContinuousLinearEquiv.smulLeft (M₁ := ℂ) (Units.mk0 r v.ne')))

lemma root_eq (u : AgreesOnCollar p x) : p '' attachingCircle = x '' attachingCircle := by
 have v : EqOn (⇑p) x attachingCircle := by
   obtain ⟨z, w, r⟩ := u
   intro y m
   exact ((r.filter_mono (nhds_le_nhdsSet m)).eq_of_nhds).trans
        (congrArg _ (rescale_fixed_on_circle m z))
 exact v.image_eq

/-- A narrow collar with its attaching torus contained in N. -/
lemma exists_small_collar
   (e : InwardBoundary g U) (c : SameBoundaryGerm g.chart x)
   {N : Set complexTwoSpace} (o : IsOpen N) (r : g.support ⊆ N) :
   ∀ᶠδ in 𝓝[>] 0,∃p:TorusParametrization,CollarAgreement p g.chart δ ∧ CollarAgreement p x δ ∧ CollarFits p U ∧ attachingImage p⊆N:= by
 obtain ⟨a, m, u, b⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
 have k:∀ᶠy in 𝓝ˢ attachingCircle,g.chart y∈N:= eventually_nhdsSet_iff_forall.mpr fun _ d=>
    (g.diffeoOn.smoothAt _ d).continuousAt.eventually (o.eventually_mem (r (mem_image_of_mem _ d)))

 filter_upwards [(eventually_of_collar
   (Eventually.and (show ∀ᶠ z in 𝓝ˢ attachingCircle,z∈a.source from a.open_source.mem_nhdsSet.mpr m)
    (k.and (Eventually.and c (eventually_nhdsSet_iff_forall.mpr e))))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin]
    with δ w (p : 0<δ)

 have z : RegularEmbedding (g.chart ∘ scaleNormal δ) collarFootprint := (smooth_rescaling p).compose
    (DiffeoOn.flat.mp (show DiffeoOn g.chart a.source from by rw[← b]; exact u))
     (fun _ h => (w.self_of_nhdsSet _ h).1)
 exact ⟨⟨_, z⟩, EventuallyEq.rfl, w.mono fun _ t => t.2.2.1, w.mono fun _ t => t.2.2.2,
      mapsTo_iff_image_subset.mp fun _ h => (w.self_of_nhdsSet _ h).2.1⟩

section regular
variable {a:complexTwoSpace} {S V:Set complexTwoSpace} (h:∀ᶠb in 𝓝 a,b∈S↔b∈V)
include h

lemma eventually_closure_iff : ∀ᶠb in 𝓝 a,b∈closure S ↔ b∈closure V:=by
 filter_upwards [eventually_eventually_nhds.mpr h] with b d
 rw[mem_closure_iff_frequently, mem_closure_iff_frequently]
 exact ⟨fun q => q.mp (d.mono fun _ l => l.mp), fun q => q.mp (d.mono fun _ l => l.mpr)⟩
lemma eventually_interior_iff : ∀ᶠb in 𝓝 a,b∈interior S ↔ b∈interior V:=by
 rw[←compl_compl (interior S),←compl_compl (interior V),←closure_compl,←closure_compl]
 exact (eventually_closure_iff (S := Sᶜ) (V := Vᶜ) (h.mono fun _ l => not_congr l)).mono fun _ l => not_congr l
end regular

theorem regular_open_near_roots (h : CollarFits p U) :
   attachingImage p ⊆ closure U ∧
   ∀ᶠz in 𝓝ˢ (attachingImage p),z∈interior (closure U) ↔ z∈U:=by
 obtain ⟨e, u, q, a⟩ := (DiffeoOn.flat.mpr p.smooth_embedding).extends_to_partialHomeomorph isCompact_collarFootprint

 have k x (d : x ∈ collarFootprint) :
   ∀ᶠy in 𝓝 x, y ∈ (p:ambientSelfMap) ⁻¹' U ↔ y∈ GeometricTopology.TorusEmbedding.openDiskCylinder:=
   (h.filter_mono (nhds_le_nhdsSet d)).mono fun y r => r.trans (GeometricTopology.TorusEmbedding.mem_openDiskCylinder y).symm

 have m : closure GeometricTopology.TorusEmbedding.openDiskCylinder = closedBall 0 1 ×ˢ univ := by simp[closure_prod_eq, closure_ball]

 have n : interior (closure GeometricTopology.TorusEmbedding.openDiskCylinder) = GeometricTopology.TorusEmbedding.openDiskCylinder := by
    rw[m, interior_prod_eq, interior_closedBall _ one_ne_zero, interior_univ]
 have j x (d:x∈collarFootprint): ∀ᶠy in 𝓝 x,p y∈closure U↔y∈closure GeometricTopology.TorusEmbedding.openDiskCylinder:= by
   filter_upwards[e.open_source.eventually_mem (u d), eventually_closure_iff (k x d)] with y f g
   exact ((and_iff_right f).symm.trans
        (Iff.trans
         (show y ∈ e.source ∩ (p : ambientSelfMap) ⁻¹' closure U ↔ y ∈ e.source ∩ closure ((p : ambientSelfMap) ⁻¹' U)
          by rw [←a, e.preimage_closure])
         (and_iff_right f))).trans g

 constructor
 · rintro _ ⟨x, d, rfl⟩
   apply (j x d).self_of_nhds.mpr; rw[m]
   exact ⟨mem_closedBall_zero_iff.mpr (mem_unitCircleSet.mp d.1).le, trivial⟩
 apply eventually_nhdsSet_iff_forall.mpr
 rintro _ ⟨x, d, rfl⟩
 suffices m:∀ᶠ y in 𝓝 x,p y∈interior (closure U) ↔ p y∈U by
   refine mem_of_superset (((DiffeoOn.flat.mpr p.smooth_embedding).localDiffeoAt x d).image_mem_nhds m) ?_
   rintro _ ⟨_, t, rfl⟩; exact t
 have l := eventually_interior_iff (S := (p : ambientSelfMap) ⁻¹' closure U) (V := closure GeometricTopology.TorusEmbedding.openDiskCylinder) (j x d)
 rw[n] at l
 filter_upwards[e.open_source.eventually_mem (u d), l, k x d] with y r t f
 exact ((and_iff_right r).symm.trans
        (Iff.trans
         (show y ∈ e.source ∩ (p : ambientSelfMap) ⁻¹' interior (closure U) ↔ y ∈ e.source ∩ interior ((p : ambientSelfMap) ⁻¹' closure U)
          by rw [←a, e.preimage_interior])
         (and_iff_right r))).trans (t.trans f.symm)

theorem isCompact_roots (q : TorusParametrization) : IsCompact (attachingImage q) :=
    isCompact_collarFootprint.image_of_continuousOn q.smooth_embedding.cont

abbrev collaredSupport (p : TorusParametrization) (x : Tower) := attachingImage p ∪ x.support
theorem isCompact_collaredSupport (p : TorusParametrization) (x : Tower) : IsCompact
    (collaredSupport p x) := (isCompact_roots _).union x.compact_support

lemma support_eq_roots_union {x : Tower} (a : AgreesOnCollar p x.attachingBoundary.chart) :
    collaredSupport p x = attachingImage p ∪ x.interiorSupport := by
  have w : x.attachingBoundary.support ⊆ attachingImage p := by
     rw[FramedCircle.support,← root_eq a]
     exact image_mono (fun _ d => GeometricTopology.TorusEmbedding.cap_in (collar_subset_cap d))
  dsimp only [collaredSupport]
  nth_rw 1 [x.support_eq_union, union_comm x.interiorSupport x.attachingBoundary.support]
  rw [← union_assoc, union_eq_self_of_subset_right w]

/-- Choosing admissible torus data in a prescribed neighborhood of the tower skeleton. -/
theorem fits_near_skeleton {x : Tower} {S : Set complexTwoSpace} (v : x.Admissible)
    (b :∃ d, x.HasLevels (paddedPattern d))
   (a : AgreesOnCollar p x.attachingBoundary.chart)
   (m : x.interiorSupport ⊆ U) (o : IsOpen U) (h : CollarFits p U)
   (r : IsOpen S) (t : collaredSupport p x ⊆ S) :
     ∃ A ⊆ S, GeometricTopology.TorusEmbedding.SupportedEmbedding SupportsTower p A ∧ interior A ⊆ U := by
 obtain ⟨d, f⟩ := regular_open_near_roots h
 have j:∀ᶠz in 𝓝ˢ (collaredSupport p x), z∈interior (closure U)→ z∈U:=by
   rw[support_eq_roots_union a]; apply eventually_nhdsSet_iff_forall.mpr
   rintro y (u|u)
   · exact (f.filter_mono (nhds_le_nhdsSet u)).mono fun _ m => m.mp
   exact (o.eventually_mem (m u)).mono fun _ i _ => i

 obtain ⟨L, ⟨l, q,-⟩, e⟩ := (isCompact_collaredSupport _ _).nhdsSet_basis_isCompact_isClosed.mem_iff.mp
     (inter_mem j (r.mem_nhdsSet.mpr t))

 let A := L ∩ closure U
 have z : interior A = interior L ∩ U := by
   rw[interior_inter]
   exact Subset.antisymm (fun _ u => ⟨u.1, (e (interior_subset u.1)).1 u.2⟩)
     (inter_subset_inter_right _ (o.subset_interior_iff.mpr subset_closure))
 have w : collaredSupport p x ⊆ interior L := fun _ c => mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet c l)
 have N {x} (d : x ∈ collarFootprint) : p x ∈ interior L :=
    w (Or.inl (mem_image_of_mem _ d))

 have U': CollarFits p (interior A) := eventually_nhdsSet_iff_forall.mpr (fun x d =>
    ((h.filter_mono (nhds_le_nhdsSet d)).and
      (((DiffeoOn.flat.mpr p.smooth_embedding).smoothAt _ d).continuousAt.eventually (isOpen_interior.eventually_mem (N d)))).mono fun y c =>
         (z ▸ (show p y ∈ interior L ∩ U ↔ ‖y.1‖<1 from (and_iff_right c.2).trans c.1)))

 refine ⟨A, fun _ i => (e i.1).2, ⟨⟨x, v,?_, a, b⟩, admissibleRegion_of_collarFits isOpen_interior U',
    q.inter_right isClosed_closure,
    fun _ i => ⟨interior_subset (N i), d (mem_image_of_mem _ i)⟩,?_⟩, z ▸ inter_subset_right⟩
 · exact fun _ i => z ▸ (show _ ∈ interior L ∩ U from ⟨w (Or.inr i.1), m i⟩)
 exact fun _ i g => ((U'.self_of_nhdsSet _ i).mp g).ne (mem_unitCircleSet.mp i.1)

end DifferentialTopology.Handles.TowerModel

end

end

end OAI

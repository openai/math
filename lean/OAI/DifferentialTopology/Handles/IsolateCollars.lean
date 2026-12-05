module

public import OAI.DifferentialTopology.Handles.ResolveCrossing

namespace OAI

@[expose] public section

/-! Isolating collars in source and target for a simultaneous local resolution. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {C : HandleSites} {f : C.ambientSurface → complexTwoSpace} {χ : ScaledDisk → ambientSelfMap} {U : Set complexTwoSpace} {p q : ScaledDisk}

/-- A two-sheet resolution problem, with ℓ chosen supporting neighborhood U for changes. -/
structure SlitEmbedding (f : C.ambientSurface → complexTwoSpace)
    (χ : ScaledDisk → ambientSelfMap) (U : Set complexTwoSpace) : Prop where
  embedding : EmbeddingOn f C.slitsᶜ
  smoothAtSlits : ∀ p ∈ C.sites, LocalDiffeoAt (χ p) 0
  injectiveCenters : InjOn (fun p => χ p 0) C.sites
  avoids : ∀ p ∈ C.sites, ∀ x ∉ C.slits, f x ≠ χ p 0
  containsNeighborhood : ∀ p ∈ C.sites, U ∈ 𝓝 (χ p 0)
  localModel : ∀p∈C.sites, ∀ᶠr in 𝓝 (0:ℝ),∀u:unitCircle, r≠0→f (C.cylinderMap p (u,r))= χ p (resolutionCylinder 0 (u,r))

def closestChartRegion (C : HandleSites) (χ : ScaledDisk → ambientSelfMap) (p : ScaledDisk) :
    Set complexTwoSpace :=
  {z|∀ r ∈ C.sites, r ≠ p → dist z (χ p 0)<dist z (χ r 0)}

lemma unique_closest_chart {z} (i : p ∈ C.sites) (j : q ∈ C.sites)
    (u : z ∈ closestChartRegion C χ p) (v : z ∈ closestChartRegion C χ q) : p = q := by
 by_contra n
 exact (u q j (Ne.symm n)).not_gt (v p i n)

lemma SlitEmbedding.closestChartRegion_mem_nhds (a : SlitEmbedding f χ U) (i : p ∈ C.sites) :
      closestChartRegion C χ p ∈ 𝓝 (χ p 0) :=
  (eventually_all_finite C.finite).mpr fun _r j =>
  by
   by_cases n : _r ≠ p
   · have u : dist (χ p 0) (χ p 0)<dist (χ p 0) (χ _r 0) := by
       rw[dist_self]; exact dist_pos.mpr (fun e => n (a.injectiveCenters j i e.symm))
     exact ((isOpen_lt (continuous_id.dist continuous_const)
           (continuous_id.dist continuous_const)).eventually_mem u).mono
          fun _ x _ => x
   filter_upwards; tauto

abbrev closedStrip (r : ℝ) : Set openCylinder := {t| |t.2| ≤ r}
abbrev openStrip (r : ℝ) : Set openCylinder := {t| |t.2|<r}
lemma isCompact_closedStrip (r : ℝ) : IsCompact (closedStrip r) := by
   rw [show closedStrip r = univ ×ˢ Icc (-r) r from Set.ext fun _ => by simp [closedStrip, abs_le]]
   exact isCompact_univ.prod isCompact_Icc

lemma openStrip_open (r) : IsOpen (openStrip r) :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const

/-- Sufficient uniform conditions at size r. -/
structure CrossingCharts (f : C.ambientSurface → complexTwoSpace)
    (χ : ScaledDisk → ambientSelfMap) (U : Set complexTwoSpace) (r : ℝ) : Prop where
  radius_lt : r < 1/4
  diffeoOn_charts : ∀ p ∈ C.sites, DiffeoOn (χ p) (closedBall 0 (r+r))
  preimage : ∀ p ∈ C.sites,∀ x ∈ closedStrip r, cylinderParam x ∈ torusChartSource ∧ (x.2 ≠ 0 → f (C.cylinderMap p x) = χ p (resolutionCylinder 0 x))
  mapsTo : ∀ p ∈ C.sites, MapsTo (χ p) (closedBall 0 (r+r)) (closestChartRegion C χ p ∩ U)

variable {r t : ℝ}

lemma SlitEmbedding.exists_crossingCharts (m : SlitEmbedding f χ U) :
   ∃ r>0, CrossingCharts f χ U r := by
 obtain ⟨d, y, w⟩ := nhds_basis_closedBall.eventually_iff.mp (cylinderParam_mem_chart.and
      ((eventually_all_finite C.finite).mpr m.localModel))
 have a:∀ᶠ r in 𝓝 (0:ℝ), CrossingCharts f χ U r:=by
    have b:∀ᶠr in 𝓝 (0:ℝ),∀p∈C.sites,
      DiffeoOn (χ p) (closedBall 0 (r+r)) ∧ MapsTo (χ p) (closedBall 0 (r+r))
       (closestChartRegion C χ p ∩ U) := (eventually_all_finite C.finite).mpr fun p i => by
         have j := m.smoothAtSlits _ i
         obtain ⟨V, o, s, g⟩ := (show DiffeoOn (χ p) {0} from
          ⟨by simpa using j, injOn_singleton ..⟩).extends_to_open isCompact_singleton
         obtain ⟨e, n, c⟩ := nhds_basis_closedBall.mem_iff.mp
              (inter_mem (o.mem_nhds (s (mem_singleton 0)))
                (j.smoothAt.continuousAt (inter_mem (m.closestChartRegion_mem_nhds i) (m.containsNeighborhood _ i))))
         filter_upwards [eventually_lt_nhds (_root_.half_pos n)] with r hr
         have k := closedBall_subset_closedBall (x := (0 : complexTwoSpace)) (show r+r ≤ e by linarith)
         exact ⟨g.mono (fun _ u => (c (k u)).1), fun _ u => (c (k u)).2⟩

    filter_upwards [b, eventually_lt_nhds y, eventually_lt_nhds
        (by norm_num : (0 : ℝ)<1/4)] with r t e c
    refine ⟨c, fun _ i => (t _ i).1,?_, fun _ i => (t _ i).2⟩
    rintro p i ⟨u, a⟩ (v : |a| ≤ r)
    have k := w (mem_closedBall_zero_iff.mpr (by simpa using v.trans e.le : ‖a‖ ≤ d))
    exact ⟨(k.1 u).1, k.2 p i u⟩
 obtain ⟨r,t,e⟩:= ((show ∀ᶠr in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds a)).exists
 exact ⟨r, t, e⟩

namespace CrossingCharts
variable (s : CrossingCharts f χ U r)
include s
lemma chart_mem_closest_region (i : p ∈ C.sites) {z : complexTwoSpace} (h :‖z‖ ≤ r+r) :
    χ p z ∈ closestChartRegion C χ p ∩ U :=
  s.mapsTo _ i (mem_closedBall_zero_iff.mpr h)

lemma cylinderMap_eq (i : p ∈ C.sites) (j : q ∈ C.sites) {x y}
    (a : x ∈ closedStrip r) (b : y ∈ closedStrip r)
    (e : C.cylinderMap p x = C.cylinderMap q y) : p = q ∧ x = y :=
  have g := C.torusInclusion_eq i j (s.preimage _ i x a).1 (s.preimage _ j y b).1 e
  have n := s.radius_lt
  have d := congrArg Prod.fst g.2
  have e := congrArg Prod.snd g.2
  ⟨g.1, Prod.ext d ((circleParam_eq_of_close
     (show |x.2-y.2|<1 from abs_lt.mpr (by
       rcases abs_le.mp (show |x.2| ≤ r from a) with ⟨_, _⟩; rcases abs_le.mp (show |y.2| ≤ r from b) with ⟨_, _⟩
       constructor<;>linarith))).mp e)⟩

lemma cylinderMap_diffeoOn (i : p ∈ C.sites) : DiffeoOn (C.cylinderMap p) (closedStrip r) :=
 ⟨fun x a => (cylinderParam_localDiffeoAt _).join ((C.diffeoOn_torusInclusion i).localDiffeoAt _ (s.preimage _ i x a).1),
   fun _ a _ b e => (s.cylinderMap_eq i i a b e).2⟩

lemma cylinderMap_mapsTo_interior (i : p ∈ C.sites) : MapsTo (C.cylinderMap p)
    (closedStrip r) C.interior :=
 fun _ u => C.torusInclusion_mem_interior i (s.preimage _ i _ u).1

end CrossingCharts

def HandleSites.stripExterior (C : HandleSites) (r : ℝ) : Set C.ambientSurface :=
    (⋃p ∈ C.sites, C.cylinderMap p '' openStrip r)ᶜ

lemma CrossingCharts.isCompact_stripExterior (s : CrossingCharts f χ U r) : IsCompact
    (C.stripExterior r) :=
  (isOpen_biUnion fun _ i => ((s.cylinderMap_diffeoOn i).mono
     (show openStrip r ⊆ closedStrip r from fun x (u : |x.2| < r) => u.le)).image
       (openStrip_open r)).isClosed_compl.isCompact

lemma HandleSites.stripExterior_avoids_slits (C : HandleSites) (h : 0<r) :
    C.stripExterior r ⊆ C.slitsᶜ := by
 rw[C.slits_range]
 apply compl_subset_compl.mpr
 exact iUnion₂_mono fun _ _ => by
   rintro _ ⟨x, rfl⟩
   exact ⟨_, show (x, (0 : ℝ)) ∈ openStrip r from by simpa [openStrip] using h, cylinderMap_zero ..⟩

/-- Scale at which the moving region avoids the fixed part. -/
structure LocalResolution (f : C.ambientSurface → complexTwoSpace)
    (χ : ScaledDisk → ambientSelfMap) (U : Set complexTwoSpace) (r t : ℝ)
    : Prop extends CrossingCharts f χ U r where
 pos : 0<t
 lt_radius : t<r
 avoids : ∀ p ∈ C.sites,∀ x ∈ C.stripExterior r,∀ z, ‖z‖ ≤ t+t → f x ≠ χ p z
 embeddingAway : EmbeddingOn f C.slitsᶜ

lemma SlitEmbedding.exists_localResolution (m : SlitEmbedding f χ U) :
    ∃ r t, LocalResolution f χ U r t := by
 obtain ⟨r, u, b⟩ := m.exists_crossingCharts
 have k := (b.isCompact_stripExterior.image_of_continuousOn (m.embedding.mono (C.stripExterior_avoids_slits u)).cont)
 have a:∀ᶠt in 𝓝 (0:ℝ), ∀p∈C.sites,∀x∈C.stripExterior r,∀z, ‖z‖≤t+t → f x≠χ p z:=
   (eventually_all_finite C.finite).mpr fun p i => by
     have n : χ p 0 ∉ f '' C.stripExterior r := fun ⟨x, v, e⟩ => m.avoids p i x (C.stripExterior_avoids_slits u v) e
     obtain ⟨e, h, w⟩ := nhds_basis_closedBall.mem_iff.mp ((m.smoothAtSlits _ i).smoothAt.continuousAt
        (k.isClosed.isOpen_compl.mem_nhds n))
     exact (eventually_lt_nhds (_root_.half_pos h)).mono fun t d _x v z g y =>
        w (mem_closedBall_zero_iff.mpr (g.trans
          (by linarith))) (y ▸ mem_image_of_mem _ v)
 obtain ⟨t,d,v,w⟩:= ((show ∀ᶠt in 𝓝[>] 0,(0:ℝ)<t from self_mem_nhdsWithin).and
     (nhdsWithin_le_nhds ((eventually_lt_nhds u).and a))).exists
 exact ⟨_, t, b, d, v, w, m.embedding⟩

end DifferentialTopology.Handles

end

end

end OAI

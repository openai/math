import OAI.Geometry.DifferentialTopology.Surgery.MeridianTori
import OAI.Geometry.DifferentialTopology.Surgery.ThickenedSurface

/-!
Thicken the root stage and its exit collars inside a prescribed neighborhood while reserving space
for the attached branches.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Geometry.DiskEmbedding
open OAI.Topology (CompactGraph)
open OAI.Topology.Cell (SquareCircle Plane)
open DiskEmbedding.Replication
open DiskEmbedding.HandleStages (squareCircleHomeo complexToSquare torusPoint AttachingChart UnitCircle circleVal polarPoint)
open DiskEmbedding.TowerReduction (AdmitsFolds HasPlugs Stage attachingImage)
open DiskEmbedding.AttachingCharts
open scoped ContDiff

variable (t : FramedSurface) {δ : ℝ}
variable {U : Set ComplexPlanePair}

lemma GropeThickening.eventually_body_subset (o : IsOpen U) (h : t.support ⊆ U) :
    ∀ᶠδ in 𝓝 0, body t δ ⊆ U := by
 simp only [body, image_subset_iff]
 change ∀ᶠδ in 𝓝 0, ∀⦃x⦄, x ∈ thickSurface t.base → thickEmbedding t δ x ∈ U

 apply (OAI.Topology.Compactness.eventually_forall_of_prod_nhds (isCompact_criticalBand t.base))
 intro x d
 simp only [thickEmbedding, comp_apply]
 apply ((t.regular.smoothAt (x.1, 0) ⟨d.1, rfl⟩).cont.tendsto.comp
    (((cont_thicken _).tendsto (_,x)).mono_right (by rw[uncurry_apply_pair,zero_thicken]))).eventually
 exact o.eventually_mem (h (mem_image_of_mem _ d.1))

lemma GropeThickening.near_entrance (e : Entrance t.root U)
    (x : ℂ)(r : x ∈ unitCircleSet) : ∀ᶠv in 𝓝 (t.base.planarChart x, (0 : ℂ)), v.1 ∈
      t.base.interior → t.chart v ∈ U := by
 have h : (x, 0) ∈ rootCircle := rootCircle_iff.mpr ⟨mem_unitCircleSet.mp r, rfl⟩
 have j := t.base.planarRegion_subset (t.base.planarRegion_side r)
 have u := t.base.entrance_rootCircle.regularAt _ h
 have m : ∀ᶠv in 𝓝 (t.base.entrance (x, 0)), v ∈ t.base.entrance ''
       {w:ComplexPlanePair | w.1 ∈ t.base.openPlane ∧ (t.root.chart w∈U ↔ ‖w.1‖<1)}:=
    u.image_mem_nhds (Eventually.and ((continuous_fst.tendsto _).eventually (t.base.open_OpenPlane.eventually_mem j)) (e _ h))
 exact m.mono (by
   rintro _ ⟨v, b, rfl⟩ g;exact b.2.mpr ((t.base.planarChart_Interior b.1).mp g))

def GropeThickening.OutsideAtRoot (t : FramedSurface) (δ : ℝ) (U : Set ComplexPlanePair) : Prop :=
  ∀p : AttachingChart, FitsRoot p t.root.chart δ → body t δ \ U ⊆ attachingImage p

lemma GropeThickening.eventually_outsideAtRoot (o : IsOpen U) (e : Entrance t.root U)
    (h : t.offRoot ⊆ U) :
   ∀ᶠδ in 𝓝 0, OutsideAtRoot t δ U := by
 have q :
     ∀ᶠδ in 𝓝 0, ∀x ∈ thickSurface t.base, x.1 ∈ t.base.interior→ thickEmbedding t δ x ∈ U := by
   apply (OAI.Topology.Compactness.eventually_forall_of_prod_nhds (isCompact_criticalBand t.base))
   intro x d

   have a : ∀ᶠv in 𝓝 (x.1, (0 : ℂ)), v.1 ∈ t.base.interior → t.chart v ∈ U := by
     by_cases b : x.1 ∈ t.base.boundary
     · obtain ⟨w, r, l⟩ := b
       rw[←l];exact near_entrance t e w r
     have k : t.embedding x.1 ∈ U := h ((t.offRoot_eq).symm ▸
           (show t.embedding _ ∈ _ from mem_image_of_mem t.embedding (show x.1 ∈ t.base.interior from ⟨d.1, b⟩)))
     exact ((t.regular.smoothAt _ (show (x.1, 0) ∈ _ from ⟨d.1, rfl⟩)).cont.eventually
         (o.eventually_mem k)).mono fun _ m _ => m
   exact (((cont_thicken _).tendsto (_, x)).mono_right
       (by rw[uncurry_apply_pair, zero_thicken])).eventually a

 filter_upwards [q] with δ j
 rintro p v _ ⟨⟨x, r, rfl⟩, a⟩
 exact (boundary_image v).le (mem_image_of_mem _ (show x ∈
       _ from ⟨Classical.byContradiction fun n =>
              a (j _ r ⟨r.1, n⟩), r.2⟩))

lemma GropeThickening.norm_squareCoords(z):‖GropeThickening.complexCoords.symm z‖=max |Complex.re z| |Complex.im z|:=rfl

lemma GropeThickening.mem_thickening_iff {a v} (w : AdmissibleWidth t δ)
    (u : a ∈ t.base.torusRegion) (h : (a, v) ∈ chartDomain t) :
   t.chart (a,v)∈body t δ ↔ |Complex.re v|≤δ ∧ |Complex.im v| ≤δ:=by

 rw[←max_le_iff, ←norm_squareCoords v]
 constructor
 · rintro ⟨⟨c, z⟩, m, e⟩
   obtain ⟨l, r⟩ := Prod.ext_iff.mp ((regular_chart t).inj (w.mapsTo m) h e)
   obtain rfl : c = a := l
   change δ•interpolateCoords (cutoff _ c) z = v at r
   rw[cutoff_one _ u, interpolateCoords_end] at r
   rw [←r, map_smul, GropeThickening.complexCoords.symm_apply_apply, norm_smul_of_nonneg w.pos.le,
       norm_quarterTurn]
   exact (mul_le_of_le_one_right w.pos.le (mem_closedBall_zero_iff.mp m.2))

 intro d; refine ⟨(a, GropeThickening.quarterTurn.symm (δ⁻¹•GropeThickening.complexCoords.symm v)),
   ⟨Or.inr u, mem_closedBall_zero_iff.mpr ?_⟩, congrArg t.chart (Prod.ext rfl ?_)⟩
 · simp only [norm_inverse_quarterTurn, norm_smul_of_nonneg (inv_pos.mpr w.pos).le]
   exact inv_mul_le_one₀ w.pos |>.mpr d
 change δ • interpolateCoords (cutoff t.base a) _ = v
 rw [cutoff_one _ u, interpolateCoords_end, GropeThickening.quarterTurn.apply_symm_apply, map_smul,
     GropeThickening.complexCoords.apply_symm_apply, smul_inv_smul₀ w.pos.ne']

lemma GropeThickening.torusRegion_mem_nhds (C : PuncturedDisk) {x} (u : x ∈ C.axes) :
    C.torusRegion∈𝓝 x := by
 have d :=
   C.isCompact_planarRegion.image_of_continuousOn (C.regular_planarChart.cont.mono
       C.planarRegion_subset)
 exact mem_of_superset
   ((C.isOpen_interior.sdiff d.isClosed).mem_nhds (show x ∈ C.interior \ _ from
     ⟨C.axes_in u,by rintro ⟨w,m,rfl⟩;exact C.planarChart_off (C.planarRegion_subset m) u⟩)) fun _ h=>
          h.1.1.resolve_left h.2

lemma GropeThickening.max_abs_eq_on_boundary {a v} (w : AdmissibleWidth t δ)
    (u : a ∈ t.base.torusRegion) (h : (a, v) ∈ chartDomain t)
  (g : t.chart (a, v) ∈ surface t δ) :
   max |Complex.re v| |Complex.im v| =δ:=by
  obtain ⟨⟨b, z⟩, k, e⟩ := g
  have r := (regular_chart t).inj (w.mapsTo (boundaryParam_sub _ k)) h e
  obtain ⟨rfl, d⟩ : b = a ∧ δ • interpolateCoords (cutoff _ b) (circleVec z) = v :=
    Prod.ext_iff.mp r
  rw [←norm_squareCoords, ←d, cutoff_one _ u, interpolateCoords_end, map_smul,
      GropeThickening.complexCoords.symm_apply_apply,
     norm_smul_of_nonneg w.pos.le, norm_quarterTurn, norm_circleVec, mul_one]

variable (i : t.AxisIndex)

lemma GropeThickening.bounds_exit_coords (x : ComplexPlanePair) :
 let y := t.base.exitChart i.1 i.2 (t.twist i) x
 |y.2.re|= |1-‖x.1‖| ∧ |y.2.im|≤‖x.2‖:=by
 intro y
 change |(complexMk _ _).re|=_∧ |(complexMk _ _).im|≤_

 rw[complexMk_re, complexMk_im]
 constructor
 · cases i.2<;> simp[TorusAxis.signed, twistNormal]
   rw [abs_sub_comm]
 exact (Complex.abs_im_le_norm ..).trans_eq (norm_rotation ..)

structure GropeThickening.RadialBounds (t : FramedSurface) (i : t.AxisIndex)
    (x : ComplexPlanePair) :
    Prop where
  mem_body_iff {δ : ℝ} (w : AdmissibleWidth t δ)(b : ‖x.2‖ < δ) :
    (t.exit i).chart x ∈ body t δ ↔ |1-‖x.1‖| ≤ δ
  boundary_eq {δ : ℝ} (w : AdmissibleWidth t δ)(b : ‖x.2‖ < δ) :
    (t.exit i).chart x ∈ surface t δ → |1-‖x.1‖| = δ

lemma GropeThickening.bounds_near_circle :
  ∀ᶠx in 𝓝ˢ rootCircle, RadialBounds t i x := by
 apply eventually_nhdsSet_iff_forall.mpr
 rintro _ ⟨q, rfl⟩
 let f := t.base.exitChart i.1 i.2 (t.twist i)
 have k := rootParam_rootCircle q
 have c : ContinuousAt f (rootParam q) :=
    ((t.base.injectiveRegularOn_exitChart i.2 i.1.prop (t.smooth_twists _ i.1.prop i.2)).smoothAt _ k).cont
 have v : (f (rootParam q)).1 ∈ t.base.axes := by
    dsimp only[f];rw[PuncturedDisk.outlet_rootParam];exact t.base.axisLoop_axes i.1.prop _ _
 have u := zeroSection_subset t (t.base.outlet_mapsTo (a := t.twist i) i.2 i.1.prop k)
 filter_upwards [c.fst (torusRegion_mem_nhds _ v), c ((isOpen_chartDomain _).mem_nhds u)] with x g r
 obtain ⟨d, e⟩ := bounds_exit_coords t i x

 constructor
 · intro δ w l
   change t.chart _ ∈ _ ↔ _
   exact (mem_thickening_iff _ w (v := (f x).2) g r).trans ((and_iff_left (e.trans l.le)).trans
       (by rw[d]))
 intro δ w l z
 have h := max_abs_eq_on_boundary _ w g r z
 rcases max_eq_iff.mp h with a|a
 · exact d.symm.trans a.1
 exact (l.not_ge (a.1.symm.le.trans e)).elim

lemma tendsto_one_sub :
   Tendsto (fun d : ℝ => 1-d) (𝓝[>] 0) (𝓝[<] 1) := by
 refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
 · simpa using (show Continuous (fun d : ℝ => 1-d) by fun_prop).tendsto 0 |>.mono_left
     (nhdsWithin_le_nhds (s := Ioi _))
 filter_upwards[self_mem_nhdsWithin] with d (h : 0 < d) using sub_lt_self _ h

lemma GropeThickening.near_exit_bounds :
    ∀ᶠδ in 𝓝[>] 0, ∀x ∈ zeroSection (closedAnnulus (1-δ)), ∀ᶠy in 𝓝 x, RadialBounds t i y :=
 tendsto_one_sub.eventually ((zeroSection_close (eventually_nhdsSet_iff_forall.mpr
    (fun _ m => eventually_eventually_nhds.mpr ((bounds_near_circle t i).filter_mono
     (nhds_le_nhdsSet m))))).filter_mono nhdsWithin_le_nhds) |>.mono
    fun _ q _ m => q m

abbrev GropeThickening.exitAnnulus (t : FramedSurface) (δ i) := collarAnnulus (t.exit i).chart (1-δ)

structure GropeThickening.ExitCollar (t : FramedSurface) (δ : ℝ) (i : t.AxisIndex) : Prop where
  subset : exitAnnulus t δ i ⊆ body t δ
  exterior_iff : ∀x ∈ rootCircle, ∀ᶠu in 𝓝 x, exitChart t δ i u ∈ (body t δ)ᶜ ↔ ‖u.1‖ < 1
  intersection_subset : surface t δ ∩ exitAnnulus t δ i ⊆ GropeThickening.BoundaryCharts.exitLoop t δ i

lemma GropeThickening.eventually_exitCollar : ∀ᶠδ in 𝓝[>] 0, ExitCollar t δ i := by
 filter_upwards [eventually_admissibleWidth t, near_exit_bounds t i] with δ w h
 set s := 1-δ
 have p : 0 < s := sub_pos.mpr w.lt_one
 have n {x:ComplexPlanePair}(u:x∈zeroSection (closedAnnulus s)):‖x.2‖<δ:=by rw[show x.2=0 from u.2,norm_zero];exact w.pos
 constructor
 · rintro _ ⟨x, u, rfl⟩
   exact (((h _ u).self_of_nhds).mem_body_iff w (n u)).mpr
     (abs_le.mpr ⟨by linarith[w.pos, u.1.2], by linarith[u.1.1]⟩)

 · intro x m
   have g := scaled_circle_in_annulus p (sub_le_self _ w.pos.le) m
   filter_upwards [
     (scaleBase s).continuous.continuousAt.eventually (h _ g),
     (continuous_snd.norm.comp (scaleBase s).continuous).continuousAt.eventually (eventually_lt_nhds (n g)),
     (continuous_fst.norm.comp (scaleBase s).continuous).continuousAt.eventually
        (eventually_lt_nhds (show ‖(scaleBase s x).1‖ < 1 by
           rw[scaleBase_eq, norm_smul_of_nonneg p.le, (rootCircle_iff.mp m).1, mul_one]
           exact sub_lt_self _ w.pos))]
     with y v l b
   change (t.exit i).chart (scaleBase s y) ∉ _ ↔ _
   change ‖(scaleBase s y).1‖ < 1 at b
   rw[v.mem_body_iff w l, abs_of_pos (sub_pos.mpr b), scaleBase_eq, norm_smul_of_nonneg p.le,
       not_le]
   calc
    δ<1-s*‖y.1‖ ↔ s*‖y.1‖ < s*1 := by unfold s; constructor <;>intro d<;>linarith
    _ ↔ ‖y.1‖ < 1 := mul_lt_mul_iff_of_pos_left p

 rintro _ ⟨g, x, u, rfl⟩
 have e := ((h _ u).self_of_nhds).boundary_eq w (n u) g
 rw [abs_of_nonneg (sub_nonneg.mpr u.1.2)] at e
 obtain ⟨y, m, rfl⟩ := small_line p u (by dsimp[s];linarith)
 exact ⟨y, m, rfl⟩

theorem GropeThickening.trim_avoiding_body
    {x : Grope}(d : x.Embedded)(u:¬x.IsLeaf)
    (q : AgreesNearCircle x.root.chart (t.exit i).chart)
    (k : Disjoint x.offRoot t.support) :
  ∀ᶠδ in 𝓝[>] 0, ∃y : Grope, x.TrimsRoot y (t.exit i).chart (1-δ) ∧ y.Embedded ∧
    x.PreservesStages y ∧
        Disjoint (body t δ) y.offRoot := by
 have l := tendsto_one_sub.eventually (d.trimsRoot u q)
 obtain ⟨e, pos, q', z, p, v, r⟩ := ((show ∀ᶠe : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
       ((near_exit_bounds t i).and l)).exists
 have w : t.support ⊆ z.supportᶜ :=
   disjoint_right.mp ((k.mono_left (v.subset_offRoot (sub_lt_self _ pos))))

 filter_upwards [eventually_admissibleWidth t, l,
     (eventually_body_subset t z.isCompact_support.isClosed.isOpen_compl w).filter_mono
     nhdsWithin_le_nhds]
     with δ m d j
 obtain ⟨y, t', f, u⟩ := d
 refine ⟨_, f, t', u, disjoint_left.mpr fun a b n => ?_⟩
 have h := v.support_eq.le (f.support_subset n.1)
 obtain ⟨g, g', rfl⟩ := h.resolve_left (j b)
 have g₂ := ((q' _ g').self_of_nhds.mem_body_iff m (by
   rw [show g.2 = 0 from g'.2, norm_zero];exact m.pos)).mp b
 exact disjoint_left.mp f.disjoint n ⟨_, ⟨⟨by linarith[(abs_le.mp g₂).2], g'.1.2⟩, g'.2⟩, rfl⟩

abbrev GropeThickening.spine(t : FramedSurface) (δ) := t.support ∪ ⋃i, exitAnnulus t δ i

lemma GropeThickening.spine_subset (r : ∀i, ExitCollar t δ i) : spine t δ ⊆ body t δ :=
   union_subset (support_subset ..) (iUnion_subset fun i => (r i).subset)

variable {t} {p : AttachingChart} {ρ : ℝ} {f : t.AxisIndex→AttachingChart} {s : ValidRadii δ ρ}

namespace GropeThickening.BoundaryCharts
variable (c : BoundaryCharts t p s f) (r : ∀i, ExitCollar t δ i)
include c
lemma disjoint_support : Disjoint (exitLocus t s) t.support :=
 (disjoint_surface_support _ c.admissible).mono_left (image_mono modelCut_sub)
include r
lemma disjoint_spine : Disjoint (exitLocus t s) (spine t δ) := by
 refine disjoint_union_right.mpr ⟨c.disjoint_support, disjoint_iUnion_right.mpr fun i => ?_⟩
 exact disjoint_left.mpr fun _ d h => disjoint_left.mp (c.disjoint_cap _) (c.exit_subset_cap _
    ((r i).intersection_subset ⟨image_mono modelCut_sub d, h⟩)) d

lemma upperSplit_exitCircle(i) :
    attachingImage (f i) ∩ spine t δ ⊆ BoundaryCharts.exitLoop t δ i := by
   rintro _ ⟨h, k⟩
   have z := c.roots_subset_surface _ h
   obtain ⟨j, l⟩ :=
     mem_iUnion.mp (k.resolve_left (disjoint_left.mp (disjoint_surface_support _ c.admissible) z))
   exact c.mem_exitLoop h ((r j).intersection_subset ⟨z, l⟩)

end GropeThickening.BoundaryCharts

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Geometry.DiskEmbedding
open OAI.Topology (CompactGraph)
open OAI.Topology.Cell (SquareCircle Plane)
open DiskEmbedding.Replication
open DiskEmbedding.HandleStages (squareCircleHomeo complexToSquare torusPoint AttachingChart UnitCircle circleVal polarPoint)
open DiskEmbedding.TowerReduction (AdmitsFolds HasPlugs Stage attachingImage)
open DiskEmbedding.AttachingCharts
open scoped ContDiff

open Manifold.LocalDiffeomorphism (AmbientDiffeo RegularEmbeddingOn)
open DiskEmbedding.HandleStages (StageCondition StageSpine CompactStage)

abbrev scaleNormal (z : ℝ) : ComplexPlanePair→ComplexPlanePair := fun p => (p.1, z•p.2)

lemma scaleNormal_mul (b a) :
    GropeThickening.scaleNormal a ∘ GropeThickening.scaleNormal b = GropeThickening.scaleNormal
      (a*b) := by
  ext <;>simp[GropeThickening.scaleNormal, mul_assoc]

@[simp] lemma scaleNormal_on_circle (x) (r) :
    GropeThickening.scaleNormal r (rootParam x) = rootParam x := by
  simp[GropeThickening.scaleNormal, rootParam]

lemma scaleNormal_rootCircle {x} (u : x ∈ rootCircle) (r) :
    GropeThickening.scaleNormal r x = x := by
  obtain ⟨_, rfl⟩ := u; exact scaleNormal_on_circle ..

@[fun_prop] lemma continuous_scaleNormal : Continuous (uncurry GropeThickening.scaleNormal) := by
  unfold uncurry GropeThickening.scaleNormal;fun_prop

def cappedStages (d : List StageKind) := .plain::.plain::d ++ [.capped, .capped]

def MatchesScale (p : AttachingChart) (f : ChartMap) :=
  ∃δ > 0, (p : ChartMap)=ᶠ[𝓝ˢ rootCircle](f ∘ GropeThickening.scaleNormal δ)

variable {p : AttachingChart} {x y : ChartMap}

lemma MatchesScale.congr (u : MatchesScale p x) (h : AgreesNearCircle y x) : MatchesScale p y := by
 obtain ⟨r, i, m⟩ := u
 exact ⟨_, i, m.trans (eventually_nhdsSet_iff_forall.mpr fun a d =>
      (h.sym.eventuallyEq_at d).comp_tendsto (
         show Tendsto (GropeThickening.scaleNormal r) _ _ from by
           refine Tendsto.mono_right
            ((continuous_scaleNormal.comp (continuous_const.prodMk continuous_id)).tendsto a) ?_
           change 𝓝 (GropeThickening.scaleNormal r a) ≤ _
           rw[scaleNormal_rootCircle d]
           )),⟩

def AdmitsGrope : StageCondition where
  holds p U := ∃z : Grope, z.Embedded ∧ z.offRoot ⊆ U ∧ MatchesScale p z.root.chart ∧ ∃d, z.HasStages (cappedStages d)
  map := by
    rintro p U ⟨z, v, b, ⟨r, n, f⟩, l, g⟩ h
    have a : IsDiffeomorphism h :=
      ⟨fun _ => (InjectiveRegularOn.flat.mpr (h.regularEmbeddingOn univ)).regularAt _ trivial,
          h.toHomeo.bijective⟩
    refine ⟨z.map a, v.map a, z.map_offRoot a ▸ image_mono b,
      ⟨r, n, ?_⟩, l, Grope.hasStages_map g a⟩
    rw[z.map_root]
    exact f.mono fun _ v => congrArg h v

abbrev fullCollar := HandleStages.attachingRegion 1

lemma isCompact_fullCollar : IsCompact fullCollar := HandleStages.compact_attachingRegion 1

lemma rootCircle_face{z : ComplexPlanePair} (h : z ∈ rootCircle) : z ∈ DiskEmbedding.HandleStages.openAttachingRegion := by
 obtain ⟨x, rfl⟩ := h
 exact ⟨x.prop, mem_ball_zero_iff.mpr (by norm_num[rootParam])⟩

lemma scale_zero_mem {z} (h : z ∈ fullCollar) : GropeThickening.scaleNormal 0 z ∈ rootCircle :=
   rootCircle_iff.mpr ⟨mem_unitCircleSet.mp h.1, zero_smul ..⟩

lemma eventually_near_fullCollar :
    ∀{Q : ComplexPlanePair→Prop}, (∀ᶠa in 𝓝ˢ rootCircle, Q a) →
       ∀ᶠr in 𝓝 0, ∀ᶠa in 𝓝ˢ fullCollar, Q (GropeThickening.scaleNormal r a) := fun {_} k =>
    (OAI.Topology.Compactness.eventually_nhdsSet_of_prod_nhds isCompact_fullCollar) fun _
      u => continuous_scaleNormal.continuousAt.eventually
      (k.filter_mono (nhds_le_nhdsSet (scale_zero_mem u)))

theorem exists_matching_scale (a : MatchesScale p x) {P : ℝ→Prop} (v : ∀ᶠδ in 𝓝[>] 0, P δ) :
  ∀ᶠs in 𝓝[>] 0, ∃(h : 0 < s)(u : s ≤ 1)(δ : ℝ), 0 < δ ∧ FitsRoot (p.scale s h u) x δ ∧ P δ := by
 obtain ⟨r, d, t⟩ := a
 have f : Tendsto (r * ·) (𝓝[>] 0) (𝓝[>] 0) := by
   refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using
    ((show Continuous (fun x=>r*x) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi _)),?_⟩
   filter_upwards[self_mem_nhdsWithin] with x (u : 0 < x) using mul_pos d u
 filter_upwards[eventually_near_fullCollar t |>.filter_mono nhdsWithin_le_nhds,
     Ioc_mem_nhdsGT (by norm_num : 0 < (1 : ℝ)), f.eventually v]
   with s l z b
 refine ⟨z.1, z.2, _, mul_pos d z.1, l.mono (fun _ k => ?_ ), b⟩
 exact k.trans (congrArg x (congrFun (GropeThickening.scaleNormal_mul s r) _))

lemma FitsRoot.matchesScale {δ} (h : FitsRoot p x δ) (u : 0 < δ) : MatchesScale p x := ⟨_, u,
   h.filter_mono (nhdsSet_mono (fun _ d => DiskEmbedding.HandleStages.openAttachingRegion_subset (rootCircle_face d)))⟩

lemma MatchesScale.scale (u : MatchesScale p x) {s : ℝ} (d : 0 < s) (t : s ≤ 1) :
    MatchesScale (p.scale s d t) x := by
 obtain ⟨r, i, w⟩ := u
 refine ⟨r*s, mul_pos i d, eventually_nhdsSet_iff_forall.mpr fun z l => ?_⟩

 filter_upwards[((continuous_scaleNormal.comp (continuous_const.prodMk continuous_id) :
   Continuous (GropeThickening.scaleNormal s)).tendsto z).eventually
       (w.filter_mono (nhds_le_nhdsSet (show GropeThickening.scaleNormal s z ∈ rootCircle from (scaleNormal_rootCircle l s).symm ▸ l)))]
   with t e using e.trans (congrArg x (congrFun (GropeThickening.scaleNormal_mul s r) t))

variable {U : Set ComplexPlanePair} {g : FramedLoop}

lemma MatchesScale.enters (u : MatchesScale p g.chart) (v : p.FacesInward U) :
      Entrance g U := by
 obtain ⟨r, d, w⟩ := u
 intro z l
 have h:GropeThickening.scaleNormal r⁻¹ z ∈ rootCircle:=by rwa[scaleNormal_rootCircle l]
 let m := ((continuous_scaleNormal.comp (continuous_const.prodMk continuous_id) :
     Continuous (GropeThickening.scaleNormal r⁻¹)).tendsto z)
 filter_upwards[m.eventually (w.filter_mono (nhds_le_nhdsSet h)),
     m.eventually (v.locally_inward _ (rootCircle_face h))]
    with y e t
 have e' : p (GropeThickening.scaleNormal r⁻¹ y) = g.chart y := by
    refine Eq.trans e (congrArg g.chart ?_)
    exact Prod.ext rfl (smul_inv_smul₀ d.ne' _)
 rw[←e'];exact t.trans (DiskEmbedding.HandleStages.mem_inwardSide _)

def FillsCollar (p : AttachingChart) (U : Set ComplexPlanePair) : Prop :=
  ∀ᶠy in 𝓝ˢ fullCollar, p y ∈ U ↔ ‖y.1‖ < 1

lemma collar_of_full (o : IsOpen U) (h : FillsCollar p U) : p.FacesInward U := by
 refine ⟨o, fun x b => ?_⟩
 simp_rw[DiskEmbedding.HandleStages.mem_inwardSide]
 exact h.filter_mono (nhds_le_nhdsSet (DiskEmbedding.HandleStages.openAttachingRegion_subset b))

lemma regular_scaleNormal {r : ℝ} (v : 0 < r) :
    RegularEmbeddingOn (GropeThickening.scaleNormal r) fullCollar :=
   RegularEmbeddingOn.id.prodMap (RegularEmbeddingOn.of_equiv (ContinuousLinearEquiv.smulLeft
         (M₁ := ℂ) (Units.mk0 r v.ne')))

lemma root_eq (u : MatchesScale p x) : p '' rootCircle = x '' rootCircle := by
 have v : EqOn (⇑p) x rootCircle := by
   obtain ⟨z, w, r⟩ := u
   intro y m
   exact ((r.filter_mono (nhds_le_nhdsSet m)).eq_of_nhds).trans
        (congrArg _ (scaleNormal_rootCircle m z))
 exact v.image_eq

/-- An attaching chart on a narrow collar with its root in the prescribed neighborhood. -/
lemma exists_matching_chart
   (e : Entrance g U)(c : AgreesNearCircle g.chart x)
   {N : Set ComplexPlanePair}(o : IsOpen N)(r : g.image ⊆ N) :
   ∀ᶠδ in 𝓝[>] 0, ∃p : AttachingChart, FitsRoot p g.chart δ ∧ FitsRoot p x δ ∧ FillsCollar p U ∧
     attachingImage p ⊆ N := by
 obtain ⟨a, m, u, b⟩ := g.regular.exists_regularChart isCompact_rootCircle
 have k : ∀ᶠy in 𝓝ˢ rootCircle, g.chart y ∈ N := eventually_nhdsSet_iff_forall.mpr fun _ d =>
    (g.regular.smoothAt _ d).cont.eventually (o.eventually_mem (r (mem_image_of_mem _ d)))

 filter_upwards [(eventually_near_fullCollar
   (Eventually.and (show ∀ᶠ z in 𝓝ˢ rootCircle, z ∈ a.source from a.open_source.mem_nhdsSet.mpr m)
    (k.and (Eventually.and c (eventually_nhdsSet_iff_forall.mpr e))))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin]
    with δ w (p : 0 < δ)

 have z : RegularEmbeddingOn (g.chart ∘ GropeThickening.scaleNormal δ) fullCollar :=
   (regular_scaleNormal p).comp
    (InjectiveRegularOn.flat.mp (show InjectiveRegularOn g.chart a.source from by rw[← b];exact u))
     (fun _ h => (w.self_of_nhdsSet _ h).1)
 exact ⟨⟨_, z⟩, EventuallyEq.rfl, w.mono fun _ t => t.2.2.1, w.mono fun _ t => t.2.2.2,
      mapsTo_iff_image_subset.mp fun _ h => (w.self_of_nhdsSet _ h).2.1⟩

section regular
variable {a : ComplexPlanePair} {S V : Set ComplexPlanePair} (h : ∀ᶠb in 𝓝 a, b ∈ S ↔ b ∈ V)
include h

lemma agree_near_closure : ∀ᶠb in 𝓝 a, b ∈ closure S ↔ b ∈ closure V := by
 filter_upwards [eventually_eventually_nhds.mpr h] with b d
 rw[mem_closure_iff_frequently, mem_closure_iff_frequently]
 exact ⟨fun q => q.mp (d.mono fun _ l => l.mp), fun q => q.mp (d.mono fun _ l => l.mpr)⟩

lemma agree_near_interior : ∀ᶠb in 𝓝 a, b ∈ interior S ↔ b ∈ interior V := by
 rw[←compl_compl (interior S), ←compl_compl (interior V), ←closure_compl, ←closure_compl]
 exact (agree_near_closure (S := Sᶜ) (V := Vᶜ) (h.mono fun _ l => not_congr l)).mono fun _
   l => not_congr l

end regular

theorem regular_open_near_roots(h : FillsCollar p U) :
   attachingImage p ⊆ closure U ∧
   ∀ᶠz in 𝓝ˢ (attachingImage p), z ∈ interior (closure U) ↔ z ∈ U := by
 obtain ⟨e, u, q, a⟩ :=
   (InjectiveRegularOn.flat.mpr p.regularEmbeddingOn).exists_regularChart isCompact_fullCollar

 have k x (d : x ∈ fullCollar) :
   ∀ᶠy in 𝓝 x, y ∈ (p : ChartMap) ⁻¹' U ↔ y ∈ DiskEmbedding.HandleStages.inwardSide :=
   (h.filter_mono (nhds_le_nhdsSet d)).mono fun y r => r.trans (DiskEmbedding.HandleStages.mem_inwardSide y).symm

 have m:closure DiskEmbedding.HandleStages.inwardSide=closedBall 0 1 ×ˢuniv:=by simp[closure_prod_eq,closure_ball]

 have n : interior (closure DiskEmbedding.HandleStages.inwardSide) = DiskEmbedding.HandleStages.inwardSide := by
    rw[m, interior_prod_eq, interior_closedBall _ one_ne_zero, interior_univ]
 have j x (d : x ∈ fullCollar) : ∀ᶠy in 𝓝 x, p y ∈ closure U ↔ y ∈ closure DiskEmbedding.HandleStages.inwardSide := by
   filter_upwards[e.open_source.eventually_mem (u d), agree_near_closure (k x d)] with y f g
   exact ((and_iff_right f).symm.trans
        (Iff.trans
         (show y ∈ e.source ∩ (p : ChartMap) ⁻¹' closure U ↔ y ∈ e.source ∩ closure ((p : ChartMap) ⁻¹' U)
          by rw [←a,e.preimage_closure])
         (and_iff_right f))).trans g

 constructor
 · rintro _ ⟨x, d, rfl⟩
   apply (j x d).self_of_nhds.mpr;rw[m]
   exact ⟨mem_closedBall_zero_iff.mpr (mem_unitCircleSet.mp d.1).le, trivial⟩
 apply eventually_nhdsSet_iff_forall.mpr
 rintro _ ⟨x, d, rfl⟩
 suffices m : ∀ᶠ y in 𝓝 x, p y ∈ interior (closure U) ↔ p y ∈ U by
   refine mem_of_superset (((InjectiveRegularOn.flat.mpr p.regularEmbeddingOn).regularAt x
         d).image_mem_nhds m) ?_
   rintro _ ⟨_, t, rfl⟩;exact t
 have l := agree_near_interior (S := (p : ChartMap) ⁻¹' closure U) (V := closure DiskEmbedding.HandleStages.inwardSide) (j x d)
 rw[n] at l
 filter_upwards[e.open_source.eventually_mem (u d), l, k x d] with y r t f
 exact ((and_iff_right r).symm.trans
        (Iff.trans
         (show y ∈ e.source ∩ (p : ChartMap) ⁻¹' interior (closure U) ↔ y ∈ e.source ∩ interior ((p : ChartMap) ⁻¹' closure U)
          by rw [←a,e.preimage_interior])
         (and_iff_right r))).trans (t.trans f.symm)

theorem isCompact_roots(q : AttachingChart) : IsCompact (attachingImage q) :=
  isCompact_fullCollar.image_of_continuousOn q.regularEmbeddingOn.continuousOn

abbrev extendedSupport(p : AttachingChart) (x : Grope) := attachingImage p ∪ x.support

theorem isCompact_extendedSupport (p : AttachingChart) (x : Grope) :
    IsCompact (extendedSupport p x) :=
  (isCompact_roots _).union x.isCompact_support

lemma extendedSupport_eq {x : Grope} (a : MatchesScale p x.root.chart) :
    extendedSupport p x = attachingImage p ∪ x.offRoot := by
  have w : x.root.image ⊆ attachingImage p := by
     rw[FramedLoop.image, ← root_eq a]
     exact image_mono (fun _ d => DiskEmbedding.HandleStages.openAttachingRegion_subset (rootCircle_face d))
  dsimp only [extendedSupport]
  nth_rw 1 [x.support_eq_union, union_comm x.offRoot x.root.image]
  rw [← union_assoc, union_eq_self_of_subset_right w]

theorem exists_protected_region {x : Grope} {S : Set ComplexPlanePair} (v : x.Embedded)
    (b : ∃d, x.HasStages (cappedStages d))
   (a : MatchesScale p x.root.chart)
   (m : x.offRoot ⊆ U)(o : IsOpen U)(h : FillsCollar p U)
   (r : IsOpen S)(t : extendedSupport p x ⊆ S) :
     ∃A ⊆ S, CompactStage AdmitsGrope p A ∧ interior A ⊆ U := by
 obtain ⟨d, f⟩ := regular_open_near_roots h
 have j : ∀ᶠz in 𝓝ˢ (extendedSupport p x), z ∈ interior (closure U)→ z ∈ U := by
   rw[extendedSupport_eq a];apply eventually_nhdsSet_iff_forall.mpr
   rintro y (u|u)
   · exact (f.filter_mono (nhds_le_nhdsSet u)).mono fun _ m => m.mp
   exact (o.eventually_mem (m u)).mono fun _ i _ => i

 obtain ⟨L, ⟨l, q, -⟩, e⟩ :=
   (isCompact_extendedSupport _ _).nhdsSet_basis_isCompact_isClosed.mem_iff.mp
     (inter_mem j (r.mem_nhdsSet.mpr t))

 let A := L∩closure U
 have z : interior A = interior L ∩ U := by
   rw[interior_inter]
   exact Subset.antisymm (fun _ u => ⟨u.1, (e (interior_subset u.1)).1 u.2⟩)
     (inter_subset_inter_right _ (o.subset_interior_iff.mpr subset_closure))
 have w : extendedSupport p x ⊆ interior L :=
   fun _ c => mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet c l)
 have N{x}(d : x ∈ fullCollar) : p x ∈ interior L :=
    w (Or.inl (mem_image_of_mem _ d))

 have U' : FillsCollar p (interior A) := eventually_nhdsSet_iff_forall.mpr (fun x d =>
    ((h.filter_mono (nhds_le_nhdsSet d)).and
      (((InjectiveRegularOn.flat.mpr p.regularEmbeddingOn).smoothAt _ d).cont.eventually (isOpen_interior.eventually_mem (N d)))).mono fun y c =>
         (z ▸ (show p y ∈ interior L ∩ U ↔ ‖y.1‖ < 1 from (and_iff_right c.2).trans c.1)))

 refine ⟨A, fun _ i => (e i.1).2, ⟨⟨x, v, ?_, a, b⟩, collar_of_full isOpen_interior U',
    q.inter_right isClosed_closure,
    fun _ i => ⟨interior_subset (N i), d (mem_image_of_mem _ i)⟩, ?_⟩, z ▸ inter_subset_right⟩
 · exact fun _ i => z ▸ (show _ ∈ interior L ∩ U from ⟨w (Or.inr i.1), m i⟩)
 exact fun _ i g => ((U'.self_of_nhdsSet _ i).mp g).ne (mem_unitCircleSet.mp i.1)

end

end OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

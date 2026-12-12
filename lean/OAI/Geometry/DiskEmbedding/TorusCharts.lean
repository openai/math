import OAI.Geometry.DiskEmbedding.MeridianCaps

/-!
Three disjoint charts on the three-torus realize the cubical boundary markings. Radial changes
of coordinates absorb a choice of small linear embeddings.
-/

namespace OAI.Geometry.DiskEmbedding.AttachingCharts

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication DifferentialTopology
open DifferentialTopology.Surgery (TorusAxis TwoTorus)
open HandleStages (squareCircleHomeo)
open SquareParam
open ModelTorus

abbrev ThreeTorus := TwoTorus×Topology.Cell.SquareCircle

abbrev Slot := Option TorusAxis

def outerDiskChart(z : Topology.Cell.Plane) : TwoTorus :=
  (DifferentialTopology.circleParam (1/2+z.1/8), DifferentialTopology.circleParam (1/2+z.2/8))

def exitAngle : TorusAxis→ℝ
 | .first=>1/4
 | .second=>3/4

def slotChart : Slot→TorusChart→ThreeTorus
 | .none,x => (outerDiskChart x.1,x.2)
 | .some r,x => (r.permute (squareCircleHomeo x.2,DifferentialTopology.circleParam (-x.1.2/8)),SquareParam.toCircle.symm (DifferentialTopology.circleParam (exitAngle r+x.1.1/8)))

def angleChange : CircleHomeo := squareCircleHomeo.trans SquareParam.toCircle.symm

def squarePoint(x : DifferentialTopology.UnitCircle) : OAI.Topology.Cell.Plane :=
  circleVec (SquareParam.toCircle.symm x)

def cubeCoords(x : ThreeTorus) : ThreePlanes :=
  ((squarePoint x.1.1, squarePoint x.1.2), circleVec x.2)

lemma squarePoint_eq {x : Topology.Cell.Plane} {s : Topology.Cell.SquareCircle}
    (e : circleVec s = x) (v : DifferentialTopology.UnitCircle) (f : SquareParam.toCircle s = v) :
    squarePoint v = x :=
  by rw [←f,squarePoint,SquareParam.toCircle.symm_apply_apply,e]

lemma squarePoint_bottom {x : ℝ} (e : x ∈ Icc (-1) 1) :
    squarePoint (DifferentialTopology.circleParam (1/4+x/8)) = (x, -1) :=
  squarePoint_eq (param_bottom e).2 _ (toCircle_bottom e (param_bottom e).2)

lemma squarePoint_right {x : ℝ} (e : x ∈ Icc (-1) 1) :
    squarePoint (DifferentialTopology.circleParam (1/2+x/8)) = (1, x) :=
  squarePoint_eq (param_right e).2 _ (toCircle_right e (param_right e).2)

lemma squarePoint_top {x : ℝ} (e : x ∈ Icc (-1) 1) :
    squarePoint (DifferentialTopology.circleParam (3/4-x/8)) = (x, 1) :=
  squarePoint_eq (param_top e).2 _ (toCircle_top e (param_top e).2)

lemma squarePoint_left {x : ℝ} (e : x ∈ Icc (-1) 1) :
    squarePoint (DifferentialTopology.circleParam (-x/8)) = (-1, x) :=
  squarePoint_eq (param_left e).2 _ (toCircle_left e (param_left e).2)

private lemma coord_bounds {r x y : ℝ} (h : ‖(x, y)‖ ≤ r) :
   (-r ≤ x ∧ x ≤ r) ∧ (-r ≤ y ∧ y ≤ r) :=
  ⟨abs_le.mp (max_le_iff.mp h).1, abs_le.mp (max_le_iff.mp h).2⟩

lemma outer_chart {z : Topology.Cell.Plane} (x : Topology.Cell.SquareCircle) (h : ‖z‖ ≤ 1) :
   cubeCoords (slotChart none (z, x)) = outerSlot (z, circleVec x) := by
 rw [slotChart, cubeCoords, outerDiskChart]
 have u := coord_bounds h
 dsimp only
 rw [squarePoint_right u.1, squarePoint_right u.2]
 rfl

lemma inner_chart {z : Topology.Cell.Plane} (x : Topology.Cell.SquareCircle) (r : TorusAxis)
    (h : ‖z‖ ≤ 1) :
   cubeCoords (slotChart (some r) (z, x)) = innerSlot r (circleVec (angleChange x), z) := by
 have u := coord_bounds h
 cases r <;> simp only[cubeCoords, slotChart, exitAngle, TorusAxis.permute_a, TorusAxis.permute_b, id_eq]
 · rw [squarePoint_left u.2, show circleVec (SquareParam.toCircle.symm _) = _ from squarePoint_bottom u.1];rfl
 erw [squarePoint_left u.2,show 3/4+z.1/8=3/4- -z.1/8 by ring,
    show circleVec (SquareParam.toCircle.symm _)=_ from squarePoint_top (x:= -z.1) (by rcases u.1;constructor<;>linarith)]
 rfl

lemma injective_cubeCoords : Injective cubeCoords := fun _ _ h =>
 have w : Injective squarePoint := circleVec_injective.comp SquareParam.toCircle.symm.injective
 Prod.ext (Prod.ext (w (congr_arg (fun z : ThreePlanes => z.1.1) h))
     (w (congr_arg (fun z : ThreePlanes => z.1.2) h))) (circleVec_injective (congr_arg Prod.snd h))

lemma image_cubeCoords : cubeCoords '' univ = threeTorus.carrier := by
 apply Subset.antisymm
 · rintro _ ⟨x, _, rfl⟩;exact ⟨⟨vec_mem_edges _, vec_mem_edges _⟩, vec_mem_edges _⟩
 rintro ⟨⟨u, v⟩, t⟩ ⟨⟨a, b⟩, d⟩
 obtain ⟨x, rfl⟩ := exists_squareCircle a
 obtain ⟨y, rfl⟩ := exists_squareCircle b
 obtain ⟨z, rfl⟩ := exists_squareCircle d
 exact ⟨((SquareParam.toCircle x, SquareParam.toCircle y), z),
     trivial, by simp [cubeCoords, squarePoint]⟩

@[fun_prop] lemma continuous_cubeCoords : Continuous cubeCoords := by
  unfold cubeCoords squarePoint; fun_prop

def chartRadius : ℝ := 3/2

def closedTube (r : ℝ) : Set TorusChart := closedBall 0 r ×ˢ univ

def openTube (r : ℝ) : Set TorusChart := ball 0 r ×ˢ univ

lemma compact_closedTube (r : ℝ) : IsCompact (closedTube r) :=
  (isCompact_closedBall ..).prod isCompact_univ

@[simp] lemma mem_closedTube (r x) : x ∈ closedTube r ↔ ‖x.1‖ ≤ r := by simp [closedTube]

@[simp] lemma mem_openTube (r x) : x ∈ openTube r ↔ ‖x.1‖ < r := by simp[openTube]

abbrev closedDomain := closedTube chartRadius

abbrev openDomain := openTube chartRadius

lemma unit_subset : closedTube 1 ⊆ closedDomain :=
  prod_mono_left (closedBall_subset_closedBall (by norm_num [chartRadius]))

@[fun_prop] lemma continuous_slotChart(i) : Continuous (slotChart i) := by
 cases i
 · unfold slotChart outerDiskChart;fun_prop
 case some r=> cases r<;>unfold slotChart TorusAxis.permute<;>fun_prop

private lemma bounds {x y : ℝ} {t : Topology.Cell.SquareCircle} (m : ((x, y), t) ∈ closedDomain) :
   (-3/2 ≤ x ∧ x ≤ 3/2) ∧ (-3/2 ≤ y ∧ y ≤ 3/2) := by
 obtain ⟨a, b⟩ := coord_bounds ((mem_closedTube _ _).mp m)
 unfold chartRadius at *; grind

lemma injOn_slotChart (i) : InjOn (slotChart i) closedDomain := by
 rintro ⟨⟨x, y⟩, u⟩ a ⟨⟨X, Y⟩, v⟩ b
 obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩ := bounds a
 obtain ⟨⟨X0, X1⟩, ⟨Y0, Y1⟩⟩ := bounds b
 cases i
 · simp only[slotChart, outerDiskChart, Prod.mk.injEq]
   rw[circleParam_eq_of_close (abs_lt.mpr (by constructor <;> linarith)),
        circleParam_eq_of_close (abs_lt.mpr (by constructor <;> linarith))]
   rintro ⟨⟨e, f⟩, t⟩; exact ⟨⟨by linarith, by linarith⟩, t⟩
 case some r=>
   simp only [slotChart, Prod.mk.injEq]
   erw [r.inj.eq_iff, SquareParam.toCircle.symm.injective.eq_iff, Prod.mk.injEq,
       circleParam_eq_of_close (abs_lt.mpr (by constructor <;> linarith)),
       circleParam_eq_of_close (abs_lt.mpr (by constructor <;> linarith))]
   rintro ⟨⟨m, t⟩, s⟩; exact ⟨⟨by linarith, by linarith⟩, squareCircleHomeo.injective m⟩

lemma disjoint_outer (r) :
    Disjoint (slotChart none '' closedDomain) (slotChart (some r) '' closedDomain) := by
 rw[disjoint_left]
 rintro _ ⟨⟨⟨x, y⟩, v⟩, h, rfl⟩ ⟨⟨⟨_, z⟩, u⟩, k, e⟩
 obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩ := bounds h
 obtain ⟨-, ⟨z0, z1⟩⟩ := bounds k
 cases r
 · have e1 := congr_arg (fun g => g.1.2) e
   have :=(circleParam_eq_of_close (show |-z/8-(1/2+y/8)|<1 from abs_lt.mpr (by constructor<;>linarith))).mp e1
   linarith
 have e1 := congr_arg (fun g => g.1.1) e
 have :=(circleParam_eq_of_close (show |-z/8-(1/2+x/8)|<1 from abs_lt.mpr (by constructor<;>linarith))).mp e1
 linarith

lemma disjoint_inner: Disjoint (slotChart (some .first) '' closedDomain) (slotChart (some .second) '' closedDomain):=by
 rw[disjoint_left]
 rintro _ ⟨⟨⟨x, y⟩, u⟩, h, rfl⟩ ⟨⟨⟨a, b⟩, v⟩, k, e⟩
 have e1 :
     DifferentialTopology.circleParam (3/4+a/8) = DifferentialTopology.circleParam (1/4+x/8) :=
   SquareParam.toCircle.symm.injective (congrArg Prod.snd e)
 obtain ⟨x0, x1⟩ := (bounds h).1
 obtain ⟨a0, a1⟩ := (bounds k).1
 rw [circleParam_eq_of_close (abs_lt.mpr (by constructor<;>linarith))] at e1
 linarith

theorem disjoint_charts : Pairwise (Disjoint on fun i : Slot => slotChart i '' closedDomain) := by
 intro i j n
 rw[onFun]
 cases i <;> cases j <;> first | exact disjoint_outer _| exact (disjoint_outer _).symm|exact (n rfl).elim|skip
 case some.some r t=>
   cases r <;> cases t <;> first | exact disjoint_inner|exact disjoint_inner.symm|exact (n rfl).elim

open OAI.Topology.InvarianceOfDomain in
lemma isOpen_image(s : Slot) {r : ℝ} (a : r ≤ chartRadius) : IsOpen (slotChart s '' openTube r) :=
 ManifoldPoint.isOpen_image torusChart_manifoldPoint (fun _ => ManifoldPoint.prod (m := 2)
     (ManifoldPoint.prod (circle_manifoldPoint _) (circle_manifoldPoint _))
     (squareCircle_manifoldPoint _))
  (continuous_slotChart s).continuousOn (injOn_slotChart s)
  (prod_mono_left (ball_subset_closedBall.trans (closedBall_subset_closedBall a)))
  (isOpen_ball.prod isOpen_univ)

def standardBoundary : MarkedBoundary TorusAxis ThreeTorus where
   carrier := (⋃i, slotChart i '' openTube 1)ᶜ
   outer x y := slotChart none (circleVec x, y)
   inner r x y := slotChart (some r) (circleVec y, x)

lemma compact_standardBoundary : IsCompact standardBoundary.carrier :=
   (isOpen_iUnion (fun s => AttachingCharts.isOpen_image s (show 1 ≤
           chartRadius by norm_num [chartRadius]))).isClosed_compl.isCompact

private lemma image_outer_slot :
   cubeCoords '' (slotChart none '' openTube 1) = outerSlot '' (ball 0 1 ×ˢedges.carrier) := by
 apply Subset.antisymm
 · rintro _ ⟨_, ⟨⟨z, x⟩, u, rfl⟩, rfl⟩
   exact ⟨_, ⟨u.1, vec_mem_edges x⟩, (outer_chart _ ((mem_openTube _ _).mp u).le).symm⟩
 rintro _ ⟨⟨z, t⟩, i, rfl⟩
 obtain ⟨x, rfl⟩ := exists_squareCircle i.2
 exact ⟨_, ⟨(z, x), ⟨i.1, trivial⟩, rfl⟩, outer_chart x (mem_ball_zero_iff.mp i.1).le⟩

private lemma image_inner_slot (r) :
   cubeCoords '' (slotChart (some r) '' openTube 1) = innerSlot r '' (edges.carrier×ˢball 0 1) := by
 apply Subset.antisymm
 · rintro _ ⟨_, ⟨⟨z, x⟩, u, rfl⟩, rfl⟩
   exact ⟨(circleVec (angleChange x), z), ⟨vec_mem_edges _, u.1⟩,
       (inner_chart x r ((mem_openTube _ _).mp u).le).symm⟩
 rintro _ ⟨⟨t, z⟩, u, rfl⟩
 obtain ⟨x, rfl⟩ := exists_squareCircle u.1
 exact ⟨_, ⟨(z, angleChange.symm x), ⟨u.2, trivial⟩, rfl⟩,
   (inner_chart _ r (mem_ball_zero_iff.mp u.2).le).trans (by rw[angleChange.apply_symm_apply])⟩

private lemma image_standardBoundary :
    cubeCoords '' standardBoundary.carrier = marking.carrier := by
 change cubeCoords '' (⋃i, slotChart i '' openTube 1)ᶜ = threeTorus.carrier\ holes.carrier
 rw [Set.compl_eq_univ_sdiff, image_sdiff injective_cubeCoords, image_cubeCoords, image_iUnion,
     holes_eq, openSquare_eq_ball]
 congr 1
 rw[←image_outer_slot]
 rw[←show innerSlot .first=lowerSlot from rfl,←show innerSlot .second=upperSlot from rfl, ←image_inner_slot,←image_inner_slot]
 ext; rw[mem_iUnion]

 constructor
 · rintro ⟨i, h⟩;cases i
   · exact Or.inl (Or.inl h)
   case some r=>
     cases r
     · exact Or.inl (Or.inr h)
     exact Or.inr h
 rintro ((h|h)|h) <;>
   first | exact ⟨none,h⟩|exact ⟨some .first,h⟩|exact ⟨some .second,h⟩

def standardMarking : TorusCoordinates TorusAxis :=
  { identityCoordinates TorusAxis with innerMeridian := fun _ => angleChange }

theorem realizes_standardMarking :
    ∃C, RealizesCoordinates standardBoundary C standardMarking ∧ C.ProjectsToSides ∧ ∀i,
      Nonempty (FramedMeridian (C.e i)) := by
 obtain ⟨C, t, o, e⟩ := exists_marked_tori
 let a :=
   Topology.CompactGraph.ofContinuousOn compact_standardBoundary cubeCoords
     continuous_cubeCoords.continuousOn image_standardBoundary injective_cubeCoords.injOn
 obtain ⟨b, u, v⟩ := t.exists_graph
 have supports0(x y) : cubeCoords (standardBoundary.outer x y) = marking.outer x y :=
   outer_chart _ (norm_circleVec _).le
 have supportsR(r x y) :
     cubeCoords (standardBoundary.inner r x y) = marking.inner r (angleChange x) y :=
   inner_chart _ _ (norm_circleVec _).le
 have goes {x z}(f : cubeCoords x = z)(m : z ∈ marking.carrier) : a.rel x z := by
   rw [← image_standardBoundary] at m
   obtain ⟨w, w0, l⟩ := m
   exact Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨injective_cubeCoords (l.trans f.symm) ▸ w0,
       f⟩
 exact ⟨C, ⟨b.trans a.symm, fun x y => ⟨_, u x y, goes (supports0 ..) (b.mem_ran (u x y))⟩,
    fun r x y => ⟨_, v r (angleChange x) y, goes (supportsR r x y) (b.mem_ran (v r (angleChange x) y))⟩⟩,
    o, e⟩

end

end OAI.Geometry.DiskEmbedding.AttachingCharts

namespace OAI.Geometry.DiskEmbedding.AttachingCharts

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication DifferentialTopology
open DifferentialTopology.Surgery (TorusAxis)
open HandleStages (squareCircleHomeo)
open scoped CircleHomeo

structure LinearChart where
    L : ℂ≃L[ℝ]Topology.Cell.Plane
    small {x} : ‖x‖ ≤ 1→‖L x‖ < 1

namespace LinearChart
variable (p : LinearChart)
open OAI.Topology.Cell.RadialHomeomorphism

private def radialBound (s : Directions Topology.Cell.Plane) : ℝ := ‖p.L.symm s.val‖⁻¹

private lemma norm_inv_pos (s : Directions Topology.Cell.Plane) :
    0 < ‖p.L.symm s.val‖ := norm_pos_iff.mpr fun n =>
  have q : s.val = 0 := p.L.symm.injective (by simp[n])
  zero_ne_one ((norm_zero).symm.trans ((q ▸ norm_direction s) : ‖(0 : Topology.Cell.Plane)‖ = 1))

private lemma radialBound_spec (s : Directions Topology.Cell.Plane) :
    0 < p.radialBound s ∧ ‖p.L.symm (p.radialBound s•s.val)‖ = 1 :=
 have h := (p.norm_inv_pos s)
 ⟨inv_pos.mpr h, by unfold radialBound;rw[map_smul, norm_smul_of_nonneg (inv_pos.mpr h).le, inv_mul_cancel₀ h.ne']⟩

private lemma isHeight : Height p.radialBound (fun _ => chartRadius) :=
  ⟨Continuous.inv₀ ((p.L.symm.continuous.comp continuous_subtype_val).norm)
     (fun _ => (p.norm_inv_pos _).ne'), fun s => (p.radialBound_spec s).1, fun s => by
    have t := p.small (p.radialBound_spec s).2.le
    rw[p.L.apply_symm_apply, norm_ray _ _ (p.radialBound_spec s).1.le] at t
    exact t.trans (by norm_num [chartRadius]),
   continuous_const⟩

private lemma unit_height :
    Height (fun _ : Directions Topology.Cell.Plane => 1) (fun _ => chartRadius) :=
  ⟨continuous_const, fun _ => zero_lt_one, fun _ => by norm_num [chartRadius], continuous_const⟩

def radialExtension : Topology.Cell.Plane≃ₜOAI.Topology.Cell.Plane := shift p.isHeight unit_height

def normalizedChart : ℂ≃ₜ OAI.Topology.Cell.Plane := p.L.toHomeomorph.trans p.radialExtension

private lemma radialExtension_spec : ∀x : Topology.Cell.Plane,
  (chartRadius ≤ ‖x‖ → p.radialExtension x = x) ∧
   (‖p.radialExtension x‖ ≤ chartRadius ↔ ‖x‖ ≤ chartRadius) ∧
   (‖p.radialExtension x‖ < 1 ↔ ‖p.L.symm x‖ < 1) ∧
   (‖p.radialExtension x‖ = 1 ↔ ‖p.L.symm x‖ = 1) := by
 intro x
 rcases eq_or_ne x 0 with rfl|n
 · simp [LinearChart.radialExtension, chartRadius]
 let s := dir n
 rw[show x = ‖x‖•s.val from norm_smul_dir n]

 unfold LinearChart.radialExtension
 rw[norm_ray s _ (norm_nonneg _), norm_shift _ _ _ _ (norm_nonneg x), shift_axis _ _ _ _
     (norm_nonneg x)]
 let h := p.norm_inv_pos s
 have b :=
   strictMono_adjust (p.isHeight.pos s) (p.isHeight.lt s) (unit_height.pos s) (unit_height.lt s)
 have v {r} := adjust_hi (r := r) (p.isHeight.pos s) (p.isHeight.lt s) (b := (1 : ℝ))
 have z := adjust_at_inner (1 : ℝ) (p.isHeight.pos s) (p.isHeight.lt s)
 refine ⟨fun m => by rw [v m], ?_, ?_, ?_⟩
 · have d := b.le_iff_le (a:=‖x‖) (b := chartRadius); rwa[v le_rfl] at d
 · rw [map_smul, norm_smul_of_nonneg (norm_nonneg _)]
   exact (show _ from z ▸ b.lt_iff_lt (a:=‖x‖) (b := p.radialBound s)).trans
     (by rw [radialBound, ←one_div];exact (lt_div_iff₀ h))
 rw [map_smul, norm_smul_of_nonneg (norm_nonneg _)]
 exact (show _ from z ▸ (b.injective.eq_iff (a:=‖x‖) (b := p.radialBound s))).trans
     (by rw [radialBound, ←one_div];exact eq_div_iff h.ne')

lemma mem_openDisk_iff (x) : ‖p.normalizedChart x‖ < 1 ↔ ‖x‖ < 1 :=
 ((p.radialExtension_spec (p.L x)).2.2.1).trans (by rw[p.L.symm_apply_apply])

lemma mem_sphere_iff (x) : ‖p.normalizedChart x‖ = 1 ↔ ‖x‖ = 1 :=
 ((p.radialExtension_spec (p.L x)).2.2.2).trans (by rw[p.L.symm_apply_apply])

def angleMap : CircleHomeo := squareCircleHomeo |>.trans
    ((Homeomorph.subtype (p := fun z => z ∈ sphere 0 1) (q := fun z => z ∈ sphere 0 1)
       p.normalizedChart (fun _=>by simp [p.mem_sphere_iff])).trans squareSphereHomeo.symm)

def torusHomeo : TorusChart≃ₜTorusChart := p.radialExtension.prodCongr (Homeomorph.refl _)

lemma mem_domain_iff(x) : p.torusHomeo x ∈ closedDomain ↔ x ∈ closedDomain :=
  (mem_closedTube _ _).trans ((p.radialExtension_spec _).2.1 |>.trans (mem_closedTube _ _).symm)

lemma fixes_outside{x : TorusChart} (g : x ∉ openDomain) : p.torusHomeo x = x :=
  Prod.ext ((p.radialExtension_spec _).1
   (le_of_not_gt (mt (mem_openTube _ x).mpr g))) rfl

lemma image_domain : p.torusHomeo '' closedDomain = closedDomain := by
  apply p.torusHomeo.surjective.preimage_injective
  rw[preimage_image_eq _ p.torusHomeo.injective]
  exact Set.ext (fun _ => (p.mem_domain_iff _).symm)

end LinearChart

structure ThreeCharts where
  chart : Slot→LinearChart

namespace ThreeCharts
variable (p : ThreeCharts)

private def slotGraph (i : Slot) :
    Topology.CompactGraph (slotChart i '' closedDomain) (slotChart i '' closedDomain) :=
  Topology.CompactGraph.ofImages (compact_closedTube _) (slotChart i) (slotChart i ∘
      (p.chart i).torusHomeo) (continuous_slotChart i).continuousOn
    ((continuous_slotChart i).comp (p.chart i).torusHomeo.continuous).continuousOn rfl
      (by rw [image_comp, LinearChart.image_domain])
    (fun _ v _ w => (injOn_slotChart i |>.eq_iff v w).trans
       (((injOn_slotChart _).comp (p.chart i).torusHomeo.injective.injOn (mapsTo_iff_image_subset.mpr
            (p.chart i).image_domain.le)).eq_iff v w).symm)

private def chartUnion := ⋃i ∈ (univ : Set Slot), slotChart i '' closedDomain

private def chartsGraph : Topology.CompactGraph chartUnion chartUnion :=
  Topology.CompactGraph.finiteUnion finite_univ p.slotGraph (by
 intros i _ j _
 rcases eq_or_ne i j with rfl|k
 · intro _ _ _ _ x y;exact (p.slotGraph i).eq_iff x y
 intro x y u v l r
 exact iff_of_false (fun d => disjoint_left.mp (disjoint_charts k) ((p.slotGraph i).mem_dom l)
     (d.symm ▸ (p.slotGraph j).mem_dom r))
   (fun d => disjoint_left.mp (disjoint_charts k) ((p.slotGraph i).mem_ran l) (d.symm ▸ (p.slotGraph j).mem_ran r)))

private def fixedRegion : Set ThreeTorus := (⋃i, slotChart i '' openDomain)ᶜ

private lemma compact_fixedRegion : IsCompact fixedRegion :=
   (isOpen_iUnion (fun i => AttachingCharts.isOpen_image i le_rfl)).isClosed_compl.isCompact

private lemma covers : chartUnion ∪ fixedRegion = univ := by
 apply eq_univ_of_forall
 intro x
 apply or_iff_not_imp_right.mpr
 intro u
 obtain ⟨i, w, d, rfl⟩ := mem_iUnion.mp (notMem_compl_iff.mp u)
 exact mem_iUnion₂.mpr ⟨_, trivial, w, (mem_closedTube _ _).mpr ((mem_openTube _ _).mp d).le, rfl⟩

private lemma fixes_overlap(x : ThreeTorus) (u : x ∈ fixedRegion) (q : x ∈ chartUnion) :
    p.chartsGraph.rel x x := by
 obtain ⟨i, _, z, k, rfl⟩ := mem_iUnion₂.mp q
 have e : z ∉ openDomain := fun l => u (mem_iUnion.mpr ⟨_, z, l, rfl⟩)
 exact ⟨i, trivial, z, k, rfl, congr_arg _ ((p.chart _).fixes_outside e)⟩

private def ambientGraph : Topology.CompactGraph (univ : Set ThreeTorus) (univ : Set ThreeTorus) :=
   (p.chartsGraph.paste (Topology.CompactGraph.refl compact_fixedRegion)
    (by
     intro x y z t u a
     obtain ⟨l, rfl⟩ := Topology.CompactGraph.refl_rel.mp a
     constructor <;> rintro rfl
     · exact p.chartsGraph.right_unique u (p.fixes_overlap x l (p.chartsGraph.mem_dom u))
     exact p.chartsGraph.left_unique u (p.fixes_overlap y l (p.chartsGraph.mem_ran u)))).cast covers covers

def coord (i : Slot) (x : ℂ) (y : Topology.Cell.SquareCircle) : ThreeTorus :=
  slotChart i ((p.chart i).L x, y)

lemma mem_domain (i : Slot) (y : Topology.Cell.SquareCircle) {x : ℂ} (d : ‖x‖ ≤ 1) :
   ((p.chart i).L x, y) ∈ closedDomain := unit_subset ((mem_closedTube _ _).mpr
       ((p.chart i).small d).le)

lemma unique {i k x x' y y'}
 (d : ‖x‖ ≤ 1)(a : ‖x'‖ ≤ 1)(e : p.coord i x y = p.coord k x' y') : i = k ∧ x = x' ∧ y = y' := by
 obtain rfl:i=k:=Classical.byContradiction <| fun t=>
    disjoint_left.mp (disjoint_charts t) (mem_image_of_mem _ (p.mem_domain _ y d)) ⟨_, p.mem_domain _ y' a, e.symm⟩
 have l := injOn_slotChart i (p.mem_domain i y d) (p.mem_domain i y' a) e
 exact ⟨rfl, (p.chart _).L.injective (congrArg Prod.fst l), congrArg Prod.snd l⟩

private lemma rel_coord(i : Slot) (x : ℂ) (y : Topology.Cell.SquareCircle) (d : ‖x‖ ≤ 1) :
   p.ambientGraph.rel (p.coord i x y) (slotChart i ((p.chart i).normalizedChart x, y)) :=
   Or.inl ⟨i, trivial, _, p.mem_domain i y d, rfl, rfl⟩

def openImage (i:Slot):Set ThreeTorus:={g|∃z:ℂ,‖z‖<1∧∃x,p.coord i z x=g}

private lemma matches_openImage(i : Slot) :
    p.ambientGraph.Matches (p.openImage i) (slotChart i '' openTube 1) := by
 intro _ _ e
 constructor
 · rintro ⟨z, l, x, rfl⟩
   exact ⟨_, (mem_openTube _ _).mpr (((p.chart i).mem_openDisk_iff z).mpr l),
      p.ambientGraph.right_unique (p.rel_coord i z x l.le) e⟩
 rintro ⟨⟨z, y⟩, q, rfl⟩
 obtain ⟨x, rfl⟩ : ∃x, (p.chart i).normalizedChart x = z := (p.chart i).normalizedChart.surjective z
 have t := ((p.chart i).mem_openDisk_iff x).mp ((mem_openTube _ _).mp q)
 exact ⟨x, t, y, p.ambientGraph.left_unique (p.rel_coord _ _ _ t.le) e⟩

def boundary : MarkedBoundary TorusAxis ThreeTorus where
   carrier := (⋃i, p.openImage i)ᶜ
   outer x y := p.coord none (squareCircleHomeo x).val y
   inner r x y := p.coord (some r) (squareCircleHomeo y).val x

private lemma matches_boundary :
    p.ambientGraph.Matches p.boundary.carrier standardBoundary.carrier := by
 exact fun _ _ e => not_congr (mem_iUnion.trans
     ((exists_congr fun i => p.matches_openImage i e).trans mem_iUnion.symm))

def marking : TorusCoordinates TorusAxis :=
  ⟨(p.chart none).angleMap, Homeomorph.refl _, fun _ => angleChange,
      fun i => (p.chart (some i)).angleMap⟩

theorem realizes_marking :
  ∃C, RealizesCoordinates p.boundary C p.marking ∧ C.ProjectsToSides ∧ ∀i,
    Nonempty (FramedMeridian (C.e i)) := by
 obtain ⟨C, w, t, o⟩ := realizes_standardMarking
 obtain ⟨b, h, u⟩ := w.exists_graph
 let z := p.ambientGraph.symm.restrict (subset_univ standardBoundary.carrier) (subset_univ _)
   (p.ambientGraph.matches_symm p.matches_boundary) compact_standardBoundary.isClosed
 refine ⟨C,
   ⟨b.trans z, ?_, ?_⟩,
   t, o⟩

 · intro x y
   let g := h ((p.chart none).angleMap x) y
   exact ⟨_, g,
    p.rel_coord none (squareCircleHomeo x).val y (Topology.Cell.RadialHomeomorphism.norm_direction (squareCircleHomeo x)).le, b.mem_ran g⟩
 intro i x y
 let g := u i x ((p.chart (some i)).angleMap y)
 exact ⟨_, g, p.rel_coord (some i) (squareCircleHomeo y).val x
     (Topology.Cell.RadialHomeomorphism.norm_direction _).le, b.mem_ran g⟩

end ThreeCharts

end

end OAI.Geometry.DiskEmbedding.AttachingCharts

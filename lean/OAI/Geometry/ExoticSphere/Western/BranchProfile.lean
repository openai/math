import OAI.Geometry.ExoticSphere.PageFibration.OrbitCharts
import OAI.Geometry.ExoticSphere.PageFibration.RadialProfiles

/-!
A radial profile interpolates between the square root near the branch point and the prescribed
collar depth farther out.
-/

/-! Raw orbit chart through one side up to height 0. Extend across node by the chart transition.
Construction of `TorusChart`. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.PageCharts.Coordinates
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve
open PageFibration PageFibration.PuncturedDisk

variable {s : ℝ}

lemma outwardDepth_zero (r : PuncturedDisk) : r.orientHeight 0 = 0 := by simp [orientHeight]

lemma outwardDepth_zero_mem (r : PuncturedDisk) : r.orientHeight 0 ∈ Icc (-2 : ℝ) 2 := by
  norm_num [outwardDepth_zero]

lemma inward {r : PuncturedDisk} (hs : s ∈ seamInterval) (h : r.orientHeight s < 0) :
    r.orientHeight s ∈ Ico (-6 : ℝ) (r.orientHeight 0) := by
  refine ⟨?_, by rwa [outwardDepth_zero]⟩
  unfold orientHeight; split
  · exact neg_le_neg hs.2.le
  exact (by norm_num [lo] : (-6 : ℝ) ≤ lo).trans hs.1.le

abbrev chartDomain (r : PuncturedDisk) := r.truncatedDomain false 0

variable {r : PuncturedDisk} {z : ℂ}

lemma chartDomain_disk : Coordinates.chartDomain r ⊆ r.disk :=
  r.truncatedDomain_subset_disk seamInterval_zero

lemma chartDomain_iff (hz : z ∈ r.disk) :
    z ∈ Coordinates.chartDomain r ↔ r.orientHeight (r.height z) < 0 := by
  rw [Coordinates.chartDomain, mem_truncatedDomain_false_iff _ hz (wide_of seamInterval_zero), outwardDepth_zero]

lemma chartDomain_lt (h : z ∈ Coordinates.chartDomain r) : r.orientHeight (r.height z) < 0 :=
  (chartDomain_iff (chartDomain_disk h)).mp h

lemma overlap {r : PuncturedDisk} (h : 0 ≤ r.orientHeight s) (l : r.orientHeight s <
      r.orientHeight r.edge) :
    s ∈ seamInterval := by
  unfold orientHeight edge at *
  revert h l; cases r.side <;> intro h l
  · exact ⟨(by norm_num [lo] : lo < 0).trans_le h, l⟩
  · simp only [↓reduceIte, neg_lt_neg_iff] at h l
    exact ⟨l, by linarith⟩

lemma domain_or_collar (p : Circle × ℂ) (hp : p.2 ∈ r.disk) :
    p.2 ∈ Coordinates.chartDomain r ∨ ∃ a, ∃ s ∈ seamInterval, r.outerChart (a, s) = p := by
  by_cases h : p.2 ∈ Coordinates.chartDomain r
  · exact .inl h
  have hs := overlap (not_lt.mp (mt (chartDomain_iff hp).mpr h)) (r.h_edge hp)
  obtain ⟨a, e⟩ := r.outerChart_reach (v := p) hs rfl
  exact .inr ⟨_, _, hs, e⟩

variable {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W}

/-- One-sided raw chart. -/
structure PartialOrbitChart (Z : SeamCoordinates W) (r : PuncturedDisk) where
  partialMap : Circle × ℂ → W.X
  pos : ∀ p, p.2 ∈ Coordinates.chartDomain r → Manifold.Orientation.PreservesOrientationAt orbit W.orientation partialMap p
  mem : ∀ p, p.2 ∈ Coordinates.chartDomain r → partialMap p ∈ Z.domain
  inj : InjOn partialMap (Prod.snd ⁻¹' Coordinates.chartDomain r)
  preservesHeight : ∀ p, p.2 ∈ Coordinates.chartDomain r → Z.height (partialMap p) = r.height p.2
  agrees_on_node : ∀ a {s}, s ∈ seamInterval → r.orientHeight s < 0 →
    partialMap (r.outerChart (a, s)) = Z.seamChart (a, s)

namespace PartialOrbitChart

variable (A : PartialOrbitChart Z r)

open Classical in
def extendToNode (p : Circle × ℂ) :=
  if p.2 ∈ Coordinates.chartDomain r then A.partialMap p
  else Z.seamChart (invFun (fun a => r.outerChart (a, r.height p.2)) p, r.height p.2)

lemma extendToNode_partialMap {p} (hp : p.2 ∈ Coordinates.chartDomain r) :
    A.extendToNode p = A.partialMap p :=
  ite_eq_left hp

lemma extendToNode_node (a) (hs : s ∈ seamInterval) :
    A.extendToNode (r.outerChart (a, s)) = Z.seamChart (a, s) := by
  unfold extendToNode; split
  next h => exact A.agrees_on_node a hs (r.h_outerChart a hs ▸ chartDomain_lt h)
  rw [r.h_outerChart _ hs, leftInverse_invFun (show Injective (fun x => r.outerChart (x, s)) from
    fun _ _ => r.outerChart_inj hs) a]

lemma extendToNode_pos (p) (hp : p.2 ∈ r.disk) :
    Manifold.Orientation.PreservesOrientationAt orbit W.orientation A.extendToNode p := by
  rcases domain_or_collar p hp with l|⟨a,s,hs,rfl⟩
  · refine (A.pos p l).germ ?_
    filter_upwards [(r.isOpen_truncatedDomain.preimage continuous_snd).mem_nhds l] with p h
      using (A.extendToNode_partialMap h).symm
  refine (r.positive_outerChart a hs).of_comp_right ((Z.seamChart_pos _ hs).germ ?_)
  filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hs] with p h
    using (A.extendToNode_node _ h).symm

lemma extendToNode_mem (p) (hp : p.2 ∈ r.disk) : A.extendToNode p ∈ Z.domain := by
  rcases domain_or_collar p hp with l|⟨a,s,hs,rfl⟩
  · rw [A.extendToNode_partialMap l]; exact A.mem p l
  rw [A.extendToNode_node _ hs]; exact Z.seamChart_mem _ hs

lemma extendToNode_preservesHeight (p) (hp : p.2 ∈ r.disk) :
    Z.height (A.extendToNode p) = r.height p.2 := by
  rcases domain_or_collar p hp with l|⟨a,s,hs,rfl⟩
  · rw [A.extendToNode_partialMap l]; exact A.preservesHeight p l
  rw [A.extendToNode_node _ hs, Z.seamChart_h _ hs, r.h_outerChart _ hs]

lemma extendToNode_inj {p q} (hp : p.2 ∈ r.disk) (hq : q.2 ∈ r.disk)
    (e : A.extendToNode p = A.extendToNode q) : p = q := by
  have f := congrArg Z.height e
  rw [A.extendToNode_preservesHeight _ hp, A.extendToNode_preservesHeight _ hq] at f
  rcases domain_or_collar p hp with l|⟨a,s,hs,rfl⟩
  · have m := (chartDomain_iff hq).mpr (f ▸ chartDomain_lt l)
    rw [A.extendToNode_partialMap l, A.extendToNode_partialMap m] at e
    exact A.inj l m e
  rw [r.h_outerChart _ hs] at f
  obtain ⟨b, rfl⟩ := r.outerChart_reach (v := q) hs f.symm
  rw [A.extendToNode_node _ hs, A.extendToNode_node _ hs] at e
  rw [Z.seamChart_inj hs e]

def orbitChart : TorusChart Z r where
  raw := A.extendToNode
  pos y z := A.extendToNode_pos (y, z)
  mem y z := A.extendToNode_mem (y, z)
  inj := A.extendToNode_inj
  height_eq y z := A.extendToNode_preservesHeight (y, z)
  seamChart a _ := A.extendToNode_node a

lemma basic_cuspAngle (k : r ≠ rightCable)
    (h : ∀ p, p.2 ∈ Coordinates.chartDomain r → Z.angle (A.partialMap p) = p.1)
    (p : Circle × ℂ) (hp : p.2 ∈ r.disk) :
    Z.angle (A.extendToNode p) = p.1 := by
  rcases domain_or_collar p hp with l|⟨a,s,hs,rfl⟩
  · rw [A.extendToNode_partialMap l, h p l]
  rw [A.extendToNode_node _ hs, Z.seamChart_x _ hs]
  cases r <;> first | rfl | exact (k rfl).elim

lemma cone_cuspAngle (A : PartialOrbitChart Z rightCable)
    (h : ∀ y z, z ∈ Coordinates.chartDomain rightCable → Z.angle (A.partialMap (y, z)) = y^2 *
        Z.angle (A.partialMap (1, z)))
    (y) (hz : z ∈ rightCable.disk) :
    Z.angle (A.extendToNode (y, z)) = y^2 * Z.angle (A.extendToNode (1, z)) := by
  by_cases l : z ∈ Coordinates.chartDomain rightCable
  · rw [A.extendToNode_partialMap l, A.extendToNode_partialMap l, h _ _ l]
  have s := overlap (not_lt.mp (mt (chartDomain_iff hz).mpr l)) (rightCable.h_edge hz)
  have X (x) : Z.angle (A.extendToNode (x, z)) = x^2 / unitDirection z := by
    have e : rightCable.outerChart ((x^2 / unitDirection z, x), rightCable.height z) = (x, z) := by
      change (x, rightCable.outer (x^2 / (x^2 / unitDirection z)) _) = _
      rw [div_div_cancel, rightCable.outer_reach (wide_of s) rfl]
    rw [← e, A.extendToNode_node _ s, Z.seamChart_x _ s]
  rw [X, X, one_pow, mul_one_div]

end PartialOrbitChart

end Western.PageCharts.Coordinates

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.PageCharts.Coordinates
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve
open PageFibration PageFibration.PuncturedDisk

open scoped ComplexConjugate

def transitionRadius := PageFibration.innerRadius true

def innerRadius : ℝ := 1/64

def depthOfRadius (t : ℝ) := 8 * Real.sqrt t - 1/2

lemma transitionRadius_pos : 0 < transitionRadius := by
  norm_num [transitionRadius, PageFibration.innerRadius]

lemma transitionRadius_innerRadius : transitionRadius < innerRadius := by
  norm_num [transitionRadius, PageFibration.innerRadius, Coordinates.innerRadius]

lemma depthOfRadius_transitionRadius : depthOfRadius transitionRadius = 0 := by
  norm_num [depthOfRadius, transitionRadius, PageFibration.innerRadius]

lemma depthOfRadius_innerRadius : depthOfRadius Coordinates.innerRadius = 1/2 := by
  norm_num [depthOfRadius, Coordinates.innerRadius]

structure BranchProfile (L : ℝ → ℝ) where
  f : ℝ → ℝ
  rise : ∀ t, 0 < t → Rising f t
  sqrt_germ : f =ᶠ[𝓝 0] Real.sqrt
  outer_profile : ∀ t, transitionRadius ≤ t → f t = L (depthOfRadius t)

variable {L : ℝ → ℝ} {t : ℝ} {z : ℂ}

lemma sqrt_rise (h : 0 < t) : Rising Real.sqrt t := by
  apply Manifold.Orientation.positiveAt_real ((eventually_gt_nhds h).mono fun _ hx =>
    contDiffAt_id.sqrt hx.ne')
  erw [(Real.hasDerivAt_sqrt h.ne').deriv]
  positivity

lemma depthOfRadius_rise (h : 0 < t) : Rising depthOfRadius t :=
  (sqrt_rise h).comp
    ((Manifold.Orientation.positive_real (f := fun y => 8*y-1/2) (by fun_prop) (by simp)).pointwise
        _)

lemma depthOfRadius_small (h : t ∈ Ioc transitionRadius Coordinates.innerRadius) :
    depthOfRadius t ∈ Ioc 0 (1/2) := by
  have inc := rising_strict (convex_Ioi 0) (fun _ h => depthOfRadius_rise h)
  have l := transitionRadius_pos.trans h.1
  exact ⟨depthOfRadius_transitionRadius ▸ inc transitionRadius_pos l h.1,
    depthOfRadius_innerRadius ▸ inc.monotoneOn l (transitionRadius_pos.trans transitionRadius_innerRadius) h.2⟩

lemma exists_branchProfile (p : Manifold.Orientation.PreservesOrientation
      Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation L) (h : 0 < L 0) :
    Nonempty (BranchProfile L) := by
  have g t ht := (depthOfRadius_rise (t := t) ht).comp (p.pointwise _)
  obtain ⟨a, ha, h₁, h₂⟩ :
      ∃ a : ℝ, 0 < a ∧ a < transitionRadius ∧ Real.sqrt a <
        (L ∘ depthOfRadius) transitionRadius := by
    simp only [comp_apply, depthOfRadius_transitionRadius]
    apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds transitionRadius_pos).and (Real.continuous_sqrt.continuousAt.eventually
       (eventually_lt_nhds (show Real.sqrt 0 < L 0 by simpa))))] with a u v
    exact ⟨u, v⟩
  obtain ⟨f, F, H, r⟩ := rising_join h₁ (sqrt_rise ha) (g _ transitionRadius_pos) h₂
  exact ⟨⟨f, fun t ht => r t (fun _ => sqrt_rise ht) (fun _ => g t ht),
    (eventually_lt_nhds ha).mono (fun t ht => F t ht.le), H⟩⟩

abbrev branchDomain := rightCable.truncatedDomain true 0

lemma branchDomain_chartDomain : branchDomain ⊆ Coordinates.chartDomain rightCable :=
  fun _ hz => ⟨hz.1, transitionRadius_pos.trans hz.2.1, hz.2.2⟩

lemma branchDomain_iff (hz : z ∈ Coordinates.chartDomain rightCable) :
    z ∈ branchDomain ↔ transitionRadius < ‖z‖ := by
  rw [branchDomain, mem_truncatedDomain_iff _ (chartDomain_disk hz) (wide_of seamInterval_zero), outwardDepth_zero,
    and_iff_right (chartDomain_lt hz), show rightCable.left = 0 from rfl, sub_zero]
  rfl

lemma chartDomain_B (h : ‖z‖ ∈ Ioc 0 Coordinates.innerRadius) :
    z ∈ Coordinates.chartDomain rightCable := by
  have t : Coordinates.innerRadius < 1 := by norm_num [Coordinates.innerRadius]
  refine ⟨(h.2.trans_lt t).trans ?_, ?_, ?_⟩
  · linarith [rightCable.rad_hi (wide_of seamInterval_zero)]
  · simpa [left, PageFibration.innerRadius] using h.1
  · intro e; have := h.2.trans_lt t; rw [e, norm_one] at this; exact lt_irrefl _ this

lemma branchAngle_radius (z : ℂ) :
    rightCable.innerChart true false (unitDirection z) (depthOfRadius ‖z‖) = z := by
  have e : innerChartRadius true false (depthOfRadius ‖z‖) = ‖z‖ := by
    change ((8 * Real.sqrt ‖z‖ - 1/2 + 1/2)/8)^2 = _
    rw [sub_add_cancel, mul_div_cancel_left₀ _ (by norm_num),
      Real.sq_sqrt (norm_nonneg _)]
  rw [innerChart, e, polarPoint_unitDirection, show rightCable.hole false = 0 from rfl, zero_add]

namespace BranchProfile

variable (H : BranchProfile L)

lemma zero : H.f 0 = 0 := by rw [H.sqrt_germ.eq_of_nhds, Real.sqrt_zero]

lemma transitionRadius_val : H.f transitionRadius = L 0 := by
  rw [H.outer_profile transitionRadius le_rfl, depthOfRadius_transitionRadius]

lemma continuous (h : 0 ≤ t) : ContinuousAt H.f t := by
  rcases h.eq_or_lt with rfl|l
  · exact Real.continuous_sqrt.continuousAt.congr H.sqrt_germ.symm
  exact LocalDiffeoAt.continuous (H.rise _ l).regular

lemma mono : StrictMonoOn H.f (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun _ h => (H.continuous h).continuousWithinAt)
    (by rw [interior_Ici]; exact fun _ h => rising_deriv (H.rise _ h))

lemma nonneg (h : 0 ≤ t) : 0 ≤ H.f t :=
  H.zero ▸ H.mono.monotoneOn self_mem_Ici h h

lemma pos (h : 0 < t) : 0 < H.f t :=
  H.zero ▸ H.mono self_mem_Ici h.le h

lemma reaches (h : t ∈ Ioc 0 (L 0)) : ∃ u ∈ Ioc 0 transitionRadius, H.f u = t := by
  refine intermediate_value_Ioc transitionRadius_pos.le
    (fun _ h => (H.continuous h.1).continuousWithinAt) ?_
  rwa [H.zero, H.transitionRadius_val]

/-- Coordinates in the tube. -/
def branchedCoords (p : Circle × ℂ) : Circle × ℂ :=
  (p.1 ^ 2 / unitDirection p.2, polarPoint p.1⁻¹ (H.f ‖p.2‖))

lemma size (p) : ‖(H.branchedCoords p).2‖ = H.f ‖p.2‖ :=
  polarPoint_norm _ (H.nonneg (norm_nonneg _))

lemma nz {p} (h : p.2 ≠ 0) : (H.branchedCoords p).2 ≠ 0 :=
  norm_pos_iff.mp (by rw [H.size]; exact H.pos (norm_pos_iff.mpr h))

lemma branchedCoords_innerRadius (l : L (1/2) < 1) {p} (h : ‖p.2‖ ≤ Coordinates.innerRadius) :
    ‖(H.branchedCoords p).2‖ < 1 := by
  rw [H.size]
  apply (H.mono.monotoneOn (norm_nonneg _) ((norm_nonneg _).trans h) h).trans_lt
  rwa [H.outer_profile Coordinates.innerRadius transitionRadius_innerRadius.le,
      depthOfRadius_innerRadius]

lemma branchedCoords_transitionRadius {p} (h : ‖p.2‖ ≤ transitionRadius) :
    ‖(H.branchedCoords p).2‖ ≤ L 0 := by
  rw [H.size, ← H.transitionRadius_val]
  exact H.mono.monotoneOn (norm_nonneg _) transitionRadius_pos.le h

lemma branchedCoords_inj {p q} (h : p.2 ≠ 0)
    (e : H.branchedCoords p = H.branchedCoords q) : p = q := by
  have n : ‖p.2‖ = ‖q.2‖ :=
    H.mono.injOn (norm_nonneg _) (norm_nonneg _) (by rw [← H.size, e, H.size])
  obtain ⟨a, b⟩ := Prod.mk.inj e
  rw [← n] at b
  have l := H.pos (norm_pos_iff.mpr h)
  have y : p.1 = q.1 := by
    simpa [unitDirection_polarPoint _ l] using congrArg unitDirection b
  rw [y, div_right_inj] at a
  exact Prod.ext y ((polarPoint_unitDirection p.2).symm.trans
      (by rw [a, n, polarPoint_unitDirection]))

lemma branchedCoords_onto (a : Circle) (h : ‖z‖ ∈ Ioc 0 (L 0)) :
    ∃ p, ‖p.2‖ ∈ Ioc 0 transitionRadius ∧ H.branchedCoords p = (a, z) := by
  obtain ⟨t, ht, f⟩ := H.reaches h
  let y := (unitDirection z)⁻¹
  let v := y^2 / a
  exact ⟨(y, polarPoint v t), by rw [polarPoint_norm _ ht.1.le]; exact ht, by
    change (y^2 / unitDirection (polarPoint v t), polarPoint y⁻¹ (H.f ‖polarPoint v t‖)) = _
    rw [unitDirection_polarPoint _ ht.1, polarPoint_norm _ ht.1.le, f]
    unfold v y
    rw [div_div_cancel, inv_inv, polarPoint_unitDirection]⟩

lemma sqrt_germ_near : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ y : Circle,
    (H.branchedCoords (y, z)).2 = conj (polarPoint y (Real.sqrt ‖z‖)) := by
  filter_upwards [continuous_norm.continuousAt.eventually
    (norm_zero (E := ℂ) ▸ H.sqrt_germ)] with z h y
  change polarPoint y⁻¹ (H.f ‖z‖) = _
  rw [h]; simp only [polarPoint, Complex.real_smul, map_mul, Complex.conj_ofReal, Circle.coe_inv_eq_conj]

open Manifold.TorusGluing

abbrev polarOrientation :=
  Manifold.Orientation.rightFirst (Manifold.Orientation.rightFirst
      Manifold.Orientation.circleOrientation Manifold.Orientation.circleOrientation)
    Manifold.Orientation.realOrientation

def polarMap (p : (Circle × Circle) × ℝ) := (p.1.1, polarPoint p.1.2 p.2)

lemma polarMap_pos (x) (h : 0 < t) :
    Manifold.Orientation.PreservesOrientationAt polarOrientation orbit polarMap (x, t) :=
  ((Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
        Manifold.Orientation.circleOrientation Manifold.Orientation.realOrientation).pointwise
      (x, t)).comp
    (((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.circleOrientation).pointwise _).prod
        (Manifold.Orientation.positiveAt_polar _ h))

def branchMatrix : TorusMatrix := ⟨2, -1, -1, 0, rfl⟩

lemma branchedCoords_neg (y) (nz : z ≠ 0) :
    Manifold.Orientation.PreservesOrientationAt orbit orbit.neg H.branchedCoords (y, z) := by
  have nt :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.circleOrientation Manifold.Orientation.circleOrientation)
        (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
          Manifold.Orientation.circleOrientation).neg branchMatrix.act := by
    rw [← angle_rev]
    exact (Manifold.Orientation.negative_turn (P := branchMatrix) (by decide)).neg
  suffices Manifold.Orientation.PreservesOrientationAt orbit orbit.neg H.branchedCoords
      (polarMap ((y, unitDirection z),‖z‖)) by
    rwa [polarMap, polarPoint_unitDirection] at this
  have l := norm_pos_iff.mpr nz
  apply (polarMap_pos _ l).of_comp_right
  have f := (nt.pointwise (y, unitDirection z)).prod (H.rise _ l)
  rw [Manifold.Orientation.rightFirst_neg_left] at f
  apply (f.comp (polarMap_pos _ (H.pos l)).neg).germ
  filter_upwards [continuous_snd.continuousAt.eventually
    (eventually_gt_nhds l)] with ⟨⟨x, w⟩, t⟩ ht
  change Circle at x w
  change ℝ at t
  change 0 < t at ht
  have e : branchMatrix.act (x,w) = (x^2 / w, x⁻¹) := by simp [TorusMatrix.act,branchMatrix,div_eq_mul_inv]
  change polarMap (branchMatrix.act (x, w), H.f t) = H.branchedCoords (x, polarPoint w t)
  rw [e, polarMap, branchedCoords]
  dsimp only; rw [unitDirection_polarPoint _ ht, polarPoint_norm _ ht.le]

end BranchProfile
end Western.PageCharts.Coordinates

end

end OAI.Geometry.ExoticSphere

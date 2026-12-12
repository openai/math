import OAI.Geometry.ExoticSphere.Diagram.AxialBox
import OAI.Geometry.ExoticSphere.Diagram.FramedTubes
import OAI.Geometry.ExoticSphere.Disk.StrandExchange

/-!
A central crossing chart and an exterior chart agree with the surrounding tube on two overlaps used
in strand reversal.
-/

/-! Coordinate layout of the reversal comparison. -/

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

/-- Field window. -/
def outerBox : AxialBox := ⟨0, 0, 17/20, 1, by norm_num, by norm_num⟩

def innerBox : AxialBox := ⟨0, 0, 4/5, 4/5, by norm_num, by norm_num⟩

def transitionBox : AxialBox := ⟨0, 0, 7/10, 7/10, by norm_num, by norm_num⟩

def middleBox : AxialBox := ⟨0, 0, 11/20, 13/20, by norm_num, by norm_num⟩

def coreBox : AxialBox := ⟨0, 0, 1/2, 1/2, by norm_num, by norm_num⟩

def endBox (east : Bool) : AxialBox :=
  ⟨if east then 7/10 else -(7/10), -(1/2), 1/50, 7/100, by norm_num, by norm_num⟩

def markingBox : AxialBox := ⟨0, -(11/20), 1/100, 1/100, by norm_num, by norm_num⟩

def outerLongBox : AxialBox := ⟨2, -(1/2), 3/2, 1/10, by norm_num, by norm_num⟩

def longBox : AxialBox := ⟨2, -(1/2), 7/5, 9/100, by norm_num, by norm_num⟩

def longEndBox (e : Bool) : AxialBox :=
  {endBox e with axialCenter := if e then 7/10 else 33/10}

lemma AxialBox.Within.trans {A B C : AxialBox} (i : A.Within B) (j : B.Within C) : A.Within C :=
  Subset.trans j (B.interior_sub.trans i)

lemma innerBox_within_outerBox : outerBox.Within innerBox := by
  apply AxialBox.within <;> norm_num [outerBox, innerBox]

lemma transitionBox_within_innerBox : innerBox.Within transitionBox := by
  apply AxialBox.within <;> norm_num [innerBox, transitionBox]

lemma middleBox_within_transitionBox : transitionBox.Within middleBox := by
  apply AxialBox.within <;> norm_num [transitionBox, middleBox]

lemma coreBox_within_middleBox : middleBox.Within coreBox := by
  apply AxialBox.within <;> norm_num [middleBox, coreBox]

lemma endBox_within_innerBox (e) : innerBox.Within (endBox e) := by
  apply AxialBox.within <;> cases e <;> norm_num [innerBox, endBox]

lemma markingBox_within_innerBox : innerBox.Within markingBox := by
  apply AxialBox.within <;> norm_num [innerBox, markingBox]

lemma transitionBox_within_outerBox : outerBox.Within transitionBox :=
  innerBox_within_outerBox.trans transitionBox_within_innerBox

lemma middleBox_within_innerBox : innerBox.Within middleBox :=
  transitionBox_within_innerBox.trans middleBox_within_transitionBox

lemma middleBox_within_outerBox : outerBox.Within middleBox :=
  innerBox_within_outerBox.trans middleBox_within_innerBox

lemma coreBox_within_outerBox : outerBox.Within coreBox :=
  middleBox_within_outerBox.trans coreBox_within_middleBox

lemma endBox_within_outerBox (e : Bool) : outerBox.Within (endBox e) :=
  innerBox_within_outerBox.trans (endBox_within_innerBox e)

lemma markingBox_within_outerBox : outerBox.Within markingBox :=
  innerBox_within_outerBox.trans markingBox_within_innerBox

lemma longBox_within_outerLongBox : outerLongBox.Within longBox := by
  apply AxialBox.within <;> norm_num [outerLongBox, longBox]

lemma longEndBox_within_longBox (e) : longBox.Within (longEndBox e) := by
  apply AxialBox.within <;> cases e <;> norm_num [longBox, longEndBox, endBox]

lemma longEndBox_within_outerLongBox (e : Bool) : outerLongBox.Within (longEndBox e) :=
  longBox_within_outerLongBox.trans (longEndBox_within_longBox e)

lemma middleBox_disjoint_endBox (e) : Disjoint middleBox.body (endBox e).body := by
  apply AxialBox.disjoint; cases e <;> norm_num [middleBox, endBox]

lemma endBoxes_disjoint : Pairwise fun i j => Disjoint (endBox i).body (endBox j).body := by
  intro i j ne; apply AxialBox.disjoint; cases i <;> cases j <;> try contradiction
  all_goals norm_num [endBox]

lemma mem_outerBoxInterior (p) : p ∈ outerBox.interior ↔ |axisCoord p| < 17/20 ∧ ‖normalCoords p‖ < 1 := by
  simp [outerBox, AxialBox.interior, AxialBox.dist_zero]

lemma outerBox_interior_subset : outerBox.interior ⊆ barrel := fun p h =>
  let ⟨x, y⟩ := (mem_outerBoxInterior p).mp h
  ⟨x.le.trans (by norm_num), y.le⟩

lemma circleParam_inj {x y : ℝ} (h : circleParam x = circleParam y) (d : |x-y| < 4) : x = y := by
  obtain ⟨n, e⟩ := spin_eq.mp h
  unfold angularParam at e
  obtain ⟨l, u⟩ := abs_lt.mp d
  have : -1 < n := by exact_mod_cast (show (-1:ℝ)<n by linarith)
  have : n < 1 := by exact_mod_cast (show (n:ℝ)<1 by linarith)
  obtain rfl : n = 0 := by omega
  push_cast at e; linarith

lemma circleParam_period (x : ℝ) : circleParam (x+4) = circleParam x :=
  spin_eq.mpr ⟨1, by unfold angularParam; push_cast; ring⟩

def rescaleTube (b : Bool) (x : ℝ) (v : Skein.Euclidean 2) :=
  straightTubeMap b (x, (1/10 : ℝ) • v)

def gauge (b : Bool) (p : Solid) : Skein.Euclidean 2 :=
  (10 : ℝ) • Boundary.signedFrame true (normalCoords p - strandCenter b)

lemma gauge_mk (b : Bool) (p) :
    gauge b p = zip2 (10*p.2, 10*(rowHeight b - p.1.2)) := by
  rw [gauge, Boundary.signedFrame_apply, ← map_smul]
  simp [normalCoords, strandCenter, horizontalNormal, zip2_fst, zip2_snd]

lemma gauge_rescaleTube (b x v) : gauge b (rescaleTube b x v) = v := by
  rw [gauge_mk, rescaleTube, straightTubeMap_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring_nf
  exact zip2_eta _

lemma rescaleTube_gauge (b p) : rescaleTube b (axisCoord p) (gauge b p) = p := by
  obtain ⟨⟨x, y⟩, z⟩ := p
  rw [gauge_mk, rescaleTube, straightTubeMap_apply]
  simp only [point, PiLp.smul_apply, smul_eq_mul, axisCoord, zip2_fst, zip2_snd]
  ring_nf

lemma dist_rescaleTube (b x v) :
    AxialBox.dist (rowHeight b) (rescaleTube b x v) = 1/10 * ‖v‖ := by
  rw [rescaleTube, AxialBox.dist]
  change ‖normalCoords (axialPoint x (strandCenter b + quarterTurn _)) - strandCenter b‖ = _
  rw [normalCoord_axialPoint, add_sub_cancel_left, norm_rotateNormal, norm_smul,
      Real.norm_of_nonneg (by norm_num)]

lemma dist_gauge (b p) : AxialBox.dist (rowHeight b) p = 1/10 * ‖gauge b p‖ := by
  simpa [rescaleTube_gauge] using dist_rescaleTube b (axisCoord p) (gauge b p)

lemma rescaleTube_pos (b) :
    Manifold.Orientation.PreservesOrientation rodDir spaceOrientation
      (uncurry (rescaleTube b)) := by
  let S : AxialBox := ⟨0, 9/10 * rowHeight b, 1, 1/10, by norm_num, by norm_num⟩
  have e : uncurry (rescaleTube b) = S.place ∘ straightTubeMap b := by
    ext ⟨x, v⟩ <;>
      simp [rescaleTube, straightTubeMap_apply, S, AxialBox.place]
    ring
  rw [e]
  exact (graphTube_pos (fun _ => smoothAt_const _)).comp S.pos

def toCoil (b : Bool) (p : Solid) : SolidTorusChart.X := (circleParam (axisCoord p), gauge b p)

lemma toCoil_pos (b) :
    Manifold.Orientation.PreservesOrientation spaceOrientation solidTorusWindingNumber (toCoil b) :=
  ((rescaleTube_pos b).inverse (g := fun p => (axisCoord p, gauge b p))
    (fun _ => Prod.ext rfl (gauge_rescaleTube ..))
    (fun p => ⟨(axisCoord p, gauge b p), rescaleTube_gauge b p⟩)).comp wrapCylinder_pos

lemma toCoil_bore (b p) : toCoil b p ∈ coilBore ↔ AxialBox.dist (rowHeight b) p < 1/10 := by
  rw [dist_gauge, mul_lt_iff_lt_one_right (by norm_num)]; rfl

lemma toCoil_rescaleTube (b x v) : toCoil b (rescaleTube b x v) = (circleParam x, v) :=
  Prod.ext rfl (gauge_rescaleTube ..)

lemma rescaleTube_field (b) {x : ℝ} (hx : |x| < 17/20) {v} (hv : ‖v‖ < 1) :
    rescaleTube b x v ∈ outerBox.interior := by
  refine (mem_outerBoxInterior _).mpr ⟨hx, ?_⟩
  rw [← AxialBox.dist_zero]
  apply (AxialBox.dist_tri _ (rowHeight b) _).trans_lt
  rw [dist_rescaleTube, sub_zero, abs_row]
  linarith

lemma toCoil_d (b p v) :
    (derivAt ambientSpace SolidTorusChart (toCoil b) p v).2 =
      (10 : ℝ) • Boundary.signedFrame true (normalCoords v) := by
  have S :
      SmoothAt SolidTorusChart (TangleCategory.Euclidean 2) Prod.snd (toCoil b p) := smoothAt_snd
  have e := S.d_comp (LocalDiffeoAt.smoothAt ((toCoil_pos b).regular p))
  rw [d_snd] at e
  change derivAt ambientSpace (TangleCategory.Euclidean 2) (gauge b) p = _ at e
  refine (DFunLike.congr_fun e.symm v).trans ?_
  unfold gauge

  let L := (10 : ℝ) • (Boundary.signedFrame true).toContinuousLinearMap
  have c :=
    smoothAt_const (A := ambientSpace) (B := TangleCategory.Euclidean 2) (x := p) (strandCenter b)
  erw [((smoothAt_normalCoords p).sub c).d_post L _, (smoothAt_normalCoords p).d_sub c, d_const,
      sub_zero,
    ContinuousLinearMap.comp_apply, d_normalCoords]
  rfl

variable {M : OpenManifold 3} {o : Orientation.Field M}

structure CoilEmbedding (o : Orientation.Field M) where
  f : SolidTorusChart.X → M.X
  pos {z} : z ∈ coilBore → Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber o f z
  inj : InjOn f coilBore

abbrev CoilEmbedding.image (t : CoilEmbedding o) := t.f '' coilBore

def TubeAttachment (c : BoxChart o outerBox) (t : CoilEmbedding o) (b : Bool) : Prop :=
  ∀ p, p ∈ outerBox.interior → ∀ z, z ∈ coilBore →
    (c.f p = t.f z ↔ toCoil b p = z)

lemma open_coil : IsOpen coilBore :=
  isOpen_lt (show Continuous (fun p : Circle × Skein.Euclidean 2 => ‖p.2‖) by fun_prop)
    continuous_const

namespace TubeAttachment
variable {c : BoxChart o outerBox} {t : CoilEmbedding o} {b : Bool}

lemma match_germ (h : TubeAttachment c t b)
    {p} (m : p ∈ outerBox.interior) (k : toCoil b p ∈ coilBore) :
    c.f =ᶠ[𝓝 p] t.f ∘ toCoil b := by
  filter_upwards [outerBox.open_interior.mem_nhds m,
    LocalDiffeoAt.continuous ((toCoil_pos b).regular p) (open_coil.mem_nhds k)]
    with q i j using (h q i _ j).mpr rfl

lemma apply_rescaleTube (h : TubeAttachment c t b) {x : ℝ} (hx : |x| < 17/20) {v} (hv : ‖v‖ < 1) :
    c.f (rescaleTube b x v) = t.f (circleParam x, v) :=
  (h _ (rescaleTube_field b hx hv) (circleParam x, v) hv).mpr (toCoil_rescaleTube b x v)

end TubeAttachment

lemma outerLongBox_mapsTo {p} (m : p ∈ outerLongBox.interior) : toCoil false p ∈ coilBore := by
  rw [toCoil_bore, rowHeight, sideSign]
  simpa using (show AxialBox.dist (-(1/2)) p < 1/10 from m.2)

def longChart (t : CoilEmbedding o) : BoxChart o outerLongBox where
  f := t.f ∘ toCoil false
  pos m := ((toCoil_pos false).pointwise _).comp (t.pos (outerLongBox_mapsTo m))
  inj := t.inj.comp (by
    intro p m q n e
    have x := circleParam_inj (congrArg Prod.fst e)
      (by rw [abs_lt]; have mp : |axisCoord p-2| < 3/2 := m.1; have mq : |axisCoord q-2| < 3/2 := n.1
          obtain ⟨_, _⟩ := abs_lt.mp mp; obtain ⟨_, _⟩ := abs_lt.mp mq
          constructor <;> linarith)
    rw [← rescaleTube_gauge false p, ← rescaleTube_gauge false q, x, (show gauge false p = gauge false q from congrArg Prod.snd e)])
    (fun _ m => outerLongBox_mapsTo m)

structure AttachedChart (o : Orientation.Field M) where
  chart : BoxChart o outerBox
  coil : CoilEmbedding o
  tubeAttachment : TubeAttachment chart coil false

namespace AttachedChart
variable (d : AttachedChart o)

abbrev lanes := LocalCrossings.longChart d.coil

abbrev middleChart := d.chart.band middleBox_within_outerBox

abbrev innerChart := d.chart.band innerBox_within_outerBox

abbrev endChart (e) := d.chart.band (endBox_within_outerBox e)

abbrev longChart := d.lanes.band longBox_within_outerLongBox

abbrev transitionChart := d.chart.band transitionBox_within_outerBox

abbrev markingChart := d.chart.band markingBox_within_outerBox

lemma axle_hit {p q} (hp : p ∈ outerLongBox.interior) (hq : q ∈ outerBox.interior)
    (e : d.chart.f q = d.lanes.f p) :
    circleParam (axisCoord q) = circleParam (axisCoord p) :=
  congrArg Prod.fst ((d.tubeAttachment q hq _ (outerLongBox_mapsTo hp)).mp e)

lemma gap {p q} (hp : p ∈ outerLongBox.interior) (hq : q ∈ outerBox.interior)
    (e : d.chart.f q = d.lanes.f p) :
    ¬ (|axisCoord q| < axisCoord p ∧ |axisCoord q| < 4-axisCoord p) := by
  rintro ⟨x, y⟩
  exact Manifold.PlanarIsotopy.spin_ne (by unfold angularParam; linarith [(le_abs_self (axisCoord q))])
    (by unfold angularParam; linarith [neg_le_abs (axisCoord q)]) (d.axle_hit hp hq e)

lemma off {p} (m : p ∈ outerLongBox.interior) :
    d.lanes.f p ∉ (d.chart.band coreBox_within_outerBox).area := by
  rw [d.chart.area]
  rintro ⟨q, k, e⟩
  have : |axisCoord q| ≤ 1/2 := by simpa [coreBox] using k.1
  obtain ⟨l,r⟩ := abs_lt.mp (show |axisCoord p-2| < 3/2 from m.1)
  apply d.gap m (coreBox_within_outerBox k) e
  constructor <;> linarith

lemma d_l : Disjoint d.middleChart.area d.longChart.area := by
  rw [middleChart, AttachedChart.longChart, d.chart.area, d.lanes.area]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨q, k, rfl⟩ ⟨p, m, e⟩
  have : |axisCoord q| ≤ 11/20 := by simpa [middleBox] using k.1
  obtain ⟨l,r⟩ := abs_le.mp (show |axisCoord p-2| ≤ 7/5 from m.1)
  apply d.gap (longBox_within_outerLongBox m) (middleBox_within_outerBox k) e.symm
  constructor <;> linarith

lemma near_coil {x : ℝ} (m : |x| < 7/10) {v} (h : ‖v‖ < 1) :
    d.coil.f (circleParam x, v) ∈ d.transitionChart.slot := by
  rw [transitionChart, d.chart.slot]
  refine ⟨_, ?_, d.tubeAttachment.apply_rescaleTube (m.trans (by norm_num)) h⟩
  refine ⟨by simpa [transitionBox, rescaleTube, straightTubeMap_apply, axisCoord] using m, ?_⟩
  apply (AxialBox.dist_tri _ (rowHeight false) _).trans_lt
  rw [dist_rescaleTube]
  simp only [transitionBox, sub_zero, abs_row]
  linarith

lemma mem_transitionSlot_iff {p} (m : p ∈ outerLongBox.interior) :
    d.lanes.f p ∈ d.transitionChart.slot ↔ 13/10 < |axisCoord p-2| := by
  constructor
  · rw [transitionChart, d.chart.slot]
    rintro ⟨q, k, e⟩
    have : |axisCoord q| < 7/10 := by simpa [transitionBox] using k.1
    by_contra! n
    obtain ⟨_, _⟩ := abs_le.mp n
    apply d.gap m (transitionBox_within_outerBox (transitionBox.interior_sub k)) e
    constructor <;> linarith

  obtain ⟨l,r⟩ := abs_lt.mp (show |axisCoord p-2| < 3/2 from m.1)
  intro k
  change d.coil.f (circleParam (axisCoord p), gauge false p) ∈ _
  rcases lt_abs.mp k with k|k
  · rw [show circleParam (axisCoord p) = circleParam
        (axisCoord p-4) by simpa using circleParam_period (axisCoord p-4)]
    apply d.near_coil _ (outerLongBox_mapsTo m); rw [abs_lt]; constructor <;> linarith
  apply d.near_coil _ (outerLongBox_mapsTo m); rw [abs_lt]; constructor <;> linarith

lemma far_coil {x : ℝ} (m : |x-2| < 7/5) {v} (h : ‖v‖ < 9/10) :
    d.coil.f (circleParam x, v) ∈ d.longChart.slot := by
  rw [AttachedChart.longChart, d.lanes.slot]
  refine ⟨rescaleTube false x v, ⟨m, ?_⟩, congrArg d.coil.f (toCoil_rescaleTube ..)⟩
  have : AxialBox.dist (rowHeight false) (rescaleTube false x v) < 9/100 := by rw [dist_rescaleTube]; linarith
  simpa [rowHeight, sideSign, longBox] using this

lemma cover (z : Circle) {v} (h : ‖v‖ < 9/10) :
    d.coil.f (z, v) ∈ d.transitionChart.slot ∪ d.longChart.slot := by
  obtain ⟨u, ⟨a, b⟩, rfl⟩ := spin_bij.surjOn (mem_univ z)
  rw [← angularParam_tb u, ← circleParam]
  by_cases m : |angularParamBack u| < 7/10
  · exact Or.inl (d.near_coil m (h.trans (by norm_num)))
  right
  rcases le_abs.mp (not_lt.mp m) with k|k
  · apply d.far_coil _ h
    unfold angularParamBack at *; rw [abs_lt]; constructor <;> linarith
  rw [← circleParam_period]
  apply d.far_coil _ h
  unfold angularParamBack at *; rw [abs_lt]; constructor <;> linarith

lemma endChart_germ (e) :
    (d.endChart e).f =ᶠ[𝓝ˢ barrel] (d.lanes.band (longEndBox_within_outerLongBox e)).f := by
  apply mem_nhdsSet_iff_forall.mpr
  intro p m
  filter_upwards [
    ((endBox e).smoothAt p).continuous (outerBox.open_interior.mem_nhds (endBox_within_outerBox e (((endBox e).place_body p).mpr m))),
    ((longEndBox e).smoothAt p).continuous (outerLongBox.open_interior.mem_nhds (longEndBox_within_outerLongBox e (((longEndBox e).place_body p).mpr m)))
    ] with q i j
  apply (d.tubeAttachment _ i _ (outerLongBox_mapsTo j)).mpr
  refine Prod.ext ?_ rfl
  change circleParam ((endBox e).axialCenter + (endBox e).halfLength*q.1.1) =
    circleParam ((longEndBox e).axialCenter + (endBox e).halfLength*q.1.1)
  cases e
  · conv_lhs => rw [← circleParam_period]
    congr 1
    simp [longEndBox, endBox]; ring
  rfl

lemma endChart_in_l (e) : (d.endChart e).area ⊆ d.longChart.slot := by
  have eq : (d.endChart e).area = (d.lanes.band (longEndBox_within_outerLongBox e)).area :=
    Set.image_congr (fun _ m => subset_of_mem_nhdsSet (d.endChart_germ e) m)
  rw [eq]; exact d.lanes.within _ _ (longEndBox_within_longBox e)

lemma endChart_slot (e) :
    (d.endChart e).slot = (d.lanes.band (longEndBox_within_outerLongBox e)).slot :=
  Set.image_congr (fun _ m => subset_of_mem_nhdsSet (d.endChart_germ e) (bore_subset m))

lemma l_endChart (e) :
    d.longChart.f ∘ (longBox.inset (longEndBox e)).f =ᶠ[𝓝ˢ barrel] (d.endChart e).f := by
  rw [AttachedChart.longChart, d.lanes.comp longBox_within_outerLongBox
      (longEndBox_within_outerLongBox e)]
  exact (d.endChart_germ e).symm

end AttachedChart

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

/-- Through strands used in both raw coordinates. -/
inductive StrandType
  | topbar
  | low (up : Bool)
  | red
  | doublet (high : Bool)

namespace StrandType

def y : StrandType → ℝ
  | topbar => 1/2
  | low _ => -(1/2)
  | red => -(11/20)
  | doublet true => -(109/200)
  | doublet false => -(111/200)

def sign : StrandType → Bool
  | low u => u
  | _ => true

def speed : StrandType → ℝ
  | doublet _ => 100
  | _ => 10

lemma pos (j : StrandType) : 0 < j.speed := by cases j <;> norm_num [StrandType.speed]

variable (j : StrandType)

abbrev atX (x) := point x j.y 0

abbrev On (p) := p = j.atX (axisCoord p)

lemma ct : Continuous j.atX := by unfold atX point; fun_prop

lemma on_iff (p) : j.On p ↔ p.1.2 = j.y ∧ p.2 = 0 := by
  obtain ⟨⟨x, y⟩, z⟩ := p
  simp [On, atX, axisCoord, point]

lemma abs_y : |j.y| < 3/5 := by
  cases j
  case doublet b => cases b <;> norm_num [y]
  all_goals norm_num [y]

lemma not_topbar (ne : j ≠ topbar) : |j.y - (-(1/2))| < 3/50 := by
  cases j
  case topbar => contradiction
  case doublet b => cases b <;> norm_num [y]
  all_goals norm_num [y]

def frameAlong (v : Solid) := j.speed • Boundary.signedFrame j.sign (normalCoords v)

lemma frameAlong_vertical : 0 < j.frameAlong Diagram.vertical 0 := by
  simpa [frameAlong, Boundary.signedFrame_apply, normalCoords, Diagram.vertical, zip2_fst,
      zip2_snd] using j.pos

end StrandType

open StrandType

abbrev topLane (q : Bool) : List StrandType := if q then [topbar] else []

abbrev lanes (q u) := low u :: topLane q

abbrev twins : List StrandType := [doublet false, doublet true]

abbrev resolutionLaws (q : Bool) := twins ++ lanes q false

lemma mem_top {j q} : j ∈ topLane q ↔ q = true ∧ j = topbar := by
  cases q <;> simp [topLane]

structure MatchesStrandsAt (w : BarrelFrame) (l : List StrandType) (p : Solid) : Prop where
  present : p ∈ TangleCategory.support w ↔ ∃ j ∈ l, j.On p
  frameAlong (j) : j ∈ l → j.On p → ∀ v, w p v = j.frameAlong v

namespace MatchesStrandsAt
variable {w w' : BarrelFrame} {l l' : List StrandType} {p : Solid}

lemma congr (h : MatchesStrandsAt w l p) (e : w p = w' p) : MatchesStrandsAt w' l p :=
  ⟨by show w' p ≠ 0 ↔ _; rw [← e]; exact h.present, fun j i m => by rw [← e]; exact h.frameAlong j i m⟩

lemma emptyList (z : w p = 0) : MatchesStrandsAt w [] p :=
  ⟨iff_of_false (fun h => h z) (by simp), by simp⟩

lemma switch (h : MatchesStrandsAt w l p)
    (e : ∀ j, j.On p → (j ∈ l ↔ j ∈ l')) : MatchesStrandsAt w l' p :=
  ⟨h.present.trans (exists_congr fun j => and_congr_left (e j)),
   fun j i o => h.frameAlong j ((e j o).mpr i) o⟩

lemma vertical (h : MatchesStrandsAt w l p) (m : p ∈ TangleCategory.support w) : 0 < w p Diagram.vertical 0 := by
  obtain ⟨j, i, o⟩ := h.present.mp m
  rw [h.frameAlong j i o]
  exact j.frameAlong_vertical

lemma flat (h : MatchesStrandsAt w l p) (m : p ∈ TangleCategory.support w) : p.2 = 0 :=
  let ⟨j, _, o⟩ := h.present.mp m; ((j.on_iff p).mp o).2

lemma append {M : OpenManifold 3} {o : Orientation.Field M}
    {B : AxialBox} {m : BoxChart o B} {v v'}
    (h : MatchesStrandsAt (m.read v) l p) (k : MatchesStrandsAt (m.read v') l' p)
    (a : p ∈ B.interior) (d : Disjoint (TangleCategory.support v) (TangleCategory.support v')) :
    MatchesStrandsAt (m.read (v+v')) (l ++ l') p := by
  constructor
  · rw [m.supp_iff a, supp_join d, mem_union, ← m.supp_iff a v, ← m.supp_iff a v', h.present,
        k.present]
    simp only [List.mem_append, or_and_right, exists_or]
  intro j i q
  rcases List.mem_append.mp i with i|i
  · have z := zero_of_off (Set.disjoint_left.mp d ((m.supp_iff a v).mp (h.present.mpr ⟨j, i, q⟩)))

    rw [show m.read (v+v') p = m.read v p from pullFrame_mono (by rw [Pi.add_apply, z, add_zero])]
    exact h.frameAlong j i q
  · have z := zero_of_off (Set.disjoint_right.mp d ((m.supp_iff a v').mp (k.present.mpr ⟨j, i, q⟩)))
    rw [show m.read (v+v') p = m.read v' p from pullFrame_mono (by rw [Pi.add_apply, z, zero_add])]
    exact k.frameAlong j i q

end MatchesStrandsAt

structure OrderedStrands (B : AxialBox) (l : List StrandType) : Prop where
  order : l.Pairwise (fun i j => i.y < j.y)
  side (j) : j ∈ l → |j.y - B.lateralCenter| < B.radius

namespace AxialBox
variable (B : AxialBox) (j : StrandType)

def offset := (j.y - B.lateralCenter)/B.radius

lemma place_offset (x) :
    B.place (point x (B.offset j) 0) = j.atX (B.axialCenter + B.halfLength * x) := by
  simp [place, offset, atX, mul_div_cancel₀ _ B.radius_pos.ne']

lemma place_on (p) :
    j.On (B.place p) ↔ p.1.2 = B.offset j ∧ p.2 = 0 := by
  have k := B.up.injective.eq_iff (a := p) (b := point p.1.1 (B.offset j) 0)
  rw [B.place_offset] at k
  refine k.trans ?_
  obtain ⟨⟨x, y⟩, z⟩ := p; simp [point]

def normalFrame : Skein.Euclidean 2 ≃L[ℝ] Skein.Euclidean 2 :=
  Units.mk0 (j.speed * B.radius) (mul_pos j.pos B.radius_pos).ne' • Boundary.signedFrame j.sign

lemma normalFrame_apply (v) :
    B.normalFrame j v = (j.speed * B.radius) • Boundary.signedFrame j.sign v := rfl

lemma frameAlong_d (p v) :
    j.frameAlong (derivAt ambientSpace ambientSpace B.place p v) = B.normalFrame j
      (normalCoords v) := by
  rw [frameAlong, B.normalCoord_d, map_smul, B.normalFrame_apply, mul_smul]

lemma normalFrame_bb :
    0 < B.normalFrame j SignedDisk.vertical 0 ∧ B.normalFrame j SignedDisk.vertical 1 = 0 := by
  rw [B.normalFrame_apply, Boundary.signedFrame_vertical]
  simpa [firstUnit, zip2_fst, zip2_snd] using mul_pos j.pos B.radius_pos

end AxialBox

namespace OrderedStrands
variable {B : AxialBox} {l : List StrandType} (h : OrderedStrands B l)

def mouth (h : OrderedStrands B l) : Boundary :=
  Boundary.make (B.offset ∘ l.get)
    (fun i => by
      rw [comp_apply, AxialBox.offset, abs_div, abs_of_pos B.radius_pos, div_lt_one B.radius_pos]
      exact h.side _ (List.get_mem ..))
    (fun _ _ e => div_lt_div_of_pos_right
      (sub_lt_sub_right ((List.pairwise_iff_get.mp h.order) _ _ e) _) B.radius_pos)
    (B.normalFrame ∘ l.get) (fun _ => B.normalFrame_bb _)

lemma ordinate_eq_offset (i) : h.mouth.y i = B.offset (l.get i) := rfl

lemma frame (i) : h.mouth.frame i = B.normalFrame (l.get i) := Boundary.make_frame ..

lemma sideSign (i) : h.mouth.plus i = (l.get i).sign := by
  have d := h.mouth.frame_dir i
  rw [h.frame, B.normalFrame_apply, Boundary.signedFrame_apply] at d
  have p := mul_pos (l.get i).pos B.radius_pos
  cases e : (l.get i).sign <;> cases f : h.mouth.plus i <;> try rfl
  all_goals rw [e] at d; simp [firstUnit, f, zip2_fst, zip2_snd] at d
  all_goals exact (p.not_gt d).elim

lemma line_supp (p) :
    p ∈ TangleCategory.support h.mouth.line ↔ ∃ j ∈ l, j.On (B.place p) := by
  rw [h.mouth.line_iff]
  simp_rw [h.ordinate_eq_offset, B.place_on]
  constructor
  · exact fun ⟨i, m⟩ => ⟨_, List.get_mem l i, m⟩
  · rintro ⟨j, jl, m⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp jl; exact ⟨i, m⟩

lemma line_frameAlong {p j} (m : j ∈ l) (k : j.On (B.place p)) (v) :
    h.mouth.line p v = j.frameAlong (derivAt ambientSpace ambientSpace B.place p v) := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp m
  obtain ⟨u, q⟩ := (B.place_on _ _).mp k
  rw [B.frameAlong_d, show p = point p.1.1 (h.mouth.y i) 0 from
    Prod.ext (Prod.ext rfl u) q, h.mouth.line_at, h.frame]

lemma line_eq {w : BarrelFrame} {p} (k : MatchesStrandsAt w l (B.place p)) :
    pullFrame (B := ambientSpace) ambientSpace B.place w p = h.mouth.line p := by
  by_cases m : p ∈ TangleCategory.support h.mouth.line
  · obtain ⟨j, m, o⟩ := (h.line_supp p).mp m
    exact DFunLike.ext _ _ fun v =>
      (k.frameAlong j m o _).trans (h.line_frameAlong m o v).symm
  rw [zero_of_off m]
  exact zero_of_off (fun a => m ((h.line_supp p).mpr
    (k.present.mp ((LocalDiffeoAt.supp_iff (B.pos.regular p)).mp a))))

end OrderedStrands

namespace BoxChart
variable {M : OpenManifold 3} {o : Orientation.Field M}
variable {R B : AxialBox} (m : BoxChart o R) {w : Frame M} {l r : List StrandType}

lemma hem (i : R.Within B) (L : OrderedStrands B l) (R' : OrderedStrands B r)
    (h : ∀ p ∈ B.body \ B.interior, ∀ᶠ q in 𝓝 p,
      (axisCoord q ≤ B.axialCenter ∧ MatchesStrandsAt (m.read w) l q) ∨
      (B.axialCenter ≤ axisCoord q ∧ MatchesStrandsAt (m.read w) r q)) :
    (m.band i).boundaryGerm ⟨L.mouth, R'.mouth⟩ w := by
  apply mem_nhdsSet_iff_forall.mpr
  intro p a
  have b := (B.place_body p).mpr a.1
  have u : ∀ᶠ q in 𝓝 p, axisCoord q = 0 → L.mouth.line q = R'.mouth.line q := by
    by_cases z : axisCoord p = 0
    · have d : 1 ≤ ‖normalCoords p‖ := by
        by_contra! k; exact a.2 ⟨by simp [z], k⟩
      exact ((L.mouth.line_zero d).trans (R'.mouth.line_zero d).symm).mono fun _ e _ => e
    filter_upwards [continuous_axisCoord.continuousAt.eventually (eventually_ne_nhds z)]
      with q n e using (n e).elim
  have t := (B.smoothAt p).continuous
  filter_upwards [t.eventually (h _ ⟨b, fun k => a.2 ((B.place_interior _).mp k)⟩),
    t (R.open_interior.mem_nhds (i b)), u] with q f g z
  change (m.band i).read w q = if axisCoord q < 0 then L.mouth.line q else R'.mouth.line q

  rw [m.trace _ _ (show B.place q ∈ _ from g)]
  rcases f with ⟨k,f⟩|⟨k,f⟩
  · rw [L.line_eq f]
    split
    · rfl
    change B.axialCenter + B.halfLength * axisCoord q ≤ _ at k
    apply z; nlinarith [B.halfLength_pos]
  · rw [R'.line_eq f, ite_eq_right]
    change _ ≤ B.axialCenter + B.halfLength * axisCoord q at k
    intro n
    linarith [mul_neg_of_pos_of_neg B.halfLength_pos n]

lemma hem_through (i : R.Within B) (L : OrderedStrands B l)
    {K : Set Solid} (cl : IsClosed K) (inside : K ⊆ B.interior)
    (h : ∀ p ∈ R.interior, p ∉ K → MatchesStrandsAt (m.read w) l p) :
    (m.band i).boundaryGerm (.through L.mouth) w := by
  apply m.hem i L L
  intro p a
  have n : p ∈ Kᶜ := fun t => a.2 (inside t)
  filter_upwards [R.open_interior.mem_nhds (i a.1), cl.isOpen_compl.mem_nhds n]
    with q k l
  rw [← or_and_right]
  exact ⟨le_total .., h q k l⟩

end BoxChart

lemma order_lanes (q u) : (lanes q u).Pairwise (fun i j => i.y < j.y) := by
  cases q <;> norm_num [lanes, topLane, y]

lemma order_resolutionLaws (q) : (resolutionLaws q).Pairwise (fun i j => i.y < j.y) := by
  cases q <;> norm_num [resolutionLaws, twins, lanes, topLane, y]

lemma middle_ordered (q) : OrderedStrands middleBox (lanes q true) :=
  ⟨order_lanes _ _, fun j _ => by
    change |j.y - 0| < 13/20; rw [sub_zero]; exact j.abs_y.trans (by norm_num)⟩

lemma inner_ordered (q) : OrderedStrands innerBox (resolutionLaws q) :=
  ⟨order_resolutionLaws _, fun j _ => by
    change |j.y - 0| < 4/5; rw [sub_zero]; exact j.abs_y.trans (by norm_num)⟩

lemma long_ordered : OrderedStrands longBox (lanes false true) :=
  ⟨order_lanes _ _, by simp [lanes, topLane, y, longBox]⟩

abbrev lowerStrands (wide : Bool) := if wide then resolutionLaws false else lanes false true

lemma end_ordered (e w) : OrderedStrands (endBox e) (lowerStrands w) :=
  ⟨by cases w; exact order_lanes ..; exact order_resolutionLaws ..,by
    cases w <;> norm_num [lowerStrands, resolutionLaws, twins, lanes, topLane, y, endBox]⟩

abbrev middlePort (q) := Ends.through (middle_ordered q).mouth

abbrev innerPort (q) := Ends.through (inner_ordered q).mouth

abbrev longPort := Ends.through long_ordered.mouth

abbrev endPort (e : Bool) : Ends :=
  ⟨(end_ordered e (!e)).mouth, (end_ordered e e).mouth⟩

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

import OAI.Geometry.ExoticSphere.PageFibration.OrbitPants

/-!
Angular flow and torus coordinates describe pairs of charts near the core of a cable.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

open PuncturedDisk
variable {s t : ℝ}

abbrev cylinderOrientation :=
  Manifold.Orientation.rightFirst Manifold.Orientation.torusOrientation
    Manifold.Orientation.realOrientation

abbrev orbit :=
  Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
    Manifold.Orientation.complexOrientation

abbrev flow :=
  Manifold.Orientation.rightFirst Manifold.Orientation.complexOrientation
    Manifold.Orientation.realOrientation

lemma smoothAt_of_preservesOrientation {n} {A B : OpenManifold n} {u : Orientation.Field A}
    {v : Orientation.Field B} {f} {x}
    (h : Manifold.Orientation.PreservesOrientationAt u v f x) : SmoothAt A B f x :=
      LocalDiffeoAt.smoothAt h.regular

lemma smoothAtCMul {n} {A : OpenManifold n} {f g : A.X → ℂ} {x}
    (hf : SmoothAt A ComplexPlane f x) (hg : SmoothAt A ComplexPlane g x) :
    SmoothAt A ComplexPlane (fun x => f x * g x) x :=
  (hf.prodVec hg).post (fun z => z.1 * z.2) (contDiff_fst.mul contDiff_snd)
    Complex.finrank_real_complex

namespace PuncturedDisk

def angleMap : PuncturedDisk → Circle × Circle → Circle × Circle
  | leftProduct, (x,y) => (x,y⁻¹)
  | rightProduct, (x,y) => (x,y/x)
  | rightCable, (x,y) => (y,y^2/x)

open Manifold.TorusGluing

def turn : PuncturedDisk → TorusMatrix
  | leftProduct => ⟨1,0,0,-1,rfl⟩
  | rightProduct => ⟨1,0,-1,1,rfl⟩
  | rightCable => ⟨0,1,-1,2,rfl⟩

variable (r : PuncturedDisk)

lemma angleMap_eq : r.angleMap = r.turn.act := by
  funext ⟨x, y⟩; cases r <;> simp [angleMap, turn, TorusMatrix.act, div_eq_inv_mul]

lemma angleMap_bij : Bijective r.angleMap := by
  cases r
  · exact bijective_iff_has_inverse.mpr ⟨leftProduct.angleMap,by rintro ⟨x,y⟩; simp [angleMap],
      by rintro ⟨x,y⟩; simp [angleMap]⟩
  · exact bijective_iff_has_inverse.mpr
      ⟨fun (x,y) => (x,y*x),by rintro ⟨x,y⟩; simp [angleMap],
       by rintro ⟨x,y⟩; simp [angleMap]⟩
  · exact bijective_iff_has_inverse.mpr
      ⟨fun (x,y) => (x^2/y,x),by rintro ⟨x,y⟩; simp [angleMap],
       by rintro ⟨x,y⟩; simp [angleMap]⟩

lemma angle_rev :
    Manifold.Orientation.torusOrientation.neg = Manifold.Orientation.rightFirst
      Manifold.Orientation.circleOrientation Manifold.Orientation.circleOrientation :=
  AtlasOrientation.neg_neg _

lemma positive_angleMap :
    Manifold.Orientation.PreservesOrientation cylinderOrientation (Manifold.Orientation.rightFirst
        (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
          Manifold.Orientation.circleOrientation) Manifold.Orientation.realOrientation)
      (Prod.map r.angleMap r.orientHeight) := by
  rw [angleMap_eq, ← angle_rev]
  by_cases h : r = leftProduct
  · rw [h]
    exact (Manifold.Orientation.negative_turn (P := leftProduct.turn) (by decide)).prod
      (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation)
  have d : 0 < r.turn.det := by cases r; contradiction; decide; decide
  have o :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation.neg r.orientHeight := by
    have : r.orientHeight = fun s => -s := by cases r; contradiction; rfl; rfl
    rw [this]
    exact Manifold.Orientation.negative_real (by fun_prop) (by simp)
  rw [Manifold.Orientation.rightFirst_neg_left, ← Manifold.Orientation.rightFirst_neg_right]
  exact (Manifold.Orientation.positive_turn d).prod o

/-- Node change of coordinates. -/
def outerChart (p : (Circle × Circle) × ℝ) : Circle × ℂ :=
  ((r.angleMap p.1).1, r.outer (r.angleMap p.1).2 p.2)

lemma outerChart_mem (x) (hs : s ∈ seamInterval) :
    (r.outerChart (x, s)).2 ∈ r.disk := r.outer_mem _ hs

lemma h_outerChart (x) (hs : s ∈ seamInterval) :
    r.height (r.outerChart (x, s)).2 = s := r.h_outer _ (wide_of hs)

lemma outerChart_reach (hs : s ∈ seamInterval) {v : Circle × ℂ} (hv : r.height v.2 = s) :
    ∃ x, r.outerChart (x, s) = v := by
  obtain ⟨x, h⟩ := r.angleMap_bij.2 (v.1, unitDirection v.2)
  refine ⟨x, ?_⟩
  unfold outerChart; dsimp; rw [h, r.outer_reach (wide_of hs) hv]

lemma outerChart_inj (hs : s ∈ seamInterval) {x y}
    (e : r.outerChart (x, s) = r.outerChart (y, s)) : x = y := by
  apply r.angleMap_bij.1
  have h := congrArg Prod.fst e
  refine Prod.ext h ?_
  simpa [outerChart, unitDirection_outer _ _ (wide_of hs)] using congrArg (unitDirection ∘
      Prod.snd) e

lemma positive_outerChart (x) (hs : s ∈ seamInterval) :
    Manifold.Orientation.PreservesOrientationAt cylinderOrientation orbit r.outerChart (x, s) := by
  have a := (r.positive_angleMap.comp (Manifold.Orientation.positive_assoc _ _ _)).pointwise (x, s)
  have b :=
    a.comp (((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.circleOrientation).pointwise _).prod
    (r.outer_pos _ (r.out_wide (wide_of hs))))
  exact b.germ (Eventually.of_forall fun (y, t) => Prod.ext rfl
    (congrArg (r.outer _) (r.out_out t)))

end PuncturedDisk

/-- The marked region with its cusp and height coordinates, node chart. -/
structure SeamCoordinates (W : Manifold.Collars.OrientedManifold 3) where
  domain : Set W.X
  height : W.X → ℝ
  angle : W.X → Circle
  seamChart : (Circle × Circle) × ℝ → W.X
  seamChart_mem : ∀ a {s}, s ∈ seamInterval → seamChart (a, s) ∈ domain
  seamChart_h : ∀ a {s}, s ∈ seamInterval → height (seamChart (a, s)) = s
  seamChart_x : ∀ a {s}, s ∈ seamInterval → angle (seamChart (a, s)) = a.1
  seamChart_inj : ∀ {s}, s ∈ seamInterval → Injective (fun a => seamChart (a, s))
  seamChart_pos : ∀ a {s}, s ∈ seamInterval → Manifold.Orientation.PreservesOrientationAt cylinderOrientation W.orientation seamChart (a, s)

variable {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} {r : PuncturedDisk}

/-- Raw orbit × circle chart. -/
structure TorusChart (Z : SeamCoordinates W) (r : PuncturedDisk) where
  raw : Circle × ℂ → W.X
  pos : ∀ a {z}, z ∈ r.disk → Manifold.Orientation.PreservesOrientationAt orbit W.orientation raw (a, z)
  mem : ∀ a {z}, z ∈ r.disk → raw (a, z) ∈ Z.domain
  inj : ∀ {p q}, p.2 ∈ r.disk → q.2 ∈ r.disk → raw p = raw q → p = q
  height_eq : ∀ a {z}, z ∈ r.disk → Z.height (raw (a, z)) = r.height z
  seamChart : ∀ a {s}, s ∈ seamInterval → raw (r.outerChart (a, s)) = Z.seamChart (a, s)

def PuncturedDisk.speed : PuncturedDisk → ℝ
  | leftProduct => 0 | rightProduct => 1 | rightCable => 1/2

lemma speed_Q (k : Bool) : (rightModel k).speed = twist k := by cases k <;> rfl

def PuncturedDisk.flip (r : PuncturedDisk) (z : ℂ) := if r = rightCable then -z else z

structure PageFlow (Z : SeamCoordinates W) (r : PuncturedDisk) where
  flow : ℂ × ℝ → W.X
  pos : ∀ {z}, z ∈ twicePuncturedDisk → ∀ t, Manifold.Orientation.PreservesOrientationAt PageFibration.flow W.orientation flow (z, t)
  mem : ∀ {z}, z ∈ twicePuncturedDisk → ∀ t, flow (z, t) ∈ Z.domain
  height_eq : ∀ {z}, z ∈ twicePuncturedDisk → ∀ t, Z.height (flow (z, t)) = heightOfRadius r.side ‖z‖
  angle_eq : ∀ {z}, z ∈ twicePuncturedDisk → ∀ t, Z.angle (flow (z, t)) = spin t
  inj : ∀ t, InjOn (fun z => flow (z, t)) twicePuncturedDisk
  shift : ∀ {z}, z ∈ twicePuncturedDisk → ∀ t, flow (z, t+1) = flow (r.flip z, t)
  reach : ∀ w ∈ Z.domain, r.orientHeight (Z.height w) ≤ 0 → Z.angle w = 1 →
    ∃ z ∈ twicePuncturedDisk, flow (z, 0) = w
  seamChart : ∀ y {s}, s ∈ seamInterval → ∀ t,
    flow (annulusCoords r.side (y, s), t) = Z.seamChart ((spin t, spin (r.speed * t)*y), s)

structure ProductChart (Z : SeamCoordinates W) (b : Bool) extends TorusChart Z
    (productModel b) where
  angle_eq : ∀ a {z}, z ∈ twicePuncturedDisk → Z.angle (raw (a, z)) = a
  reach : ∀ w ∈ Z.domain, (productModel b).orientHeight (Z.height w) ≤ 0 →
    ∃ a z, z ∈ twicePuncturedDisk ∧ raw (a, z) = w

abbrev flowRev :=
  Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
    Manifold.Orientation.complexOrientation

lemma swap_flow : Manifold.Orientation.PreservesOrientation flow flowRev Prod.swap :=
  Manifold.Orientation.positive_swap Manifold.Orientation.complexOrientation
    Manifold.Orientation.realOrientation

namespace ProductChart
variable {b : Bool} (A : ProductChart Z b)

private lemma disk {z : ℂ} (hz : z ∈ twicePuncturedDisk) : z ∈ (productModel b).disk := by
  rwa [pc_disk]

def pageFlow : PageFlow Z (productModel b) where
  flow p := A.raw (spin p.2, p.1)
  pos hz t :=
    ((swap_flow.comp (spin_positive.prod (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.complexOrientation))).pointwise _).comp (A.pos _ (ProductChart.disk hz))
  mem hz _ := A.mem _ (ProductChart.disk hz)
  height_eq hz t := (A.height_eq _ (ProductChart.disk hz)).trans (by cases b <;> rfl)
  angle_eq hz t := A.angle_eq _ hz
  inj t _ hz _ hw e := (Prod.mk.inj (A.inj (ProductChart.disk hz) (ProductChart.disk hw) e)).2
  shift hz t := by rw [PageFibration.spin_add,spin_one,mul_one]; cases b <;> rfl
  reach w hw l e := by
    obtain ⟨a, z, hz, rfl⟩ := A.reach w hw l
    rw [A.angle_eq _ hz] at e
    exact ⟨z, hz, by rw [e, PageFibration.spin_zero]⟩
  seamChart y s hs t := by
    rw [← A.seamChart _ hs]
    congr 1
    cases b
    · change _ = leftProduct.outerChart ((spin t, spin (0*t)*y), _)
      rw [zero_mul, PageFibration.spin_zero, one_mul]
      rfl
    · change _ = (spin t, rightProduct.outer (spin (1*t)*y / spin t) _)
      rw [one_mul, mul_div_cancel_left]
      rfl

end ProductChart

structure CableTube (Z : SeamCoordinates W) extends TorusChart Z rightCable where
  tube : Circle × ℂ → W.X
  axis_pos : ∀ a, Manifold.Orientation.PreservesOrientationAt orbit W.orientation tube (a, 0)
  axis_mem : ∀ a, tube (a, 0) ∈ Z.domain
  axis_h : ∀ a, Z.height (tube (a, 0)) = heightOfRadius true 0
  axis_x : ∀ a, Z.angle (tube (a, 0)) = a
  axis_free : ∀ a b {z}, z ∈ rightCable.disk → tube (a, 0) ≠ raw (b, z)
  reach : ∀ w ∈ Z.domain, rightCable.orientHeight (Z.height w) ≤ 0 →
    (∃ a z, z ∈ rightCable.disk ∧ raw (a, z) = w) ∨ tube (Z.angle w, 0) = w
  axis_near : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ rightCable.disk → ∀ y,
    tube (Z.angle (raw (y, z)), polarPoint y (Real.sqrt ‖z‖)) = raw (y, z)
  squareRootPhase : ℂ → Circle
  squareRootPhase_smoothAt : ∀ {z}, z ∈ rightCable.disk → SmoothAt ComplexPlane smoothCircle squareRootPhase z
  squareRootPhase_const : ∀ᶠ z in 𝓝 (0 : ℂ), squareRootPhase z = squareRootPhase 0
  squareRootPhase_seamChart : ∀ y {s}, s ∈ seamInterval → squareRootPhase (rightCable.outer y s) = 1
  squareRootPhase_sq : ∀ y {z}, z ∈ rightCable.disk →
    Z.angle (raw (y, z)) = y^2 / (squareRootPhase z ^ 2 * unitDirection z)

lemma half_spin_sq (t : ℝ) : spin (t/2) ^ 2 = spin t := by
  rw [sq, ← PageFibration.spin_add, add_halves]

namespace CableTube
variable (A : CableTube Z) {z w : ℂ}

def cablePhase (z : ℂ) := A.squareRootPhase (z^2) * unitDirection z

lemma cablePhase_smoothAt (hz : z ∈ twicePuncturedDisk) (nz : z ≠ 0) :
    SmoothAt ComplexPlane smoothCircle A.cablePhase z :=
  ((A.squareRootPhase_smoothAt (square_disk.mpr ⟨hz, nz⟩)).comp
    (LocalDiffeoAt.smoothAt (square_pos nz).regular)).mulCirc (smoothAt_unitDirection nz)

lemma cablePhase_neg (nz : z ≠ 0) : A.cablePhase (-z) = -A.cablePhase z := by
  apply Subtype.ext
  simp [cablePhase, unitDirection_val, nz, neg_div]

def flowAngle (z : ℂ) (t : ℝ) := A.cablePhase z * spin (t/2)

lemma flow_x (hz : z ∈ twicePuncturedDisk) (nz : z ≠ 0) (t) :
    Z.angle (A.raw (A.flowAngle z t, z^2)) = spin t := by
  rw [A.squareRootPhase_sq _ (square_disk.mpr ⟨hz, nz⟩), flowAngle, cablePhase, mul_pow, mul_pow,
    half_spin_sq, unitDirection_square nz, mul_div_cancel_left]

def cableFlow (p : ℂ × ℝ) : W.X :=
  if p.1 = 0 then A.tube (spin p.2, 0) else A.raw (A.flowAngle p.1 p.2, p.1^2)

lemma flow_axis (t) : A.cableFlow (0, t) = A.tube (spin t, 0) := ite_eq_left rfl

lemma flow_raw (nz : z ≠ 0) (t) :
    A.cableFlow (z, t) = A.raw (A.flowAngle z t, z^2) := ite_eq_right nz

private lemma spin_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation (fun t : ℝ => spin (t/2)) :=
  (Manifold.Orientation.positive_real (f := fun t => t/2) (by fun_prop) (by simp)).comp
    spin_positive

private lemma flow_pos (hz : z ∈ twicePuncturedDisk) (nz : z ≠ 0) (t : ℝ) :
    Manifold.Orientation.PreservesOrientationAt flow W.orientation A.cableFlow (z, t) := by
  have b :
      SmoothAt (R.prod ComplexPlane) smoothCircle (fun p : ℝ × ℂ => A.flowAngle p.2 p.1) (t, z) :=
    (smoothAt_snd.postSmoothAt (A.cablePhase_smoothAt hz nz)).mulCirc
      (smoothAt_fst.postSmoothAt (smoothAt_of_preservesOrientation (spin_pos.pointwise _)))
  have c := Manifold.Orientation.positiveAt_skew_left b
    ((spin_pos.comp (Manifold.Orientation.positive_rotation (A.cablePhase z))).pointwise t) (square_pos nz)
  refine (((swap_flow.pointwise _).comp c).comp
    (A.pos _ (square_disk.mpr ⟨hz, nz⟩))).germ ?_
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_ne_nhds nz)]
    with p hp using (A.flow_raw hp _).symm

private def a (t : ℝ) := A.squareRootPhase 0 * spin (t/2)

private lemma via_tube :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t,
      A.tube (spin t, (A.a t : ℂ) * z) = A.cableFlow (z, t) := by
  have c : Tendsto (fun z : ℂ => z^2) (𝓝 0) (𝓝 0) := by
    have ct : ContinuousAt (fun z : ℂ => z ^ 2) 0 := by fun_prop
    simpa [ContinuousAt] using ct
  filter_upwards [c.eventually A.axis_near, c.eventually A.squareRootPhase_const,
      twicePuncturedDisk_open.mem_nhds (by norm_num [twicePuncturedDisk] : (0:ℂ) ∈ twicePuncturedDisk)] with z h l hz t

  by_cases n : z = 0
  · rw [n, mul_zero, flow_axis]
  specialize h (square_disk.mpr ⟨hz, n⟩) (A.flowAngle z t)
  rw [A.flow_x hz n, norm_pow, Real.sqrt_sq (norm_nonneg _)] at h
  rw [A.flow_raw n, ← h]
  have : A.flowAngle z t = A.a t * unitDirection z := by rw [flowAngle,a,cablePhase,l,mul_right_comm]
  rw [this, polarPoint, Circle.coe_mul, ← mul_smul_comm, ← polarPoint, polarPoint_unitDirection]

private lemma axis_flow_pos (t : ℝ) :
    Manifold.Orientation.PreservesOrientationAt flow W.orientation A.cableFlow (0, t) := by
  have u : SmoothAt R smoothCircle A.a t :=
    smoothAt_of_preservesOrientation ((spin_pos.comp (Manifold.Orientation.positive_rotation _)).pointwise _)
  have b :
      SmoothAt (R.prod ComplexPlane) ComplexPlane (fun p : ℝ × ℂ => (A.a p.1 : ℂ) * p.2) (t, 0) :=
    smoothAtCMul ((show SmoothAt (R.prod ComplexPlane) R Prod.fst (t, 0) from smoothAt_fst).postSmoothAt (u.postSmoothAt (smoothAt_val _))) smoothAt_snd
  have c := Manifold.Orientation.positiveAt_skew_right b (spin_positive.pointwise _)
    ((Manifold.Orientation.positive_complex_mul (by simp : (A.a t : ℂ) ≠ 0)).pointwise _)
  have g :
      Manifold.Orientation.PreservesOrientationAt orbit W.orientation A.tube (spin t, (A.a t : ℂ) *
          0) := by
    rw [mul_zero]; exact A.axis_pos _
  refine (((swap_flow.pointwise _).comp c).comp g).germ ?_
  filter_upwards [continuous_fst.continuousAt.eventually A.via_tube]
    with p hp using hp _

private lemma ne_core (hz : z ∈ twicePuncturedDisk) (nz : z ≠ 0) (t : ℝ) :
    A.cableFlow (0, t) ≠ A.cableFlow (z, t) := by
  rw [flow_axis, flow_raw _ nz]
  exact A.axis_free _ _ (square_disk.mpr ⟨hz, nz⟩)

private lemma one (hz : z ∈ twicePuncturedDisk) (hw : w ∈ twicePuncturedDisk)
    (e : A.cableFlow (z, t) = A.cableFlow (w, t)) : z = w := by
  by_cases nz : z = 0
  · subst z
    exact by_contra fun h => A.ne_core hw (Ne.symm h) _ e
  by_cases nw : w = 0
  · subst w; exact (A.ne_core hz nz _ e.symm).elim
  rw [A.flow_raw nz, A.flow_raw nw] at e

  obtain ⟨a, b⟩ := Prod.mk.inj (A.inj (square_disk.mpr ⟨hz, nz⟩)
    (square_disk.mpr ⟨hw, nw⟩) e)
  rw [flowAngle, flowAngle, mul_left_inj, cablePhase, cablePhase, b, mul_right_inj] at a
  have n := congrArg (fun z : ℂ => Real.sqrt ‖z‖) b
  simp only [norm_pow, Real.sqrt_sq (norm_nonneg _)] at n
  exact (polarPoint_unitDirection z).symm.trans (by rw [a, n, polarPoint_unitDirection])

private lemma hits (hw : w ∈ rightCable.disk) (y)
    (e : Z.angle (A.raw (y, w)) = 1) :
    ∃ z ∈ twicePuncturedDisk, A.cableFlow (z, 0) = A.raw (y, w) := by
  rw [A.squareRootPhase_sq _ hw, div_eq_one] at e
  let z := polarPoint (y / A.squareRootPhase w) (Real.sqrt ‖w‖)
  have sq : z^2 = w := by
    have u : (y / A.squareRootPhase w)^2 = unitDirection w := by
      rw [div_pow, e, mul_div_cancel_left]
    refine Eq.trans ?_ (polarPoint_unitDirection w)
    simp only [z, polarPoint, Complex.real_smul, mul_pow,
      ← Circle.coe_pow, u, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
  have ⟨hz, nz⟩ := square_disk.mp (sq.symm ▸ hw)
  have l : unitDirection z = y / A.squareRootPhase w :=
    unitDirection_polarPoint _ (Real.sqrt_pos.2 (norm_pos_iff.mpr hw.2.1))
  exact ⟨z,
      hz, by rw [A.flow_raw nz, flowAngle, cablePhase, sq, l, mul_div_cancel, zero_div, PageFibration.spin_zero, mul_one]⟩

def pageFlow : PageFlow Z rightCable where
  flow := A.cableFlow
  pos {z} hz t := by
    by_cases n : z = 0
    · rw [n]; exact A.axis_flow_pos t
    exact A.flow_pos hz n t
  mem {z} hz t := by
    by_cases n : z = 0
    · rw [n, flow_axis]; exact A.axis_mem _
    rw [A.flow_raw n]; exact A.mem _ (square_disk.mpr ⟨hz, n⟩)
  height_eq {z} hz t := by
    by_cases n : z = 0
    · rw [n, flow_axis, norm_zero]; exact A.axis_h _
    rw [A.flow_raw n, A.height_eq _ (square_disk.mpr ⟨hz, n⟩)]; exact square_h z
  angle_eq {z} hz t := by
    by_cases n : z = 0
    · rw [n, flow_axis, A.axis_x]
    rw [A.flow_raw n]; exact A.flow_x hz n _
  inj t _ hz _ hw := A.one hz hw
  reach w hw l e := by
    rcases A.reach w hw l with ⟨y,z,hz,rfl⟩ | g
    · exact A.hits hz y e
    · exact ⟨0, by norm_num [twicePuncturedDisk], by rw [flow_axis, PageFibration.spin_zero, ← e, g]⟩
  shift {z} _ t := by
    change _ = A.cableFlow (-z, t)
    by_cases n : z = 0
    · rw [n, neg_zero, flow_axis, flow_axis, PageFibration.spin_add, spin_one, mul_one]
    rw [A.flow_raw n, A.flow_raw (neg_ne_zero.mpr n), flowAngle, flowAngle,
      A.cablePhase_neg n, add_div, PageFibration.spin_add, spin_half, neg_sq]
    congr 2
    apply Subtype.ext; simp

  seamChart y s hs t := by
    have nz : annulusCoords true (y, s) ≠ 0 := polarPoint_ne _ (rightProduct.rad_pos (wide_of hs))
    have u : (spin (t/2)*y)^2 / spin t = y^2 := by
      rw [mul_pow, half_spin_sq, mul_div_cancel_left]
    change A.cableFlow (annulusCoords true (y, s), t) = Z.seamChart ((_, spin (1/2 * t)*y), s)
    rw [A.flow_raw nz, ← A.seamChart _ hs]
    have r : unitDirection (annulusCoords true (y, s)) = y :=
      rightProduct.unitDirection_outer y (wide_of hs)
    rw [flowAngle, cablePhase, square_outer, A.squareRootPhase_seamChart _ hs, r, one_mul,
        mul_comm y,
      show 1/2 * t = t/2 by ring]
    change _ = A.raw (spin (t/2)*y, rightCable.outer ((spin (t/2)*y)^2 / spin t) s)
    rw [u]

end CableTube

def Right (Z : SeamCoordinates W) : Bool → Type
  | true => ProductChart Z true
  | false => CableTube Z

variable {k : Bool}

def rightTorusChart : (A : Right Z k) → TorusChart Z (rightModel k) :=
  match k with
  | true => ProductChart.toTorusChart
  | false => CableTube.toTorusChart

def rightPageFlow : Right Z k → PageFlow Z (rightModel k) :=
  match k with
  | true => ProductChart.pageFlow
  | false => CableTube.pageFlow

/-- Two-piece raw atlas. -/
structure PairedCharts (k : Bool) (Z : SeamCoordinates W) where
  left : ProductChart Z false
  right : Right Z k

def PairedCharts.torusChart (A : PairedCharts k Z) : (b : Bool) → TorusChart Z (part k b)
  | false => A.left.toTorusChart
  | true => rightTorusChart A.right

def PairedCharts.pageFlow (A : PairedCharts k Z) : (b : Bool) → PageFlow Z (part k b)
  | false => A.left.pageFlow
  | true => rightPageFlow A.right

end PageFibration

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

open PuncturedDisk
variable {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W}

/-- B orbit chart with cable rules. -/
structure CableChart (Z : SeamCoordinates W) extends TorusChart Z rightCable where
  x_smoothAt : ∀ w ∈ Z.domain, SmoothAt W.toOpenManifold smoothCircle Z.angle w
  turn : ∀ y {z}, z ∈ rightCable.disk →
    Z.angle (raw (y, z)) = y^2 * Z.angle (raw (1, z))
  vertical : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ rightCable.disk → Z.angle (raw (1, z)) = (unitDirection z)⁻¹
  constant : ∃ c, ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ rightCable.disk → Z.angle (raw (1, z)) = c
  tube : Circle × ℂ → W.X
  axis_pos : ∀ a, Manifold.Orientation.PreservesOrientationAt orbit W.orientation tube (a, 0)
  axis_mem : ∀ a, tube (a, 0) ∈ Z.domain
  axis_h : ∀ a, Z.height (tube (a, 0)) = heightOfRadius true 0
  axis_x : ∀ a, Z.angle (tube (a, 0)) = a

  axis_free : ∀ a b {z}, z ∈ rightCable.disk → tube (a, 0) ≠ raw (b, z)
  reach : ∀ w ∈ Z.domain, rightCable.orientHeight (Z.height w) ≤ 0 →
    (∃ a z, z ∈ rightCable.disk ∧ raw (a, z) = w) ∨ tube (Z.angle w, 0) = w
  axis_near : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ rightCable.disk → ∀ y,
    tube (Z.angle (raw (y, z)), polarPoint y (Real.sqrt ‖z‖)) = raw (y, z)

namespace CableChart
variable (p : CableChart Z) {s : ℝ} {z : ℂ}

lemma x_seamChart (y) (hs : s ∈ seamInterval) :
    Z.angle (p.raw (1, rightCable.outer y s)) = y⁻¹ := by
  have e := p.seamChart (y⁻¹, 1) hs
  change p.raw (1, rightCable.outer (1^2/y⁻¹) s) = _ at e
  rw [one_pow, one_div, inv_inv] at e
  rw [e]
  exact Z.seamChart_x _ hs

open Classical in
private def ratio (z : ℂ) :=
  if z ∈ rightCable.disk then (Z.angle (p.raw (1, z)) * unitDirection z)⁻¹
  else if z = 1 then p.constant.choose⁻¹
  else 1

private lemma ratio_val (hz : z ∈ rightCable.disk) :
    p.ratio z = (Z.angle (p.raw (1, z)) * unitDirection z)⁻¹ := ite_eq_left hz

private lemma ratio_smoothAt (hz : z ∈ rightCable.disk) :
    SmoothAt ComplexPlane smoothCircle p.ratio z := by
  have f := smoothAt_of_preservesOrientation (p.pos 1 hz)
  have q : SmoothAt ComplexPlane W.toOpenManifold (fun z => p.raw (1, z)) z :=
    ((smoothAt_const (B := smoothCircle) 1).pair smoothAt_id).postSmoothAt f
  have r := q.postSmoothAt (p.x_smoothAt _ (p.mem _ hz))
  refine ((r.mulCirc (smoothAt_unitDirection hz.2.1)).invCirc).congr ?_
  filter_upwards [rightCable.disk_open.mem_nhds hz] with z hz
  exact (p.ratio_val hz).symm

private lemma ratio_seamChart (y) (hs : s ∈ seamInterval) :
    p.ratio (rightCable.outer y s) = 1 := by
  rw [p.ratio_val (rightCable.outer_mem y hs), p.x_seamChart y hs,
    rightCable.unitDirection_outer y (wide_of hs), inv_mul_cancel, inv_one]

private lemma ratio_eq_one_of_height_lt (hz : rightCable.height z < 6) : p.ratio z = 1 := by
  by_cases h : z ∈ rightCable.disk
  · have m : rightCable.height z ∈ seamInterval := ⟨neg_lt_neg_iff.mp (rightCable.h_edge h), hz⟩
    exact (rightCable.outer_reach (wide_of m) rfl) ▸ p.ratio_seamChart (unitDirection z) m
  rw [ratio, ite_eq_right h, ite_eq_right]
  rintro rfl
  norm_num [PuncturedDisk.height, altitude, heightOfRadius, side, show rightCable ≠ leftProduct by decide] at hz

private lemma ratio_near : ∀ᶠ z in 𝓝 (0 : ℂ), p.ratio z = 1 := by
  filter_upwards [p.vertical, eventually_ne_nhds (zero_ne_one' ℂ)] with z h n
  unfold ratio
  split
  · rw [h ‹_›, inv_mul_cancel, inv_one]
  · rfl

private lemma ratio_continuous : Continuous p.ratio := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : rightCable.height z < 6
  · refine (continuousAt_const (y := (1 : Circle))).congr ?_
    filter_upwards [rightCable.h_continuous.continuousAt.eventually (eventually_lt_nhds hz)]
      with z hz using (p.ratio_eq_one_of_height_lt hz).symm
  have n : ‖z‖ < rightCable.radius := by
    rw [← rad_edge, rightCable.lt_rad rightCable.edge_wide (norm_nonneg _)]
    change -rightCable.height z < -lo
    unfold lo; linarith
  by_cases nz : z = 0
  · subst z
    exact continuousAt_const.congr (EventuallyEq.symm p.ratio_near)
  by_cases o : z = 1
  · subst z
    have g : ContinuousAt (fun z => (p.constant.choose * unitDirection z)⁻¹) 1 :=
      (continuousAt_const.mul (unitDirection_continuousAt nz)).inv
    refine g.congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually (eventually_lt_nhds n),
      eventually_ne_nhds nz, p.constant.choose_spec] with z h n e
    by_cases hz : z = 1
    · subst z
      rw [show unitDirection 1 = 1 from unitDirection_circle 1, mul_one,
        ratio, ite_eq_right (fun h => h.2.2 rfl), ite_eq_left rfl]
    rw [p.ratio_val ⟨h, n, hz⟩, e ⟨h, n, hz⟩]
  exact (p.ratio_smoothAt ⟨n, nz, o⟩).continuous

private lemma root_lift :
    ∃ a, (∀ z, spin (a z) = p.ratio z) ∧ Continuous a ∧
      ∀ y {s}, s ∈ seamInterval → a (rightCable.outer y s) = 0 := by
  obtain ⟨a, u, e⟩ := PageFibration.spin_lift p.ratio_continuous
  let N := Circle × seamInterval
  have : PreconnectedSpace seamInterval := Subtype.preconnectedSpace isPreconnected_Ioo
  let f (q : N) := rightCable.outer q.1 q.2
  have cf : Continuous f := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y, s⟩
    have h :=
      smoothAt_of_preservesOrientation (rightCable.outer_pos y (rightCable.out_wide (wide_of s.2)))
    have g : ContinuousAt (fun q : N => (q.1, rightCable.orientHeight q.2)) (y, s) :=
      (continuous_fst.prodMk (continuous_snd.subtype_val.neg)).continuousAt
    have c :=
      h.continuous.comp (f := fun q : N => (q.1, rightCable.orientHeight q.2)) (x := (y, s)) g
    exact c.congr (Eventually.of_forall fun q => congrArg (rightCable.outer q.1)
        (rightCable.out_out _))
  have E (q : N) : spin ((a ∘ f) q) = 1 := by
    change (spin ∘ a) _ = _
    rw [← e]; exact p.ratio_seamChart _ q.2.2
  let r : N := (1, ⟨0, seamInterval_zero⟩)
  refine ⟨fun z => a z - a (f r), ?_, u.sub continuous_const, ?_⟩
  · intro z
    rw [PageFibration.spin_sub, show spin (a (f r)) = 1 from E r, div_one, e]; rfl
  · exact fun y _ hs => sub_eq_zero.mpr (spin_const (u.comp cf) E (y, ⟨_, hs⟩) r)

private lemma seed_exists :
    ∃ seed : ℂ → Circle,
      (∀ z ∈ rightCable.disk, SmoothAt ComplexPlane smoothCircle seed z) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), seed z = seed 0) ∧
      (∀ y {s}, s ∈ seamInterval → seed (rightCable.outer y s) = 1) ∧
      (∀ y {z}, z ∈ rightCable.disk →
        Z.angle (p.raw (y,z)) = y^2 / (seed z ^ 2 * unitDirection z)) := by
  obtain ⟨a, e, u, n⟩ := p.root_lift
  refine ⟨fun z => spin (a z / 2), ?_, ?_, ?_, ?_⟩
  · intro z hz
    have c : SmoothAt ComplexPlane smoothCircle (spin ∘ a) z :=
      (p.ratio_smoothAt hz).congr (Eventually.of_forall (fun z => (e z).symm))
    have g := spin_here (a z)
    have k : SmoothAt ComplexPlane R a z :=
      (c.postSmoothAt g.localDiffeoAt_inv.smoothAt).congr (g.left.comp_tendsto u.continuousAt)
    exact (k.post (fun t : ℝ => t/2) (by fun_prop) _).wrap
  · have g := spin_here (a 0)
    filter_upwards [u.continuousAt.eventually g.left, p.ratio_near] with z f h
    have l := g.left.eq_of_nhds
    have w : spin (a z) = spin (a 0) := by
      rw [e, e, h, p.ratio_near.self_of_nhds]
    rw [show a z = a 0 from f.symm.trans ((congrArg _ w).trans l)]
  · intro y s hs
    dsimp only; rw [n y hs, zero_div, PageFibration.spin_zero]
  · intro y z hz
    rw [p.turn y hz, half_spin_sq, e, p.ratio_val hz]
    rw [mul_inv, mul_assoc _ (unitDirection z)⁻¹ (unitDirection z), inv_mul_cancel, mul_one,
        div_inv_eq_mul]

def cableTube : CableTube Z :=
  { p with
    squareRootPhase := p.seed_exists.choose
    squareRootPhase_smoothAt := fun hz => p.seed_exists.choose_spec.1 _ hz
    squareRootPhase_const := p.seed_exists.choose_spec.2.1
    squareRootPhase_seamChart := p.seed_exists.choose_spec.2.2.1
    squareRootPhase_sq := p.seed_exists.choose_spec.2.2.2 }

end CableChart
end PageFibration

end

end OAI.Geometry.ExoticSphere

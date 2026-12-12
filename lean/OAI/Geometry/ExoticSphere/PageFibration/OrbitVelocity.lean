import OAI.Geometry.ExoticSphere.PageFibration.PageSections

/-!
Derivatives of the orbit coordinates control lifts of normal vectors from the section to the total
space.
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
variable {k : Bool} {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W}

/-- A jet via path. -/
structure VelocityAt {n : ℕ} (A : OpenManifold n) (f : ℝ → A.X) (x : A.X) (v : ModelSpace A) :
    Prop where
  smoothAt : SmoothAt R A f 0
  origin : f 0 = x
  velocity : derivAt R A f 0 (1 : ℝ) = v

namespace VelocityAt
variable {m n : ℕ} {A : OpenManifold m} {C : OpenManifold n} {f : ℝ → A.X} {x : A.X}
  {v : ModelSpace A}

lemma velocity_eq {y} {u} (h : VelocityAt A f x v) (g : VelocityAt A f y u) : v = u :=
  h.velocity.symm.trans g.velocity

lemma pair (h : VelocityAt A f x v) {g y w} (j : VelocityAt C g y w) :
    VelocityAt (A.prod C) (fun t => (f t, g t)) (x, y) (v, w) :=
  ⟨h.smoothAt.pair j.smoothAt, Prod.ext h.origin j.origin, by
    erw [h.smoothAt.d_pair j.smoothAt]
    exact Prod.ext h.velocity j.velocity⟩

lemma post (h : VelocityAt A f x v) {g} (s : SmoothAt A C g x) :
    VelocityAt C (g ∘ f) (g x) (derivAt A C g x v) := by
  rw [← h.origin] at s ⊢
  exact ⟨s.comp h.smoothAt,
      rfl, by rw [s.d_comp h.smoothAt, ContinuousLinearMap.comp_apply, h.velocity]⟩

lemma still (A : OpenManifold m) (x : A.X) : VelocityAt A (fun _ => x) x 0 :=
  ⟨smoothAt_const x, rfl, by erw [d_const]; rfl⟩

lemma germ (h : VelocityAt A f x v) {g} (e : f =ᶠ[𝓝 0] g) : VelocityAt A g x v :=
  ⟨h.smoothAt.congr e, e.symm.eq_of_nhds.trans h.origin,
   by rw [← d_congr e]; exact h.velocity⟩

lemma time : VelocityAt R id 0 (1 : ℝ) :=
  ⟨smoothAt_id, rfl, by erw [d_id]; rfl⟩

lemma line (v : ℝ) : VelocityAt R (fun t => v*t) 0 v :=
  ⟨smoothAt_of_global (by exact ContDiff.contMDiff (by fun_prop)) _, mul_zero v,
    by erw [d_self]
       change fderiv ℝ (fun t => v*t) 0 1 = v
       rw [fderiv_eq_smul_deriv]; simp⟩

lemma rotate (x : Circle) : VelocityAt smoothCircle (fun t => x * spin t) x (angularVelocity x) :=
  ⟨(smoothAt_const (B := smoothCircle) x).mulCirc
      (smoothAt_spin _), by simp [PageFibration.spin_zero], rfl⟩

lemma angleChange (x : Circle) (v : ℝ) :
    VelocityAt smoothCircle (fun t => x * spin (v*t)) x (v • angularVelocity x) := by
  have h := (line v).post (rotate x).smoothAt
  rw [(rotate x).origin,
      show derivAt R smoothCircle _ _ v = v • angularVelocity x by
        rw [← (rotate x).velocity, ← map_smul, smul_eq_mul, mul_one]] at h
  exact h

lemma sweep' (x : Circle) (v : ℝ) :
    VelocityAt smoothCircle (fun t => spin (v*t) * x) x (v • angularVelocity x) :=
  (angleChange x v).germ (Eventually.of_forall fun _ => mul_comm ..)

end VelocityAt

abbrev ambientCylinder := smoothCircle.prod ComplexPlane

abbrev torusCylinder := (smoothCircle.prod smoothCircle).prod R

variable {r : PuncturedDisk} {s : ℝ} {z : ℂ}

def fiber (p : Circle × ℂ) : ModelSpace ambientCylinder := (angularVelocity p.1, 0)

namespace PuncturedDisk

def coverDegree : PuncturedDisk → ℝ | rightCable => 2 | _ => 1

lemma coverDegree_bounds (r : PuncturedDisk) : r.coverDegree ∈ Icc (1 : ℝ) 2 := by
  cases r <;> norm_num [coverDegree]

lemma coverDegree_Q (k : Bool) : twist k * (rightModel k).coverDegree = 1 := by
  cases k <;> norm_num [twist, rightModel, coverDegree]

def pace (r : PuncturedDisk) : ℝ := if r.side then 1 else 0

def torusVelocity (r : PuncturedDisk) (p : torusCylinder.X) : ModelSpace torusCylinder :=
  ((r.coverDegree • angularVelocity p.1.1, r.pace • angularVelocity p.1.2), 0)

/-- Ordinary and squared readings of the regular orbit. -/
def baseMap (r : PuncturedDisk) (z : ℂ) := if r = rightCable then z^2 else z

def regular (r : PuncturedDisk) : Set ℂ := {z | z ∈ twicePuncturedDisk ∧ (r = rightCable → z ≠ 0)}

lemma baseMap_disk (hz : z ∈ r.regular) : r.baseMap z ∈ r.disk := by
  cases r
  · exact hz.1
  · exact hz.1
  · exact square_disk.mpr ⟨hz.1, hz.2 rfl⟩

lemma baseMap_localDiffeoAt (hz : z ∈ r.regular) :
    Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane r.baseMap z := by
  cases r
  · exact localDiffeoAt_id
  · exact localDiffeoAt_id
  · exact (square_pos (hz.2 rfl)).regular

lemma torusVelocity_outerChart (r : PuncturedDisk) (a : Circle × Circle) (s t : ℝ) :
    let p := r.outerChart (a, s)
    r.outerChart ((a.1 * spin (r.coverDegree*t), a.2 * spin (r.pace*t)), s) =
    (p.1 * spin t, p.2) := by
  cases r <;> simp [outerChart, angleMap, pace, coverDegree, side, PageFibration.spin_zero]
  rw [two_mul, PageFibration.spin_add, (mul_pow _ _ 2), ← sq]
  simp

end PuncturedDisk

def TorusChart.normalVector (m : TorusChart Z r) (p : Circle × ℂ) : ModelSpace W.toOpenManifold :=
  derivAt ambientCylinder W.toOpenManifold m.raw p (fiber p)

lemma TorusChart.velocityAt (m : TorusChart Z r) (x) (hz : z ∈ r.disk) :
    VelocityAt W.toOpenManifold (fun t => m.raw (x*spin t, z)) (m.raw (x, z))
      (m.normalVector (x, z)) :=
  ((VelocityAt.rotate x).pair (VelocityAt.still ComplexPlane z)).post
    (smoothAt_of_preservesOrientation (m.pos _ hz))

lemma TorusChart.normalVector_seamChart (m : TorusChart Z r) (a) (hs : s ∈ seamInterval) :
    m.normalVector (r.outerChart (a, s)) = derivAt torusCylinder W.toOpenManifold Z.seamChart (a, s)
      (r.torusVelocity (a, s)) := by
  apply (m.velocityAt _ (r.outerChart_mem a hs)).velocity_eq (y := Z.seamChart (a, s))
  refine ((((VelocityAt.angleChange a.1 r.coverDegree).pair
          (VelocityAt.angleChange a.2 r.pace)).pair (VelocityAt.still R s)).post
    (smoothAt_of_preservesOrientation (Z.seamChart_pos a hs))).germ ?_
  exact Eventually.of_forall fun t =>
    (m.seamChart _ hs).symm.trans (congrArg _ (r.torusVelocity_outerChart a s t))

namespace SectionCharts
variable (S : SectionCharts Z k)

def sectionNormal (a : Cutoff) (p : ℂ) : ModelSpace W.toOpenManifold :=
  derivAt (ComplexPlane.prod R) W.toOpenManifold (S.gluedFlow a) (p, 0) (0, (1 : ℝ))

lemma velocityAt {p} (a) (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) :
    VelocityAt W.toOpenManifold (fun t => S.gluedFlow a (p, t)) (S.mark.f (0, p))
      (S.sectionNormal a p) := by
  rw [← S.gluedFlow_zero a hp]
  exact ((VelocityAt.still ComplexPlane p).pair VelocityAt.time).post
    (smoothAt_of_preservesOrientation (S.gluedFlow_pos a hp _))

lemma mark_seamChart (y) (hs : s ∈ Icc (-4 : ℝ) 4) :
    S.mark.f (0, S.M.centralAnnulus (y, s)) = Z.seamChart ((1, y), s) := by
  rw [← S.gluedFlow_zero standard (S.M.centralAnnulus_mem _ hs),
      S.gluedFlow_seamChart standard _ hs]
  simp [Cutoff.angularFlow, PageFibration.spin_zero]

lemma sectionNormal_seamChart (a y) (hs : s ∈ Icc (-4 : ℝ) 4) :
    S.sectionNormal a (S.M.centralAnnulus (y, s)) =
    derivAt torusCylinder W.toOpenManifold Z.seamChart ((1, y), s)
      ((a.rate s • angularVelocity 1, a.rotationRate k s • angularVelocity y), 0) := by
  apply (S.velocityAt a (S.M.centralAnnulus_mem y hs)).velocity_eq (y := Z.seamChart ((1, y), s))
  refine ((((VelocityAt.sweep' 1 (a.rate s)).pair
    (VelocityAt.sweep' y (a.rotationRate k s))).pair (VelocityAt.still R s)).post
      (smoothAt_of_preservesOrientation (Z.seamChart_pos _ (seamInterval_of hs)))).germ ?_
  refine Eventually.of_forall fun t => ?_
  simp [S.gluedFlow_seamChart a _ hs, Cutoff.angularFlow]

end SectionCharts

namespace PairedCharts
variable (A : PairedCharts k Z) (D : PageSection Z)
variable {b : Bool}

def fiberPhase (b : Bool) : ℂ → Circle :=
  match b with
  | false => fun _ => 1
  | true =>
    (show (k : Bool) → Right Z k → ℂ → Circle from
      fun
      | true => fun _ _ => 1
      | false => CableTube.cablePhase) k A.right

def liftPoint (b : Bool) (z : ℂ) : Circle × ℂ :=
  (A.fiberPhase b z, (part k b).baseMap z)

lemma lift_smoothAt (hz : z ∈ (part k b).regular) :
    SmoothAt ComplexPlane ambientCylinder (A.liftPoint b) z := by
  have h : SmoothAt ComplexPlane smoothCircle (A.fiberPhase b) z := by
    cases b
    · exact smoothAt_const (B := smoothCircle) 1
    cases k
    · exact CableTube.cablePhase_smoothAt A.right hz.1 (hz.2 rfl)
    · exact smoothAt_const (B := smoothCircle) 1
  exact h.pair (baseMap_localDiffeoAt hz).smoothAt

lemma lift_flow (hz : z ∈ (part k b).regular) (t : ℝ) :
    (A.torusChart b).raw ((A.fiberPhase b z)*spin t, (part k b).baseMap z) =
      (A.pageFlow b).flow (z, (part k b).coverDegree*t) := by
  cases b
  · change (A.left.raw (1*_, _)) = A.left.raw (spin (1*t), _)
    rw [one_mul, one_mul]; rfl
  cases k
  · change (CableTube.toTorusChart A.right).raw (_, _) = CableTube.cableFlow A.right (z, 2*t)
    rw [CableTube.flow_raw A.right (hz.2 rfl), CableTube.flowAngle,
      show 2*t/2 = t by ring]
    rfl
  · change (ProductChart.toTorusChart A.right).raw (1*_, _) =
      (ProductChart.toTorusChart A.right).raw (spin (1*t), _)
    rw [one_mul, one_mul]; rfl

lemma lift_mark (hz : z ∈ (part k b).regular) :
    (A.torusChart b).raw (A.liftPoint b z) =
      D.f (0, (A.sectionCharts D).M.map b z) := by
  have h := A.lift_flow hz 0
  rw [PageFibration.spin_zero, mul_one, mul_zero] at h
  exact h.trans ((A.sectionCharts D).matchAt b hz.1)

lemma lift_sectionNormal (a : Cutoff) (ha : a.c = (rightModel k).coverDegree)
    (hz : z ∈ (part k b).regular)
    (e : a.q (heightOfRadius b ‖z‖) = (part k b).pace) :
    (A.torusChart b).normalVector (A.liftPoint b z) =
      (A.sectionCharts D).sectionNormal a ((A.sectionCharts D).M.map b z) := by
  have v := (A.sectionCharts D).velocityAt a ((A.sectionCharts D).M.sub b hz.1)
  refine ((A.torusChart b).velocityAt _ (baseMap_disk hz)).velocity_eq
    (v.germ (Eventually.of_forall fun t => ?_))
  dsimp only
  rw [A.lift_flow hz]
  cases b
  · rw [(A.sectionCharts D).gluedFlow_P a hz.1 e,
      show (part k false).coverDegree = 1 from rfl, one_mul]; rfl
  · rw [(A.sectionCharts D).gluedFlow_Q a hz.1 (by rw [e, pace, part_side]; rfl), ha]
    rfl

end PairedCharts

lemma tip_regular (k b) (y) (hs : s ∈ seamInterval) :
    annulusCoords b (y, s) ∈ (part k b).regular := by
  refine ⟨tip_mem b y hs, fun _ => ?_⟩
  cases b
  · exact polarPoint_ne y⁻¹ (leftProduct.rad_pos (wide_of hs))
  · exact polarPoint_ne _ (rightProduct.rad_pos (wide_of hs))

lemma PairedCharts.lift_tip (A : PairedCharts k Z) (b : Bool) (y) (hs : s ∈ seamInterval) :
    A.liftPoint b (annulusCoords b (y, s)) = (part k b).outerChart ((1, y), s) := by
  have f := A.lift_flow (tip_regular k b y hs) 0
  have g := (A.pageFlow b).seamChart y hs 0
  rw [part_side, PageFibration.spin_zero, mul_zero, PageFibration.spin_zero, one_mul] at g
  rw [PageFibration.spin_zero, mul_one, mul_zero, g] at f
  exact (A.torusChart b).inj (baseMap_disk (tip_regular k b y hs)) (outerChart_mem _ _ hs)
    (f.trans ((A.torusChart b).seamChart _ hs).symm)

end PageFibration

end

end OAI.Geometry.ExoticSphere

import OAI.Geometry.ExoticSphere.CableGluing
import OAI.Geometry.ExoticSphere.TorusHolonomy

/-!
The loop crossing the band in one description of the handle lies in the pants of the other. Its
holonomy conjugates the two boundary holonomies at the self-gluing.
-/

/-! ## The geometric self paths in the punctured-torus pages of the bars -/

namespace OAI.Geometry.ExoticSphere.BarHolonomy

open Set Function Metric unitInterval Filter _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Bars.Handle Bars
open Sum (inl inr)
open TorusHolonomy (boundaryInclusion)
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192
variable (b : Bool)

abbrev RightPants := CircleProduct.Space (pants true)

abbrev LeftPants := CircleProduct.Space (pants false)

abbrev Cylinder := Cylinder.Space smoothTorus

abbrev pantsBoundary :
    Collar (Manifold.TorusModel.Torus ⊕ Manifold.TorusModel.Torus)
      (CircleProduct.Space (pants b)) :=
  Handle.selfGluing.pairedCollar (attachingBody b)

abbrev cylinderBoundary : Collar (Manifold.TorusModel.Torus ⊕ Manifold.TorusModel.Torus) Cylinder :=
  insertedCylinder.collar

abbrev pantsMap : C(CircleProduct.Space (pants b), PageSpace) :=
  ⟨includePants b, (pants_closedEmbedding b).continuous⟩

abbrev bandMap : C(BarHolonomy.Cylinder, PageSpace) :=
  ⟨includeBand b, (band_closedEmbedding b).continuous⟩

lemma gluing :
    ((pantsBoundary b).span BarHolonomy.cylinderBoundary).IsPushout (pantsMap b) (bandMap b) := by
  refine pushout_of_quotient (D := (pantsBoundary b).span BarHolonomy.cylinderBoundary)
    (Handle.pageQuotient b).model ?_
  rintro (x|x); exact Or.inl ⟨rfl,rfl⟩; exact Or.inr ⟨rfl,rfl⟩

abbrev outerPort := TorusHolonomy.boundaryInclusion (attachingBody b) (parametrization 3) 0

abbrev leftPort :=
  (pantsBoundary b).boundaryMap.comp (sumInl (A := Manifold.TorusModel.Torus)
      (B := Manifold.TorusModel.Torus))

abbrev rightPort :=
  (pantsBoundary b).boundaryMap.comp (sumInr (A := Manifold.TorusModel.Torus)
      (B := Manifold.TorusModel.Torus))

abbrev outerTorus : C(Manifold.TorusModel.Torus, PageSpace) :=
  TorusHolonomy.boundaryInclusion page pageParametrization ()

lemma outer_eq (x : Manifold.TorusModel.Torus) : pantsMap b (outerPort b x) = outerTorus x := by
  change _ = ((TorusHolonomy.boundaryInclusion page _ _) x); erw [show outerPort b x = (attachingBody b).collar.boundary (Handle.selfGluing.free (pageParametrization.chart () x)) from congrArg (attachingBody b).collar.boundary (selfGluing_free x).symm]
  exact Handle.free_collar b 0 x

lemma left_eq (x : Manifold.TorusModel.Torus) :
    pantsMap b (leftPort b x) = bandMap b (x, ClosedBand.left 0) :=
  (BarHolonomy.gluing b).commutes (inl x)

lemma right_eq (x : Manifold.TorusModel.Torus) :
    pantsMap b (rightPort b x) = bandMap b (x, ClosedBand.right 0) :=
  (BarHolonomy.gluing b).commutes (inr x)

lemma leftPort_eq (x : Manifold.TorusModel.Torus) :
    leftPort b x = TorusHolonomy.boundaryInclusion (attachingBody b) (parametrization 3) 1 x :=
  congrArg (attachingBody b).collar.boundary (selfGluing_p x)

lemma rightPort_eq (x : Manifold.TorusModel.Torus) :
    rightPort b x = TorusHolonomy.boundaryInclusion (attachingBody b) (parametrization 3) 2
      (TorusMatrix.invertSecond.act x) := by
  have k : TorusMatrix.invertSecond.act x=(x.1,x.2⁻¹) := by simp [TorusMatrix.invertSecond,TorusMatrix.act]
  rw [k]; exact congrArg (attachingBody b).collar.boundary (selfGluing_q x)

def punctureAngle : Circle := Circle.exp (1/4)

def crossingPoint : OAI.Geometry.Manifold.TorusModel.Torus := (1, punctureAngle⁻¹)

private lemma angle_mem : 1/4 ∈ Icc (-limit) limit := mem_angleRange (by norm_num)

private lemma re_bound (x : ℂ) (h : x∈unitDiskInterior) : |(scaleQuarter x).re|<1/4 := lt_of_le_of_lt
  (Complex.abs_re_le_norm _) (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/4 : ℝ))]; linarith only [show ‖x‖ < 1 from mem_openDisk.mp h])

lemma section_mem (u : Circle) : (punctureAngle, u) ∈ Surface := (mem_surface _).2 (by
  rintro ⟨x, H, E⟩; have k := re_bound x.val H; have e : Circle.exp (scaleQuarter x.val).re = punctureAngle := congrArg Prod.fst E
  have g : (scaleQuarter x.val).re=1/4 := by rw [← arg_exp (mem_angleRange (le_trans k.le (by norm_num : (1/4:ℝ) ≤ 1))),e]; exact arg_exp angle_mem
  exact (abs_lt.mp k).2.ne g)

def transverseCircle : C(Circle, PageSpace) :=
  ⟨fun u => (1, ⟨(punctureAngle, u), section_mem u⟩), continuous_const.prodMk
      ((continuous_const.prodMk continuous_id).subtype_mk _)⟩

lemma transverseCircle_one : transverseCircle 1 = outerTorus 1 := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change (punctureAngle, 1) = torusExp (scaleQuarter (Lattice.CollarWidth.diskWidth.annulusChart
        _).val)
  erw [Lattice.CollarWidth.diskWidth.annulusChart_zero (1 : Circle)]; change (punctureAngle, 1) = torusExp (scaleQuarter 1); unfold torusExp
  exact Prod.ext (congrArg Circle.exp (by simp [scaleQuarter] : _ = (scaleQuarter 1).re))
    (by simp [scaleQuarter])

lemma includeBand_apply (x : Manifold.TorusModel.Torus) (v : ClosedBand) :
    pageInclusion (includeBand true (x, v)) = (x.1, (x.2⁻¹, complementaryArc v)) :=
  Prod.ext rfl (directionEquiv_true ..)

lemma transverseCircle_arc (v : ClosedBand) :
    transverseCircle (complementaryArc v) = bandMap true (crossingPoint, v) := by
  apply pageInclusion_injective; erw [show pageInclusion _ = _ from includeBand_apply crossingPoint v]; change _ = (1, ( (punctureAngle⁻¹)⁻¹, _)); rw [inv_inv]; rfl

lemma mem_range_pants (x : PageSpace) :
    x ∈ range (pantsMap b) ↔ InPrincipalArc ((directionEquiv b).symm x.2.val).1 := by
  rw [← Handle.mem_range_pants]; constructor
  · rintro ⟨p, rfl⟩; exact mem_range_self _
  rintro ⟨v, h⟩; exact ⟨(x.1, v), Prod.ext rfl h⟩

lemma mem_range_left (v : Circle) : transverseCircle v ∈ range (pantsMap false) := by
  erw [BarHolonomy.mem_range_pants, show (directionEquiv false).symm _ =
      (punctureAngle, v) from ((directionEquiv false).symm_apply_eq).2
      (directionEquiv_false _).symm]
  exact exp_mem_principal _ angle_mem

lemma mem_range_right (v : Circle) (h : InPrincipalArc v) :
    transverseCircle v ∈ range (pantsMap true) := by
  rw [BarHolonomy.mem_range_pants]; erw [show (directionEquiv true).symm _ = (v, punctureAngle⁻¹) from ((directionEquiv true).symm_apply_eq).2 (by change (punctureAngle, v) = directionEquiv true (v, punctureAngle⁻¹); rw [directionEquiv_true, inv_inv])]
  exact h

abbrev leftBase := outerPort false 1

abbrev rightBase := outerPort true 1

abbrev pageBase := outerTorus 1

lemma map_base : pantsMap b (outerPort b 1) = pageBase := outer_eq b _

def crossBand : PathClass (crossingPoint, ClosedBand.left 0) (crossingPoint, ClosedBand.right 0) :=
  ((curveClass ExteriorFundamentalGroup.traverse).cast ExteriorFundamentalGroup.traverse_zero.symm
      ExteriorFundamentalGroup.traverse_one.symm).map (rightSlice crossingPoint)

def liftArc {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {x y : X}
    (r : C(X, M)) (R : IsEmbedding r) (u : Curve M) (h : ∀ t, u t ∈ range r) (hx : u 0 = r x)
      (hy : u 1 = r y) : PathClass x y := by
  let v := liftsInto R u h
  refine (curveClass v).cast ?_ ?_
  · exact R.injective (hx.symm.trans (of_liftsInto R u h 0).symm)
  exact R.injective (hy.symm.trans (of_liftsInto R u h 1).symm)

lemma lift_eval {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {G : Type*} [Group G]
    (T : AlgebraicTopology.GroupoidVanKampen.Transport M G)
    {r : C(X, M)} (R : IsEmbedding r) (u : Curve M) {x y : X} (h : ∀ t, u t ∈ range r)
      (hx : u 0 = r x) (hy : u 1 = r y) :
    (T.pull r).eval (liftArc r R u h hx hy) = T.read u := by
  rw [liftArc, eval_cast, eval_curveClass]; change T.read _ = T.read _; exact congrArg T.read (ContinuousMap.ext fun t => of_liftsInto R u h t)

namespace CrossingLoop

abbrev AngleRange := Icc (-limit) limit

def low : AngleRange := ⟨-limit, ⟨le_rfl, by linarith only [limit_pos]⟩⟩

def high : AngleRange := ⟨limit, ⟨by linarith only [limit_pos], le_rfl⟩⟩

def zero : AngleRange := ⟨0, by constructor <;> linarith only [limit_pos]⟩

def anglePath (s : AngleRange) : Curve PageSpace :=
  transverseCircle.comp ⟨fun t => Circle.exp (Icc.convexComb zero s t).val, by fun_prop⟩

lemma anglePath_zero (s : AngleRange) : anglePath s 0 = pageBase := by
  change transverseCircle (Circle.exp _) = _; rw [Icc.convexComb_zero, show zero.val = (0 : ℝ) from rfl, Circle.exp_zero]; exact transverseCircle_one

lemma anglePath_one (s : AngleRange) : anglePath s 1 = transverseCircle (Circle.exp s) := by
  change transverseCircle (Circle.exp _) = _; rw [Icc.convexComb_one]

lemma low_endpoint : anglePath low 1 = pantsMap true (leftPort true crossingPoint) := by
  rw [left_eq, ← transverseCircle_arc, anglePath_one, arc_left]; rfl

lemma high_endpoint : anglePath high 1 = pantsMap true (rightPort true crossingPoint) := by
  rw [right_eq, ← transverseCircle_arc, anglePath_one, arc_right]; rfl

lemma anglePath_mem (s : AngleRange) (t : I) : anglePath s t ∈ range (pantsMap b) := by
  cases b; exact mem_range_left _; exact mem_range_right _ (exp_mem_principal _ (Icc.convexComb zero s t).2)

abbrev p := leftPort true crossingPoint

abbrev q := rightPort true crossingPoint

def toLeft : PathClass rightBase p :=
  liftArc (pantsMap true) (pants_closedEmbedding true).isEmbedding (anglePath low)
    (anglePath_mem _ _) ((anglePath_zero low).trans (map_base true).symm) low_endpoint

def toRight : PathClass rightBase q :=
  liftArc (pantsMap true) (pants_closedEmbedding true).isEmbedding (anglePath high)
    (anglePath_mem _ _) ((anglePath_zero high).trans (map_base true).symm) high_endpoint
-- Chosen L-presentation matching the section basepoint.

def liftCircle (u : Circle) : LeftPants := (mem_range_left u).choose

lemma map_lift (u : Circle) : pantsMap false (liftCircle u) = transverseCircle u :=
  (mem_range_left u).choose_spec

def liftLeft : PathClass leftBase (liftCircle (complementaryArc (ClosedBand.left 0))) :=
  liftArc (pantsMap false) (pants_closedEmbedding false).isEmbedding
    (anglePath low) (anglePath_mem _ _) ((anglePath_zero _).trans (map_base false).symm)
      (low_endpoint.trans ((left_eq true crossingPoint).trans
        ((transverseCircle_arc (ClosedBand.left 0)).symm.trans (map_lift _).symm)))

def liftRight : PathClass leftBase (liftCircle (complementaryArc (ClosedBand.right 0))) :=
  liftArc (pantsMap false) (pants_closedEmbedding false).isEmbedding
    (anglePath high) (anglePath_mem _ _) ((anglePath_zero _).trans (map_base false).symm)
      (high_endpoint.trans ((right_eq true crossingPoint).trans
        ((transverseCircle_arc (ClosedBand.right 0)).symm.trans (map_lift _).symm)))

def crossPath : Curve PageSpace :=
  transverseCircle.comp ((⟨complementaryArc, Handle.continuous_arc⟩ : C(↑ClosedBand, Circle)).comp
      ExteriorFundamentalGroup.traverse)

def liftCrossing :
    PathClass (liftCircle (complementaryArc (ClosedBand.left 0)))
      (liftCircle (complementaryArc (ClosedBand.right 0))) :=
  liftArc (pantsMap false) (pants_closedEmbedding false).isEmbedding
    crossPath (fun _ => mem_range_left _) (by simp only [crossPath, ContinuousMap.comp_apply, ExteriorFundamentalGroup.traverse_zero, map_lift]; rfl)
    (by simp only [crossPath, ContinuousMap.comp_apply, ExteriorFundamentalGroup.traverse_one, map_lift]; rfl)

variable {G : Type*} [Group G] (T : AlgebraicTopology.GroupoidVanKampen.Transport PageSpace G)

lemma eval_left :
    (T.pull (pantsMap true)).eval toLeft = (T.pull (pantsMap false)).eval liftLeft := by
  rw [toLeft, liftLeft, lift_eval, lift_eval]

lemma eval_right :
    (T.pull (pantsMap true)).eval toRight = (T.pull (pantsMap false)).eval liftRight := by
  rw [toRight, liftRight, lift_eval, lift_eval]

lemma eval_crossing :
    (T.pull (bandMap true)).eval crossBand = (T.pull (pantsMap false)).eval liftCrossing := by
  erw [liftCrossing, lift_eval, crossBand, ← pull_eval, eval_cast, eval_curveClass]; change T.read _ = T.read _
  exact congrArg T.read (ContinuousMap.ext fun t => (transverseCircle_arc
        (ExteriorFundamentalGroup.traverse t)).symm)

def loopClass : PathClass leftBase leftBase := liftLeft ◇> liftCrossing ◇> liftRight.symm

lemma eval_loopClass : (T.pull (pantsMap false)).eval CrossingLoop.loopClass =
    (T.pull (pantsMap true)).eval toLeft * (T.pull (bandMap true)).eval crossBand * ((T.pull (pantsMap true)).eval toRight)⁻¹ := by rw [eval_left, eval_right, eval_crossing,CrossingLoop.loopClass,eval_trans,eval_trans, eval_symm]

end CrossingLoop
end

end OAI.Geometry.ExoticSphere.BarHolonomy

/-! ## Use abelian opposite to get the self-match witness -/

namespace OAI.Geometry.ExoticSphere.BarHolonomy

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Bars Bars.Handle
open Sum (inl inr)
open TorusHolonomy hiding Slope torusLoop
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

variable {A G : Type*} [Group A] [Group G]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
/-- Image abelian at every point. -/
def IsAbelian (U : AlgebraicTopology.GroupoidVanKampen.Transport X G) :=
  ∀ (x : X) (p q : PathClass x x), Commute (U.eval p) (U.eval q)

namespace IsAbelian

lemma of_gauge {T U : AlgebraicTopology.GroupoidVanKampen.Transport X G} (h : IsAbelian U)
    (k : GaugeEquivalent T U) :
    IsAbelian T := by
  intro x p q
  have E (p : PathClass x x) : T.eval p = MulAut.conj (k.choose x) (U.eval p) :=
    k.choose_spec.eval p
  rw [E p, E q]; exact (h x p q).map _

lemma pullback {T : AlgebraicTopology.GroupoidVanKampen.Transport X G} (h : IsAbelian T) (f : C(Y, X)) :
    IsAbelian (T.pull f) := by
  intro x p q; rw [pull_eval, pull_eval]; apply h

lemma map {f : A →* G} [IsMulCommutative f.range] (T : AlgebraicTopology.GroupoidVanKampen.Transport X A) :
    IsAbelian (T.mapGroup f) := by
  intro x p q; rw [mapGroup_eval, mapGroup_eval]; exact setLike_mul_comm (show f (T.eval p) ∈ f.range from ⟨_, rfl⟩) ⟨_, rfl⟩

end IsAbelian

abbrev Slope := TorusHolonomy.Slope

namespace SelfGluing
open CrossingLoop SeamRelations
open MulAut (conj)

def leftLoop (w : BarHolonomy.Slope) : PathClass rightBase rightBase :=
  toLeft ◇> ((TorusHolonomy.loopClass crossingPoint w).map (leftPort true)) ◇> toLeft.symm

def rightLoop (w : BarHolonomy.Slope) : PathClass rightBase rightBase := by
  let D := toRight.cast rfl (rightPort_eq true crossingPoint).symm
  exact D ◇> ((TorusHolonomy.loopClass (TorusMatrix.invertSecond.act crossingPoint) w).map
      (TorusHolonomy.boundaryInclusion (attachingBody true) (parametrization 3) 2)) ◇> D.symm

def outerLoop (w : BarHolonomy.Slope) : PathClass rightBase rightBase :=
  (TorusHolonomy.loopClass 1 w).map (outerPort true)

variable (T : AlgebraicTopology.GroupoidVanKampen.Transport RightPants G)

def peripheral (x : Manifold.TorusModel.Torus) (i : Fin 3) :=
  TorusHolonomy.peripheral T (attachingBody true) (parametrization 3) i x

lemma eval_leftLoop (w : BarHolonomy.Slope) :
    T.eval (leftLoop w) = conj (T.eval toLeft) (SelfGluing.peripheral T crossingPoint 1 w) := by
  have e := pathClass_map_eq (leftPort_eq true) (TorusHolonomy.loopClass crossingPoint w)
  unfold leftLoop SelfGluing.peripheral; rw [eval_trans, eval_trans, eval_symm, peripheral_eq_eval]; erw [e, eval_cast]; rfl

lemma eval_rightLoop (w : BarHolonomy.Slope) :
    T.eval (rightLoop w) = conj (T.eval toRight) (SelfGluing.peripheral T
        (TorusMatrix.invertSecond.act crossingPoint) 2 w) := by
  dsimp only [rightLoop]; unfold SelfGluing.peripheral; rw [eval_trans, eval_trans, eval_symm, eval_cast, peripheral_eq_eval]; rfl

lemma eval_outerLoop (w : BarHolonomy.Slope) :
    T.eval (outerLoop w) = SelfGluing.peripheral T 1 0 w :=
  (peripheral_eq_eval ..).symm

lemma fiber_eq (w : ℤ) : T.eval (outerLoop (w, 0)) = T.eval (rightLoop (w, 0)) := by
  rw [eval_outerLoop, eval_rightLoop, SelfGluing.peripheral, SelfGluing.peripheral]; rw [fiber_peripheral, fiber_peripheral]; exact Eq.trans (TorusHolonomy.fiber_loop_conj T _
    (p := toRight.cast rfl (rightPort_eq true crossingPoint).symm)) (by rw [eval_cast])

variable (U : AlgebraicTopology.GroupoidVanKampen.Transport PageSpace G)

abbrev rightTransport := U.pull (pantsMap true)

abbrev leftTransport := U.pull (pantsMap false)

def conjugator := ((leftTransport U).eval CrossingLoop.loopClass)⁻¹
include U
lemma commutes_outer (h : IsAbelian (leftTransport U))
    (p : PathClass (1 : Manifold.TorusModel.Torus) 1) :
    Commute (conjugator U) ((rightTransport U).eval (p.map (outerPort true))) := by
  have e := ((h leftBase CrossingLoop.loopClass (p.map (outerPort false))).inv_left)
  suffices k : (rightTransport U).eval (p.map (outerPort true))=(leftTransport U).eval (p.map (outerPort false)) by rw [k]; exact e
  unfold rightTransport leftTransport; rw [pull_eval, pull_eval]
  rw [pathClass_two_paths_eq (g := outerPort false) (s := pantsMap false)
      (h := fun x => (outer_eq true x).trans (outer_eq false x).symm), eval_cast]

lemma eval_leftPort (w : BarHolonomy.Slope) :
    (rightTransport U).eval ((TorusHolonomy.loopClass crossingPoint w).map (leftPort true)) =
    holonomy ((U.pull (bandMap true)).pull (leftSlice (ClosedBand.left 0))) crossingPoint w := by
  unfold rightTransport; erw [pull_eval, pathClass_two_paths_eq (g := (leftSlice (ClosedBand.left 0) (A := Manifold.TorusModel.Torus))) (s := bandMap true) (h := left_eq true) (TorusHolonomy.loopClass crossingPoint w), eval_cast, holonomy]
  exact ( (pull_eval ..).trans (pull_eval ..) ).symm

lemma eval_rightPort (w : BarHolonomy.Slope) :
    holonomy ((U.pull (bandMap true)).pull (leftSlice (ClosedBand.right 0))) crossingPoint w =
    SelfGluing.peripheral (rightTransport U) (TorusMatrix.invertSecond.act crossingPoint) 2
      (transform TorusMatrix.invertSecond w) := by
  unfold SelfGluing.peripheral TorusHolonomy.peripheral; rw [← holonomy_transform, pull_comp, pull_comp]
  apply holonomy_congr
  erw [pull_comp]; apply U.pull_congr
  intro x; exact (right_eq true x).symm.trans (congrArg (pantsMap true) (rightPort_eq true x))

lemma conjugate_left (w : BarHolonomy.Slope) :
    conj (conjugator U) ((rightTransport U).eval (leftLoop w)) = (rightTransport U).eval
      (rightLoop (transform TorusMatrix.invertSecond w)) := by
  unfold leftLoop conjugator
  rw [eval_rightLoop, eval_trans, eval_trans, eval_symm, eval_leftPort, ←eval_rightPort,
      show (leftTransport U).eval CrossingLoop.loopClass = _ from eval_loopClass U]
  let D := U.pull (bandMap true)
  let v :=
    (curveClass ExteriorFundamentalGroup.traverse).cast ExteriorFundamentalGroup.traverse_zero.symm
      ExteriorFundamentalGroup.traverse_one.symm
  have F :
      holonomy (D.pull (leftSlice (ClosedBand.left 0))) crossingPoint w = conj (D.eval crossBand)
        (holonomy (D.pull (leftSlice (ClosedBand.right 0))) crossingPoint w) :=
    conjugate_along_right D (TorusHolonomy.loopClass crossingPoint w) v
  change conj (((rightTransport U).eval toLeft * D.eval crossBand *
        ((rightTransport U).eval toRight)⁻¹)⁻¹) _ = _
  rw [show holonomy ((U.pull (bandMap true)).pull (leftSlice (ClosedBand.left 0))) crossingPoint w =
      _ from F]
  unfold rightTransport; dsimp only [D]; simp only [MulAut.conj_apply]; group

variable (f : A →* G) (E : AlgebraicTopology.GroupoidVanKampen.Transport RightPants A) (k : ℕ)

lemma selfMatch (h : IsAbelian (leftTransport U)) (via : GaugeEquivalent (E.mapGroup f)
      (rightTransport U)) {V W D C : A} (S0 : ℤ)
    (e d c : BarHolonomy.Slope)
    (vert : Represents E (attachingBody true) (parametrization 3) 0 (S0, 0) V)
    (extL : Represents E (attachingBody true) (parametrization 3) 0 e W) (departs :
        Represents E (attachingBody true) (parametrization 3) 1 d D) (arrives :
        Represents E (attachingBody true) (parametrization 3) 2 c C)
    (map : transform TorusMatrix.invertSecond d = k • ((S0, 0) : BarHolonomy.Slope) - c) :
      SelfMatch f V W D C k := by
  have hd : IsConj D (E.eval (leftLoop d)) := by rw [eval_leftLoop]; exact (departs.at_point crossingPoint).trans (isConj_conj ..)
  have ha : IsConj C (E.eval (rightLoop c)) := by rw [eval_rightLoop]; exact (arrives.at_point _).trans (isConj_conj ..)
  obtain ⟨a, va⟩ := TorusHolonomy.isConj_iff.1 hd; obtain ⟨b, vb⟩ := TorusHolonomy.isConj_iff.1 ha
  let s : Slope := (S0, 0)
  have hv : IsConj V (E.eval (outerLoop s)) := eval_outerLoop E s ▸ vert
  have hw : IsConj W (E.eval (outerLoop e)) := eval_outerLoop E e ▸ extL
  obtain ⟨u, v⟩ := TorusHolonomy.isConj_iff.1 hv; obtain ⟨ux, x⟩ := TorusHolonomy.isConj_iff.1 hw
  let r := via.choose rightBase
  refine ⟨u, ux, a, b, conj r (conjugator U), ?_⟩
  have l (p : PathClass rightBase rightBase) : f (E.eval p) = conj r ((rightTransport U).eval p) :=
    (mapGroup_eval ..).symm.trans (via.choose_spec.eval _)
  rw [←va, ←vb, ←v, ←x, l, l, l, l];
  refine ⟨(commutes_outer U h _).map _, (commutes_outer U h _).map _, ?_⟩
  calc
    _ = conj r (conj (conjugator U) ((rightTransport U).eval (leftLoop d))) := by simp only [MulAut.conj_apply]; group
    _ = _ := ?_
  rw [conjugate_left, map, eval_rightLoop, eval_rightLoop, fiber_eq (rightTransport U) S0,
      eval_rightLoop]
  dsimp only [SelfGluing.peripheral, TorusHolonomy.peripheral]; rw [holonomy_sub, holonomy_nsmul]; simp only [map_pow, map_mul, map_inv]

end SelfGluing
end

end OAI.Geometry.ExoticSphere.BarHolonomy

/-! ## Handle normal generation -/

namespace OAI.Geometry.ExoticSphere.BarHolonomy

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Bars Bars.Handle
open Sum (inl inr)
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

variable {A G : Type*} [Group A] [Group G]
open CrossingLoop

lemma cylinder_surjective (x : Manifold.TorusModel.Torus) :
    SurjectiveOnLoops BarHolonomy.cylinderBoundary.boundaryMap (inl x) := by
  let b := surjectiveOnLoops_leftSlice (x := x) (y := ClosedBand.left 0)
  intro p; obtain ⟨q, e⟩ := b p
  refine ⟨q.map sumInl, ?_⟩; rw [← e]
  induction q using Path.Homotopic.Quotient.ind with | mk q => rfl

def cylinderRows : AttachmentComponents BarHolonomy.cylinderBoundary.boundaryMap Unit Bool := by
  let _ : PathConnectedSpace Cylinder :=
    inferInstanceAs (PathConnectedSpace (Manifold.TorusModel.Torus × ClosedBand))
  exact AttachmentComponents.dual _ crossingPoint crossingPoint

open OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing.Star SelfGluing

lemma trivial_of_pants (T : AlgebraicTopology.GroupoidVanKampen.Transport PageSpace G)
    (h : (leftTransport T).TrivialHolonomy) (k : (rightTransport T).TrivialHolonomy) :
    T.TrivialHolonomy := by
  let A := BarHolonomy.gluing true
  have R : TrivialHolonomy (T.pull A.j') := by
    let _ : PathConnectedSpace Cylinder :=
      inferInstanceAs (PathConnectedSpace (Manifold.TorusModel.Torus × ClosedBand))
    apply TrivialHolonomy.of_base (a := BarHolonomy.cylinderBoundary.boundaryMap (inl crossingPoint)); apply HolonomyLE.bot_iff.1; apply (cylinder_surjective crossingPoint).pull_holonomyLE_iff.1
    rw [← pull_seam_eq]
    exact (k.pull (pantsBoundary true).boundaryMap).bot _
  have e : edgeValue A cylinderRows rightBase T () true = 1 := by
    let p₁ := basedPaths rightBase (leftPort true crossingPoint); let p₂ := basedPaths rightBase (rightPort true crossingPoint)
    change (rightTransport T).eval p₁ * (T.pull A.j').eval (cylinderRows.connector () true) *
      ((rightTransport T).eval p₂)⁻¹ = _
    erw [k.eval_eq p₁ toLeft, k.eval_eq p₂ toRight, R.eval_eq (cylinderRows.connector () true) crossBand]; exact (eval_loopClass T).symm.trans (h.eval _)
  let _ : PathConnectedSpace PageSpace :=
    inferInstanceAs (PathConnectedSpace (Circle × Handle.puncturedTorus.complement))
  refine TrivialHolonomy.of_base (HolonomyLE.bot_iff.1 (holonomyLE A cylinderRows rightBase T ⊥
        (of_trivialHolonomy A cylinderRows rightBase T R) (k.bot _) ?_))
  rintro ⟨⟩ ⟨⟩ h'; exact (h' rfl).elim; exact e

end

end OAI.Geometry.ExoticSphere.BarHolonomy

/-! `Represents` inputs at the away port (after the smooth frame reordering). -/

namespace OAI.Geometry.ExoticSphere.BarHolonomy

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Bars Bars.Handle
  Bars.Pairing Bars.Transport
open Sum (inl inr)
open TorusHolonomy hiding Slope torusLoop
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open SelfGluing
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

variable {A G : Type*} [Group A] [Group G]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Base across cylinder height.

def endTransport (T : AlgebraicTopology.GroupoidVanKampen.Transport (X×ClosedBand) G) :=
  T.pull (leftSlice (ClosedBand.right 0))

lemma pullback_gauge (U : AlgebraicTopology.GroupoidVanKampen.Transport (X×ClosedBand) G) :
    GaugeEquivalent ((endTransport U).pull ContinuousMap.fst) U := by
  refine GaugeEquivalent.homotopic U (r := (leftSlice (ClosedBand.right 0)).comp ContinuousMap.fst)
    (s := ContinuousMap.id _) ?_
  exact ⟨⟨⟨fun p => (p.2.1, Icc.convexComb (ClosedBand.right 0) p.2.2 p.1), by fun_prop⟩,
        fun x => Prod.ext rfl (Icc.convexComb_zero ..), fun x => Prod.ext rfl
        (Icc.convexComb_one ..)⟩⟩

namespace Handle
variable {P : CollaredManifold X (CircleProduct.boundary 3)}
  {Q : CollaredManifold Y (CircleProduct.boundary 3)}
  {B D : Parametrization (CircleProduct.boundary 3) (Fin 3)}
variable {C : Matching (AttachingRegions.PortPair 3) HandleMatch Empty}
variable (F : HandleIdentification P Q B D C) (T : AlgebraicTopology.GroupoidVanKampen.Transport
    Handle.Cylinder G)

def boundaryTransport := T.pull F.corner.red.boundaryMap

lemma left_gauge :
    GaugeEquivalent (leftTransport (endTransport T)) (((boundaryTransport F T).pull sumInl).pull
        (homeoMap F.leftEquiv.homeomorph.symm)) := by
  let g := (F.corner.red.boundaryMap.comp sumInl).comp (homeoMap F.leftEquiv.homeomorph.symm)
  have e : ContinuousMap.fst.comp g = pantsMap false := ContinuousMap.ext fun x =>
      (congrArg Prod.fst (F.attach_left _)).trans (congrArg (includePants false) (F.leftEquiv.homeomorph.apply_symm_apply x)) -- Careful _. Need composition.
  unfold leftTransport; rw [←e]
  exact (pullback_gauge T).pull g
lemma right_gauge :
    GaugeEquivalent (rightTransport (endTransport T)) (((boundaryTransport F T).pull sumInr).pull
        (homeoMap F.rightEquiv.homeomorph.symm)) := by
  let g := (F.corner.red.boundaryMap.comp sumInr).comp (homeoMap F.rightEquiv.homeomorph.symm)
  have e : ContinuousMap.fst.comp g = pantsMap true := ContinuousMap.ext fun x =>
      (congrArg Prod.fst (F.attach_right _)).trans (congrArg (includePants true) (F.rightEquiv.homeomorph.apply_symm_apply x))
  unfold rightTransport; rw [←e]; exact (pullback_gauge T).pull g

lemma trivial_of_sides (h : ((boundaryTransport F T).pull sumInl).TrivialHolonomy)
    (k : ((boundaryTransport F T).pull sumInr).TrivialHolonomy) :
    T.TrivialHolonomy := by
  apply TrivialHolonomy.gaugeEquivalent (T := ((endTransport T).pull _)) _ (pullback_gauge T).symm
  exact (trivial_of_pants (endTransport T) ((h.pull _).gaugeEquivalent (left_gauge ..))
      ((k.pull _).gaugeEquivalent (right_gauge ..))).pull _

lemma trivial_of_boundary (h : (T.pull F.corner.red.boundaryMap).TrivialHolonomy) :
    T.TrivialHolonomy :=
  trivial_of_sides F T (h.pull sumInl) (h.pull sumInr)

structure PortRelations (Λ : ComponentMap (Fin 3) (Fin 3)) (p q r : Fin 3) (s : ℤ) (k : ℕ) :
    Prop where
  index_outer : Λ.index p = 0
  index_left : Λ.index q = 1
  index_right : Λ.index r = 2
  fiber_slope : transform (Λ.matrix p) firstAxis = (s, 0)
  section_slope : transform TorusMatrix.invertSecond (transform (Λ.matrix q) secondAxis) = k • ((s, 0) : BarHolonomy.Slope) - transform (Λ.matrix r) secondAxis

lemma relations03 : PortRelations assembly03.rightEquiv.componentMap 0 1 2 1 1 := by
  constructor <;> decide

lemma relations12 : PortRelations assembly12.rightEquiv.componentMap 2 0 1 (-1) 0 := by
  constructor <;> decide

lemma relations45 : PortRelations assembly45.rightEquiv.componentMap 1 0 2 (-1) 2 := by
  constructor <;> decide

variable {f : A→*G} {o : AlgebraicTopology.GroupoidVanKampen.Transport Y A}

lemma selfMatch {p q r : Fin 3} {s : ℤ} {k : ℕ} (u : GaugeEquivalent (o.mapGroup f)
      ((boundaryTransport F T).pull sumInr))
    (l : PortRelations F.rightEquiv.componentMap p q r s k)
      (h : IsAbelian ((boundaryTransport F T).pull sumInl)) {a b d e : A}
    (v : Represents o Q D p firstAxis a) (x : Represents o Q D p secondAxis b)
      (w : Represents o Q D q secondAxis d) (y : Represents o Q D r secondAxis e) :
      SeamRelations.SelfMatch f a b d e k := by
  have uR :
      GaugeEquivalent ((o.pull (homeoMap F.rightEquiv.homeomorph.symm)).mapGroup f)
        (rightTransport (endTransport T)) :=
    (u.pull _).trans (right_gauge F T).symm
  have hL : IsAbelian (leftTransport (endTransport T)) :=
    IsAbelian.of_gauge (h.pullback _) (left_gauge F T)
  refine SelfGluing.selfMatch (endTransport T) f _ k hL uR _
    (transform (F.rightEquiv.componentMap.matrix p) secondAxis) _ _ ?_ ?_ ?_ ?_ l.section_slope
  · have g := v.transport F.rightEquiv; rw [l.index_outer, l.fiber_slope] at g; exact g
  · have g := x.transport F.rightEquiv; rw [l.index_outer] at g; exact g
  · have g := w.transport F.rightEquiv; rw [l.index_left] at g; exact g
  have g := y.transport F.rightEquiv; rw [l.index_right] at g; exact g

end Handle
end

end OAI.Geometry.ExoticSphere.BarHolonomy

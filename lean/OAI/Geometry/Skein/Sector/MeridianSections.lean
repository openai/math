import OAI.Geometry.Skein.DiskReading.LevelCurve
import OAI.Geometry.Skein.Sector.CyclicEvaluation
import OAI.Geometry.Skein.Sector.TransportComposition

/-!
Express meridian intersections in angular coordinates and arrange transversality away from the input
balls.
-/

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink DiskReading RadialCoordinates DiskReading.Filling
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {a : Arc}
variable (P : AxisChart) (q : P.PreservesOrientation T)
namespace AxisChart

private def addTurn (p : ℝ × OpenSolidTorus) : ℝ × OpenSolidTorus := (p.1 + 2*π, p.2)

private lemma mem_angleDomain_fullTurn (a : Arc) (x : ℝ) :
    x+2*π ∈ angleDomain a.complement.complement.mid ↔ x ∈ angleDomain a.mid := by
  unfold angleDomain mid
  rw [mem_Ioo, mem_Ioo, a.lo_complement_complement, a.hi_complement_complement]; constructor <;> intro h <;> (constructor <;> linarith [h.1, h.2])

private lemma radialChart_fullTurn (a : Arc) (x : ℝ×OpenSolidTorus) :
    P.radialChart (-a.hi) x = P.radialChart (-a.complement.complement.hi) (addTurn x) := by
  rw [P.radialChart_fun, P.radialChart_fun]
  unfold addTurn; dsimp only; rw [a.hi_complement_complement, show x.1+2*π + -(a.hi+2*π) = x.1 + -a.hi by ring]

variable (a) in
lemma sectorChart_fullTurn {x} (u : x ∈ chartDomain a.mid) :
    P.sectorChart T (-a.hi) a (restrictedChart T a.mid x) = P.sectorChart T
      (-a.complement.complement.hi) a.complement.complement (restrictedChart T a.mid x) := by
  rw [P.sectorChart_fun _ _ _ u, P.radialChart_fullTurn,
      ← P.sectorChart_fun T _ a.complement.complement
    (show addTurn x ∈ chartDomain a.complement.complement.mid from ⟨(mem_angleDomain_fullTurn a x.1).2 u.1, u.2⟩)]
  simp only [restrictedChart_fun, addTurn, Circle.exp_add_two_pi]

include h in
lemma sectorChart_eventuallyEq {x} (u : x ∈ a.closedSector T R) :
    (P.sectorChart T (-a.hi) a : S.X→ AmbientSpace) =ᶠ[𝓝 x] P.sectorChart T
      (-a.complement.complement.hi) a.complement.complement := by
  rw [a.closedSector_eq_image T] at u
  obtain ⟨p, i, rfl⟩ := u
  have k := restrictedChart_coverage T a.mid p (product_subset_chart h a i)
  exact ((restrictedChart T a.mid).eventually_iff_comp k).2
    (((restrictedChart T a.mid).open_source.eventually_mem k).mono fun _ p =>
    P.sectorChart_fullTurn a (restrictedChart_source T a.mid ▸ p))

variable {E D : BoundaryLink R} (f : Region.Filling (sector T h a E D))

protected def next : Region.Filling (sector T h a.complement.complement E D) :=
  f.recast (a.sector_complement_complement h T).symm

private lemma frame_fullTurn (x) : (AxisChart.next f).frame x = f.frame x :=
  congrArg (fun p => p.frame x) (Filling.same_sheet _ f)

private lemma closedSector_fullTurn :
    a.complement.complement.closedSector T R = a.closedSector T R := by
  rw [closedSector, closedSector, closedArc_complement_complement]

include h in

lemma closedImage_fullTurn (T : FramedTube S.X) :
    P.closedImage a.complement.complement (-a.complement.complement.hi) R =
      P.closedImage a (-a.hi) R := by
  rw [closedImage, closedImage, ← P.image_closedSector T h (-a.hi) a, ← P.image_closedSector T h
      (-a.complement.complement.hi) a.complement.complement, closedSector_fullTurn]
  exact EqOn.image_eq (fun _ i => (P.sectorChart_eventuallyEq (h := h) i).self_of_nhds.symm)

lemma innerBall_fullTurn :
    (roundPort (a.lo + -a.hi)) = roundPort (a.complement.complement.lo +
        -a.complement.complement.hi) := by
  rw [lo_complement_complement, hi_complement_complement]; congr 1; ring

lemma shellSheet_fullTurn :
    P.shellSheet (-a.hi) f = P.shellSheet (-a.complement.complement.hi) (AxisChart.next f) := by
  apply FramedSubmanifold.ext_frame; funext x
  by_cases i : x ∈ P.closedImage a (-a.hi) R
  · rw [closedImage, ← P.image_closedSector T h _ a] at i; obtain ⟨x, i, rfl⟩ := i
    have k := P.sectorChart_wall T h (-a.hi) a i; have t := P.sectorChart_eventuallyEq (h := h) i
    apply DFunLike.ext; intro v; obtain ⟨v, rfl⟩ := ((P.sectorChart T (-a.hi) a).tangentIso k).surjective v
    refine (P.shellSheet_frame _ i v).trans ((DFunLike.congr_fun (frame_fullTurn f x).symm v).trans
        ?_)
    change _ = (P.shellSheet (-a.complement.complement.hi) (AxisChart.next f)).frame _
      ((P.sectorChart T (-a.hi) a).tangent x v)
    rw [tangent_congr _ _ t, t.self_of_nhds]; exact (P.shellSheet_frame _ (closedSector_fullTurn.symm ▸ i) v).symm
  · unfold shellSheet choiceFrame; dsimp only [FramedSubmanifold.ofLocalFrames]
    classical
    simp [i, P.closedImage_fullTurn (h := h) T, ← innerBall_fullTurn]

lemma evaluation_fullTurn (p : EvaluationLaws S.ballData) (j : Bidegree)
    (x : S.ballData.Label (P.rimLink E) j) :
    (P.ballDiagram q f j x).evaluation = (P.ballDiagram q (AxisChart.next f) j x).evaluation := by
  apply p.reparam
  refine ⟨?_, fun y _ => congrArg (fun p => p.frame y) (P.shellSheet_fullTurn f)⟩
  rw [P.ballDiagram_inputs, P.ballDiagram_inputs]; unfold inputBalls
  rw [show (AxisChart.next f).slots = f.slots from Filling.same_slots ..]
  apply List.rel_append ?_ (List.Forall₂.cons (DiskReading.Slot.reparam_of_same S.reparam_id
        ⟨rfl, ?_⟩) .nil)
  · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr ?_))
    intro i k
    refine DiskReading.Slot.reparam_of_same S.reparam_id ⟨rfl, ?_⟩
    have z : i∈(AxisChart.next f).slots := by rw [show (AxisChart.next f).slots=f.slots from Filling.same_slots ..]; exact k
    rw [transportSlot_port, transportSlot_port, P.transportPort_eq _ _ q _
        (P.transportSlot_sub _ f k), P.transportPort_eq _ _ q _ (P.transportSlot_sub _
          (AxisChart.next f) z)]
    exact fun x p => (i.port.chart.continuousAt (i.port.disk_subset_source p)).eventually
      (P.sectorChart_eventuallyEq (h := h) (a.openSector_subset_closedSector T (f.slots_in k ⟨_, p, rfl⟩)))
  change EmbeddedBall.SameGerm (roundPort (a.lo + -a.hi)) (roundPort (a.complement.complement.lo + -a.complement.complement.hi)); rw [innerBall_fullTurn]; exact .refl _

end AxisChart

end

end OAI.Geometry.Skein.Sector.Meridian.Transport

/-! ## Action on the disk fiber -/

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink DiskReading RadialCoordinates Region.Filling
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}
variable (P : AxisChart) (q : P.PreservesOrientation T)
variable (p : EvaluationLaws S.ballData)
namespace AxisChart
variable {E D B : BoundaryLink R} {u v w : Arc}
variable (j : Bidegree) (f : Region.Filling (sector T h u E D))
  (x : S.ballData.Label (P.rimLink E) j)

abbrev FiberSpace (H : BallOperations) (P : AxisChart) (E : BoundaryLink R) := Fiber H (P.rimLink E)

include p in
lemma evaluation_linear (c d : ℂ) (y : S.ballData.Label (P.rimLink E) j) :
    (P.ballDiagram q f j (c • x + d • y)).evaluation = c • (P.ballDiagram q f j x).evaluation+d •
      (P.ballDiagram q f j y).evaluation := by
  apply p.linear
  exact ⟨f.slots.map (P.transportSlot u (-u.hi) q),[], roundPort (u.lo + -u.hi), P.rimLink E, j, x,
      y, rfl, rfl, rfl, rfl, rfl⟩

def gradedTransport : S.ballData.Label (P.rimLink E) j →ₗ[ℂ] FiberSpace S.ballData P D where
  toFun x := (P.ballDiagram q f j x).evaluation
  map_add' x y := by simpa using P.evaluation_linear q p j f x 1 1 y
  map_smul' c x := by simpa using P.evaluation_linear q p j f x c 0 x

def transportMap : FiberSpace S.ballData P E →ₗ[ℂ] FiberSpace S.ballData P D :=
  DirectSum.toModule ℂ _ _ (fun j => P.gradedTransport q p j f)

variable (E D u) in

def sectorMap :
    SectorModule T h u E D →ₗ[ℂ] FiberSpace S.ballData P E →ₗ[ℂ] FiberSpace S.ballData P D :=
  SkeinModule.lift (v := fun f => P.transportMap q p f) (by
  have e {v w : FiberSpace S.ballData P E →ₗ[ℂ] FiberSpace S.ballData P D}
      (p : ∀ j x, v (includeLabel S.ballData (P.rimLink E) j x) =
        w (includeLabel S.ballData (P.rimLink E) j x)) :
      v = w :=
    DirectSum.linearMap_ext _ (fun j => LinearMap.ext (fun x => p j x))
  have t (j) (x) (f : Region.Filling (sector T h u E D)) : P.transportMap q p f (includeLabel S.ballData (P.rimLink E) j x)=(P.ballDiagram q f j x).evaluation := by rw [transportMap,includeLabel, DirectSum.toModule_lof]; rfl
  exact {
    linearCombination k := e fun j x => by simp only [LinearMap.add_apply,LinearMap.smul_apply,t]; exact (P.respects_relations q j x p).linearCombination k
    swap k := e fun j x => by simp only [LinearMap.smul_apply,t]; exact (P.respects_relations q j x p).swap k
    reparametrization k := e fun j x => by rw [t,t]; exact (P.respects_relations q j x p).reparametrization k
    plug k := e fun j x => by rw [t,t]; exact (P.respects_relations q j x p).plug k
    move F m k := e fun j x => by rw [t,t]; exact (P.respects_relations q j x p).move F m k })

@[simp] lemma sectorMap_class : (P.sectorMap q p E D u) f.cls = P.transportMap q p f :=
  SkeinModule.lift_cls _ _

@[simp] lemma transportMap_homogeneous :
    P.transportMap q p f (includeLabel S.ballData (P.rimLink E) j x) =
      (P.ballDiagram q f j x).evaluation := by
  rw [transportMap, includeLabel, DirectSum.toModule_lof]; rfl

lemma exists_homogeneous_transport :
    ∃ y : Bidegree, y.1 = j.1 + weight SeparatingCut.Slot.h f.slots ∧
    P.transportMap q p f (includeLabel S.ballData (P.rimLink E) j x) ∈ LinearMap.range
      (includeLabel S.ballData (P.rimLink D) y) := by
  rw [transportMap_homogeneous]; refine ⟨_, ?_, _, rfl⟩
  rw [← Filling.h_degree, ballDiagram_inputs, inputBalls, weight_append, P.weight_transportSlot]; simp [inputBall, DiskReading.Slot.h, add_comm]

lemma phaseShift : P.transportMap q p f = P.transportMap q p (AxisChart.next f) :=
  DirectSum.linearMap_ext _ (fun j => LinearMap.ext (fun x => by
    change P.transportMap q p f (includeLabel _ _ j x) = P.transportMap q p _ (includeLabel _ _ j x); rw [transportMap_homogeneous, transportMap_homogeneous]
    exact P.evaluation_fullTurn q f p j x ))

open _root_.OAI.Geometry.Skein.Sector.Meridian.Transport.AxisChart.Composition

set_option maxHeartbeats 400000 in
private lemma transportMap_evaluation (g : Region.Filling (sector T h v D B))
    (e : u.Concatenates v w) :
    P.transportMap q p g (P.ballDiagram q f j x).evaluation =
      (P.ballDiagram q ((e.sectorGluing h).glueFilling g f) j x).evaluation := by
  let s := P.ballDiagram q f j x
  exact (transportMap_homogeneous P q p s.degree g s.label).trans
    (p.substitute (compose P q e f g j x))

theorem transportMap_comp (g : Region.Filling (sector T h v D B)) (e : u.Concatenates v w) :
    (P.transportMap q p g).comp (P.transportMap q p f) = P.transportMap q p
      ((e.sectorGluing h).glueFilling g f) := by
  apply DirectSum.linearMap_ext _
  intro j; apply LinearMap.ext; intro x
  change P.transportMap q p g (P.transportMap q p f (includeLabel _ _ _ _)) =
    P.transportMap q p _ (includeLabel _ _ _ _)
  rw [transportMap_homogeneous, transportMap_homogeneous]
  exact transportMap_evaluation P q p j f x g e

theorem transportMap_id (f : Region.Filling (sector T h u E E)) (z : f.slots=[])
    (x : EqOn f.frame (E.torusSheet T).frame (u.closedSector T R)) :
    P.transportMap q p f = LinearMap.id := by
  apply DirectSum.linearMap_ext _; intro j; apply LinearMap.ext; intro w
  change P.transportMap q p f (includeLabel _ _ _ _) = includeLabel _ _ _ _
  rw [transportMap_homogeneous]
  apply p.id (u.lo + -u.hi); linarith [u.pos]; rw [ballDiagram_inputs, inputBalls, z]; rfl
  apply FramedSubmanifold.ext_frame
  funext v; rw [P.ballDiagram_sheet]; by_cases i : v ∈ P.closedImage u (-u.hi) R
  · rw [closedImage, ← P.image_closedSector T h _ u] at i; obtain ⟨y, i, rfl⟩ := i
    have k := P.sectorChart_wall T h (-u.hi) u i
    apply DFunLike.ext; intro w; obtain ⟨w, rfl⟩ := ((P.sectorChart T (-u.hi) u).tangentIso k).surjective w
    exact (P.shellSheet_frame _ i w).trans ((DFunLike.congr_fun (x i) w).trans
        (DFunLike.congr_fun (P.pullback_cone_frame T (-u.hi) u E (P.sectorChart_source T _ _ ▸ k))
          w).symm)
  by_cases d : v ∈ (roundPort (u.lo + -u.hi)).inside
  · exact P.frame_inner _ f d
  by_cases k : v ∈ (roundPort (u.hi + -u.hi)).body
  · exact (P.frame_zero _ f ⟨k, d⟩ i).trans (P.cone_frame_vanishes u _ ⟨k, d⟩ E i).symm
  exact P.frame_outer _ f k

end AxisChart

end

end OAI.Geometry.Skein.Sector.Meridian.Transport

/-! Actual orientation/conormals, and includes inside both balls too. -/

namespace OAI.Geometry.Skein.Sector.Meridian.Transport.AxisChart

open scoped _root_.Topology ContDiff _root_.Manifold Real Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink DiskReading RadialCoordinates Region.Filling
  DiskReading.LevelCurve DiskReading.LevelCurve.Orientation
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {a : Arc}
  {E D : BoundaryLink R} (P : AxisChart) (f : Region.Filling (sector T h a E D))
variable (l : ℝ)

-- Longitude at `OpenSolidTorus`.
abbrev InAngleDomain (r : ℝ) := r ∈ Arc.angleDomain 0

section
variable {X Y U V N M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [TopologicalSpace M] [ChartedSpace U N] [ChartedSpace V M]
local instance (priority := 3) : ChartedSpace (U× V) (N× M) := prodChartedSpace U N V M
variable (φ : Manifold.SmoothPartialEquiv X U X N) (ψ : Manifold.SmoothPartialEquiv Y V Y M)

def intoProduct : Manifold.SmoothPartialEquiv (X× Y) (U × V) (X× Y) (N× M) := {
  __ := φ.toPartialEquiv.prod ψ.toPartialEquiv
  open_source := φ.open_source.prod ψ.open_source
  open_target := φ.open_target.prod ψ.open_target
  contMDiffOn_toFun := by
    rw [← chartedSpaceSelf_prod]; let : ChartedSpace (X×Y) (X×Y) := prodChartedSpace X X Y Y; exact (ProductCharts.prod φ ψ).contMDiffOn
  contMDiffOn_invFun := by
    rw [← chartedSpaceSelf_prod]; let : ChartedSpace (X×Y) (X×Y) := prodChartedSpace X X Y Y; exact (ProductCharts.prod φ ψ).symm.contMDiffOn }

lemma intoProd_tang {x} (p : x ∈ (intoProduct φ ψ).source) :
    (intoProduct φ ψ).tangent x = (φ.tangent x.1).prodMap (ψ.tangent x.2) := by

  have t := ProductCharts.tangent_prod φ ψ p
  unfold tangent at t ⊢
  dsimp only [prod, intoProduct] at t ⊢
  erw [← chartedSpaceSelf_prod]; exact t

end

def angular : Manifold.SmoothPartialEquiv EdgeModel SolidTorusModel EdgeModel OpenSolidTorus :=
  intoProduct (Arc.chart 0) (refl (Euclidean 2) (Euclidean 2))

lemma angular_source {x} : x ∈ angular.source ↔ InAngleDomain x.1 := and_iff_left trivial

def reorderCoordinates : RectangleModel ≃L[ℝ] RectangleModel :=
  ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ (Euclidean 2)).symm.trans
    ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ _))).trans (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)

def unwrapAngle := (ofLinearEquiv reorderCoordinates).trans (intoProduct (refl ℝ ℝ) angular)

lemma unwind_source {x} : x ∈ unwrapAngle.source ↔ InAngleDomain x.1 :=
  (show _ from and_iff_right (by trivial : x ∈ univ)).trans
    ((and_iff_right trivial).trans angular_source)

def meridianChart := unwrapAngle.trans (P.radialChart l)

lemma clockChart_source {x} : x ∈ (P.meridianChart l).source ↔ InAngleDomain x.1 :=
  (and_iff_left (by
  change _ ∈ (P.radialChart l).source; simp)).trans unwind_source
 lemma polarChart_apply_meridian (x) : P.meridianChart l x = P.radialChart l (unwrapAngle x) := rfl

lemma meridianChart_apply (x : RectangleModel) :
    P.meridianChart l x = radial (x.2.1+l, P.embedding (Circle.exp x.1, perpendicular x)) := by
  rw [polarChart_apply_meridian, P.radialChart_fun]; rfl

lemma mem_closedShell_iff {x} : P.meridianChart l x ∈ closedShell a l ↔ x.2.1 ∈ a.extent :=
  P.radialChartClosedShell a l

lemma mem_closedImage_iff {x} :
    P.meridianChart l x ∈ P.closedImage a l R ↔ x.2.1 ∈ a.extent ∧ x.2.2 ∈ Metric.closedBall 0 R :=
  P.timeBlock_mem l

/-- Surface in the wire coordinates. -/
def meridianSheet := (P.shellSheet l f).pushforward (P.meridianChart l).symm

lemma meridianSheet_support {x} (i : InAngleDomain x.1) :
    x ∈ (P.meridianSheet f l).support ↔ P.meridianChart l x ∈ (P.shellSheet l f).support :=
   (P.shellSheet l f).mem_pushforward _ ((P.clockChart_source l).mpr i)

lemma meridianSheet_frame {x} (i : InAngleDomain x.1) :
    (P.meridianSheet f l).frame x = ((P.shellSheet l f).frame (P.meridianChart l x)).comp
      ((P.meridianChart l).tangent x) :=
  (P.shellSheet l f).pushforward_frame _ ((P.clockChart_source l).mpr i)

namespace MeridianDots
variable (E)

-- Frame not needed apart from axial plane block, compute it directly from `OpenSolidTorus` read.
abbrev diskInclusion : Euclidean 2 →L[ℝ] SolidTorusModel := ContinuousLinearMap.inr ℝ _ _

def transverseFrame (x : OpenSolidTorus) := (E.link.frame x).comp diskInclusion

def determinant (x : OpenSolidTorus) := (transverseFrame E x).det

variable {E}

lemma angular_tang {x} (i : x ∈ angular.source) (v : Euclidean 2) :
    angular.tangent x (0, v) = (0, v) := by
  unfold angular
  rw [intoProd_tang _ _ i, tangent_refl]; simp

lemma unwind_tang {x} (i : x ∈ unwrapAngle.source) (v : Euclidean 2) :
    unwrapAngle.tangent x (0, 0, v) = (0, 0, v) := by
  unfold unwrapAngle; rw [tangent_trans _ _ i, tangent_ofLinearEquiv, ContinuousLinearMap.comp_apply]
  erw [intoProd_tang _ _ i.2, tangent_refl]; exact Prod.ext rfl (angular_tang i.2.2 v)

lemma unwind_arrow {x} (i : x ∈ unwrapAngle.source) (v : ℝ) :
    unwrapAngle.tangent x (timeInclusion v) = (v, 0) := by
  unfold unwrapAngle; rw [tangent_trans _ _ i, tangent_ofLinearEquiv, ContinuousLinearMap.comp_apply]
  erw [intoProd_tang _ _ i.2, tangent_refl]; exact Prod.ext rfl (map_zero (angular.tangent (reorderCoordinates x).2))

variable {x : RectangleModel}

lemma pulled (i : InAngleDomain x.1) (v : RectangleModel) :
    (P.rimLink E).cone.frame (P.meridianChart l x) ((P.meridianChart l).tangent x v) =
    E.link.frame (unwrapAngle x).2 (unwrapAngle.tangent x v).2 := by
  unfold meridianChart; rw [trans_apply, tangent_trans _ _ ((P.clockChart_source l).2 i), ContinuousLinearMap.comp_apply]; exact P.radialChart_frame ..

lemma bottom_cone (k : x.2.1 = a.lo) :
    (P.shellSheet l f).frame =ᶠ[𝓝 (P.meridianChart l x)] (P.rimLink E).cone.frame := by
  apply P.arrive l f; rw [P.meridianChart_apply, radial_mem_body, k]

lemma top_cone (k : x.2.1 = a.hi) :
    (P.shellSheet l f).frame =ᶠ[𝓝 (P.meridianChart l x)] (P.rimLink D).cone.frame := by
  apply P.frame_near_outer l f; rw [P.meridianChart_apply, radial_mem_inside, k]; exact lt_irrefl _

lemma normalDet_meridianSheet {F : BoundaryLink R} (i : InAngleDomain x.1)
    (k : (P.shellSheet l f).frame (P.meridianChart l x) = (P.rimLink F).cone.frame
        (P.meridianChart l x)) :
    normalDet (P.meridianSheet f l) x = determinant F (unwrapAngle x).2 ∧
      (P.meridianSheet f l).frame x (timeInclusion 1) = 0 := by
  rw [normalDet, P.meridianSheet_frame _ _ i, k, determinant, transverseFrame]
  refine ⟨congrArg ContinuousLinearMap.det (DFunLike.ext _ _ (fun v => ?_)), ?_⟩
  · refine (pulled P l i (normalInclusion v)).trans ?_
    exact congrArg _ (congrArg Prod.snd (unwind_tang (unwind_source.mpr i) v))
  refine (pulled P l i (timeInclusion 1)).trans ?_
  rw [unwind_arrow (unwind_source.mpr i)]; exact map_zero _

lemma cone_mem (x) (E : BoundaryLink R) :
    P.meridianChart l x ∈ (P.rimLink E).cone.support ↔ (unwrapAngle x).2 ∈ E.link.support := by
  rw [P.polarChart_apply_meridian, P.radialChart_fun, FramedLink.cone_radial]
  exact (E.link.mem_pushforward_apply P.embedding (by rw [P.total]; trivial))

lemma first_mem (i : InAngleDomain x.1) (k : x.2.1 = a.lo) :
    x ∈ (P.meridianSheet f l).support ↔ (unwrapAngle x).2 ∈ E.link.support := by
  rw [P.meridianSheet_support _ _ i, ← FramedSubmanifold.frame_ne,
      (bottom_cone P f l k).self_of_nhds, FramedSubmanifold.frame_ne, cone_mem]

lemma last_mem (i : InAngleDomain x.1) (k : x.2.1 = a.hi) :
    x ∈ (P.meridianSheet f l).support ↔ (unwrapAngle x).2 ∈ D.link.support := by
  rw [P.meridianSheet_support _ _ i, ← FramedSubmanifold.frame_ne, (top_cone P f l k).self_of_nhds,
      FramedSubmanifold.frame_ne, cone_mem]

end MeridianDots

variable (q : P.PreservesOrientation T) (θ : ℝ)
open Set

abbrev intersections := levelSet (P.meridianSheet f l) θ a.lo a.hi

lemma intersections_support {x} (v : θ ∈ angleDomain 0) (i : x ∈ P.intersections f l θ) :
    P.meridianChart l x ∈ (P.shellSheet l f).support ∩ closedShell a l :=
  ⟨(P.meridianSheet_support _ _ ((show x.1 = θ from i.2.1) ▸ v)).1 i.1,
      (P.mem_closedShell_iff l).2 i.2.2⟩

lemma intersections_compact {x} (v : θ ∈ angleDomain 0) (i : x ∈ P.intersections f l θ) :
    x.2.2 ∈ Metric.closedBall 0 R := by
  have s := P.intersections_support _ _ _ v i
  have u : P.meridianChart l x ∈ P.closedImage a l R := by
    by_contra p; exact s.1 (P.frame_zero l f s.2 p)
  exact ((P.mem_closedImage_iff l).1 u).2

end

end OAI.Geometry.Skein.Sector.Meridian.Transport.AxisChart

/-! ## Transverse meridians in arbitrary multiplicity -/

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped _root_.Topology _root_.Manifold ContDiff Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink DiskReading RadialCoordinates Region.Filling
  DiskReading.LevelCurve DiskReading.LevelCurve.Orientation
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {a : Arc}
    {E D : BoundaryLink R} (P : AxisChart) (q : P.PreservesOrientation T)
      (f : Region.Filling (sector T h a E D)) (l : ℝ)
namespace AxisChart

def longitude (T : FramedTube S.X) (x : S.X) : Circle := ((Arc.standard T).symm x).2.1

def longitudeBand (T : FramedTube S.X) (a : Arc) (R : ℝ) (v : Set ℝ) :=
  a.closedSector T R ∩ longitude T ⁻¹' (Circle.exp '' v)

include h in
lemma longitude_eq {x : S.X} (u : x ∈ a.closedSector T R) {v : RectangleModel}
    (p : P.sectorChart T l a x = P.meridianChart l v) :
    longitude T x = Circle.exp v.1 := by
  rw [a.closedSector_eq_image T] at u; obtain ⟨y, i, rfl⟩ := u
  change P.sectorChart T l a (restrictedChart T a.mid y) = _ at p; rw [P.sectorChart_fun _ _ _ (AxisChart.product_subset_chart h a i)] at p
  have t : y = unwrapAngle v :=
    (P.radialChart l).injOn_source (by simp) (by simp) ((show P.radialChart l y =
          P.radialChart l (unwrapAngle v) from p))
  unfold longitude; change ((Arc.standard T).symm ((Arc.standard T) (Circle.exp y.1, y.2))).2.1 = _
  rw [(Arc.standard T).symm_apply_apply (product_subset_source T h (show (Circle.exp y.1, y.2) ∈ univ×ˢclosedTube R from ⟨trivial, i.2⟩)), t]; rfl

include h in
lemma isCompact_longitudeBand (K : Set ℝ) (q : IsCompact K) :
    IsCompact (longitudeBand T a R K) := by
  refine (a.isCompact_closedSector T h).of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed (f := longitude T) ?_
      (a.isCompact_closedSector T h).isClosed (q.image Circle.exp.continuous).isClosed)
    inter_subset_left
  exact fun _ i => (((Arc.standard T).symm.continuousAt (closedRegion_subset_target T h
          (a.closedSector_subset_closedRegion T i))).snd.fst).continuousWithinAt

lemma longitudeBand_mono {A B} (i : A ⊆ B) : longitudeBand T a R A ⊆ longitudeBand T a R B :=
  inter_subset_inter_right _ (preimage_mono (image_mono i))

def AvoidsLongitude (v : Set ℝ) := Disjoint (bodies f.slots) (longitudeBand T a R v)

variable (j : Bidegree) (x : S.ballData.Label (P.rimLink E) j)

lemma outside_inputBalls {A} (p : AvoidsLongitude f A) {y} (k : P.meridianChart l y ∈
      closedShell a l) (i : y.1 ∈ A) :
    P.meridianChart l y ∉ slotInteriors (P.inputBalls l q f j x) := by
  rw [P.holes_inputBalls]; rintro (v|v); swap; exact k.2 v
  obtain ⟨x, u, w⟩ := v; let s := holes_subset _ u
  exact Set.disjoint_left.mp p s ⟨a.openSector_subset_closedSector T (f.bodies s),
      (show longitude T x ∈ Circle.exp '' A from
    (longitude_eq P l (h := h) (a.openSector_subset_closedSector T (f.bodies s)) w) ▸ mem_image_of_mem _ i)⟩

lemma intersection_in_puncturedSheet {A t} (g : AvoidsLongitude f A) (p : t ∈ A)
    (i : InAngleDomain t) {y} (u : y ∈ P.intersections f l t) :
    P.meridianChart l y ∈ ((P.shellSheet l f).support ∩ (slotInteriors (P.inputBalls l q f j x))ᶜ) ∩
      (roundPort (a.hi+l)).body := by
  have e := P.intersections_support f l t i u
  exact ⟨⟨e.1, P.outside_inputBalls _ f _ j x g e.2 ((show y.1 = t from u.2.1) ▸ p)⟩, e.2.1⟩

def meridianBox (A : Set ℝ) (a : Arc) (R : ℝ) :=
  A ×ˢ (a.extent ×ˢ Metric.closedBall (0 : Euclidean 2) R)

def sheetInBox (A : Set ℝ) := meridianBox A a R ∩ (P.meridianSheet f l).support

include q in
lemma box_compact {A : Set ℝ} (cp : IsCompact A) (u : A ⊆ angleDomain 0) (p : AvoidsLongitude f A) :
    IsCompact (P.sheetInBox f l A) := by
  let j : Bidegree := (0, 0); let x : S.ballData.Label (P.rimLink E) j := 0
  let K :=
    ((P.shellSheet l f).support ∩ (slotInteriors (P.inputBalls l q f j x))ᶜ) ∩
      (roundPort (a.hi+l)).body
  let V := meridianBox A a R
  have c : IsCompact V := cp.prod (isCompact_Icc.prod (isCompact_closedBall ..))
  have t : V ⊆ (P.meridianChart l).source := fun _ p => (P.clockChart_source l).2 (u p.1)
  have e : P.sheetInBox f l A = V∩ P.meridianChart l ⁻¹' K := by
    ext y; constructor; intro m
    · let v := u (show y.1 ∈ A from m.1.1); have b := (P.mem_closedShell_iff l).mpr (show y.2.1 ∈ a.extent from m.1.2.1)
      exact ⟨m.1, ⟨(P.meridianSheet_support f l v).1 m.2, P.outside_inputBalls _ f _ j x p b m.1.1⟩,
          b.1⟩
    rintro ⟨p, (k : _ ∈ K)⟩; exact ⟨p, (P.meridianSheet_support f l (u p.1)).2 k.1.1⟩
  rw [e]; exact c.of_isClosed_subset (((P.meridianChart l).continuousOn.mono t).preimage_isClosed_of_isClosed c.isClosed (P.compact_puncturedSheet l q f j x).isClosed) inter_subset_left

lemma sheetInBox_inter_level {t} {A : Set ℝ} (e : t ∈ A) (i : InAngleDomain t) :
    P.sheetInBox f l A ∩ (level ⁻¹' {t}) = P.intersections f l t := by
  ext x; constructor
  · intro v; exact ⟨v.1.2, v.2, v.1.1.2.1⟩
  intro v; exact ⟨⟨⟨(show x.1 = t from v.2.1) ▸ e, v.2.2, P.intersections_compact f l t i v⟩, v.1⟩, v.2.1⟩

open SeparatingCut.Straightening

lemma compact_exceptional {K : Set RectangleModel}
    {W : FramedSubmanifold RectangleModel RectangleModel 2} (h : IsCompact K) (p : K ⊆ W.support) :
    IsCompact (K ∩ Straightening.criticalSet level W) := by
  let U := ⋃ (c : PositiveChart W), c.c.source
  have v : IsOpen U := isOpen_iUnion (fun i => i.c.open_source)
  have j : K∩ Straightening.criticalSet level W = K \ U := by
    ext x; constructor
    · intro u; refine ⟨u.1, fun i => ?_⟩; obtain ⟨c, e⟩ := mem_iUnion.mp i; exact u.2.2 (regularAt_of_chart c.toLevelChart e (p u.1))
    intro u; exact ⟨u.1, p u.1, fun e => u.2 (mem_iUnion.mpr (exists_positiveChart (p u.1) e))⟩
  rw [j]; exact h.of_isClosed_subset (h.isClosed.sdiff v) sdiff_subset

include q
lemma exists_transverse_interval {w y : ℝ} (v : w < y) (p : AvoidsLongitude f (Icc w y))
    (i : Icc w y ⊆ angleDomain 0) :
    ∃ x z, Icc x z ⊆ Ioo w y ∧ x < z ∧ ∀ r ∈ Icc x z, RegularStrip (P.meridianSheet f l) r a.lo
      a.hi := by
  let V := P.sheetInBox f l (Icc w y)
  let W := P.meridianSheet f l; let C := V ∩ Straightening.criticalSet level W
  have k : IsCompact V := P.box_compact q f l isCompact_Icc i p
  have u :=
    Straightening.critical_values_bound level level.contMDiff k (show V ⊆
        W.support from Set.inter_subset_right)
  have c : IsCompact C := compact_exceptional k inter_subset_right
  have b : (2 : ENNReal)/3 < Module.finrank ℝ ℝ := by rw [Module.finrank_self,ENNReal.div_lt_iff] <;> norm_num
  obtain ⟨t, m, d⟩ :=
    (dense_compl_of_dimH_lt_finrank (u.trans_lt b)).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr v)
  let s := (c.image level.continuous).isClosed
  obtain ⟨j, g, k', m'⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (isOpen_Ioo.mem_nhds d)
        (s.isOpen_compl.mem_nhds m))
  obtain ⟨z, z', w'⟩ := exists_between k'.2
  have U : Icc t z ⊆ Ioo w y ∩ (level '' C)ᶜ :=
    fun l u => m' ⟨lt_of_lt_of_le k'.1 u.1, lt_of_le_of_lt u.2 w'⟩
  refine ⟨t, z, U.trans inter_subset_left, z', fun r e => ?_⟩
  let J := Ioo_subset_Icc_self (U e).1; have u' := i J
  have h := P.sheetInBox_inter_level f l J u'
  refine ⟨a.pos, ?_, fun x p => ?_, ?_⟩
  · change IsCompact (P.intersections f l r); rw [← h]; exact k.inter_right (isClosed_singleton.preimage level.continuous)
  · by_contra w
    obtain ⟨b, j⟩ := (show x ∈ V∩ (level ⁻¹' {r}) from h.symm ▸ p); exact ((U e).2 ⟨x, ⟨b, p.1, w⟩, j⟩).elim
  intro x p v
  let i := u'; replace i : InAngleDomain x.1 := (show x.1 = r from p.2.1) ▸ i
  rcases v with q|q
  · exact (MeridianDots.normalDet_meridianSheet P f l i (MeridianDots.bottom_cone _ _ _ q |>.self_of_nhds)).2
  exact (MeridianDots.normalDet_meridianSheet P f l i (MeridianDots.top_cone _ _ _ q |>.self_of_nhds)).2

end AxisChart

end

end OAI.Geometry.Skein.Sector.Meridian.Transport

namespace OAI.Geometry.Skein.Sector.Meridian.Transport.AxisChart

open scoped _root_.Topology _root_.Manifold ContDiff Real Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink DiskReading RadialCoordinates Region.Filling
  DiskReading.LevelCurve DiskReading.LevelCurve.Orientation
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {a : Arc}
    {E D : BoundaryLink R} (P : AxisChart) (q : P.PreservesOrientation T)
      (f : Region.Filling (sector T h a E D))

def FrequentlyTransverse (U : ℝ→Prop) : Prop := ∀ w v, w < v → Icc w v ⊆ Arc.angleDomain 0 →
  ∃ x y, x < y ∧ Icc x y ⊆ Icc w v ∧ ∀ q ∈ Icc x y, U q

namespace FrequentlyTransverse
variable {U V : ℝ→ Prop}

lemma pick (p : FrequentlyTransverse U) : ∃ u ∈ Arc.angleDomain 0, U u := by
  have i : Icc (-1 : ℝ) 1 ⊆ angleDomain 0 :=
    fun x p => ⟨by linarith [p.1, Real.two_le_pi], by linarith [p.2, Real.two_le_pi]⟩
  obtain ⟨u, v, s, e, k⟩ := p (-1) 1 (by norm_num) i
  let g := left_mem_Icc.mpr s.le; exact ⟨u, i (e g), k u g⟩

lemma combine (p : FrequentlyTransverse U) (q : FrequentlyTransverse V) :
    FrequentlyTransverse (fun r => U r ∧ V r) := by
  intro i j v m
  obtain ⟨a, b, t, e, n⟩ := p i j v m
  obtain ⟨c, d, u, l, k⟩ := q a b t (e.trans m)
  exact ⟨c, d, u, l.trans e, fun r p => ⟨n r (l p), k r p⟩⟩

lemma mono (p : FrequentlyTransverse U) (q : ∀ x ∈ angleDomain 0, U x→ V x) :
    FrequentlyTransverse V := by
  intro i j v m; obtain ⟨a, b, t, n, h⟩ := p i j v m; exact ⟨a, b, t, n, fun r v => q _ (m (n v)) (h r v)⟩

lemma all (p : ∀ x ∈ angleDomain 0, U x) : FrequentlyTransverse U :=
  fun x y i h => ⟨x, y, i, Subset.rfl, fun s u => p s (h u)⟩

end FrequentlyTransverse

theorem exists_transverse_motion (w v : ℝ) (u : w < v) (r : Icc w v ⊆ angleDomain 0) :
    ∃ (m : PositiveDiffeomorph S) (e : m.IsotopicIn (a.openSector T R)) (x y : ℝ), x < y ∧ Icc x y ⊆
      Ioo w v ∧
      AvoidsLongitude (f.push m e.within) (Icc x y) := by
  let B : Set Circle := (fun p : SeparatingCut.Slot S => longitude T (p.port.center S.orientation)) '' {x|x∈ f.slots}
  have g : B.Finite := f.slots.finite_toSet.image _
  have q :=
    (Ioo_infinite u).image ((show InjOn Circle.exp (Arc.angleDomain 0) from (chart
            0).injOn_source).mono (Ioo_subset_Icc_self.trans r))
  obtain ⟨_, ⟨t, i, rfl⟩, e⟩ :=
    not_subset.mp (show ¬(Circle.exp '' Ioo w v) ⊆ B from fun p => q (g.subset p))
  obtain ⟨b, y, c, j⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (isOpen_Ioo.mem_nhds i)
        (Circle.exp.continuous.continuousAt.eventually (g.isClosed.isOpen_compl.mem_nhds e)))
  obtain ⟨x, p, k⟩ := exists_between c.2
  let V := longitudeBand T a R (Icc t x)
  have z := isCompact_longitudeBand (a := a) (T := T) (h := h) (Icc t x) isCompact_Icc
  have l : Icc t x ⊆ Ioo b y := fun r h => ⟨c.1.trans_le h.1, h.2.trans_lt k⟩
  have mng (s : SeparatingCut.Slot S) (p : s ∈ f.slots) : Vᶜ ∈ 𝓝 (s.port.center S.orientation) := by
    apply z.isClosed.isOpen_compl.mem_nhds
    intro v
    obtain ⟨x, g, u⟩ := v.2
    exact (j (l g)).2 (u.symm ▸ mem_image_of_mem _ p)
  obtain ⟨δ, Z, L, Q, E⟩ := compress_slots _ (a.isOpen_openSector T h).isClosed_compl
    (disjoint_compl_left.mono_right (show bodies _ ⊆ a.openSector T R from f.bodies)) f.apart mng
  use δ.step 1, (show δ.Inside (a.openSector T R) from L).isotopicIn Z, t, x, p, l.trans (j.trans inter_subset_left)
  erw [AvoidsLongitude, Filling.push_slots, push_bodies, Set.disjoint_left]; rintro _ ⟨x, k, rfl⟩; obtain ⟨s, u, j⟩ := (mem_bodies _).1 k; exact E s u j

include q in
lemma alwaysTransportMap (p : EvaluationLaws S.ballData) :
    FrequentlyTransverse (fun r => ∃ g : Region.Filling (sector T h a E D), P.transportMap q p g =
        P.transportMap q p f ∧ AvoidsLongitude g {r} ∧ RegularStrip (P.meridianSheet g (-a.hi)) r
        a.lo a.hi) := by
  intro w v u r; obtain ⟨m, e, x, y, i, j, k⟩ := exists_transverse_motion f w v u r
  let g := f.push m e.within
  have l := j.trans Ioo_subset_Icc_self
  obtain ⟨a', b, I, J, v'⟩ := P.exists_transverse_interval q g (-a.hi) i k (l.trans r)
  exact ⟨a', b, J, I.trans (Ioo_subset_Icc_self.trans l), fun y u => ⟨g, (by
    unfold g; rw [← sectorMap_class, ← sectorMap_class, ← respects.move f m (show m.IsotopicIn (sector T h a E D).freeRegion from e)]),
    k.mono_right (longitudeBand_mono (singleton_subset_iff.mpr (Ioo_subset_Icc_self (I u)))), v' y u⟩⟩

end

end OAI.Geometry.Skein.Sector.Meridian.Transport.AxisChart

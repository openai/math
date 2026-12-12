import OAI.Geometry.Skein.BallOperations.BinaryDrawings
import OAI.Geometry.Skein.Projection.EvaluationLaws

/-!
A collared extension of a boundary diffeomorphism determines a cylinder drawing. Gluing the cylinder
implements a change of boundary coordinates.
-/

/-! ## Cylinders with positive sphere changes -/

namespace OAI.Geometry.Skein.SignedMovie

open Skein Function Set Filter Manifold.PartialDiffeomorph
open DiskReading BallOperations
open scoped _root_.Manifold _root_.Topology
noncomputable section

open Projection.BallEvaluation

/-- A positive global port, radial outwards from 1, including germs. -/
structure CollaredExtension (f : SphereDiffeomorph) where
  chart : BallChart
  extends_boundary : BallChart.Extends chart f
  mem_source : ∀ x, x ∈ chart.chart.source
  mem_target : ∀ x, x ∈ chart.chart.target
  agrees_radially : ∀ x ∉ disk 4, (fun y => chart.chart y) =ᶠ[𝓝 x] RadialLift.euclideanMap f

namespace CollaredExtension
variable {K L R : FramedLink}

open RadialCoordinates ProductCharts
/-- Cone on the rim move. -/
theorem coneFrame_pullback (a : LinkEquiv L R) (x : AmbientSpace) (p : x ≠ 0) :
    (R.cone.frame (RadialLift.euclideanMap a.map x)).comp ((RadialLift.map a.map).tangent x) =
      L.cone.frame x := by
  rw [RadialLift.euclideanMap_eq _ p]
  let z := radial.symm x
  rw [show x = radial z from (radial.apply_symm_apply p).symm]
  let E := prod (refl ℝ ℝ) a.map.toPartialDiffeomorph
  have e : ((RadialLift.map a.map).tangent (radial z)).comp (radial.tangent z) =
      (radial.tangent (E z)).comp (E.tangent z) := by
    rw [←tangent_trans radial (RadialLift.map a.map) (x := z) ⟨trivial, RadialLift.mem_source _ _
          (radial_ne_zero _)⟩,
      ←tangent_trans E radial (x := z) ⟨⟨trivial, trivial⟩, trivial⟩]
    apply tangent_congr
    exact Eventually.of_forall fun _ => by
      change radial (E (radial.symm (radial _))) = radial _
      rw [radial.symm_apply_apply trivial];rfl
  apply ContinuousLinearMap.ext
  intro t
  obtain ⟨w, h⟩ := (radial.tangentIso (x := z) trivial).surjective t
  rw [←h]
  change R.cone.frame (radial (E (radial.symm (radial z))))
    (((RadialLift.map a.map).tangent _ ∘L radial.tangent z) _) = _
  rw [e, radial.symm_apply_apply (by trivial)]
  refine Eq.trans (R.cone_frame _ _ _)
    (Eq.trans ?_ (L.cone_frame _ _ _).symm)
  unfold E
  rw [tangent_prod _ _ (show z ∈ E.source from ⟨trivial, trivial⟩), ←a.carries]
  exact L.sheet.pushforward_frame_apply _ (show z.2 ∈
      a.map.toPartialDiffeomorph.source from trivial) w.2

variable {f : SphereDiffeomorph} {a : LinkEquiv L R}

def innerBall (l : CollaredExtension f) (t : ℝ) :=
  l.chart.place (roundPort t).chart (roundPort t).preserves_orientation (fun _ _ => trivial)

theorem reparam_innerBall (l : CollaredExtension f) (t : ℝ) :
    (l.innerBall t).Reparametrization (roundPort t) f := by
  unfold innerBall
  refine ⟨?_, ?_, fun x => congrArg (fun y => (roundPort t).chart y)
      (l.extends_boundary.restriction x)⟩
  · erw [EmbeddedBall.place_body, l.extends_boundary.body];rfl
  · erw [EmbeddedBall.place_inside, l.extends_boundary.inside];rfl

theorem mem_innerBall_source (l : CollaredExtension f) (t x) : x ∈ (l.innerBall t).chart.source :=
  ⟨l.mem_source _, trivial⟩

theorem mem_innerBall_target (l : CollaredExtension f) (t x) : x ∈ (l.innerBall t).chart.target :=
  ⟨trivial, l.mem_target _⟩

theorem eventually_radial_innerBall (l : CollaredExtension a.map) (t : ℝ) (x : AmbientSpace)
    (hx : x ∉ disk 4) :
    ∀ᶠ z in 𝓝 x, (R.cone.frame ((l.innerBall t).chart z)).comp ((l.innerBall t).chart.tangent z) =
      L.cone.frame z := by
  have ex : x ≠ 0 := by intro e; apply hx; rw [disk,Metric.mem_ball,e]; simp
  filter_upwards [(l.agrees_radially x hx).eventually_nhds, isOpen_ne.eventually_mem ex] with z h n
  change (fun y => l.chart.chart y) =ᶠ[𝓝 z] RadialLift.euclideanMap a.map at h
  have j : (fun y => l.chart.chart y) =ᶠ[𝓝 z] (fun y => RadialLift.map a.map y) :=
    h.trans ((isOpen_ne.eventually_mem n).mono fun y k => RadialLift.euclideanMap_eq _ k)
  ext1 v
  change R.cone.frame (radialDilation t (l.chart.chart z))
    (((l.chart.chart.trans (ofLinearEquiv (radialDilation t))).tangent z) v) = _
  rw [tangent_trans _ (ofLinearEquiv (radialDilation t)) ⟨l.mem_source z, trivial⟩,
      tangent_ofLinearEquiv, tangent_congr _ _ j,
    show l.chart.chart z = RadialLift.euclideanMap a.map z from h.self_of_nhds]
  exact (DFunLike.congr_fun (cyl_pull R _ _) _).trans
    (DFunLike.congr_fun (coneFrame_pullback a z n) _)

theorem collar_frame (l : CollaredExtension a.map) (t : ℝ)
    {B : FramedSubmanifold AmbientSpace AmbientSpace 2}
    (out : ∀ x ∉ disk 4, B.frame =ᶠ[𝓝 x] L.cone.frame)
    (y) (n : y ∉ (l.innerBall t).inside) :
    (B.pushforward (l.innerBall t).chart).frame =ᶠ[𝓝 y] R.cone.frame := by
  let F := (l.innerBall t).chart
  let x := F.symm y
  have g := F.symm.continuousAt (l.mem_innerBall_target t y)
  have ex : x ∉ disk 4 := fun i =>
    n ⟨_, i, F.apply_symm_apply (l.mem_innerBall_target t y)⟩
  filter_upwards [g.eventually (l.eventually_radial_innerBall t _ ex),
      g.eventually (out x ex)] with z hz e
  ext1 v
  obtain ⟨w, r⟩ := (F.tangentIso (l.mem_innerBall_source t (F.symm z))).surjective v
  rw [←r]
  have q := F.apply_symm_apply (l.mem_innerBall_target t z)
  have s := (B.pushforward_frame_apply F (l.mem_innerBall_source t (F.symm z)) w).trans
    ((DFunLike.congr_fun e w).trans (DFunLike.congr_fun hz w).symm)
  erw [q] at s; exact s

def cylinder (l : CollaredExtension a.map) (t : ℝ) (p : t < 0) : UnaryDrawing L R where
  ball _ := l.innerBall t
  disjoint_balls {i j} h := False.elim (h (Subsingleton.elim i j))
  surface := L.cone.pushforward (l.innerBall t).chart
  center_not_mem _ := fun h =>
    L.zero_not_mem_cone (((l.innerBall t).chart.symm_apply_apply (l.mem_innerBall_source t 0)) ▸
      (show (l.innerBall t).chart.symm ((l.innerBall t).chart 0) ∈ _ from
      (L.cone.mem_pushforward _ (l.mem_innerBall_target t _)).mp h))
  collar _ _ _ _ := Eventually.of_forall fun w =>
    ContinuousLinearMap.ext fun x => L.cone.pushforward_frame_apply _ (l.mem_innerBall_source t _) x
  interior _ := by
    rw [(l.reparam_innerBall t).body]
    exact (BallOperations.cylinder R t p).interior 0
  outer_collar z w := l.collar_frame t (fun _ _ => EventuallyEq.rfl) z
    ((l.reparam_innerBall t).inside.symm ▸
      (mt (fun h => (BallOperations.cylinder R t p).interior 0 ((roundPort t).inside_sub h)) w :
       z ∉ (roundPort t).inside))
  compact_exterior := by
    unfold PuncturedSurface.exteriorSurface PuncturedSurface.outside PuncturedSurface.ballInteriors
    dsimp only; rw [iUnion_const]
    have eq : (L.cone.pushforward (l.innerBall t).chart).support ∩ (l.innerBall t).insideᶜ =
        R.cone.support ∩ (l.innerBall t).insideᶜ := by
      ext x; rw [mem_inter_iff, mem_inter_iff, and_congr_left_iff]
      intro h
      rw [← FramedSubmanifold.frame_ne, ← FramedSubmanifold.frame_ne,
        (l.collar_frame t (fun _ _ => (EventuallyEq.rfl (f := L.cone.frame))) _ h).self_of_nhds]
    rw [eq, (l.reparam_innerBall t).inside]
    have b := (BallOperations.cylinder R t p).compact_exterior
    unfold PuncturedSurface.exteriorSurface PuncturedSurface.outside PuncturedSurface.ballInteriors
      BallOperations.cylinder at b
    dsimp only at b; rw [iUnion_const] at b
    exact b

theorem cylinder_spec (l : CollaredExtension a.map) (t : ℝ) (p : t < 0) :
    let d := CollaredExtension.cylinder (a := a) l t p
    (d.ball 0).Reparametrization (roundPort t) a.map ∧ Set.EqOn d.surface.frame R.cone.frame
      (d.ball 0).insideᶜ :=
  ⟨l.reparam_innerBall t, fun _ h =>
    (l.collar_frame t (fun _ _ => (EventuallyEq.rfl (f := L.cone.frame))) _ h).self_of_nhds⟩

end CollaredExtension

end

end OAI.Geometry.Skein.SignedMovie

namespace OAI.Geometry.Skein.SignedMovie

open Skein Function Set Filter Manifold.PartialDiffeomorph
open DiskReading BallOperations
open scoped _root_.Manifold _root_.Topology
noncomputable section

variable {K L R : FramedLink}

/-- Trivial change. -/
def identityChart : BallChart := ⟨refl _ _, by simp, by
  rw [ℬ.chart_preservesOrientation_iff]
  intro x _
  change 0 < ((refl AmbientSpace AmbientSpace).tangent x).det
  rw [tangent_refl]
  change 0 < (LinearMap.id : AmbientSpace →ₗ[ℝ] AmbientSpace).det
  simp
⟩

@[simp] theorem identityChart_body : identityChart.body = closedDisk 4 :=
  image_id ..

@[simp] theorem identityChart_interior : identityChart.inside = disk 4 :=
  image_id ..

theorem changes_of_reparam {f : SphereDiffeomorph} {P B : BallChart} (p : P.Reparametrization B f) :
    let y :=
      P.place B.chart.symm (ℬ.preservesOrientation_symm B.preserves_orientation)
        (p.body ▸ B.body_sub_target)
    BallChart.Extends y f := by
  dsimp only
  refine ⟨?_, ?_, fun x => Eq.trans (congrArg B.chart.symm (p.boundary_eq x))
    (B.chart.symm_apply_apply (B.disk_subset_source (Metric.sphere_subset_closedBall (f x).2)))⟩
  · rw [EmbeddedBall.place_body, p.body]
    exact LeftInvOn.image_image fun x h => B.chart.symm_apply_apply (B.disk_subset_source h)
  · rw [EmbeddedBall.place_inside, p.inside]
    exact LeftInvOn.image_image fun x h => B.chart.symm_apply_apply
      (B.disk_subset_source (Metric.ball_subset_closedBall h))

theorem positiveChart_iff_acts (a : LinkEquiv L R) :
    IsPositiveReparametrization a.map ↔ MovieEvaluation.RealizableReparam a := by
  constructor
  · rintro ⟨b, p⟩
    exact ⟨b, identityChart, p.body.trans identityChart_body.symm,
        p.inside.trans identityChart_interior.symm, p.restriction⟩
  rintro ⟨_, _, p⟩
  exact ⟨_, changes_of_reparam p⟩

variable {f g h : SphereDiffeomorph} {c d : BallChart}

theorem changes_comp (p : BallChart.Extends c f) (q : BallChart.Extends d g)
    (e : ∀ x, g (f x) = h x) :
    BallChart.Extends (c.place d.chart d.preserves_orientation (p.body.symm ▸ d.disk_subset_source))
      h := by
  constructor
  · rw [EmbeddedBall.place_body, p.body]; exact q.body
  · rw [EmbeddedBall.place_inside, p.inside]; exact q.inside
  · intro x
    change d.chart (c.chart _) = _
    rw [p.restriction, q.restriction, e]

theorem positiveChart_comp (p : IsPositiveReparametrization f) (q : IsPositiveReparametrization g)
    (e : ∀ x, g (f x) = h x) : IsPositiveReparametrization h := by
  obtain ⟨_, C⟩ := p; obtain ⟨_, D⟩ := q
  exact ⟨_, changes_comp C D e⟩

open Projection.BallEvaluation RadialCoordinates

def CollaredExtension.identity (L) : CollaredExtension (LinkEquiv.refl L).map where
  chart := identityChart
  extends_boundary := ⟨identityChart_body, identityChart_interior, fun _ => rfl⟩
  mem_source _ := trivial
  mem_target _ := trivial
  agrees_radially x w := by
    have i : x ≠ 0 := by intro h; apply w; rw[h]; simp [disk]
    filter_upwards [isOpen_ne.eventually_mem i] with y a
    change y = ‖y‖ • (direction y : AmbientSpace)
    rw [direction_val a, smul_inv_smul₀ (norm_ne_zero_iff.mpr a)]

end

end OAI.Geometry.Skein.SignedMovie

/-!
## Outer reparameterization on actual balls

Graft with a cylinder with a positive change on its input, then compare to an axial graft
with the reparametrized movie. Product collars here, including on the outgoing sphere for
the *change supplied*.
-/

namespace OAI.Geometry.Skein.SignedMovie

open Skein Function Set Filter Manifold.PartialDiffeomorph
open DiskReading BallOperations
open scoped _root_.Manifold _root_.Topology
noncomputable section

namespace CollaredExtension
variable {K L R : FramedLink} {b : LinkEquiv K R} (l : CollaredExtension b.map)
    (t : ℝ) (p : t < 0) {n : ℕ} {k : Fin n → FramedLink}
    (d : BallDiagram k K)

def rescaleDrawing : BallDiagram k R where
  toPuncturedSurface := d.toPuncturedSurface.push (l.innerBall t).chart (l.innerBall t).preserves_orientation
    (fun x _ => l.mem_innerBall_source t x)
  outer_collar x nx := l.collar_frame t d.outer_collar x (fun h =>
    nx ((l.cylinder t p).interior 0 ((l.innerBall t).inside_sub h)))
  interior i := by
    dsimp only [PuncturedSurface.push];rw [EmbeddedBall.place_body]
    exact (image_mono ((d.interior i).trans Metric.ball_subset_closedBall)).trans
      ((l.cylinder t p).interior 0)
  compact_exterior := by
    let P := l.innerBall t
    let F := P.chart
    erw [PuncturedSurface.push_exteriorSurface, show P.chart.source = univ from eq_univ_of_forall
      (fun x => l.mem_innerBall_source t x), univ_inter]
    let d' := l.cylinder t p
    have outside (x : AmbientSpace) (h : x ∉ P.inside) :
        x ∈ F '' d.exteriorSurface ↔ x ∈ d'.exteriorSurface := by
      let w := F.symm x
      have e : F w = x := F.apply_symm_apply (l.mem_innerBall_target ..)
      have j : w ∉ disk 4 := fun u => h ⟨_, u, e⟩
      have out : w ∈ d.outside := by
        intro r
        obtain ⟨i, v⟩ := mem_iUnion.mp r
        exact j (d.interior i ((d.ball i).inside_sub v))
      have ex : x ∈ d'.outside := by
        intro r
        obtain ⟨_, v⟩ := mem_iUnion.mp r
        exact h v
      rw [PuncturedSurface.exteriorSurface, PuncturedSurface.exteriorSurface, mem_inter_iff,
          and_iff_left ex,
        show x ∈ d'.surface.support ↔ w ∈ K.cone.support from
          FramedSubmanifold.mem_pushforward _ _ (l.mem_innerBall_target ..), ←FramedSubmanifold.frame_ne,
        ←(d.outer_collar _ j).self_of_nhds, FramedSubmanifold.frame_ne]
      constructor
      · rintro ⟨y, i, k⟩
        have : y = w := (F.symm_apply_apply (l.mem_innerBall_source t y)).symm.trans
          (congrArg F.symm k)
        exact this ▸ i.1
      exact fun u => ⟨w, ⟨u, out⟩, e⟩
    change IsCompact (F '' d.exteriorSurface ∩ closedDisk 4)
    suffices e : F '' d.exteriorSurface ∩ closedDisk 4 =
        F '' (d.exteriorSurface ∩ closedDisk 4) ∪ (d'.exteriorSurface ∩ closedDisk 4) by
      rw [e]
      exact (d.compact_exterior.image (continuous_iff_continuousAt.mpr
        (show ∀ x, ContinuousAt F x from fun x => F.continuousAt (l.mem_innerBall_source ..)))).union d'.compact_exterior
    refine Subset.antisymm (fun x h => ?_) ?_
    · by_cases o : x ∈ P.inside
      swap; exact Or.inr ⟨(outside x o).mp h.1, h.2⟩
      obtain ⟨w, a, rfl⟩ := o
      obtain ⟨y, s, q⟩ := h.1
      have e : y = w := F.injOn (l.mem_innerBall_source t y) (l.mem_innerBall_source t w) q
      exact Or.inl ⟨w, ⟨e ▸ s, Metric.ball_subset_closedBall a⟩, rfl⟩
    rintro x (⟨y,⟨a,z⟩,rfl⟩|⟨m,u⟩)
    · exact ⟨mem_image_of_mem _ a, Metric.ball_subset_closedBall
          (d'.interior 0 (mem_image_of_mem _ z))⟩
    exact ⟨(outside _ (fun h => m.2 (mem_iUnion.mpr ⟨0, h⟩))).mpr m, u⟩

theorem cylinder_comp : IsComposite (l.cylinder t p) d (l.rescaleDrawing t p d) where
  slot _ := .refl _
  outside x hx := ((l.cylinder_spec t p).2 hx).trans
    (l.collar_frame t d.outer_collar x hx).self_of_nhds.symm
  inside _ _ := rfl

variable {k' : Fin n → FramedLink}
    (e : BallDiagram k' R) (g : ∀ i, LinkEquiv (k i) (k' i))

/-- Compare with an axial graft. -/
theorem rescaleDrawing_reparam (a : BallChart.TransportsDrawing l.chart b g d e) :
    let r := l.rescaleDrawing t p d
    let s := (identity R).rescaleDrawing (b := .refl R) t p e
    (∀ i, (r.ball i).Reparametrization (s.ball i) (g i).map) ∧
    ∀ x, (∀ i, x ∉ (r.ball i).inside) → r.surface.frame x = s.surface.frame x := by
  let r := l.rescaleDrawing t p d
  let s := (identity R).rescaleDrawing (b := .refl R) t p e
  let m := l.cylinder t p
  constructor
  · intro i
    have E := (a.inputs i).place (roundPort t).chart (roundPort t).preserves_orientation
      (fun _ _ => trivial) (fun _ _ => trivial)
    show (r.ball i).Reparametrization (s.ball i) _
    refine ⟨?_, ?_, E.boundary_eq⟩
    · exact E.body
    · exact E.inside
  intro x hx
  by_cases h : x ∈ (l.innerBall t).inside
  swap
  · have h' : x ∉ ((identity R).innerBall t).inside := by
      rw [((identity R).reparam_innerBall t).inside, ← (l.reparam_innerBall t).inside]
      exact h
    exact (l.collar_frame t d.outer_collar _ h).self_of_nhds.trans
      ((identity R).collar_frame t e.outer_collar _ h').self_of_nhds.symm
  obtain ⟨y, w, rfl⟩ := h
  have A := a.frame y (Metric.ball_subset_closedBall w) (fun i j =>
    hx i (show (l.innerBall t).chart y ∈ (r.ball i).inside by
      unfold r rescaleDrawing
      dsimp only [PuncturedSurface.push]
      rw [EmbeddedBall.place_inside]
      exact mem_image_of_mem _ j))
  let X := (l.innerBall t).chart
  let Y := ((identity R).innerBall t).chart
  have txy : X.tangent y = (Y.tangent (l.chart.chart y)).comp (l.chart.chart.tangent y) := by
    rw [←tangent_trans _ _ (x := y) ⟨l.mem_source y, (identity R).mem_innerBall_source t _⟩]
    exact tangent_congr _ _ (Eventually.of_forall fun _ => rfl)
  show (d.surface.pushforward X).frame (X y) = (e.surface.pushforward Y).frame (Y (l.chart.chart y))
  ext1 u
  obtain ⟨v, j⟩ := (X.tangentIso (x := y) (l.mem_innerBall_source t y)).surjective u
  rw [← show X.tangent y v = u from j, d.surface.pushforward_frame_apply X
      (l.mem_innerBall_source t y) v]
  rw [←A]
  rw [txy]
  exact (e.surface.pushforward_frame_apply Y ((identity R).mem_innerBall_source t _) _).symm

end CollaredExtension

end

end OAI.Geometry.Skein.SignedMovie

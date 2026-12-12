import OAI.Geometry.Skein.DiskReading
import OAI.Geometry.Skein.Projection.EmbeddedBalls

/-!
Represent a ball filling by conical charts and a surface map. Check compatibility with changes of
inputs and substitution.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace BallEvaluation
open DiskReading

lemma regularCone(L : FramedLink) : RegularCone (coordinateSurface L.cone) := by
 let W := coordinateSurface L.cone
 have z : 0 ∉ W.support := (fun h => L.zero_not_mem_cone (by change euclideanEquiv 0 ∈ L.cone.support at h;rwa[map_zero euclideanEquiv] at h))
 have b(x)(n : (x : SpaceTime) ≠ 0) : FramedLocus.RegularAt (fun _ : ℝ => framedLocus W) 0 x :=
   regularAt_coordinateSurface _ fun v =>
      not_frequently.mp (mem_closure_iff_frequently.not.mp
         (fun w=>v (L.cone_closed_away_from_zero (fun e=>n (euclideanEquiv.injective (by rw[e,map_zero]))) w)))
 have j(k : ℝ)(p : 0 < k)(x) : PullsBackAt W W (k • ·) x := by
    let u := Manifold.PartialDiffeomorph.ofLinearEquiv (radialDilation (Real.log k))
    refine (pullsBackAt u (show euclideanEquiv x ∈ u.source from trivial)
      (S := L.cone) (T := L.cone) (by
        dsimp only [u];rw [Manifold.PartialDiffeomorph.tangent_ofLinearEquiv];exact cyl_pull ..)).resp ?_
    exact Eventually.of_forall fun y => by
       change _ = euclideanEquiv.symm (radialDilation _ _)
       rw [radialDilation_apply, Real.exp_log p, map_smul, euclideanEquiv.symm_apply_apply]

 refine ⟨⟨zeroOffSupport_coordinateSurface _, z, ?_, fun _ q _ => (j _ q _).agrees_pullback
       (zeroOffSupport_coordinateSurface _) (zeroOffSupport_coordinateSurface _)⟩, b⟩
 intro x
 by_cases m : x ∈ W.support
 swap
 · change W.conormal x x = _
   rw [zeroOffSupport_coordinateSurface _ _ m];rfl

 obtain ⟨f, u, d, e⟩ := (b _ (ne_of_mem_of_not_mem m z)).form m
 let g := fun x => f (0, x)
 have h : HasFDerivAt g (W.conormal x) x := by
   have y := e.self_of_nhds m
   change fderiv ℝ g x = W.conormal x at y
   rw[←y]
   exact ((u.self_of_nhds.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
       (by simp)).hasFDerivAt
 let t := fun k : ℝ => k • x
 have l : t 1 = x := one_smul _ _
 have k:HasDerivAt t x 1:=by simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
 have p : g∘t=ᶠ[𝓝 1]fun _ => 0 := by
    filter_upwards [isOpen_Ioi.eventually_mem (zero_lt_one' ℝ),
     (continuousAt_const.prodMk k.continuousAt).eventually (l.symm ▸ d)] with y v w
    exact w.mp ((j y v _).mem.mpr m)
 exact ((show HasFDerivAt g (W.conormal x) (t 1) from by rwa[l]).comp_hasDerivAt 1 k
    |>.congr_of_eventuallyEq p.symm).unique (hasDerivAt_const ..)

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

open Manifold.PartialDiffeomorph RadialCoordinates ProductCharts
namespace BallEvaluation.RadialLift

def map(f : SphereDiffeomorph) : Iso := radial.symm.trans
    ((prod (refl ℝ ℝ) f.toPartialDiffeomorph).trans radial)

lemma mem_source(f : SphereDiffeomorph) (x : AmbientSpace) (e : x ≠ 0) : x ∈ (map f).source :=
  ⟨e, ⟨⟨trivial, trivial⟩, trivial⟩⟩

def euclideanMap(f : SphereDiffeomorph) (x : AmbientSpace) : AmbientSpace :=
  ‖x‖ • (f (direction x) : AmbientSpace)

lemma euclideanMap_eq(f : SphereDiffeomorph) {x : AmbientSpace} (i : x ≠ 0) :
    euclideanMap f x = map f x := by
 change _ = Real.exp (Real.log ‖x‖) • (f _ : AmbientSpace)
 rw [Real.exp_log (norm_pos_iff.mpr i)]
 rfl

lemma norm_euclideanMap(f : SphereDiffeomorph) (x) : ‖euclideanMap f x‖ = ‖x‖ := by
  simp[euclideanMap, norm_smul]

lemma left_inv(f g : SphereDiffeomorph)
 (e : ∀x, g (f x) = x) (x : AmbientSpace) :
 euclideanMap g (euclideanMap f x) = x := by
 unfold euclideanMap
 by_cases i : x = 0
 · simp[i]
 have t : euclideanMap f x ≠ 0 := norm_pos_iff.mp (by rw[norm_euclideanMap];exact norm_pos_iff.mpr i)
 have j : direction (euclideanMap f x) = f (direction x) := by
   apply Subtype.ext
   rw[direction_val t, norm_euclideanMap, euclideanMap, inv_smul_smul₀ (norm_ne_zero_iff.mpr i)]
 change euclideanMap g (euclideanMap f x) = x
 conv_lhs => unfold euclideanMap;change ‖euclideanMap f x‖ • (g (direction (euclideanMap f x)) : AmbientSpace)
 rw[norm_euclideanMap, j, e, direction_val i, smul_inv_smul₀ (norm_ne_zero_iff.mpr i)]

def coordinateMap(f : SphereDiffeomorph) (x : SpaceTime) : SpaceTime :=
  euclideanEquiv.symm (euclideanMap f (euclideanEquiv x))

lemma radiusPreserving (f : SphereDiffeomorph) :
    RadialIsotopy.RadiusPreserving (RadialLift.coordinateMap f) := by
 refine ⟨fun x => by rw[euclideanRadius, RadialLift.coordinateMap, euclideanEquiv.apply_symm_apply, norm_euclideanMap];rfl, ?_⟩
 intro x y
 have v:euclideanEquiv x≠0:=by simpa using y
 exact ((locallyInvertible_coordinateMap _ (RadialLift.mem_source f _ v)).smoothNear.and
     ((euclideanEquiv.continuous.continuousAt.eventually (isOpen_ne.eventually_mem v)).mono
   fun z j => (show RadialLift.coordinateMap f z = BallEvaluation.coordinateMap (map f) z from congrArg euclideanEquiv.symm (euclideanMap_eq _ j))).eventually_nhds).mono fun _ p =>
      p.1.congr_of_eventuallyEq p.2

lemma coordinateMap_smul (f : SphereDiffeomorph) (k : ℝ) (p : 0 < k) (x : SpaceTime) :
    RadialLift.coordinateMap f (k • x) = k • RadialLift.coordinateMap f x := by
 unfold RadialLift.coordinateMap euclideanMap
 by_cases y : x = 0
 · simp[y]
 have v:euclideanEquiv x≠0:=by simpa using y
 have w : direction (k • euclideanEquiv x) = direction (euclideanEquiv x) := by
    apply Subtype.ext
    rw [direction_val (smul_ne_zero p.ne' v), direction_val v, norm_smul, smul_smul]
    simp [p.ne', abs_of_pos p]
 rw[map_smul euclideanEquiv, w, norm_smul, Real.norm_eq_abs, abs_of_pos p, mul_smul, map_smul]

lemma exists_ambientMap(f : SphereDiffeomorph) :
  ∃g : AmbientHomeomorph, (g : SpaceTime→SpaceTime) = RadialLift.coordinateMap f ∧
    RadialIsometry g := by

 obtain ⟨g, e, _, s⟩ :=
   RadialIsotopy.exists_homeomorph (radiusPreserving f) (radiusPreserving f.symm)
    (fun z => by rw[RadialLift.coordinateMap, RadialLift.coordinateMap, euclideanEquiv.apply_symm_apply, left_inv f _ f.symm_apply_apply, euclideanEquiv.symm_apply_apply])
    (fun z => by rw[RadialLift.coordinateMap, RadialLift.coordinateMap, euclideanEquiv.apply_symm_apply, left_inv f.symm _ f.apply_symm_apply, euclideanEquiv.symm_apply_apply])
 exact ⟨g, e, ⟨by rw[e];exact (radiusPreserving _).same, by rw[e];exact coordinateMap_smul _, s⟩⟩

def ambientMap(f : SphereDiffeomorph) : AmbientHomeomorph := (exists_ambientMap f).choose

lemma ambientMap_spec(f) :
    (ambientMap f : SpaceTime→SpaceTime) = RadialLift.coordinateMap f ∧ RadialIsometry
      (ambientMap f) :=
  (exists_ambientMap f).choose_spec

lemma on_unitSphere(f) (x : SpaceTime) (h : euclideanRadius x = 1) :
    euclideanEquiv (ambientMap f x) = (f (direction (euclideanEquiv x)) : AmbientSpace) ∧
      (direction (euclideanEquiv x) : AmbientSpace) = euclideanEquiv x := by
 rw[(ambientMap_spec f).1, RadialLift.coordinateMap, euclideanEquiv.apply_symm_apply, euclideanMap,
     show ‖euclideanEquiv x‖ = 1 from h, one_smul]
 exact ⟨rfl, by rw[direction_val (norm_ne_zero_iff.mp (show euclideanRadius x ≠ 0 from h ▸ one_ne_zero)), show ‖euclideanEquiv x‖ = 1 from h, inv_one, one_smul]⟩

lemma pullsBackAt {L K} (f : LinkEquiv L K) :
   ∀x, PullsBackAt (coordinateSurface K.cone) (coordinateSurface L.cone) (ambientMap f.map) x := by
 intro x
 by_cases y : x = 0
 · subst y
   exact PullsBackAt.of_not_mem (by rw[(ambientMap_spec _).2.apex];exact (regularCone _).avoidsOrigin) (regularCone _).avoidsOrigin
 have v:euclideanEquiv x≠0:=by simpa using y
 refine PullsBackAt.resp (BallEvaluation.pullsBackAt (map f.map) (RadialLift.mem_source f.map _ v)
     ?_) ((euclideanEquiv.continuous.continuousAt.eventually (isOpen_ne.eventually_mem v)).mono
     fun _ y => by
   rw[(ambientMap_spec _).1]; exact congrArg euclideanEquiv.symm (euclideanMap_eq _ y))
 let z := (radial.symm (euclideanEquiv x))
 rw [show euclideanEquiv x = radial z from (radial.apply_symm_apply v).symm]

 let R := prod (refl ℝ ℝ) f.map.toPartialDiffeomorph
 have e : (map f.map).tangent (radial z) ∘L radial.tangent z =
    radial.tangent (R z) ∘L R.tangent z := by
    rw [←tangent_trans radial (map f.map) (x := z) ⟨trivial, RadialLift.mem_source _ _
          (DiskReading.radial_ne_zero _)⟩,
        ←tangent_trans R radial (x := z) ⟨⟨trivial, trivial⟩, trivial⟩]
    apply tangent_congr
    exact Eventually.of_forall fun _ => by
       change radial (R (radial.symm (radial _))) = radial _
       rw[radial.symm_apply_apply (by trivial)];rfl
 apply ContinuousLinearMap.ext; intro t
 obtain ⟨w, g⟩ := (radial.tangentIso (x := z) (by trivial)).surjective t
 change (radial.tangent z) w = t at g
 rw[←g]
 change K.cone.frame _ (((map f.map).tangent _ ∘L _) _) = _
 rw[e]
 change K.cone.frame (radial (R (radial.symm (radial z)))) _ = _
 rw [radial.symm_apply_apply (by trivial)]
 refine Eq.trans (K.cone_frame (R z).1 _ _)
    (Eq.trans ?_ (L.cone_frame z.1 _ _).symm)
 unfold R
 rw [tangent_prod _ _ (show z ∈ R.source from ⟨trivial, trivial⟩), ←f.carries]
 exact L.sheet.pushforward_frame_apply _ (show z.2 ∈ f.map.toPartialDiffeomorph.source from trivial)
   w.2

end BallEvaluation.RadialLift

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

open DiskReading
namespace BallEvaluation

abbrev Port := Skein.EmbeddedBall ℬ

abbrev AmbientHomeomorph.ExtendsPort(t : Port) (f : Projection.AmbientHomeomorph) : Prop :=
  (f : SpaceTime→SpaceTime)=ᶠ[𝓝ˢ (euclideanRadius.closedBall 1)] BallEvaluation.coordinateMap
    t.chart

abbrev RepresentsPort(t : Port) (G : Projection.EmbeddedBall) : Prop :=
  AmbientHomeomorph.ExtendsPort t G.chart

theorem exists_ball (t : Port) (R : ParametrizedCone) :
    ∃G : Projection.EmbeddedBall, RepresentsPort t G ∧ G.cone = R := by
 have i : ∀x ∈ euclideanRadius.closedBall 1, euclideanEquiv x ∈ t.chart.source :=
   fun _ y => t.disk_subset_source ((mem_closedDisk_iff _).mpr y)
 obtain ⟨g, h, e⟩ :=
   MatrixPaths.extends_near_compact (show (0 : SpaceTime) ∈
       euclideanRadius.closedBall 1 from euclideanRadius.zero.le.trans zero_le_one)
     (euclideanRadius.compact_closedBall 1) (euclideanRadius.convex 1)
     (fun x b => locallyInvertible_coordinateMap t.chart (i _ b))
     (positive_coordinateMap _ t.preserves_orientation (i 0 (euclideanRadius.zero.le.trans zero_le_one)))
     (fun _ hx _ hy k => euclideanEquiv.injective
       (t.chart.injOn_source (i _ hx) (i _ hy) (euclideanEquiv.symm.injective k)))
 exact ⟨⟨R, g, h.toSmoothInvertible, h.pos _⟩, e, rfl⟩

variable {t u : Port} {G H : Projection.EmbeddedBall}

lemma RepresentsPort.chart_eq(h : RepresentsPort t G) {x : SpaceTime} (i : euclideanRadius x ≤ 1) :
   euclideanEquiv (G.chart x) = t.chart (euclideanEquiv x) :=
   ((congrArg euclideanEquiv (EventuallyEq.eq_of_nhds (show (G.chart : SpaceTime→SpaceTime)=ᶠ[𝓝 x]
           BallEvaluation.coordinateMap t.chart from eventually_nhdsSet_iff.mp h x i))).trans
       (euclideanEquiv.apply_symm_apply _))

lemma RepresentsPort.mem_closedBall (h : RepresentsPort t G) (x) :
    euclideanEquiv x ∈ t.body ↔ x ∈ G.closedBall := by
  constructor
  · rintro ⟨w, m, q⟩
    obtain ⟨z, rfl⟩ := euclideanEquiv.surjective w
    have s := (mem_closedDisk_iff z).mp m
    rw [←euclideanEquiv.injective ((h.chart_eq s).trans q)]
    change G.radius _ ≤ 1
    rwa [G.radius_chart]
  obtain ⟨y, rfl⟩ := G.chart.surjective x
  intro k; change G.radius _ ≤ 1 at k; rw [G.radius_chart] at k
  exact ⟨_, (mem_closedDisk_iff _).mpr k, (h.chart_eq k).symm⟩

lemma RepresentsPort.mem_interior (h : RepresentsPort t G) (x) :
    euclideanEquiv x ∈ t.inside ↔ x ∈ G.interior := by
  constructor
  · rintro ⟨w, m, q⟩
    obtain ⟨z, rfl⟩ := euclideanEquiv.surjective w
    have s := (mem_disk_iff z).mp m
    rw [←euclideanEquiv.injective ((h.chart_eq s.le).trans q)]
    change G.radius _ < 1
    rwa [G.radius_chart]
  obtain ⟨y, rfl⟩ := G.chart.surjective x
  intro k; change G.radius _ < 1 at k; rw [G.radius_chart] at k
  exact ⟨_, (mem_disk_iff _).mpr k, (h.chart_eq k.le).symm⟩

lemma RepresentsPort.center_eq (h : RepresentsPort t G) : euclideanEquiv G.center = t.center ℬ := by
   simpa[Skein.EmbeddedBall.center] using h.chart_eq (euclideanRadius.zero.le.trans zero_le_one)

lemma RepresentsPort.same(h : RepresentsPort t G) (e : t.SameGerm u) : RepresentsPort u G := by
   apply eventually_nhdsSet_iff.mpr
   intro x i
   exact (show (G.chart:SpaceTime→SpaceTime)=ᶠ[𝓝 x]BallEvaluation.coordinateMap t.chart from eventually_nhdsSet_iff.mp h _ i).trans <|
      (euclideanEquiv.continuous.continuousAt.eventually (e _ ((mem_closedDisk_iff _).mpr i)).eventually).mono
        fun _ y => congrArg euclideanEquiv.symm y

variable {f : SphereDiffeomorph}

lemma balls_agree(h : RepresentsPort t G) (k : RepresentsPort u H) (e : u.Reparametrization t f) :
   G.closedBall = H.closedBall ∧ G.interior = H.interior ∧ ∀x, euclideanRadius x = 1→H.chart x =
     G.chart (RadialLift.ambientMap f x) := by
 refine ⟨ Set.ext fun x=>by rw[←h.mem_closedBall,←k.mem_closedBall,e.body],
          Set.ext fun x=>by rw[←h.mem_interior,←k.mem_interior,e.inside],?_⟩
 intro x i
 obtain ⟨a, b⟩ := RadialLift.on_unitSphere f x i
 apply euclideanEquiv.injective
 rw [k.chart_eq i.le, h.chart_eq (((RadialLift.ambientMap_spec f).2.radius x).le.trans i.le), a]
 nth_rw 1 [←b]
 exact e.boundary_eq _

theorem extends_radial_lift (e : u.Reparametrization t f) :
    PositiveAtInfinity (RadialLift.ambientMap f) := by
 obtain ⟨F, S, M, a, b, c, d⟩ :=
   (regularCone FramedLink.empty).exists_cone_presentation 0 (fun y => (y rfl).elim)
 let R : ParametrizedCone :=
   ⟨⟨M, S, a.locallyInvertible⟩, _, regularCone FramedLink.empty, a, b.positiveAtInfinity, c⟩

 obtain ⟨G, h, _⟩ := exists_ball t R
 obtain ⟨H, k, _⟩ := exists_ball u R
 obtain ⟨_, o, i⟩ := balls_agree h k e
 have p : RadialExtension.CompatibleExtension (G.chart.symm * H.chart) (RadialLift.ambientMap f) :=
    ⟨(RadialLift.ambientMap_spec _).2, EquivalentBalls.invertible_transition _ _, EquivalentBalls.positive_transition _ _,
      fun _ y => G.chart.symm_apply_eq.mpr (i _ y), fun x y => by
       exact le_of_not_gt fun v => y.not_gt (by
         have m : H.chart x ∈ G.interior := v
         rw [o] at m
         change H.radius _ < 1 at m;rwa[H.radius_chart] at m)⟩
 exact p.positiveAtInfinity

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

open DiskReading
namespace BallEvaluation
/-- Chosen presentation of actual rim link by marked colour. -/
structure ConePresentation extends ParametrizedCone where
 rimLink : FramedLink
 surface_eq : surface = coordinateSurface rimLink.cone

lemma exists_conePresentation (L : FramedLink) : ∃d : ConePresentation, d.rimLink = L := by
 obtain ⟨_, _, _, m, n, d, _⟩ := (regularCone L).exists_cone_presentation 0 (fun i => (i rfl).elim)
 exact ⟨⟨⟨⟨_, _, m.locallyInvertible⟩, _, regularCone L, m, n.positiveAtInfinity, d⟩, _, rfl⟩, rfl⟩

structure InputBall where
 port : Port
 presentation : ConePresentation

namespace InputBall

abbrev link(x : InputBall) := x.presentation.rimLink

abbrev genericLink(x : InputBall) := x.presentation.link

def Apart(x y : InputBall) := Disjoint x.port.body y.port.body

def interiors(l : List InputBall):=⋃g ∈ l, g.port.inside

lemma mem_interiors {y : AmbientSpace} {l : List InputBall} :
    y ∈ interiors l ↔ ∃x ∈ l, y ∈ x.port.inside := by
  simp[interiors]

def SamePresentation(x y : InputBall) : Prop :=
  x.presentation = y.presentation ∧ x.port.SameGerm y.port

def Represents(x : InputBall) (g : Projection.EmbeddedBall) : Prop :=
  RepresentsPort x.port g ∧ g.cone = x.presentation.toParametrizedCone

structure Collar(x : InputBall) (S : FramedSheet) : Prop where
  none : x.port.center ℬ ∉ S.support
  collar(z : AmbientSpace)(h : z ∈ closedDisk 4) :
    ∀ᶠ y in 𝓝 z, ((S.frame (x.port.chart y)).comp (x.port.chart.tangent y)) = x.link.cone.frame y

end InputBall

structure ValidSheet (d : ConePresentation) (l : List InputBall) (S : FramedSheet) : Prop where
  collar(x)(m : x ∈ l) : x.Collar S
  interior_(x)(m : x ∈ l) : x.port.body ⊆ disk 4
  disjoint : l.Pairwise InputBall.Apart
  outerCollar(x : AmbientSpace)(m : x ∉ disk 4) : S.frame=ᶠ[𝓝 x] d.rimLink.cone.frame
  avoidsCenter(x)(w : x ∉ S.support)(e : x ∉ InputBall.interiors l) : ∀ᶠ z in 𝓝 x, z ∉ S.support
-- From closed support away. can prove separately.

open InputBall
variable {d : ConePresentation} {l : List InputBall} {S : FramedSheet}

lemma locally_pullsBack {x : InputBall} {g : Projection.EmbeddedBall}
    (m : x.Collar S) (v : Represents x g)
    (z : SpaceTime)(h : euclideanRadius z ≤ 1) :
    ∀ᶠ y in 𝓝 z, PullsBackAt (coordinateSurface S) g.cone.surface g.chart y := by
  rw [v.2, x.presentation.surface_eq]
  let j := (mem_closedDisk_iff z).mpr h

  filter_upwards [euclideanEquiv.continuous.continuousAt.eventually (m.collar _ j),
     euclideanEquiv.continuous.continuousAt.eventually
       (x.port.chart.open_source.eventually_mem (x.port.disk_subset_source j)),
     (show (g.chart : SpaceTime→SpaceTime)=ᶠ[𝓝 z] BallEvaluation.coordinateMap x.port.chart from eventually_nhdsSet_iff.mp v.1 _ h).eventually_nhds]
     with y k s n
  exact (pullsBackAt _ s k).resp n

lemma ValidSheet.ballPresentation {q} (v : ValidSheet d l S)
    (f : List.Forall₂ InputBall.Represents l q) :
  BallPresentation q d.toParametrizedCone (coordinateSurface S) ∧
    ExteriorCone.Hidden q d.toParametrizedCone (coordinateSurface S) := by

 have u : ExteriorCone.Hidden q d.toParametrizedCone (coordinateSurface S) := by
    refine ⟨?_, ?_⟩
    · intro x y
      rw [d.surface_eq]
      have r := v.outerCollar _ fun h => not_lt.mpr y ((mem_disk_iff _).mp h)
      exact (euclideanEquiv.continuous.continuousAt.eventually r.eventually).mono fun _ s => agreeAt
        s
    intro g h
    obtain ⟨x, y, m, _⟩ := forall₂_exists_left f g h
    apply le_of_lt;apply (mem_disk_iff _).mp;apply v.interior_ _ y
    rw [m.center_eq]
    exact x.port.center_body ℬ
 have a(x)(j : x ∈ q) := forall₂_exists_left f x j
 refine ⟨⟨zeroOffSupport_coordinateSurface _, fun x e => ?_,
       (euclideanRadius.tendsto_atTop.eventually (eventually_ge_atTop 1)).mono
      (fun _ h => (u.tops _ h).self_of_nhds), fun g j => ?_, ?_⟩, u⟩

 · apply regularAt_coordinateSurface; intro j
   by_cases y : euclideanEquiv x ∈ interiors l
   swap
   · exact v.avoidsCenter _ j y
   obtain ⟨t, m, r⟩ := mem_interiors.mp y
   obtain ⟨g, w, h⟩ := forall₂_exists_right f t m
   obtain ⟨z, rfl⟩ := g.chart.surjective x
   let c :=
     locally_pullsBack (v.collar _ m) h z ((g.radius_chart _).symm ▸ le_of_lt
         ((h.1.mem_interior _).mp r))

   let reg := g.cone.regularCone.reg z (fun p => e g w (by rw[p]))
   let o : ∀ᶠ x in 𝓝 z, x ∉ g.cone.surface.support :=
      (continuousAt_const.prodMk continuousAt_id).eventually
        (reg.away (mt c.self_of_nhds.mem.mpr j))
   erw [←(g.chart.trans euclideanEquiv.toHomeomorph).map_nhds_eq z]
   exact (c.and o).mono fun _ y => mt y.1.mem.mp y.2

 · obtain ⟨_, h, w⟩ := a _ j; exact locally_pullsBack (v.collar _ h) w
 have w := map_eq_of_forall₂ f (fun t => euclideanEquiv ⁻¹' t.port.body) EmbeddedBall.closedBall
   (fun _ _ e => Set.ext fun _ => e.1.mem_closedBall _)
 have y : (l.map fun t => euclideanEquiv ⁻¹' t.port.body).Pairwise Disjoint :=
   List.pairwise_map.mpr <| v.disjoint.imp fun h=>h.preimage _
 rw [w] at y
 have r := List.pairwise_map.mp y;exact r

lemma Collar.ok {x : InputBall} (z : x.port.center ℬ ∉ S.support)
   (c : ∀a ∈ closedDisk 4, a ≠ 0→ ∀ᶠ b in 𝓝 a,
      ((S.frame (x.port.chart b)).comp (x.port.chart.tangent b)) = x.link.cone.frame b) :
   x.Collar S := by
 refine ⟨z, fun a h => ?_⟩
 by_cases v : a = 0
 swap
 · exact c _ h v
 subst a
 filter_upwards [Metric.isOpen_ball.eventually_mem (show (0 : AmbientSpace) ∈
       disk 4 by simp [disk])] with y p
 by_cases w : y = 0
 · subst y
   erw [S.frame_zero_off_support _ z, x.link.cone.frame_zero_off_support _ x.link.zero_not_mem_cone];rfl
 exact (c y (Metric.ball_subset_closedBall p) w).self_of_nhds

lemma ValidSheet.holds
   (cl : ∀x ∈ l, x.Collar S)(u : ∀x ∈ l, (InputBall.port x).body ⊆ disk 4)
   (a : l.Pairwise Apart)
   (o : ∀x ∉ disk 4, S.frame=ᶠ[𝓝 x] d.rimLink.cone.frame)
   (w : IsCompact (S.support ∩ (interiors l)ᶜ ∩ closedDisk 4)) : ValidSheet d l S := by
 refine ⟨cl, u, a, o, ?_⟩
 intro x m e
 by_cases y : x ∈ disk 4
 swap

 · have j:x≠0:=fun p=> by simp[p,disk] at y
   have p : x ∉ d.rimLink.cone.support := by
      rw [←FramedSubmanifold.frame_ne, ←(o _ y).eq_of_nhds, FramedSubmanifold.frame_ne]
      exact m
   have n:∀ᶠ t in 𝓝 x,t∉d.rimLink.cone.support:=not_frequently.mp <| by
      rw [←mem_closure_iff_frequently]
      exact fun h => p (d.rimLink.cone_closed_away_from_zero j h)
   exact ((o _ y).eventually.and n).mono fun z h => by
      rw [←FramedSubmanifold.frame_ne, h.1, FramedSubmanifold.frame_ne];exact h.2

 by_cases r : ∃i ∈ l, x ∈ (port i).body
 · obtain ⟨i, n, z, h, rfl⟩ := r
   have s := (i.port.disk_subset_source h)
   have j : z ≠ 0 := fun u => e (mem_interiors.mpr ⟨i, n, u.symm ▸ i.port.center_inside ℬ⟩)
   have v (k)(b : k ∈ i.port.chart.source)
      (p : (S.frame (i.port.chart k)).comp (i.port.chart.tangent k) = i.link.cone.frame k) :
      i.port.chart k ∈ S.support ↔ k ∈ i.link.cone.support := by
      obtain ⟨_, rfl⟩ := euclideanEquiv.surjective k
      have := (pullsBackAt _ b p).mem
      unfold coordinateSurface BallEvaluation.coordinateMap at this
      change (euclideanEquiv (euclideanEquiv.symm _) ∈ S.support) ↔ _ at this
      rwa[euclideanEquiv.apply_symm_apply] at this

   have n' : z ∉ closure (i.link.cone.support) :=
       fun d => m ((v _ s ((cl _ n).collar _ h |>.self_of_nhds)).mpr
          (i.link.cone_closed_away_from_zero j d))
   erw [←i.port.chart.toOpenPartialHomeomorph.map_nhds_eq s]
   rw [eventually_map]
   filter_upwards [isClosed_closure.isOpen_compl.eventually_mem n',
     i.port.chart.open_source.eventually_mem s, (cl _ n).collar _ h] with w v' b j
   exact fun m => v' (subset_closure ((v _ b j).mp m))

 push Not at r
 filter_upwards [Metric.isOpen_ball.eventually_mem y,
      w.isClosed.isOpen_compl.eventually_mem (show x ∉ (S.support ∩ _ ∩ _) from fun y => m y.1.1),
      (Filter.eventually_all_finite (List.finite_toSet l)).mpr (fun i j =>
        (port i).body_closed.isOpen_compl.eventually_mem (r _ j))]
    with t i q g
 intro p
 exact q ⟨⟨p, by intro e; obtain ⟨a, m, n⟩ := mem_interiors.mp e; exact g _ m (a.port.inside_sub n)⟩,
     Metric.ball_subset_closedBall i⟩

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

open DiskReading
namespace BallEvaluation
open InputBall

def EquivalentInputs(x y : InputBall) : Prop :=
  ∃F : LinkEquiv x.link y.link, x.port.Reparametrization y.port F.map ∧
    y.genericLink = x.genericLink ∧ y.presentation.chart =
      RadialLift.ambientMap F.map*x.presentation.chart

lemma EquivalentInputs.refl (x) : EquivalentInputs x x := by
 refine ⟨.refl _, .of_same (.refl _), rfl, ?_⟩
 suffices e: RadialLift.ambientMap (LinkEquiv.refl x.link).map=1 by rw[e,one_mul]
 ext1 y
 rw [(RadialLift.ambientMap_spec _).1]
 unfold RadialLift.coordinateMap RadialLift.euclideanMap
 change euclideanEquiv.symm (‖euclideanEquiv y‖ • (RadialCoordinates.direction _ : AmbientSpace)) =
   y
 by_cases i : (euclideanEquiv y) = 0
 · exact euclideanEquiv.injective (by simp [i])
 rw [RadialCoordinates.direction_val i, smul_inv_smul₀ (norm_ne_zero_iff.mpr i),
     euclideanEquiv.symm_apply_apply]

lemma equivalent_balls_of_reparametrization {x y : InputBall} {g h : Projection.EmbeddedBall}
   (w : EquivalentInputs x y)(s : x.Represents g)(u : y.Represents h) :
   EquivalentBalls h g := by
 obtain ⟨f, m, j, k⟩ := w
 obtain ⟨i, p, r⟩ := balls_agree u.1 s.1 m
 refine ⟨i, p, ?_, _, ⟨(RadialLift.ambientMap_spec f.map).2, extends_radial_lift m, ?_⟩, ?_, r⟩
 · rw [s.2, u.2]; exact j
 · rw [s.2, u.2, y.presentation.surface_eq, x.presentation.surface_eq];exact RadialLift.pullsBackAt f
 rw [s.2, u.2, k]

def BallRepresentatives(l : List InputBall) (k : List Projection.EmbeddedBall) :=
  List.Forall₂ Represents l k

lemma exists_representatives(l) : ∃k, BallRepresentatives l k := by
 induction l with
 | nil=>exact ⟨_,List.Forall₂.nil⟩
 | cons a l ih=>
   obtain ⟨_, r⟩ := ih; obtain ⟨_, s⟩ := exists_ball a.port a.presentation.toParametrizedCone
   exact ⟨_, List.Forall₂.cons s r⟩

def RepresentsMap(d : ConePresentation) (l : List InputBall) (S : FramedSheet) (p : ClosedMap) :=
  ∃k, BallRepresentatives l k ∧ SurfaceMap (k.map EmbeddedBall.coneChart) d.toConeChart
    (coordinateSurface S) p

variable {d : ConePresentation} {l r : List InputBall} {S T : FramedSheet} {i j : ClosedMap}

lemma exists_coneEquivalence {k q : List Projection.EmbeddedBall}
    (a : ValidSheet d l S)(b : ValidSheet d r T)
    (e : List.Forall₂ EquivalentInputs l r)
    (p : EqOn S.frame T.frame (interiors l)ᶜ)
    (s : BallRepresentatives l k)(u : BallRepresentatives r q) :
    ∃f : Projection.AmbientHomeomorph, ConeEquivalence f (k.map EmbeddedBall.coneChart)
      (q.map EmbeddedBall.coneChart)
       d.toConeChart d.toConeChart (coordinateSurface S) (coordinateSurface T) := by
 have y : List.Forall₂ (fun g y => ∃x : InputBall, x.Represents g ∧ EquivalentInputs x y) k r :=
     forall₂_mono (f := Function.swap Represents) (fun g x y s e => ⟨_, s, e⟩) (forall₂_flip (fun _ _ => id) s) e
 have h : List.Forall₂ EquivalentBalls q k :=
   forall₂_flip (R := Function.swap EquivalentBalls) (fun _ _ => id)
     (forall₂_mono (fun _ _ _ ⟨_, c, y⟩ m => equivalent_balls_of_reparametrization y c m) y u)

 have v(x)(n : ∀g ∈ k, x ∉ EmbeddedBall.interior g) : euclideanEquiv x ∈ (interiors l)ᶜ := by
     intro z; obtain ⟨_, m, i⟩ := mem_interiors.mp z
     obtain ⟨_, q, w⟩ := forall₂_exists_right s _ m
     exact n _ q ((w.1.mem_interior _).mp i)
 obtain ⟨_, f⟩ :=
   EquivalentBalls.exists_equivalence_list (b.ballPresentation u).1 (a.ballPresentation s).1 h
     (fun _ n => agreeAt (p (v _ n)).symm)
 exact ⟨_, f.inv⟩

lemma ValidSheet.exists_map(a : ValidSheet d l S) : ∃i, RepresentsMap d l S i := by
 obtain ⟨_, w⟩ := exists_representatives l
 obtain ⟨_, h⟩ := (a.ballPresentation w).1.exists_surfaceMap
 exact ⟨_, _, w, h⟩

lemma RepresentsMap.shift (a : ValidSheet d l S) (b : ValidSheet d r T)
    (e : List.Forall₂ EquivalentInputs l r)
    (p : EqOn S.frame T.frame (interiors l)ᶜ)
    (w : RepresentsMap d l S i) : RepresentsMap d r T i := by
 obtain ⟨_, s, y⟩ := w
 obtain ⟨_, u⟩ := exists_representatives r
 exact ⟨_, u, y.transport (exists_coneEquivalence a b e p s u).choose_spec⟩

lemma RepresentsMap.surfaceMap(a : ValidSheet d l S) (h : RepresentsMap d l S i) {k}
    (s : BallRepresentatives l k) :
   SurfaceMap (k.map EmbeddedBall.coneChart) d.toConeChart (coordinateSurface S) i := by
 obtain ⟨_, p, y⟩ := h
 exact y.transport (exists_coneEquivalence a a (forall₂_refl _ fun _ _ => EquivalentInputs.refl _)
     (fun ⦃_⦄ _ => rfl) p s).choose_spec

lemma RepresentsMap.unique (a : ValidSheet d l S) (h : RepresentsMap d l S i)
    (k : RepresentsMap d l S j) :
    i.Homotopic j := by
 obtain ⟨_, w⟩ := exists_representatives l
 exact (h.surfaceMap a w).unique (k.surfaceMap a w)

lemma BallRepresentatives.keys {k} (c : BallRepresentatives l k) :
    (k.map EmbeddedBall.coneChart).map ConeChart.link = l.map genericLink := by
 rw[List.map_map, ← map_eq_of_forall₂ c genericLink (ConeChart.link ∘ EmbeddedBall.coneChart)
     (fun _ _ e => congrArg (fun i : ParametrizedCone => i.link) e.2.symm)]

lemma RepresentsMap.ends (w : RepresentsMap d l S i) :
    i.source = concatenatedWord (l.map genericLink) ∧ i.target = closedWord d.link.curve := by
 obtain ⟨_, s, y⟩ := w
 rw[←s.keys];exact y.ends

theorem identity_map {x : ℝ} :
   RepresentsMap d [⟨roundPort x, d⟩] d.rimLink.cone (MovieMap.identity
       (closedWord d.link.curve)) := by
 obtain ⟨g, h, s⟩ := exists_ball (roundPort x) d.toParametrizedCone
 refine ⟨_, List.Forall₂.cons ⟨h, s⟩ .nil, ?_⟩
 rw[←d.surface_eq]
 have m : ConeChart.Matches id d.toConeChart g.coneChart := by
    refine ⟨congrArg (fun y : ParametrizedCone => y.link) s.symm, _, Real.exp_pos x, ?_⟩
    have a :
        (g.chart : SpaceTime→SpaceTime)=ᶠ[𝓝 (d.chart 0)]BallEvaluation.coordinateMap
          (roundPort x).chart :=
       eventually_nhdsSet_iff.mp h _ (by rw [d.radial.apex]; exact euclideanRadius.zero.le.trans zero_le_one)
    filter_upwards [d.chart.continuous.continuousAt.eventually a.eventually] with z y
    change g.chart (g.cone.chart z) = _
    rw [s, y]
    unfold BallEvaluation.coordinateMap
    rw[roundPort_apply, radialDilation_apply, map_smul, euclideanEquiv.symm_apply_apply,
        d.radial.ray _ (Real.exp_pos _)]
 exact (identity_surfaceMap d.toParametrizedCone).transport (show ConeEquivalence 1 _ _ _ _ _ _ from
    ⟨⟨.cons m .nil, rfl, EventuallyEq.rfl, fun _ _ => LocallyInvertible.id⟩, PullsBackAt.refl _⟩)

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace BallEvaluation
open DiskReading InputBall

def transportBall (G : Projection.AmbientHomeomorph) (v : SmoothInvertible G)
    (p : LocallyInvertible.pos G 0) (g : Projection.EmbeddedBall) :
    Projection.EmbeddedBall where
 cone := g.cone
 chart := G*g.chart
 smoothInvertible := v.mul g.smoothInvertible
 positive_det := LocallyInvertible.pos_comp (f := G) (g := g.chart) (v.locallyInvertible _) (g.smoothInvertible.locallyInvertible _) (v.pos p _) g.positive_det

structure TransportsInput(c : Iso) (x y : InputBall) : Prop where
  color : y.presentation = x.presentation
  near (z)(i : z ∈ closedDisk 4) : ∀ᶠ w in 𝓝 z, y.port.chart w = c (x.port.chart w)

variable {d : ConePresentation} {l r t l' t' r' : List InputBall}
  {a b : List Projection.EmbeddedBall} {S A B : FramedSheet} {j i : ClosedMap}

lemma BallRepresentatives.mount {c} {G : Projection.AmbientHomeomorph} (v : SmoothInvertible G)
    (p : LocallyInvertible.pos G 0)
    (e : List.Forall₂ (TransportsInput c) l l')
    (s : BallRepresentatives l a)
    (h : ValidSheet d l S)
    (m : (G : SpaceTime→SpaceTime)=ᶠ[𝓝ˢ (euclideanRadius.closedBall 1)] BallEvaluation.coordinateMap
        c) :
    BallRepresentatives l' (a.map (transportBall G v p)) := by
 rw [BallRepresentatives, List.forall₂_map_right_iff]
 refine forall₂_mono (f := fun y x => x ∈ l ∧ TransportsInput c x y) ?_ (forall₂_flip
    (fun _ _ => id) (forall₂_more e (fun _ t _ _ y => ⟨t, y⟩))) s

 rintro y x g ⟨w, k⟩ ⟨i, u⟩
 refine ⟨eventually_nhdsSet_iff.mpr fun z b => ?_,
     u.trans (congrArg ConePresentation.toParametrizedCone k.color.symm)⟩
 let j : (g.chart : SpaceTime→SpaceTime)=ᶠ[𝓝 z]BallEvaluation.coordinateMap x.port.chart :=
   eventually_nhdsSet_iff.mp i _ b
 have f : euclideanEquiv (g.chart z) ∈ disk 4 :=
   h.interior_ _ w ⟨_, (mem_closedDisk_iff _).mpr b, (i.chart_eq b).symm⟩
 let n : (G : SpaceTime→SpaceTime)=ᶠ[𝓝 (g.chart z)] BallEvaluation.coordinateMap c :=
   eventually_nhdsSet_iff.mp m _ ((mem_disk_iff _).mp f).le
 filter_upwards [j.eventually, g.chart.continuous.continuousAt.eventually n.eventually,
    euclideanEquiv.continuous.continuousAt.eventually (k.near _ ((mem_closedDisk_iff _).mpr b))] with t a r y
 change G (g.chart _) = _
 rw[r, a]
 unfold BallEvaluation.coordinateMap;rw [euclideanEquiv.apply_symm_apply, y]

lemma BallRepresentatives.alike
   (h : BallRepresentatives l a)(e : List.Forall₂ SamePresentation l l') :
     BallRepresentatives l' a := by
 exact forall₂_mono (f := swap SamePresentation) (g := Represents)
     (fun _ _ _ k j => ⟨j.1.same k.2, j.2.trans (congrArg _ k.1)⟩)
     (forall₂_flip (fun _ _ => id) e) h

lemma coneChart_transport(l : List Projection.EmbeddedBall) (G : Projection.AmbientHomeomorph)
    (v : SmoothInvertible G) (p : LocallyInvertible.pos G 0) :
  (l.map (transportBall G v p)).map EmbeddedBall.coneChart = (l.map EmbeddedBall.coneChart).map
    (ConeChart.pushforward v) := by
 simp only [List.map_map];exact rfl

lemma RepresentsMap.substitute{x : InputBall}
 (o : ValidSheet d (l++x::r) S) (w : ValidSheet x.presentation t B)
 (Aok : ValidSheet d (l'++t'++r') A)
 (lead : List.Forall₂ SamePresentation l l')
 (trail : List.Forall₂ SamePresentation r r')
 (mid : List.Forall₂ (TransportsInput x.port.chart) t t')
 (out : EqOn S.frame A.frame x.port.insideᶜ)
 (within_ : EqOn (B.pushforward x.port.chart).frame A.frame x.port.inside)
 (O : RepresentsMap d (l++x::r) S i) (Y : RepresentsMap x.presentation t B j) :
  RepresentsMap d (l'++t'++r') A ((insertMap l r genericLink j).vcomp i) := by
 obtain ⟨a, p⟩ := exists_representatives l;obtain ⟨b, q⟩ := exists_representatives r
 obtain ⟨v, f⟩ := exists_representatives t
 obtain ⟨g, m, n⟩ := exists_ball x.port x.presentation.toParametrizedCone
 have U : BallRepresentatives (l++x::r) (a++g::b) :=
    List.rel_append p (.cons ⟨m, n⟩ q)
 have h :
     BallRepresentatives (l'++t'++r') (a++v.map (transportBall g.chart g.smoothInvertible
           g.positive_det)++b) :=
   List.rel_append
   (List.rel_append (p.alike lead) (f.mount g.smoothInvertible g.positive_det mid w m)) (q.alike trail)

 have T: g.cone.toConeChart = x.presentation.toConeChart:= by rw[n]
 have J := (Aok.ballPresentation h).1.conicalSurface
 refine ⟨_, h, ?_⟩
 rw [List.map_append, List.map_append, coneChart_transport] at J ⊢
 rw [show insertMap l r genericLink j = insertMap (a.map EmbeddedBall.coneChart)
     (b.map EmbeddedBall.coneChart) ConeChart.link j
       by unfold insertMap;rw[p.keys,q.keys]]
 refine ExteriorCone.substitute (G := g) (o.ballPresentation U).1 (O.surfaceMap o U)
    (n.symm ▸ (w.ballPresentation f).2) (T.symm ▸ Y.surfaceMap w f) J ?_ ?_

 · intro z t
   have u : x.port.chart (euclideanEquiv z) ∈ x.port.inside :=
     mem_image_of_mem _ ((mem_disk_iff _).mpr t)
   have s := x.port.disk_subset_source ((mem_closedDisk_iff _).mpr t.le)
   refine (pullsBackAt _ s ?_).resp (eventually_nhdsSet_iff.mp m _ t.le)
   rw [←within_ u]
   exact ContinuousLinearMap.ext fun _ => FramedSubmanifold.pushforward_frame_apply _ _ s _
 intro z t
 have k := agreeAt (out (show euclideanEquiv z ∈ _ from mt (m.mem_interior _).mp (not_lt.mpr t)))
 exact k

theorem RepresentsMap.moved
 (e : AmbientSpace ≃ₘ⟮𝓡 4, 𝓡 4⟯ AmbientSpace)
 (p:ℬ.PreservesOrientation ℬ e.toPartialDiffeomorph)
 (h : (e : AmbientSpace→AmbientSpace)=ᶠ[cocompact AmbientSpace] id)
 (v : ValidSheet d l A) (m : List.Forall₂ (TransportsInput e.toPartialDiffeomorph) l l')
 (i : RepresentsMap d l A j) : RepresentsMap d l' (A.pushforward e.toPartialDiffeomorph) j := by
 let t := e.toPartialDiffeomorph
 let G := (euclideanEquiv.toHomeomorph.trans e.toHomeomorph).trans euclideanEquiv.toHomeomorph.symm
 have y : SmoothInvertible G :=
   LocallyInvertible.smoothInvertible fun _ => locallyInvertible_coordinateMap t trivial
 have s := positive_coordinateMap _ p (x := 0) trivial
 obtain ⟨_, k, u⟩ := i
 refine ⟨_, k.mount y s m v EventuallyEq.rfl, u.transport
     (ConeEquivalence.inv (f := G) (show ConeEquivalence G _ _ _ _ _ _ from ?_))⟩
 refine ⟨⟨?_, rfl, ?_, fun _ _ => y.locallyInvertible _⟩, fun _ => pullsBackAt t trivial ?_⟩
 · erw[coneChart_transport]
   exact List.forall₂_map_left_iff.mpr (forall₂_refl _ fun _ _ => ⟨rfl, 1, one_pos, Eventually.of_forall fun _ => by rw [one_smul];rfl⟩)
 · exact (Tendsto.eventually
     (Tendsto.comp euclideanEquiv.toHomeomorph.map_cocompact.le d.chart.map_cocompact.le) h.eventually).mono
      (fun _ y => (congrArg euclideanEquiv.symm y).trans (euclideanEquiv.symm_apply_apply _))
 exact ContinuousLinearMap.ext fun _ => FramedSubmanifold.pushforward_frame_apply A t trivial _

theorem RepresentsMap.swap{x y}
 (O : ValidSheet d (l++x::y::r) S)
 (h : RepresentsMap d (l++x::y::r) S i) :
  ∃j, SwapsFactors (closedWord y.presentation.link.curve) (closedWord x.presentation.link.curve) j ∧
     RepresentsMap d (l++y::x::r) S ((insertMap l r genericLink j).vcomp i) := by

 obtain ⟨a, p⟩ := exists_representatives l;obtain ⟨b, q⟩ := exists_representatives r
 obtain ⟨c, u, n⟩ := exists_ball x.port x.presentation.toParametrizedCone
 obtain ⟨d', v, m⟩ := exists_ball y.port y.presentation.toParametrizedCone
 have A := h.surfaceMap O (k := a++c::d'::b)
    (List.rel_append p (.cons ⟨u, n⟩ (.cons ⟨v, m⟩ q)))
 rw [List.map_append, List.map_cons, List.map_cons] at A
 obtain ⟨j, r, e⟩ := A.swap
 refine ⟨j, ?_, _, List.rel_append p (.cons (show Represents y _ from ⟨v, m⟩)
     (.cons (show Represents x _ from ⟨u, n⟩) q)), ?_⟩
 · change SwapsFactors (closedWord d'.cone.link.curve) (closedWord c.cone.link.curve) _ at r
   rwa [n, m] at r
 unfold insertMap at *
 rw[p.keys, q.keys] at e
 rwa [List.map_append, List.map_cons, List.map_cons]

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace BallEvaluation
variable {t : List InputBall} {w x : InputBall} {l r : List InputBall} {n : ConePresentation}
  {S : FramedSheet}
open InputBall DiskReading

lemma ValidSheet.set {p q : List InputBall}
   (a : ValidSheet n p S)
   (y : List.map (fun x => (x.port, x.link)) p = q.map (fun x => (x.port, x.link))) :
   ValidSheet n q S := by
   have f : List.Forall₂ (fun x z => InputBall.port x = z.port ∧ link x = z.link) p q := by
      simp only [←Prod.mk.injEq]
      exact List.forall₂_map_right_iff.mp
        (List.forall₂_map_left_iff.mp (y ▸ forall₂_refl Eq (fun _ _ => rfl)))
   have h := map_eq_of_forall₂ f InputBall.port InputBall.port fun _ _ i => i.1
   refine ⟨?_, ?_, ?_, a.outerCollar, ?_⟩
   · intro x k
     obtain ⟨z, l, h, j⟩ := forall₂_exists_left f _ k
     obtain ⟨m, n⟩ := a.collar _ l
     rw[h, j] at n;rw[h] at m
     exact ⟨m, n⟩
   · intro x k;obtain ⟨z, l, h, j⟩ := forall₂_exists_left f _ k
     rw[←h];exact a.interior_ _ l

   · have b : (p.map InputBall.port).Pairwise (fun x y => Disjoint x.body y.body) :=
         List.pairwise_map.mpr a.disjoint
     rw [h] at b
     have c := List.pairwise_map.mp b
     exact c
   intro z m k
   apply a.avoidsCenter z m
   intro h;obtain ⟨x, j, w⟩ := mem_interiors.mp h
   obtain ⟨y, a, e, _⟩ := forall₂_exists_right f _ j;exact k (mem_interiors.mpr ⟨y, a, by rwa[←e]⟩)

structure InputChange(x w : InputBall) (i : ClosedMap) : Prop where
  port_eq : x.port = w.port
  link_eq : x.link = w.link
  reparametrizationMap : ReparametrizationMap w.presentation.toParametrizedCone x.presentation.toParametrizedCone i

theorem RepresentsMap.inputChange {i j : ClosedMap}
   (b : ValidSheet n (l++ x::r) S)
   (u : RepresentsMap n (l++x::r) S i)
   (h : InputChange x w j) :
  ValidSheet n (l++ w::r) S ∧ RepresentsMap n (l++ w::r) S
    ((insertMap l r genericLink j).vcomp i) := by
 refine ⟨b.set (by simp [h.port_eq, h.link_eq]), ?_⟩
 obtain ⟨a, p⟩ := exists_representatives l;obtain ⟨b', q⟩ := exists_representatives r
 obtain ⟨c, v, s⟩ := exists_ball x.port x.presentation.toParametrizedCone
 let k := c.push w.presentation.toParametrizedCone
 refine ⟨a++k::b', List.rel_append p (.cons ⟨?_, rfl⟩ q), ?_⟩
 · rw[←h.port_eq];exact v

 have m : BallRepresentatives (l++x::r) (a++c::b') := List.rel_append p (.cons ⟨v, s⟩ q)
 have f : ReparametrizationMap k.cone c.cone j := s.symm ▸ h.reparametrizationMap
 have e := (b.ballPresentation m).1.reparametrize_input (u.surfaceMap b m) f rfl
 unfold insertMap at *
 rwa[p.keys, q.keys] at e

def ExtendsPositively{L K} (f : LinkEquiv L K) := PositiveAtInfinity (RadialLift.ambientMap f.map)

def transportCone(d : ConePresentation) {K : FramedLink} (f : LinkEquiv d.rimLink K)
    (w : ExtendsPositively f) :
    ConePresentation where
 rimLink := K
 link := d.link
 chart := RadialLift.ambientMap f.map*d.chart
 locallyInvertible := ((RadialLift.ambientMap_spec _).2.mul d.radial).locallyInvertible
 surface := coordinateSurface K.cone
 surface_eq := rfl
 regularCone := regularCone _
 radial := (RadialLift.ambientMap_spec _).2.mul d.radial
 positiveAtInfinity := PositiveAtInfinity.mul w d.positiveAtInfinity
 pullsBack x := (RadialLift.pullsBackAt f _).comp (d.surface_eq ▸ d.pullsBack x)

theorem compatible_transport
    (x y : InputBall)
    (f : LinkEquiv x.link y.link)
    (h : x.port.Reparametrization y.port f.map)
    {j : ClosedMap}
    (p : ReparametrizationMap (transportCone x.presentation f
          (extends_radial_lift h)).toParametrizedCone y.presentation.toParametrizedCone j) :
    let w := InputBall.mk y.port (transportCone x.presentation f (extends_radial_lift h))
    InputChange y w j ∧ EquivalentInputs x w:=by exact ⟨⟨rfl,rfl,p⟩,f,h,rfl,rfl⟩

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

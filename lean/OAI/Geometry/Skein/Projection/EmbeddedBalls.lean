import OAI.Geometry.Skein.Projection.ConePresentation
import OAI.Geometry.Skein.StrandChart

/-!
Describe a conical surface by disjoint embedded balls. Compatible changes of the ball charts
preserve the resulting surface map.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

/-- Actual geometric colour. -/
structure ParametrizedCone extends ConeChart where
  surface : FramedSurface
  regularCone : RegularCone surface
  radial : RadialIsometry chart
  positiveAtInfinity : PositiveAtInfinity chart
  pullsBack (x) : PullsBackAt surface (link.Cone 0) chart x

structure ConeIsometry(f : AmbientHomeomorph) (a b : ParametrizedCone) : Prop where
  radial : RadialIsometry f
  positiveAtInfinity : PositiveAtInfinity f
  lift(x) : PullsBackAt a.surface b.surface f x

lemma positiveAtInfinity_id : PositiveAtInfinity 1 :=
  ⟨1, SmoothInvertible.id, LocallyInvertible.pos_id, .rfl⟩

structure EmbeddedBall where
  cone : ParametrizedCone
  chart : AmbientHomeomorph
  smoothInvertible : SmoothInvertible chart
  positive_det : LocallyInvertible.pos chart (0 : SpaceTime)

namespace EmbeddedBall

def coneChart(g : EmbeddedBall) : ConeChart :=
  ConeChart.pushforward g.smoothInvertible g.cone.toConeChart

lemma positiveAtInfinity(g : EmbeddedBall) : PositiveAtInfinity g.coneChart.chart :=
  .mul ⟨_, g.smoothInvertible, g.smoothInvertible.pos g.positive_det,
      .rfl⟩ g.cone.positiveAtInfinity

abbrev center(g : EmbeddedBall) := g.chart 0

def radius(g : EmbeddedBall) (x) := euclideanRadius (g.chart.symm x)

abbrev closedBall(g:EmbeddedBall):Set SpaceTime:={x|g.radius x≤1}

abbrev interior(g:EmbeddedBall):Set SpaceTime:={x|g.radius x<1}

abbrev Disjoint(g h : EmbeddedBall) : Prop := _root_.Disjoint g.closedBall h.closedBall

@[simp]
lemma radius_chart(g : EmbeddedBall) (x : SpaceTime) :
    g.radius (g.chart x) = euclideanRadius x := by
  simp[radius]

lemma continuous_radius(g : EmbeddedBall) : Continuous g.radius :=
  euclideanRadius.continuous.comp g.chart.symm.continuous

lemma compact_closedSubball(g:EmbeddedBall)(r):IsCompact {x|g.radius x≤r}:=by
 rw[show {x|g.radius x≤r}=g.chart '' euclideanRadius.closedBall r from (g.chart.image_eq_preimage_symm (euclideanRadius.closedBall r)).symm]
 exact (euclideanRadius.compact_closedBall _).image g.chart.continuous

@[simp]
lemma vertex_eq_center(g : EmbeddedBall) : g.coneChart.vertex = g.center :=
  congrArg g.chart g.cone.radial.apex

lemma vertex_mem(g : EmbeddedBall) : g.radius g.coneChart.vertex < 1 := by
 rw[g.vertex_eq_center]
 rw [g.radius_chart, euclideanRadius.zero];exact zero_lt_one

def push(g : EmbeddedBall) (c : ParametrizedCone) : EmbeddedBall := {g with cone := c}

end EmbeddedBall

/-- W exterior proper + collars all the way into punctures. -/
structure BallPresentation(l : List EmbeddedBall) (B : ParametrizedCone) (W : FramedSurface) :
    Prop where
 zeroOffSupport : W.ZeroOffSupport
 regularOffCenters(x : SpaceTime)(a : ∀g ∈ l, x ≠ EmbeddedBall.center g) : FramedLocus.RegularAt (fun _ : ℝ => framedLocus W) 0 x
 outputCone : ∀ᶠ x in cocompact SpaceTime, W.AgreeAt B.surface x
 inputCones(g : EmbeddedBall)(h : g ∈ l) (x)(b : euclideanRadius x ≤ 1) : ∀ᶠ y in 𝓝 x, PullsBackAt W g.cone.surface g.chart y
 disjoint : l.Pairwise EmbeddedBall.Disjoint

namespace BallPresentation
variable {l : List EmbeddedBall} {B : ParametrizedCone} {W : FramedSurface}

lemma conicalSurface (a : BallPresentation l B W) :
    ConicalSurface (l.map EmbeddedBall.coneChart) B.toConeChart W := by
 refine ⟨List.pairwise_map.mpr <| a.disjoint.imp (fun {g h} e y=>?_),
         a.zeroOffSupport, fun _ t => a.regularOffCenters _ fun g h => ?_, ?_, ?_⟩

 · exact disjoint_left.mp e g.vertex_mem.le (show g.coneChart.vertex ∈ h.closedBall by rw[y]; exact h.vertex_mem.le)
 · exact fun y => t _ (List.mem_map_of_mem h) (y.trans g.vertex_eq_center.symm)
 · rintro _ m
   obtain ⟨g, h, rfl⟩ := List.mem_map.mp m
   exact (g.cone.chart.continuous.continuousAt.eventually
     (a.inputCones g h (g.cone.chart 0) (by simp[g.cone.radial.apex]))).mono
       fun _ y => y.comp (g.cone.pullsBack _)
 exact (Tendsto.eventually B.chart.map_cocompact.le a.outputCone).mono
    fun _ y => (PullsBackAt.make' y).comp (B.pullsBack _)

lemma exists_surfaceMap (a : BallPresentation l B W) :
    ∃q, SurfaceMap (l.map EmbeddedBall.coneChart) B.toConeChart W q :=
 a.conicalSurface.exists_surfaceMap (by intro k h;obtain ⟨g, _, rfl⟩ := List.mem_map.mp h; exact g.positiveAtInfinity) B.positiveAtInfinity

end BallPresentation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace euclideanRadius

/-- Thicken collar radius 1. -/
lemma eventually_near_unitBall {Q : SpaceTime→Prop} (a : ∀x ∈ closedBall 1, ∀ᶠ y in 𝓝 x, Q y) :
    ∀ᶠ r in 𝓝 (1 : ℝ), ∀x ∈ closedBall r, Q x := by
 filter_upwards [eventually_le_nhds (show (1 : ℝ) < 2 by norm_num), UpperCompactAt.near_uniform
     (p := (1 : ℝ))
    (P := fun r x => euclideanRadius x ≤ r→Q x)
    (compact_closedBall 2) (by
      intro x _
      by_cases b : x ∈ closedBall 1
      · exact (continuousAt_snd.eventually (a x b)).mono fun _ y _ => y
      exact ((continuousAt_fst.sub (euclideanRadius.continuous.continuousAt.comp
              (x := (1, x)) continuousAt_snd)).eventually
        (isOpen_Iio.eventually_mem (show 1-euclideanRadius x < 0 from sub_neg.mpr (lt_of_not_ge b)))).mono
          fun _ y e => ((sub_neg.mp y).not_ge e).elim)]
   with r t h x i
 exact h x ((show euclideanRadius x ≤ r from i).trans t) i

end euclideanRadius

lemma BallPresentation.locally_avoids_balls {l r : List EmbeddedBall} {k : EmbeddedBall}
    {B : ParametrizedCone} {A : FramedSurface}
   (a : BallPresentation (l++k::r) B A){x} (s : x ∈ k.closedBall) :
 ∀ᶠ z in 𝓝 x, ∀g ∈ l++r, z ∉ g.closedBall := by
 apply Filter.eventually_all_finite (List.finite_toSet (l++r)) |>.mpr
 intro g m
 obtain ⟨_, h, u⟩ := List.pairwise_append.mp a.disjoint
 have d : Disjoint k.closedBall g.closedBall := by
   rcases List.mem_append.mp m with y | y
   · exact (u _ y k List.mem_cons_self).symm
   exact (List.pairwise_cons.mp h).1 _ y
 exact (g.compact_closedSubball 1).isClosed.isOpen_compl.eventually_mem (disjoint_left.mp d s)

lemma EmbeddedBall.chart_radius(g : EmbeddedBall) (x) : g.coneChart.radius x = g.radius x := by
 change euclideanRadius (g.cone.chart.symm _) = _; rw[g.cone.radial.inv.radius];rfl

namespace ExteriorCone
/-- Can paste on closed ball. -/
structure Hidden(t : List EmbeddedBall) (Y : ParametrizedCone) (W : FramedSurface) : Prop where
  tops : ∀x, 1 ≤ euclideanRadius x→∀ᶠ y in 𝓝 x, W.AgreeAt Y.surface y
  center_radius_le_one : ∀g ∈ t, euclideanRadius g.center ≤ 1

variable {l t r : List EmbeddedBall} {N : ParametrizedCone} {G : EmbeddedBall}
  {V B W : FramedSurface} {i j : ClosedMap}

lemma substitute
   (a : BallPresentation (l++G::r) N V)
   (m : SurfaceMap ((l++G::r).map EmbeddedBall.coneChart) N.toConeChart V i)
   (d : Hidden t G.cone B)
   (o : SurfaceMap (t.map EmbeddedBall.coneChart) G.cone.toConeChart B j)
   (z : ConicalSurface ((l.map EmbeddedBall.coneChart)++(t.map EmbeddedBall.coneChart).map
         (ConeChart.pushforward G.smoothInvertible)++(r.map EmbeddedBall.coneChart)) N.toConeChart
       W)
   (on : ∀x, euclideanRadius x < 1→PullsBackAt W B G.chart x)
   (off : ∀x, 1 ≤ G.radius x→V.AgreeAt W x)
   :
   SurfaceMap ((l.map EmbeddedBall.coneChart)++(t.map EmbeddedBall.coneChart).map
       (ConeChart.pushforward G.smoothInvertible)++(r.map EmbeddedBall.coneChart))
     N.toConeChart W ((insertMap (l.map EmbeddedBall.coneChart) (r.map EmbeddedBall.coneChart)
           ConeChart.link j).vcomp i) := by
 let A := a.inputCones G (List.mem_append_right _ List.mem_cons_self)

 have e : ∀ᶠ q in 𝓝 (1 : ℝ), ∀x, euclideanRadius x ≤ q→PullsBackAt W B G.chart x := by
    apply euclideanRadius.eventually_near_unitBall; intro x s
    by_cases k : euclideanRadius x < 1
    · exact ((isOpen_lt euclideanRadius.continuous continuous_const).eventually_mem k).mono
        fun y => on _

    filter_upwards [A _ s, d.tops _ (le_of_not_gt k)] with y v h
    by_cases b : euclideanRadius y < 1
    · exact on _ b
    have k : PullsBackAt V B G.chart y := v.comp (PullsBackAt.make' h.symm)
    exact (PullsBackAt.make' (off _ ((G.radius_chart y).symm ▸ le_of_not_gt b)).symm).comp k
 have y :
     ∀ᶠ q in 𝓝 (1 : ℝ), ∀x, euclideanRadius x ≤ q→∀h ∈ l++r, G.chart x ∉
       EmbeddedBall.closedBall h :=
   euclideanRadius.eventually_near_unitBall fun x b => G.chart.continuous.continuousAt.eventually
     (a.locally_avoids_balls (x := G.chart x) (by change G.radius _ ≤ 1;rwa[G.radius_chart]))
 obtain ⟨q, p, h, s, k⟩ :=
   (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ q in 𝓝[>] (1 : ℝ), 1 < q)
    ((e.and (y.and (euclideanRadius.eventually_near_unitBall A))).filter_mono nhdsWithin_le_nhds)).exists
 refine SurfaceMap.substitute G.smoothInvertible
    (by rwa [List.map_append, List.map_cons] at m)
    o (show (0 : ℝ) < 1 from zero_lt_one) p ?_ ?_ ?_ ?_ z ?_ ?_

 · exact fun x b => (k _ ((G.cone.radial.radius _).le.trans b)).comp (G.cone.pullsBack x)
 · exact fun x b => (PullsBackAt.make'
       ((d.tops _ (b.trans_eq (G.cone.radial.radius x).symm)).self_of_nhds)).comp
     (G.cone.pullsBack x)
 · intro j u
   change q ≤ G.coneChart.radius _
   rw [←List.map_append] at u
   obtain ⟨b, m, rfl⟩ := List.mem_map.mp u
   rw[G.chart_radius]
   exact le_of_not_gt fun i => s _ i.le _ m ((by rw[G.chart.apply_symm_apply];exact b.vertex_mem.le))
 · intro i j
   obtain ⟨b, m, rfl⟩ := List.mem_map.mp j
   rw[ConeChart.radius, G.cone.radial.inv.radius, b.vertex_eq_center]
   exact d.center_radius_le_one _ m
 · exact fun x u => h x ((G.cone.radial.inv.radius _).ge.trans u)
 exact fun x u => PullsBackAt.make' (off _ (u.trans_eq (G.chart_radius _)))

end ExteriorCone

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

lemma identity_surfaceMap (N : ParametrizedCone) :
    SurfaceMap [N.toConeChart] N.toConeChart N.surface (MovieMap.identity
        (closedWord N.link.curve)) := by
 let p : LocatedLink := (N.link, 0)
 have r : RegularCone (N.link.Cone 0) :=
     (FramedSurface.eq_of_agreeAt (fun x => (N.pullsBack x).agrees_pullback N.regularCone.zeroOffSupport (N.link.zeroOffSupport_cone _))) ▸ (N.regularCone.etch N.radial)
 refine ⟨[p], p.cone, N.chart, ?_, ⟨⟨List.Forall₂.cons ?_ .nil, rfl, EventuallyEq.rfl, ?_⟩,
       N.pullsBack⟩,
   Eventually.mono (self_mem_nhdsWithin : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a) fun a h =>
    (eventually_gt_atTop a).mono fun b g => LocatedLink.identity_on_cone p a b h g⟩
 · refine ⟨⟨List.pairwise_singleton _ _, r.zeroOffSupport, fun x k => r.reg _
         (k p List.mem_cons_self), ?_ ,
        Eventually.of_forall fun _ => FramedSurface.AgreeAt.refl ..⟩, fun _ h => (GenericLink.shell h).1⟩
   intro _ y;rw [List.mem_singleton] at y; subst y; exact Eventually.of_forall fun _ => FramedSurface.AgreeAt.refl ..
 · refine ⟨rfl, 1, one_pos, Eventually.of_forall fun x => ?_⟩
   change N.chart (x+0) = _
   rw [add_zero, one_smul]
 intro x s
 exact N.radial.locallyInvertible _ (fun y => s p.translatedChart List.mem_cons_self
     (y.trans p.translatedChart_vertex.symm))

variable {Y B : ParametrizedCone} {i j : ClosedMap}

def ReparametrizationMap (B Y : ParametrizedCone) (p : ClosedMap) :=
  B.surface = Y.surface ∧ SurfaceMap [B.toConeChart] Y.toConeChart Y.surface p

def standardBall(B : ParametrizedCone) : EmbeddedBall :=
  ⟨B, 1, SmoothInvertible.id, LocallyInvertible.pos_id _⟩

lemma standardBall_chart(B : ParametrizedCone) : (standardBall B).coneChart = B.toConeChart := by
 rw [EmbeddedBall.coneChart, ConeChart.pushforward]
 cases B; dsimp only [standardBall]; simp

lemma standardBall_presentation(B Y : ParametrizedCone) (u : B.surface = Y.surface) :
    BallPresentation [standardBall B] Y Y.surface where
 zeroOffSupport := Y.regularCone.zeroOffSupport
 outputCone := Eventually.of_forall fun _ => FramedSurface.AgreeAt.refl ..
 disjoint:=by simp
 regularOffCenters x m := Y.regularCone.reg _ (m _ List.mem_cons_self)
 inputCones _ t _ _ := by
    rw [List.mem_singleton] at t; subst t
    rw [←u];exact Eventually.of_forall fun _ => PullsBackAt.refl ..

lemma exists_reparametrizationMap(B Y : ParametrizedCone) (u : B.surface = Y.surface) :
    ∃p, ReparametrizationMap B Y p := by
 simpa [ReparametrizationMap, u, standardBall_chart] using (standardBall_presentation B Y
     u).exists_surfaceMap

def SameEmbeddedCone(g h : EmbeddedBall) := g.cone.surface = h.cone.surface ∧ g.chart = h.chart

lemma SameEmbeddedCone.refl(g) : SameEmbeddedCone g g := ⟨rfl, rfl⟩

variable {q l : List EmbeddedBall} {V : FramedSurface}

lemma BallPresentation.congr (a : BallPresentation l B V) (f : List.Forall₂ SameEmbeddedCone l q) :
     BallPresentation q B V := by
   refine ⟨a.zeroOffSupport, fun x u => a.regularOffCenters x (fun g h => ?_), a.outputCone, ?_, ?_⟩
   · obtain ⟨_, i, j⟩ := forall₂_exists_right f _ h
     unfold EmbeddedBall.center; rw[j.2];exact u _ i
   · intro x h v j
     obtain ⟨g, y, m, n⟩ := forall₂_exists_left f _ h
     rw [←m, ←n]
     exact a.inputCones g y v j
   have y : (l.map EmbeddedBall.closedBall).Pairwise Disjoint := List.pairwise_map.mpr a.disjoint
   have t : l.map EmbeddedBall.closedBall = q.map EmbeddedBall.closedBall :=
     map_eq_of_forall₂ f _ _ fun x y h => by
     unfold EmbeddedBall.closedBall EmbeddedBall.radius
     rw [h.2]
   rw [t] at y; have k := List.pairwise_map.mp y;exact k

lemma BallPresentation.reparametrize_input {t : List EmbeddedBall} {g h : EmbeddedBall}
    (a : BallPresentation (l++g::t) B V)
    (w : SurfaceMap ((l++g::t).map EmbeddedBall.coneChart) B.toConeChart V j)
    (e : ReparametrizationMap h.cone g.cone i)
    (f : g.chart = h.chart) :
   SurfaceMap ((l++h::t).map EmbeddedBall.coneChart) B.toConeChart V
     ((insertMap (l.map EmbeddedBall.coneChart) (t.map EmbeddedBall.coneChart) ConeChart.link
         i).vcomp j) := by

 have k := a.congr (q := l++h::t)
    (List.rel_append (forall₂_refl (l := l) _ fun _ _ => SameEmbeddedCone.refl _)
      (.cons (show SameEmbeddedCone g h from ⟨e.1.symm, f⟩) (forall₂_refl _ fun _ _ => SameEmbeddedCone.refl _)))
 have b :
     ((l++[h])++t).map EmbeddedBall.coneChart =
       (l.map EmbeddedBall.coneChart)++([standardBall h.cone].map EmbeddedBall.coneChart).map
       (ConeChart.pushforward g.smoothInvertible)++t.map EmbeddedBall.coneChart := by
    simp only [List.map_append, List.map_cons, standardBall_chart, List.map_nil]
    congr
    show h.coneChart = _
    cases h; cases g; dsimp at f;subst f; rfl
 have r := k.conicalSurface
 rw[←List.singleton_append, ←List.append_assoc, b] at r ⊢
 apply ExteriorCone.substitute a w _ (by simpa [standardBall_chart] using e.2) r
   (fun x y => (a.inputCones g (List.mem_append_right _ List.mem_cons_self) x y.le).self_of_nhds)
   (fun _ _ => FramedSurface.AgreeAt.refl ..)
 exact ⟨fun _ _ => Eventually.of_forall fun _ => FramedSurface.AgreeAt.refl ..,
     fun g y => (List.mem_singleton.mp y) ▸ (euclideanRadius.zero.le.trans zero_le_one)⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

def closedSubball(X:EmbeddedBall)(r:ℝ): Set SpaceTime:={x|X.radius x≤r}

lemma eventually_closedSubball {X : EmbeddedBall} {Q : SpaceTime→Prop}
   (w : ∀x ∈ X.closedBall, ∀ᶠ y in 𝓝 x, Q y) : ∀ᶠ r in 𝓝 (1 : ℝ), ∀x ∈ closedSubball X r, Q x := by
 let v :=
   euclideanRadius.eventually_near_unitBall (Q := Q ∘ X.chart) fun x
     y => X.chart.continuous.continuousAt.eventually
     (w _ (by change X.radius _ ≤ 1;rwa[X.radius_chart]))
 filter_upwards [v] with r h x k
 simpa only [Homeomorph.apply_symm_apply, Function.comp_apply] using h _ k

lemma disjoint_closedSubballs_near_one {X Y : EmbeddedBall}
    (d : EmbeddedBall.Disjoint X Y) :
    ∀ᶠ r in 𝓝 (1 : ℝ), Disjoint (closedSubball X r) (closedSubball Y r) := by

 obtain ⟨s, t, b⟩ :=
   Eventually.exists (Eventually.and (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s)
    ((eventually_closedSubball (X := X) (Q := fun x => x ∉ Y.closedBall)
      fun _ h => (Y.compact_closedSubball 1).isClosed.isOpen_compl.eventually_mem (disjoint_left.mp d h)).filter_mono nhdsWithin_le_nhds))

 filter_upwards [eventually_le_nhds t, eventually_closedSubball (X := Y) (Q := fun x => x ∉
       closedSubball X s)
     fun x h => (X.compact_closedSubball s).isClosed.isOpen_compl.eventually_mem (fun y => b _ y h)]
    with r u e
 exact disjoint_left.mpr fun x y z => e _ z ((show X.radius x ≤ r from y).trans u)

structure EquivalentBalls(X Y : EmbeddedBall) : Prop where
 closedBall_eq : X.closedBall = Y.closedBall
 open_eq : X.interior = Y.interior
 link_eq : X.cone.link = Y.cone.link
 isometry : ∃H, ConeIsometry H X.cone Y.cone ∧ X.cone.chart = H * Y.cone.chart ∧
    ∀x, euclideanRadius x = 1→Y.chart x = X.chart (H x)

lemma symm_apply_mem_region {f g : AmbientHomeomorph} (s : Set SpaceTime)
 (e : ∀x, x ∉ s→f x = g x) {x}(m : x ∈ s) : g.symm (f x) ∈ s := by
 by_contra h
 exact h (by rw [f.injective ((e _ h).trans (g.apply_symm_apply _))];exact m)

namespace EquivalentBalls
variable {X Y : EmbeddedBall} {U V : FramedSurface}

lemma invertible_transition (X Y : EmbeddedBall) : SmoothInvertible (X.chart.symm * Y.chart) :=
  X.smoothInvertible.inverse_homeomorph.mul Y.smoothInvertible

lemma positive_transition (X Y : EmbeddedBall) :
    LocallyInvertible.pos (show AmbientHomeomorph from X.chart.symm * Y.chart) 0 :=
   LocallyInvertible.pos_comp (f := X.chart.symm) (g := Y.chart)
      (X.smoothInvertible.inverse_homeomorph.locallyInvertible _)
        (Y.smoothInvertible.locallyInvertible _) (X.smoothInvertible.pos_inv
          (X.smoothInvertible.pos X.positive_det) _) Y.positive_det

lemma exists_local_equivalence (b : EquivalentBalls X Y) {r : ℝ}
  (p : 1 < r)
  (x : ∀z, Y.radius (X.chart z) ≤ r→PullsBackAt U X.cone.surface X.chart z)
  (y : ∀z, euclideanRadius z ≤ r→PullsBackAt V Y.cone.surface Y.chart z)
  (e : ∀x ∈ closedSubball Y r, x ∉ Y.interior→U.AgreeAt V x) :
    ∃f : AmbientHomeomorph, (∀x, x ∉ closedSubball Y r→f x = x) ∧
      ConeChart.Matches f X.coneChart Y.coneChart ∧
        (∀x, x ≠ Y.coneChart.vertex→ LocallyInvertible f x) ∧
      (∀x ∈ closedSubball Y r, PullsBackAt U V f x) := by
 let g := X.chart.symm * Y.chart
 obtain ⟨H, h, v, w⟩ := b.isometry
 have s : RadialExtension.CompatibleExtension g H :=
   ⟨h.radial, invertible_transition X Y, positive_transition X Y,
    fun z u => X.chart.symm_apply_eq.mpr (w z u), by
      intro z y; exact le_of_not_gt fun t => y.not_gt (by
        have m : Y.chart z ∈ X.interior := t
        rw[b.open_eq] at m
        change Y.radius _ < 1 at m;rwa[Y.radius_chart] at m)⟩
 have o(z):euclideanRadius (Y.chart.symm (Y.chart z))=euclideanRadius z:=by simp
 have a(z)(m : euclideanRadius z ≤ r) : PullsBackAt U X.cone.surface X.chart (g z) :=
    x _ (by change Y.radius (X.chart (X.chart.symm (Y.chart z))) ≤ _; rwa[X.chart.apply_symm_apply, Y.radius_chart])
 have l(z)(m : euclideanRadius z ∈ Icc 1 r) :
     PullsBackAt X.cone.surface U X.chart.symm (Y.chart z) := by
    have i := (a z m.2).inv
    change PullsBackAt _ _ _ (X.chart (X.chart.symm _)) at i
    rwa [X.chart.apply_symm_apply] at i

 have d(z)(m : euclideanRadius z ∈ Icc 1 r) := PullsBackAt.make' (e (Y.chart z)
    (by change Y.radius _ ≤ r; rw[Y.radius_chart];exact m.2)
    (by change ¬ Y.radius _<1; rw[Y.radius_chart];exact not_lt.mpr m.1))
 obtain ⟨f, t, m, q, k⟩ :=
   RadialExtension.exists_extension s X.cone.regularCone.toHomogeneousSurface
     Y.cone.regularCone.toHomogeneousSurface h.lift p
    fun z u => (l z u).comp ((d z u).comp (y z u.2))

 refine ⟨X.chart*f*Y.chart.symm, ?_, ⟨b.link_eq, 1, one_pos, ?_⟩, ?_, ?_⟩
 · intro z u
   rw [Homeomorph.mul_apply, Homeomorph.mul_apply,
      (q _ (lt_of_not_ge u).le).self_of_nhds]
   simp[g]
 · filter_upwards [Y.cone.chart.continuous.continuousAt.eventually
      (show (f:SpaceTime→SpaceTime) =ᶠ[𝓝 (Y.cone.chart 0)] H by rw [Y.cone.radial.apex]; exact m)] with z y
   change X.chart (f (Y.chart.symm (Y.chart (Y.cone.chart z)))) = X.chart _
   rw [Y.chart.symm_apply_apply, y, one_smul, v];rfl
 · exact fun z u => (X.smoothInvertible.locallyInvertible _).comp
    ((t _ (fun e => u (Y.vertex_eq_center.symm ▸ (Y.chart.symm_apply_eq.mp e)))).comp
      (Y.smoothInvertible.inverse_homeomorph.locallyInvertible _))

 intro z u
 have c : euclideanRadius (Y.chart.symm z) ≤ r := u
 have i : PullsBackAt U X.cone.surface X.chart (f (Y.chart.symm z)) := x _ (by
    have := symm_apply_mem_region (f := f) (g := g) (euclideanRadius.closedBall r)
       (fun _ v => (q _ (lt_of_not_ge v).le).self_of_nhds) (x := Y.chart.symm z) u
    exact this)
 have j := (y _ c).inv
 rw[Y.chart.apply_symm_apply] at j
 exact (i.comp (k _ c)).comp j

end EquivalentBalls

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {n : ℕ} {X Y : Fin n→EmbeddedBall} {U V : FramedSurface} {B : ParametrizedCone}

namespace EquivalentBalls
open scoped Function

lemma exists_equivalence
   (b : BallPresentation (List.ofFn X) B U)
   (c : BallPresentation (List.ofFn Y) B V)
   (h : ∀i, EquivalentBalls (X i) (Y i))
   (w : ∀x, (∀i, x ∉ (Y i).interior)→U.AgreeAt V x) :
   ∃F : AmbientHomeomorph, ConeEquivalence F ((List.ofFn X).map EmbeddedBall.coneChart)
     ((List.ofFn Y).map EmbeddedBall.coneChart)
       B.toConeChart B.toConeChart U V := by

 have S : ∀ᶠ r in 𝓝 (1 : ℝ), Pairwise (Disjoint on fun i => closedSubball (Y i) r) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => by
       rcases lt_trichotomy i j with a|rfl|a
       · exact (disjoint_closedSubballs_near_one (List.pairwise_ofFn.mp c.disjoint a)).mono fun _ y
           _ => y
       · exact Eventually.of_forall fun _ e => (e rfl).elim
       exact (disjoint_closedSubballs_near_one (List.pairwise_ofFn.mp c.disjoint a)).mono fun _ y
         _ => y.symm

 have e :
     ∀ᶠ r in 𝓝 (1 : ℝ), ∀i z, euclideanRadius z ≤ r→PullsBackAt V (Y i).cone.surface
       (Y i).chart z :=
    eventually_all.mpr fun i => euclideanRadius.eventually_near_unitBall (c.inputCones _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

 let J(i)(x) := PullsBackAt U (X i).cone.surface (X i).chart ((X i).chart.symm x)
 have l : ∀ᶠ r in 𝓝 (1 : ℝ), ∀i x, (Y i).radius x ≤ r→J i x := eventually_all.mpr fun i =>
   eventually_closedSubball fun x j => by
     rw[←(h i).closedBall_eq] at j
     exact (X i).chart.symm.continuous.continuousAt.eventually
       (b.inputCones _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ j)

 obtain ⟨r,p,u,t,v⟩:=Eventually.exists <| Eventually.and
     (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r)
     ((S.and (e.and l)).filter_mono nhdsWithin_le_nhds)
 let K := fun i => closedSubball (Y i) r
 have E(i) := exists_local_equivalence (h i) p
    (fun z j => by have a := v i _ j;unfold J at a; rwa[Homeomorph.symm_apply_apply] at a)
    (t i) (fun x j e => w _ (fun k => by
       by_cases y : k = i
       · subst y; exact e
       exact fun f => disjoint_left.mp (u (Ne.symm y)) j
         ((show (Y k).radius x < 1 from f).le.trans p.le)))
 choose g o a d m using E
 obtain ⟨F, q, y, j⟩ :=
   LocalHomeomorphisms.glue_disjoint (fun i => (Y i).compact_closedSubball r) u o

 refine ⟨F, ⟨?_, rfl, Tendsto.eventually B.chart.map_cocompact.le j.eventually, ?_
      ⟩, ?_⟩
 · simp only [List.map_ofFn]
   refine List.forall₂_iff_get.mpr ⟨by simp, fun i h t => ?_⟩
   let k : Fin n := ⟨i, by simpa using h⟩
   simpa [k] using (a k).resp (eventually_nhdsSet_iff.mp (q _) _ ((Y k).vertex_mem.le.trans p.le))
 · intro x e
   by_cases z : ∀i, x ∉ K i
   · exact LocallyInvertible.id.congr (y x z)
   push Not at z;obtain ⟨i, z⟩ := z
   exact (d i x (e _ (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)))).congr
     (eventually_nhdsSet_iff.mp (q _) x z)
 intro x
 by_cases z : ∀i, x ∉ K i
 · exact (PullsBackAt.make' (w _ fun i h => z i ((show (Y i).radius x < 1 from h).le.trans
           p.le))).resp (y x z)
 push Not at z; obtain ⟨i, z⟩ := z
 exact (m i x z).resp (eventually_nhdsSet_iff.mp (q _) x z)

lemma exists_equivalence_list {l r : List EmbeddedBall}
   (b : BallPresentation l B U)
   (c : BallPresentation r B V)
   (h : List.Forall₂ EquivalentBalls l r)
   (w : ∀x, (∀i ∈ r, x ∉ EmbeddedBall.interior i)→U.AgreeAt V x) :
   ∃F : AmbientHomeomorph, ConeEquivalence F (l.map EmbeddedBall.coneChart)
     (r.map EmbeddedBall.coneChart)
       B.toConeChart B.toConeChart U V := by
 have k :=
   (show ∃n, ∃X Y : Fin n→EmbeddedBall, l = List.ofFn X ∧ r = List.ofFn Y ∧ ∀i,
       EquivalentBalls (X i) (Y i) by
    clear b c w
    induction h with
    | nil=>exact ⟨0,Fin.elim0,Fin.elim0,rfl,rfl,fun i=>i.elim0⟩
    | @cons a d _ _ e _ ih =>
      obtain ⟨n, X, Y, rfl, rfl, m⟩ := ih
      exact ⟨n+1,Fin.cons a X,Fin.cons d Y,by simp,by simp,fun i=>by cases i using Fin.cases <;>  simp [m,e]⟩)
 obtain ⟨_, _, _, rfl, rfl, m⟩ := k
 exact exists_equivalence b c m (fun x t => w _ fun i h => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h;exact t _)

end EquivalentBalls

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

def planeEquiv : TransversePlane ≃L[ℝ] Euclidean 2 := LinearEquiv.toContinuousLinearEquiv {
  toFun := fun x => WithLp.toLp _ ![x.1, x.2]
  invFun := fun v => (v 0, v 1)
  left_inv := by intro; simp
  right_inv := by intro; ext i;fin_cases i <;> simp
  map_add' := by intros;ext i;fin_cases i <;> simp
  map_smul' := by intros;ext i;fin_cases i <;> simp }

lemma mem_closedDisk_iff(x : SpaceTime) :
    euclideanEquiv x ∈ closedDisk 4 ↔ euclideanRadius x ≤ 1 := by
  simp[closedDisk, euclideanRadius]

lemma mem_disk_iff(x : SpaceTime) : euclideanEquiv x ∈ disk 4 ↔ euclideanRadius x < 1 := by
  simp[disk, euclideanRadius]

namespace BallEvaluation

abbrev FramedSheet := FramedSubmanifold AmbientSpace AmbientSpace 2

abbrev Iso := Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace AmbientSpace

def coordinateSurface(S : FramedSheet) : FramedSurface := ⟨euclideanEquiv ⁻¹' S.support,
   fun x => planeEquiv.symm.toContinuousLinearMap ∘L S.frame (euclideanEquiv x) ∘L euclideanEquiv.toContinuousLinearMap⟩

variable {S T : FramedSheet}

lemma zeroOffSupport_coordinateSurface(S) : (coordinateSurface S).ZeroOffSupport := fun _ y => by
   dsimp only [coordinateSurface];rw [S.frame_zero_off_support _ y];simp

lemma agreeAt {x} (w : S.frame (euclideanEquiv x) = T.frame (euclideanEquiv x)) :
    (coordinateSurface S).AgreeAt (coordinateSurface T) x := ⟨by
   change euclideanEquiv x ∈ S.support ↔ euclideanEquiv x ∈ T.support
   rw[←S.frame_ne, ←T.frame_ne, w],
   by dsimp only [coordinateSurface]; rw[w]⟩

lemma chart {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Manifold.SmoothPartialEquiv E F E F){x}(h : x ∈ u.source) :
   SmoothNear (u : E→F) x ∧ HasFDerivAt u (u.tangent x) x := by
 have n : SmoothNear (u : E→F) x := (u.open_source.eventually_mem h).mono fun _ m =>
       contMDiffAt_iff_contDiffAt.mp (u.contMDiffOn.contMDiffAt (u.open_source.mem_nhds m))
 have q:u.tangent x= fderiv ℝ u x:=by rw[Manifold.PartialDiffeomorph.tangent, mfderiv_eq_fderiv]
 exact ⟨n, q.symm ▸ (n.self_of_nhds.differentiableAt (by simp)).hasFDerivAt⟩

lemma regularAt_coordinateSurface(x : SpaceTime) (n : euclideanEquiv x ∉ S.support→∀ᶠ z in 𝓝
      (euclideanEquiv x), z ∉ S.support) :
 FramedLocus.RegularAt (fun _ : ℝ => framedLocus (coordinateSurface S)) 0 x := by

 let L : FramedLocus AmbientSpace :=
   ⟨S.support, fun z => planeEquiv.symm.toContinuousLinearMap ∘L S.frame z⟩
 have W : FramedLocus.RegularAt (fun _ : ℝ => L) 0 (euclideanEquiv x) := by
    refine ⟨fun r => (continuousAt_snd (p := (0, euclideanEquiv x))).eventually (n r),
       fun m => planeEquiv.symm.surjective.comp (S.frame_surj m), ?_⟩

    intro h; obtain ⟨u, v, a⟩ := S.exists_flattening_chart _ h
    let M := (planeEquiv.symm.toContinuousLinearMap ∘L normalProjection 2)
    refine ⟨M ∘ u ∘ Prod.snd, ?_, ?_, ?_⟩
    · exact (continuousAt_snd.eventually (chart u v).1).mono fun _ e =>
         M.contDiff.contDiffAt.comp _ (e.comp _ contDiffAt_snd)
    · exact (continuousAt_snd.eventually (u.open_source.eventually_mem v)).mono
         fun y i => (a _ i).1.symm.trans (map_eq_zero_iff _ planeEquiv.symm.injective).symm
    exact (continuousAt_snd.eventually (u.open_source.eventually_mem v)).mono fun y i m => by
         change fderiv ℝ (M ∘ u) y.2 = _ ∘L S.frame y.2
         rw [(M.hasFDerivAt.comp _ (chart u i).2).fderiv, (a _ i).2 m]
         rfl
 have e := W.pullback (r := fun _ => 0) (p := 0) (l := fun (_ : ℝ) => euclideanEquiv)
    (Eventually.of_forall fun _ => contDiffAt_const)
    (Eventually.of_forall fun _ => euclideanEquiv.contDiff.contDiffAt.comp _ contDiffAt_snd)
    (show Surjective (fderiv ℝ euclideanEquiv x) from euclideanEquiv.fderiv (x := x) ▸ euclideanEquiv.surjective)
 convert e using 2
 ext1
 · rfl
 funext k; unfold FramedLocus.pullback; dsimp only;rw [euclideanEquiv.fderiv];rfl

variable {u : Iso}

def coordinateMap(u : Iso) : SpaceTime→SpaceTime :=
  fun x => euclideanEquiv.symm (u (euclideanEquiv x))

lemma derivative_coordinateMap (u : Iso) {x : SpaceTime} (m : euclideanEquiv x ∈ u.source) :
 fderiv ℝ (BallEvaluation.coordinateMap u) x = euclideanEquiv.symm.toContinuousLinearMap ∘L
   u.tangent (euclideanEquiv x) ∘L euclideanEquiv.toContinuousLinearMap :=
 (euclideanEquiv.symm.hasFDerivAt.comp x ((chart u m).2.comp x euclideanEquiv.hasFDerivAt)).fderiv

lemma locallyInvertible_coordinateMap (u : Iso) {x : SpaceTime} (m : euclideanEquiv x ∈ u.source) :
    LocallyInvertible (BallEvaluation.coordinateMap u) x := by

 refine ⟨(euclideanEquiv.continuous.continuousAt.eventually (chart u m).1).mono fun _ y =>
       euclideanEquiv.symm.contDiff.contDiffAt.comp _ (y.comp _ euclideanEquiv.contDiff.contDiffAt), ?_⟩
 rw [derivative_coordinateMap _ m]
 exact euclideanEquiv.symm.surjective.comp ((u.tangentIso m).surjective.comp
     euclideanEquiv.surjective)

lemma pullsBackAt (u : Iso) {x} (m : euclideanEquiv x ∈ u.source)
 (e : (S.frame (u (euclideanEquiv x))).comp (u.tangent (euclideanEquiv x)) =
     T.frame (euclideanEquiv x)) :
    PullsBackAt (coordinateSurface S) (coordinateSurface T) (BallEvaluation.coordinateMap u) x := by

 have k : (u (euclideanEquiv x)) ∈ S.support ↔ euclideanEquiv x ∈ T.support := by
   rw [←S.frame_ne, ←T.frame_ne, ←e]
   constructor

   · intro h v
     apply h
     ext1 z; obtain ⟨y, rfl⟩ := (u.tangentIso m).surjective z
     exact DFunLike.congr_fun v _
   exact fun h v => h (v.symm ▸ ContinuousLinearMap.zero_comp _)
 have r : euclideanEquiv (BallEvaluation.coordinateMap u x) = u (euclideanEquiv x) :=
   euclideanEquiv.apply_symm_apply _
 refine ⟨?_, fun _ => locallyInvertible_coordinateMap u m, fun _ => ?_⟩
 · change euclideanEquiv _ ∈ S.support ↔ euclideanEquiv x ∈ T.support
   rwa[r]
 unfold FramedSurface.pullback coordinateSurface
 apply ContinuousLinearMap.ext; intro
 dsimp only
 simp only [derivative_coordinateMap _ m, ←e, r, ContinuousLinearMap.comp_apply,
     ContinuousLinearEquiv.coe_coe, euclideanEquiv.apply_symm_apply]

lemma positive_coordinateMap(u : Iso)
    (a : (Manifold.ChartOrientation.standard _).PreservesOrientation
      (Manifold.ChartOrientation.standard _) u)
   {x : SpaceTime}(v : euclideanEquiv x ∈ u.source) :
    LocallyInvertible.pos (BallEvaluation.coordinateMap u) x := by
 rw [LocallyInvertible.pos, derivative_coordinateMap _ v]
 rw [(Manifold.ChartOrientation.standard AmbientSpace).chart_preservesOrientation_iff] at a
 exact (show 0 < (u.tangent _).det from a _ v).trans_eq
    ((u.tangent _).toLinearMap.det_conj euclideanEquiv.symm.toLinearEquiv).symm

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

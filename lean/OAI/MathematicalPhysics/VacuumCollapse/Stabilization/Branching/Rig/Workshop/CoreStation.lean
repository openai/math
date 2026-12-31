module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreTerrain
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Station setup for charts

`Stock` is used in preparation; here at a specified lift, a `Station`.
`Desk` packages the data used in the chart formulas themselves (at one
station). We are going to construct a patch for each Desk.
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar

structure Desk where
  v : Vertex
  g : Met
  pole : V 4 → V 4
  roof : ℝ
  γ : ℝ
  r : ℝ

variable [Zoom] [Depth] [Bench]

abbrev desk : Hy (Kit → Lift → Desk) :=
  fun d i => ⟨d.vertex i,met d.f,pole d,roof,γ,r⟩

/-- Station in preparation. We work in the full chart preparation context
(hence include all routine zoom assumptions, etc.). -/
structure Station [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
    (d : Hy Kit) (i : Hy Lift) : Prop extends Seat d where
  has : Ev (d.has i)

/-- At an image point. -/
structure Land (d : Hy Kit) (i : Hy Lift) (y : Hy (V 4)) : Prop where
  loc : Ev (y ∈ X)
  lat_le : Ev (lat y ≤ roof)
  same : Ev (d.f y = d.g y)
  clear : weak = true → Ev (∀ j, d.has j → j ≠ i → ¬ Around δ (d.vertex j).x y)

def sky : Hy (Kit → ℕ → Half → Set (V 3)) :=
  fun d => if weak then d.beams else Kit.sectors

def launch : Hy (Kit → Lift → Half → V 4 → V 3 → Prop) :=
  fun d => d.Launch budget (sky d)

namespace Station
open scoped SmoothBranching.Ultra.Grow Vec

variable [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h
/-- Abbreviation to access this station's data. -/
abbrev D (_h : Station d i) : Hy Desk := desk d i

lemma cones : Ev (d.Cones S budget (sky d)) := by
  cases w : weak
  · simpa [sky,w] using (h.strongTests w).mono Kit.StrongTests.toCones
  · simpa [sky,w] using (h.weakTests w).mono Kit.WeakTests.toCones

lemma ready' : Ev (Ready cap budget d.g (d.v i.1)) :=
  h.has.mp (h.ready.all _)

lemma vgood : Ev (h.D.v.Good h.D.g) :=
  (h.background_f.echo.and (h.has.and h.cones)).mono fun g =>
    vertex_good g.1 (g.2.2.ready _ g.2.1).toGood

lemma vx : Ev (h.D.v.x ∈ X) := h.vgood.mono Vertex.Good.mem

lemma vp : Ev (0 < h.D.v.L) := h.vgood.mono Vertex.Good.pos

lemma pole_vertex : Ev (h.D.pole h.D.v.x = h.D.v.E *ᵥ e₀) := h.has.mp (h.aligned.all i)

lemma length :
    Ev (0 < h.D.v.L) ∧ h.D.v.L ≐[low] rad h.D.v.x :=
  ⟨h.vp,(vertex_tick h.ready').2⟩

lemma sound : Sound low h.D.v.E :=
  (h.bank.frame h.vx ((h.vertex h.has).mono Vertex.Good.pull)
    (h.pole_vertex.mono Eq.symm)).mono spare_low

lemma rear : Ev (lat h.D.v.x ≤ cap - 2 / budget) :=
  h.ready'.mono fun h => (lat_dy _ _).trans_le h.lat

lemma agree : Ev (d.Agree budget h.D.v.x) := by
  cases w : weak
  · exact (h.fake_eq w).mono fun h _ _ => congrFun h _
  · filter_upwards [h.request w,h.has] with _ f hi using
      vertex_agree f.reg.echo f.fake.echo (f.tests.site _ hi)

lemma mild : Mild h.D.g := h.bank.model.met

lemma air : Flight.Air low h.D.g := h.bank.model.air.mono spare_low

lemma mid : Ev (d.mid = (cap0 + cap)/2) := by
  filter_upwards [h.cap_eq,h.cap0_eq] with _ e f
  rw [Kit.mid,e,f]; ring

lemma collar_roof :
    Ev (cap < protectMargin ∧ protectMargin < roof ∧ roof < d.mid ∧
      (roof ∈ collar ∧ d.mid < 1 ∨ 1 < roof)) := by
  filter_upwards [h.mid,h.hall_good] with _ e g
  obtain ⟨a,b,c,d'⟩ : cut 0.182 ≤ cap ∧ cap < cap0 ∧
      (cap0 ≤ cut 0.203 ∨ 1 < cap) ∧ (cap0 < 1 ∨ 1 < cap) :=
    ⟨g.rear,g.lt,g.top,g.caps⟩
  rw [e,roof,protectMargin,collar,mem_Icc]
  refine ⟨by linarith only [b], by linarith only [b], by linarith only [b], ?_⟩
  by_cases u : 1 < cap
  · right; linarith only [b,u]
  left
  exact ⟨⟨by linarith only [a,b], by linarith only [b,c.resolve_right u]⟩,
    by linarith only [b,d'.resolve_right u]⟩

variable {y : Hy (V 4)} (l : Local low h.D.v.x y)
include l

lemma behind : Ev (lat y < cap) ∧ lat y-cap ≐[low] 1 := by
  have f : lat y ≲[low] 1 := by
    unfold lat; rigrow [component y 0]
  have e : Ev (lat y-lat h.D.v.x ≤ 1/budget) := by ugrow [l.lat_near,B_tick]
  have a : Ev (lat y-cap ≤ -(1/budget)) := by
    filter_upwards [e,h.rear] with _ e k
    linear_combination e+k
  ugrow [a,f,B_tick,Kind.cap.level_bound,spare_low]

lemma same_germ : Ev (d.f =ᶠ[𝓝 y] d.g) := by
  have e : Ev (‖y-h.D.v.x‖ < budget⁻¹ * rad h.D.v.x) := by rigrow [l.tiny,B_tick]
  filter_upwards [h.agree,e] with _ g e using
    ((continuousAt_id.sub continuousAt_const).norm.eventually_lt_const e).mono
      (fun _ hy => g _ hy.le)

lemma same_met : Ev (h.D.g =ᶠ[𝓝 y] met d.g) :=
  (h.same_germ l).mono fun e => e.fun_comp EAlg.mat

lemma near_land : Land d i y := by
  refine ⟨l.right,by ugrow [h.collar_roof.left,h.collar_roof.right.left,(h.behind l).1],
    (h.same_germ l).mono fun e => e.self_of_nhds,fun w => ?_⟩
  refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ev_imp.mpr fun ne => ev_not.mpr fun e => ?_
  have s : Ev (budget⁻¹ * rad h.D.v.x ≤ ‖(d.vertex j).x-h.D.v.x‖) := by
    filter_upwards [h.weakTests w,h.has,hj,ne] with _ t hi hj ne using t.spaced _ hi _ hj ne.symm
  unfold Around at e
  have g : Local low (d.vertex j).x y := ⟨by rigrow! [e,l.tiny,l.rad_eq,margin_tick,low_light]⟩
  change False
  rigrow [s,B_tick,(l.trans g.symm).tiny]

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

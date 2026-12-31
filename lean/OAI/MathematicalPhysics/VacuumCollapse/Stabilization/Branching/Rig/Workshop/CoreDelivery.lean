module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Station.CoreMeeting
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreRecopy
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreFitted
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Delivery of cone charts

We finish injectivity using the encounter results. Then collect
pointwise results as the uniform guarantees on installed charts.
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

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight

namespace Station
open scoped Vec

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable [CurvatureAPI]

variable {z u : Hy (V 4)} {k m : Hy Half}
variable (mem : Ev (z ∈ Ω d i))
include mem

lemma long (l : ¬ Local light h.D.v.x (h.D.ψ z)) : ∃ k : Hy Half, h.Scope k z :=
  h.far_scope mem (by
    have t : ¬ ‖z‖ ≺[light] 1 := fun p => l (h.near_ψ p).2
    rigrow [t])

lemma tiny_of_local (l : Local light h.D.v.x (h.D.ψ z)) : ‖z‖ ≺[light] 1 := by
  by_contra n
  obtain ⟨_,v⟩ := h.far_scope mem (by rigrow [n])
  refine n (v.local_iff.mp ⟨?_⟩)
  rigrow [(v.x_light.symm.trans l).tiny,v.value.mono (congrArg (· - v.x))]

omit mem

namespace Scope

variable {h} (v : h.Scope k z) (w : h.Scope m u)
include v

omit [CurvatureAPI] in
lemma far_of (l : ¬ Local light h.D.v.x (h.D.ψ z)) : ¬ Local light v.x v.y :=
  fun x => l ⟨by rigrow [(v.x_light.trans x).tiny,v.value.mono (congrArg (· - h.D.v.x))]⟩

lemma hears :
    Ev (dir (h.D.hear (pin (s k z)) v.p) = bearing k z) := by
  filter_upwards [h.view (pinned v.tiny),v.one] with _ a o
  erw [a.hear (rad_one_ne o),dir_smul (a.pos (rad_one_ne o)),dir,o,inv_one,one_smul]

lemma monotone (l : ¬ Local light v.x v.y) :
    Ev (StrictMonoOn (h.D.stride k (s k z) (bearing k z)) (Ici 0)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun a => ev_forall.mpr fun _ =>
    ev_imp.mpr fun _ => ev_imp.mpr fun b => v.strict a b (.inr (v.fires l))

variable {v w}

lemma unique [Lor.PathTheory] (b : Meeting v w)
    (l : ¬ Local light v.x v.y) : Ev (z=u) := by
  have l' : ¬ Local light w.x w.y := fun t => l (b.symm.together t)
  filter_upwards [b.half l,b.time,b.unique l,b.symm.unique l',v.chron w,w.chron v,
    v.hears,w.hears,v.q_sub,w.q_sub,v.monotone l,v.nonneg,w.nonneg] with
    _ f t L R A B V W C D M p q
  have a : s k z = s m u := by
    rcases lt_trichotomy (s k z) (s m u) with r|r|r
    · exfalso; exact (chron_time (A r)).ne (by rw [(L (.inr (A r))).1])
    · exact r
    · exfalso; exact (chron_time (B r)).ne (by rw [(R (.inr (B r))).1])
  have x : v.x=w.x := congrArg h.D.birth a
  have h' : bearing k z = bearing m u := by rw [← V,a,(L (.inl x)).2,W]
  have s' : ρ z = ρ u := M.injOn p q (by rw [← C,t,x,a,h',f,D])
  exact (put_s k z).symm.trans (by rw [a,h',s',f,put_s])

end Scope

lemma injective [Lor.PathTheory] :
    Ev (InjOn h.D.ψ (Ω d i)) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun p => ev_forall.mpr fun u =>
    ev_imp.mpr fun q => ev_imp.mpr fun e => ?_
  have w := e.mono (congrArg (· - h.D.v.x))
  by_cases l : Local light h.D.v.x (h.D.ψ z)
  · exact h.head_ψ.injective (h.tiny_of_local p l)
      (h.tiny_of_local q ⟨by rigrow [l.tiny,w]⟩) e
  · obtain ⟨_,v⟩ := h.long p l
    obtain ⟨_,b⟩ := h.long q (fun t => l ⟨by rigrow [t.tiny,w]⟩)
    have m : Meeting v b := by
      refine ⟨v.x_light.symm.trans b.x_light,?_⟩
      filter_upwards [v.value,e,b.value] with _ a e f; rwa [←a,←f]
    exact Scope.unique m (v.far_of l)

include mem in
lemma separation (w : weak = true) {j : Hy Lift} (q : Ev (d.has j)) (ne : Ev (i ≠ j)) :
    ¬ Local light (d.vertex j).x (h.D.ψ z) := by
  intro l
  have g : ¬ Local light h.D.v.x (h.D.ψ z) := by
    intro t
    have b : Ev (budget⁻¹ * rad h.D.v.x ≤ ‖(d.vertex j).x-h.D.v.x‖) := by
      filter_upwards [h.weakTests w,h.has,q,ne] with _ s p q n using s.spaced _ p _ q n
    change False
    rigrow [(t.trans l.symm).tiny,b,B_tick,low_light]
  obtain ⟨_,v⟩ := h.long mem g
  have t := ((v.fires (v.far_of g)).weak_clear v.seg w).right
  have n : Ev (¬ Around budget⁻¹ (d.vertex j).x (h.D.ψ z)) := by
    filter_upwards [t,v.value,q,ne] with _ t e q n
    rw [e]; exact t _ q n
  unfold Around at n
  change False
  rigrow [n,l.tiny,B_tick,low_light]

variable [Print]

lemma prism [Lor.PathTheory] : Prism d i where
  zero := h.ψ_vertex.left
  jac_zero := h.ψ_vertex.right.left
  M_zero := h.ψ_vertex.right.right
  inj := by simp only [Print.chart_eq,Desk.patch]; exact h.injective
  here p := h.here p
  close m := h.close (tiny_center m)
  plane_zero := ev_forall.mpr fun _ => ev_imp.mpr fun b => h.plane_zero b
  plane_inj := by simp only [Print.chart_eq,Desk.patch]; exact h.nook_inj
  same_plane := .of_forall (by
    intro _ n u e
    simp only [Print.chart_eq,Desk.patch]
    have p := show h.D.page n = h.D.page u by rw [Desk.page,Desk.page,e]
    exact ⟨p,funext fun z => show h.D.skull n z = h.D.skull u z from
      by rw [Desk.skull,Desk.skull,p,e]⟩)
  plane b m := h.plane_at b (tiny_nook m)
  through := h.through (.of_forall (by intro; rw [Print.chart_eq]; exact ⟨rfl,rfl⟩))
  echo := h.echo_patch

lemma shared {j : Hy Lift} (g : Station d j) (w : weak = true) (ne : Ev (i ≠ j))
    {y : Hy (V 4)} (s : Ev (Bench.sees d i k z y))
    (p : Ev (y ∈ (chart d j).ψ '' Ω d j)) :
    Ev (d.Launch budget d.beams i k ((chart d i).emit k z) ((chart d i).shoot k z)) := by
  obtain ⟨v,e⟩ := h.sees s
  simp only [Print.chart_eq,Desk.patch] at p ⊢
  obtain ⟨u,p⟩ := ev_exists.mp p
  have a : ¬ Local light h.D.v.x (g.D.ψ u) :=
    g.separation p.left w h.has (ne.mono Ne.symm)
  have b : Ev (g.D.ψ u-h.D.v.x=h.D.ψ z-h.D.v.x) :=
    (p.right.and e).mono fun k => congrArg (· - _) (k.1.trans k.2.symm)
  have r := (v.fires (v.far_of (fun l => a ⟨by rigrow [l.tiny,b]⟩))).fired
  simp only [launch,sky,w,↓reduceIte] at r
  exact r

lemma assembly {j : Hy Lift} (g : Station d j)
    {y : Hy (V 4)} (s : Ev (Bench.sees d i k z y)) (p : Ev (Bench.sees d j m u y))
    (n : Ev (Around δ ((chart d i).emit k z) ((chart d j).emit m u))) :
    Meeting (h.sees s).1 (g.sees p).1 := by
  simp only [Print.chart_eq] at n
  exact meeting _ _ (((h.sees s).2.and (g.sees p).2).mono fun k => k.1.trans k.2.symm) n

end Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [TrailTheory] [CurvatureAPI]
  [Print] [Lor.PathTheory] [Lor.PushAPI]

lemma Seat.deliver {d : Hy Kit} (h : Seat d) : Spot d := by
  have f {i : Hy Lift} (m : Ev (d.has i)) : Station d i := ⟨h,m⟩
  refine ⟨h.toPost,fun m => (f m).prism, fun m => (f m).thread,fun s => (f s.left).sight s,
    fun w => ?_,?_,?_⟩
  all_goals refine ev_forall.mpr fun i => ev_forall.mpr fun k => ev_forall.mpr fun z =>
    ev_forall.mpr fun y => ev_imp.mpr fun s => ev_forall.mpr fun j => ?_
  · exact ev_imp.mpr fun ne => ev_imp.mpr fun mj => ev_imp.mpr ((f s.left).shared (f mj) w ne s)
  · refine ev_forall.mpr fun u => ev_imp.mpr fun t => ev_imp.mpr fun n => ?_
    simp only [Print.chart_eq]
    exact ((f s.left).assembly (f t.left) s t n).same.mono fun k => k rfl
  · refine ev_forall.mpr fun m => ev_forall.mpr fun u => ev_imp.mpr fun t => ev_imp.mpr fun n =>
      ev_forall.mpr fun zz => ev_imp.mpr fun r => ?_
    simp only [Print.chart_eq] at r
    obtain ⟨v,e⟩ := (f s.left).sees r
    exact ((f s.left).assembly (f t.left) s t n).order v
      ((v.value.and e).mono fun g => g.1.symm.trans g.2)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

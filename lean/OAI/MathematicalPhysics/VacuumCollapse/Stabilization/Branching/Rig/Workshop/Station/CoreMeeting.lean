module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Station.CoreThread
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreTravel

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Station

/-!
# Two-ray encounters

Local chronological control for short trips, and the unique ray
condition for long ones. Comparison of labels using push-up.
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

open scoped Vec

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable [CurvatureAPI]

omit [CurvatureAPI] in
lemma push [Lor.PushAPI] : Ev ((Lor.ofSlice (met d.f)).PushUp X) :=
  h.air.reg.mono fun e => (Lor.regular_ofSlice (fun x m => (e x m).sliced) isOpen_X
    (fun x m => ((e x m).cd.of_le (by decide)).contDiffWithinAt)).pushUp

namespace Scope

variable {h} {k : Hy Half} {z : Hy (V 4)} (v : h.Scope k z)
include v

lemma causal [Lor.PathTheory] :
    Ev ((k=.future → (Lor.ofSlice (met d.f)).Causal X v.x v.y) ∧
        (k=.past → (Lor.ofSlice (met d.f)).Causal X v.y v.x)) := by
  filter_upwards [v.reach,v.stride_specs.1] with _ r p
  have c : (Lor.ofSlice (met d.f)).CausalOn (pos h.D.g v.x v.p) (uIcc (v.x 0) v.q) := by
    refine .of_deriv (fun _ m => (r.sub m).deriv.differentiableAt) (fun t m => ?_)
    rw [(r.sub m).deriv.deriv]
    have w := (r.sub m).reverse
    exact tang_causal w.regular.sliced w.nonzero
  have b : MapsTo (pos h.D.g v.x v.p) (uIcc (v.x 0) v.q) X := fun _ m => (r.sub m).finish
  constructor
  · intro f
    have l : v.x 0 < v.q := by simpa only [f,Half.sign_future,one_mul,sub_pos] using p
    simpa only [pos_start] using! c.causal_of_le b l.le Icc_subset_uIcc
  · intro f
    have l : v.q < v.x 0 := by simpa only [f,Half.sign_past,neg_one_mul,neg_sub,sub_pos] using p
    simpa only [pos_start] using! c.causal_of_le b l.le (by rw [uIcc_of_ge l.le])

omit [CurvatureAPI] in
lemma x_light : Local light h.D.v.x v.x :=
  ⟨by rigrow [v.narrow,h.birth_near v.tiny,h.length,low_light]⟩

lemma local_iff : Local light v.x v.y ↔ ‖z‖ ≺[light] 1 := by
  constructor
  · intro l
    rigrow [l.tiny,v.motion,v.stride_specs,v.tick,v.sizes,v.pos_a,
      v.nonneg.mono Real.one_le_exp,low_light]
  · exact fun l => ⟨by rigrow [v.motion,v.gap_tiny (by rigrow [l,v.sizes]),low_light]⟩

lemma fires (q : ¬ Local light v.x v.y) : v.toToken.Launch :=
  v.launch.resolve_left (by rw [v.local_iff] at q; rigrow [q,v.sizes])

lemma null (l : Local light v.x v.y) :
    Ev (¬ (Lor.ofSlice (met d.f)).Chron X v.x v.y ∧
        ¬ (Lor.ofSlice (met d.f)).Chron X v.y v.x) := by
  have t := v.local_iff.mp l
  have b : Ev (ρ z < h.D.γ) := by
    change Ev (ρ z < γ)
    rigrow [v.sizes,t,γ_tick]
  filter_upwards [h.no_chron t v.one,v.pos_a,b,v.one] with _ g p b o
  have e : v.y = h.D.plane (bearing k z) z := by
    change h.D.full k z = _
    rw [h.D.as_plane p b,Desk.page,dir,o,inv_one,one_smul]
  rw [Desk.screen_bearing p,←e] at g
  exact g

end Scope

variable {h} {j : Hy Lift} {g : Station d j} {k m : Hy Half}
    {z u : Hy (V 4)}

structure Meeting (v : h.Scope k z) (w : g.Scope m u) : Prop where
  near : Local light v.x w.x
  meet : Ev (v.y=w.y)

namespace Meeting

variable {v : h.Scope k z} {w : g.Scope m u} (b : Meeting v w)
include b

section
omit [CurvatureAPI]

lemma symm : Meeting w v := ⟨b.near.symm,b.meet.mono Eq.symm⟩

lemma time : Ev (v.q = w.q) := b.meet.mono (congrArg (fun x : V 4 => x 0))

lemma together (l : Local light v.x v.y) : Local light w.x w.y :=
  ⟨by rigrow [(b.near.symm.trans l).tiny,b.meet.mono (congrArg (· - w.x))]⟩

end

lemma half (l : ¬ Local light v.x v.y) : Ev (k=m) := by
  by_contra s
  have t : Ev (|v.q-v.x 0| ≤ |(w.x-v.x) 0|) := by
    filter_upwards [v.stride_specs.1,w.stride_specs.1,b.time,ev_not.mpr s] with _ p q t n
    rw [← t] at q
    rw [Pi.sub_apply]
    rcases (show k=.past ∧ m=.future ∨ k=.future ∧ m=.past from by
      revert n; cases k <;> cases m <;> simp) with ⟨r,s⟩|⟨r,s⟩
    all_goals
      have a := congrArg Half.sign r
      have d := congrArg Half.sign s
      rw [a] at p; rw [d] at q
      simp at p q
      exact abs_le.mpr (by constructor <;> linarith [le_abs_self (w.x 0 - v.x 0),neg_le_abs (w.x 0 - v.x 0)])
  exact l ⟨by rigrow [t,v.motion,b.near.tiny,low_light]⟩

lemma unique (l : ¬ Local light v.x v.y) :
    Ev (v.x = w.x ∨ (Lor.ofSlice (met d.f)).Chron X v.x w.x →
      v.x = w.x ∧ v.p = w.p) := by
  have a := v.fires l
  have c := w.fires (fun r => l (b.symm.together r))
  have n : Ev (‖w.x-v.x‖ ≤ rad v.x / budget) := by rigrow [b.near.tiny,B_tick,low_light]
  have p : Ev (v.q ≠ v.x 0 ∧ w.q ≠ w.x 0) := by rigrow [v.stride_specs,w.stride_specs]
  filter_upwards [h.cones,a.fired,c.fired,b.half l,n,p,b.time,b.meet,
    Warrant.mid v.seg,Warrant.mid w.seg] with _ T a c s n p e r V W cmp
  change launch d j m w.x w.p at c
  rw [← s] at c W
  refine T.unique _ _ _ _ _ _ _ a c n cmp _ V ?_ p.1 ?_ ?_
  · rw [e]; exact W
  · rw [e]; exact p.2
  · change pos (met d.f) v.x v.p v.q = pos (met d.f) w.x w.p w.q at r
    rwa [←e] at r

variable [Lor.PathTheory] [Lor.PushAPI]

lemma same :
    Ev (k=m → ¬(Lor.ofSlice (met d.f)).Chron X v.x w.x) := by
  by_cases l : Local light v.x v.y
  · filter_upwards [h.push,v.causal,w.causal,v.null l,w.null (b.together l),b.meet]
      with _ p a c n m e s t
    rw [← e] at c m
    rcases (show k=.past ∨ k=.future by cases k <;> simp) with r|r
    · exact m.2 (p.right (a.2 r) t)
    · exact n.1 (p.left t (c.1 (s.symm.trans r)))
  · filter_upwards [b.unique l] with _ r _ t
    exact (chron_time t).ne (by rw [(r (.inr t)).1])

end Meeting

variable [Lor.PathTheory]

lemma Scope.chron (v : h.Scope k z) (w : h.Scope m u) :
    Ev (s k z < s m u → (Lor.ofSlice (met d.f)).Chron X v.x w.x) :=
  ev_imp.mpr (h.birth_chron v.tiny w.tiny)

lemma Meeting.order [Lor.PushAPI] {v : h.Scope k z} {w : g.Scope m u}
    (b : Meeting v w) {z' : Hy (V 4)} (v' : h.Scope k z')
    (e : Ev (v'.y=w.x)) :
    Ev (0 ≤ m.sign * (s k z - s k z')) := by
  have l := (v'.x_light.symm.trans v.x_light).trans b.near
  have n := v'.null ⟨by rigrow [l.tiny,e.mono (congrArg (· - v'.x))]⟩
  filter_upwards [h.push,v.causal,w.causal,v'.causal,n,b.meet,e,
    b.same,b.symm.same,v.chron v',v'.chron v] with _ p a c d r f e S T L R
  rw [← f] at c; rw [e] at d r
  by_contra! t
  rcases (show m=.past ∨ m=.future by cases m <;> simp) with q|q
  · have t := R (by simpa [q] using t)
    rcases (show k=.past ∨ k=.future by cases k <;> simp) with s|s
    · exact T (q.trans s.symm) (p.right (d.2 s) t)
    · exact r.1 (p.left (p.left t (a.1 s)) (c.2 q))
  · have t := L (by simpa [q] using t)
    rcases (show k=.past ∨ k=.future by cases k <;> simp) with s|s
    · exact r.2 (p.right (c.1 q) (p.right (a.2 s) t))
    · exact S (s.trans q.symm) (p.left t (d.1 s))

omit [Lor.PathTheory] [CurvatureAPI] in
lemma meeting (v : h.Scope k z) (w : g.Scope m u)
    (e : Ev (h.D.ψ z = g.D.ψ u)) (a : Ev (Around δ v.x w.x)) :
    Meeting v w where
  near := ⟨by
    unfold Around at a
    rigrow [margin_tick,a,x_pos v.x_light.right]⟩
  meet := by
    filter_upwards [e,v.value,w.value] with _ e f g
    rwa [← f,← g]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Station

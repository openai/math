module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreStride
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Rate estimates for the radial mapping

Upper estimates in cone coordinates.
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
open SmoothBranching.Ultra.Extensions
open scoped Vec

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight

lemma trans_jet (β : Budget) (x : Hy ℝ) :
    AllJetAt β 1 Real.smoothTransition x := by
  rcases ev_or.mp (show Ev (x < 0 ∨ 0 ≤ x) from .of_forall (lt_or_ge ..)) with h|h
  · have j : AllJetAt β 1 (fun _ => (0:ℝ)) x := by rijet []
    exact j.congr (h.mono fun a => (gt_mem_nhds a).mono
      fun _ t => Real.smoothTransition.zero_of_nonpos t.le)
  rcases ev_or.mp (show Ev (1 < x ∨ x ≤ 1) from .of_forall (lt_or_ge ..)) with g|g
  · have j : AllJetAt β 1 (fun _ => (1:ℝ)) x := by rijet []
    exact j.congr (g.mono fun a => (lt_mem_nhds a).mono
      fun _ t => Real.smoothTransition.one_of_one_le t.le)
  obtain ⟨a,_,m⟩ := isCompact_Icc.exists_near (show Ev (x ∈ Icc 0 1) from h.and g)
  exact .of_near Real.smoothTransition.contDiff.contDiffAt m

abbrev Ticket := ℝ × V 3 × ℝ

namespace Desk

variable (D : Desk)

def clockOn (k : Half) (t : Ticket) := D.clock k t.1 t.2.1 t.2.2
def eventOn (k : Half) (t : Ticket) := D.event k t.1 t.2.1 t.2.2

end Desk

namespace Station.Pass

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} {h : Station d i}
variable {k : Hy Half} {t a : Hy ℝ} {w : Hy (V 3)} (v : h.Pass k t w a)
include v

abbrev point (_ : h.Pass k t w a) : Hy Ticket := (t,w,a)

lemma size : ‖v.point‖ ≲[subp] 1 := by
  unfold point
  rigrow [v.range_a,v.one,v.tiny,low_subp,T_tick]

lemma x_jet : AllJetAt subp (rad v.x) (fun s : Ticket => h.D.birth s.1) v.point := by
  rijet [h.birth_jet v.tiny,v.tick,v.size,low_subp]

variable [CurvatureAPI]

lemma p_jet : AllJetAt subp (rad v.x)⁻¹ (fun s : Ticket => h.D.aim s.1 s.2.1) v.point := by
  have j := h.note_jet (pinned v.tiny) v.one
  refine .comp_left (f:=fun s : Ticket => (pin s.1,s.2.1)) (g:=fun u => h.D.note u.1 u.2)
    (by unfold pin; rijet [v.size]) ?_
  rijet [j,low_subp,v.tick]

lemma volume_jet (l : v.toToken.Launch) :
    AllJetAt subp h.D.v.L (fun s : Ticket => h.D.volume k s.1 s.2.1) v.point := by
  by_cases f : Ev (Clipped h.D.roof k)
  · have j : AllJetAt subp h.D.v.L (fun s : Ticket => h.D.peak s.1 s.2.1) v.point := by
      have c := h.stop_jet (z:=v.point) (x:=fun s : Ticket => h.D.birth s.1)
        (p:=fun s => h.D.aim s.1 s.2.1) l f v.size v.x_jet v.p_jet
      unfold Desk.peak
      rijet [c,v.x_jet,v.tick,low_subp]
    exact j.congr (f.mono fun e => .of_forall fun _ => ite_eq_left e)
  · have z : AllJetAt subp h.D.v.L (fun _ => h.D.v.L) v.point := by rijet []
    refine z.congr ?_
    exact ((ev_not.mpr f).mono fun e => .of_forall fun _ => ite_eq_right e)

lemma far_jet (l : v.toToken.Launch) :
    AllJetAt subp (h.D.v.L * Real.exp a)
      (fun s : Ticket => h.D.volume k s.1 s.2.1 * Real.exp (s.2.2-1)) v.point := by
  have j := jet_exp (b:=subp) (x:=v.point) (u:=fun s => s.2.2-1)
    (by rijet [v.size])
  exact ((v.volume_jet l).mul j).mono (by
    simp only [Real.exp_sub]
    rigrow [Real.exp_pos 1])

omit [CurvatureAPI] in
lemma first_jet (s : a ≺[low] 1) :
    AllJetAt subp (h.D.v.L * Real.exp a)
      (fun s : Ticket => h.D.first k s.1 s.2.1 s.2.2) v.point := by
  have j := h.N_jet (z:=put k t a w) (by unfold put; rigrow [s,v.tiny,v.one,sign_unit k])
  have m : AllJetAt subp 1 (fun s : Ticket => put k s.1 s.2.2 s.2.1) v.point := by
    unfold put; rijet [v.size,sign_unit k]
  unfold Desk.first
  rijet [m,j,v.x_jet,sign_unit k,v.tick,v.nonneg.mono Real.one_le_exp,low_subp]

lemma stride_jet :
    AllJetAt subp (h.D.v.L * Real.exp a)
      (fun s : Ticket => h.D.stride k s.1 s.2.1 s.2.2) v.point := by
  have c (t : Ticket) : ContinuousAt (fun z : Ticket => z.2.2) t := by fun_prop
  rcases v.use_speed with m|l
  · refine (v.first_jet (by rigrow [m,γ_tick,v.nonneg])).congr ?_
    filter_upwards [m,γ_tick.1] with _ m p
    exact ((c v.point).eventually_lt_const m).mono fun _ n => (h.D.early p k _ _ n).1
  have j := v.far_jet l
  by_cases b : Ev (2*γ < a)
  · refine j.congr ?_
    filter_upwards [b,γ_tick.1] with _ b p
    exact ((c v.point).eventually_const_lt b).mono fun _ n => (h.D.late p k _ _ n).1
  have r : AllJetAt subp 1 (fun s : Ticket => roll h.D.γ s.2.2) v.point :=
    .comp_left (f:=fun s : Ticket => s.2.2 / γ - 1)
      (by rijet [v.size,γ_tick,light_mac,mac_subp]) (trans_jet _ _)
  unfold Desk.stride
  rijet [r,j,v.first_jet (by rigrow [b,v.nonneg,γ_tick])]

lemma q_jet : AllJetAt subp (rad v.y) (h.D.clockOn k) v.point := by
  unfold Desk.clockOn Desk.clock
  rijet [v.stride_jet,v.x_jet,v.tick,v.nonneg.mono Real.one_le_exp,v.radius_eq,
    low_light,light_mac,mac_subp,sign_unit k]

lemma y_jet : AllJetAt subp (rad v.y) (h.D.eventOn k) v.point :=
  (v.arc.plot (X:=fun s : Ticket => h.D.birth s.1)
    (P:=fun s => h.D.aim s.1 s.2.1) (Q:=h.D.clockOn k) (z:=v.point)
    (.of_forall rfl) (.of_forall rfl) (.of_forall rfl) v.x_jet v.p_jet v.q_jet).1

end Station.Pass
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

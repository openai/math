module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Dispatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Weather
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Services

/-!
# Edge dispatch

For a short edge (either orientation), with the coefficient cutoff
raised enough on reception, the transport is available, with rate
supported away from p.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P2 P3.Stars P4 SharedCat

variable {s : Setting} {X : Scene s} {P : Platform s} {i j c d : ℝ}


variable {w : Window}

structure Scene.Route (X : Scene s) (i j : ℝ) (w : Window) : Prop where
  left : i ∈ X.face
  right : j ∈ X.face
  ne : i ≠ j
  short : s.Small w
  edge (P : Platform s) : P.edge i j w ∈ P.cuts X

lemma Scene.Edge.route (e : X.Edge i j w) (g : s.Small w) : X.Route i j w :=
  ⟨e.left,e.right,e.ne,g,fun P => P.edge_cuts e⟩

lemma Setting.Small.transpose (g : s.Small w) : s.Small w.transpose := by
  obtain ⟨a,b,l,p⟩ := g
  refine ⟨-b,-a,by linarith,fun _ t h => ?_⟩
  obtain ⟨_,_⟩ := p () (-t) ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h)
  exact ⟨by linarith,by linarith⟩

lemma Scene.Route.flip (u : X.Route i j w) : X.Route j i w.transpose :=
  ⟨u.right,u.left,u.ne.symm,u.short.transpose,fun P => by rw [P.edge_flip]; exact u.edge P⟩

abbrev ReadyToFly (w : Window) := (monochrome w).CanSwitch

lemma can_fly (w : Window) (c d : ℝ) : ∃ t, d ≤ t ∧ ReadyToFly w c t :=
  ((Filter.eventually_ge_atTop d).and ((mono_spoke w).switch_eventually c)).exists

abbrev prism (w : Window) := revCut (monochrome w).seamCut


lemma Setting.Small.waive (g : s.Small w) :
    (monochrome w).cost s.Y s.v = 0 := by
  apply Spoke.cost_good _ s.good
  refine ((mono_spoke w).span_lt_iff _ s.k.pos |>.mpr ?_).le
  obtain ⟨a,b,l,p⟩ := g
  exact ⟨a,b,l,fun _ => p ()⟩

abbrev Setting.due (s : Setting) (w : Window) :=
  Pole.uniform ((monochrome w).cost s.Y)

namespace Platform

abbrev tariff (P : Platform s) (w : Window) : P.W.Cap :=
  Ctrl.const _ ((monochrome w).cost s.Y)

lemma quoted (g : s.Small w) : P.Quoted (P.tariff w) :=
  ⟨fun _ => (mono_spoke w).cost_nonneg _, by ext; exact g.waive⟩

abbrev glide (P : Platform s) (i j c d : ℝ) (w : Window) :
    WOp (P.ink i c) (P.ink j d) :=
  (WAtom.tran s.Y (P.a j) (P.a i) d c (prism w) true (s.due w)).op

variable (h : P.Has X.face) (u : X.Route i j w)

include h u in
lemma separate : P.a j ≠ P.a i :=
  fun e => u.ne (h.inj u.left u.right e.symm)


include h u in
lemma fly (l : ReadyToFly w c d) :
    P.Dispatch X (P.glide i j c d w) (P.rate j (P.tariff w)) (P.tariff w) := by
  refine ⟨h,u.right,?_,quoted u.short,le_rfl⟩
  let g : Gate P.W.b P.W.I :=
    Gate.edge (P.a i) (P.a j) (P.edge_ctrl w).seamCut
  have wf : g.WF := ⟨(separate h u).symm,(P.edge_ctrl w).short⟩
  have k : P.Restr (g.rev.cuts P.W.dial) (P.cuts X) := by
    rw [Gate.cuts_rev]
    change P.Restr [P.edge i j w] _
    exact P.W.station.restr (by simpa using u.edge P)
  exact (Station.Transport.tranSign (S := P.W.station) (.plus s.Y) (P.a j) (P.a i)
    (fun _ => d) (fun _ => c) (revCut (P.edge_ctrl w).seamCut) true (P.tariff w).uniform
    wf.rev (fun _ => (mono_spoke w).forward l) (fun _ => (mono_spoke w).pays_transpose _)
    (P.valid _) (P.valid _)).has.res ((X.safe h).solid _) ((X.safe h).solid _) k

end Platform
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

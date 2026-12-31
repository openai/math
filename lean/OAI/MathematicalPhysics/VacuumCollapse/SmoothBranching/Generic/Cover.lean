module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.GenericPanel

/-!
# Privacy of marks

If a probe has an untouched tube along certain marked trajectories,
the associated sockets are quiet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

@[expose] public section
noncomputable section

open Hb Ultra Bichar Set Filter Topology

structure Cover (j : Job) (s : Program) (W : Set Socket) (g : Met) (S : Set (V 4)) : Prop where
  bridges : ∀ n ∈ j.c.nodes, ∀ t, s.bridgePoint g n t ∈ interior S
  red : ∀ t, Frame.point g s.source t ∈ S
  logic : ∀ a ∈ j.c.emitters, logicEvent s.knob a ∈ S
  socket : ∀ x ∈ j.c.sockets, x ∈ W → ∀ t ∈ s.half x, s.point g x.cord t ∈ S

lemma Cover.quiet {j : Job} {s : Program} {W : Set Socket} {g : Met} {S : Set (V 4)}
    (h : Cover j s W g S) {g' : Met} (e : ∀ y ∈ S, g' =ᶠ[𝓝 y] g) :
    Quiet j s W g g' where
  bridges n hn t _ := (e _ (interior_subset (h.bridges n hn t))).symm
  red t _ := (e _ (h.red t)).symm
  logic a ha := (e _ (h.logic a ha)).symm
  socket x hx hx' t ht := (e _ (h.socket x hx hx' t ht)).symm

open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

namespace Panel

structure Hushed (h : Panel) (W : Set Socket) (x y : h.Space) : Prop where
  z : h.z y = h.z x
  priv : h.kit.Private h.j W (h.metric x) (h.metric y) (h.z x)

variable {h : Panel} {x y : h.Space} {s : Program} {W : Set Socket} {U S : Set (V 4)}

lemma Hushed.detune (a : h.Hushed W x y) : h.d y = 0 :=
  funext fun n => a.priv.detune n n.property

lemma Hushed.eval (a : h.Hushed W x y) {r : Row} (hr : r ∈ h.j.rows)
    (hs : r.shielded W) : h.eval y r = h.eval x r := by
  unfold Panel.eval
  rw [a.z]
  exact a.priv.eval r hr hs

lemma Hushed.tax (a : h.Hushed univ x y) (w : h.Fees) : h.tax w y = h.tax w x := by
  apply Finset.sum_congr rfl
  intro r _
  rw [a.eval r.property]
  cases r.1 <;> simp [Row.shielded]

lemma Trial.hushed [MarkAPI] {G : Params h.B → h.Space} {p : Page} {q : HC (Params h.B)}
    {v : HC h.Space} (t : h.Trial G p q v) (b : h.Base (G (p, 0)) U s)
    (fixed : Ev (OnCube duo (v.2 = (G (p, 0)).2)))
    (cov : Cover h.j s W (h.metric (G (p, 0))) S)
    (tube : Tube duo (h.metric (G (p, 0))) S (h.metric v)) :
    Ev (OnCube duo (h.Hushed W (G (p, 0)) v)) := by
  filter_upwards [fixed, tube.agrees, t.eventually (b.privacy W)] with _ e f hpriv
  intro _ ha
  exact ⟨congrArg h.knobs (e ha), hpriv ha (cov.quiet (f ha))⟩

end Panel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

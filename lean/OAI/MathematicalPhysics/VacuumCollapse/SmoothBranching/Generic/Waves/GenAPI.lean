module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Pose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericMusic

/-!
# Probe generation for genericity (Cd3, Cf, Xp)

At a station in the Arena, send finitely many probes to a common event.
Request the interactions for pairs meeting only at the event.

* A common observation window, also carried by each phase (`Zone`),
  is returned before final narrowing to the requested tube width ε.
* At each pose we have an axis of trial vertices and a `Carrier` for
  the observation data. Two test polarizations throughout.
* Each interacting pair gives a trial including the choir field
  (`Panel.Extra`). Only the path's axes need to be consistent between
  trials, not the companion vertices.
* The trial metrics and modes are exactly unperturbed (as germs)
  outside the tubes in the closed horizon and along red.
* In the observation window, they agree with the synthetic metric and
  its first order slow perturbation. More precisely `synthetic` uses
  a slow variable s; at s = 0 its metric agrees with the trial's,
  and the derivative w.r.t. s multiplied by K^r agrees with the mode.
* Recall `Extra` includes the `Change` condition on the releases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stab Cal Set Bichar EAlg EAlg.Reduced
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Points requesting silence for a probe pair. -/
def hush (s : Shell) (ε : ℝ) (l m : Pose) : Set (V 4) :=
  {x | s.sheet.gap x ≤ 0 ∧ x ∉ l.tube s ε ∪ m.tube s ε} ∪
  {x | sp x = (s.red (x 0)).1}

section
variable (u : Arena) (p : Page)
local notation "shot" => u.star p

structure Eligible (e : V 4) (l : Pose) (fr : Fin 2 → V 4) : Prop where
  event : l.e = e
  before : e 0 < l.z 0
  valid : l.Valid u.env.farm (cap true) (shot).site.shell
  gallery : (l.z, l.p) ∈ u.gallery
  frame : IsScreen (body (encode ((shot).I e))) (l.q (shot).site.shell e) fr
  safe : ∃ ε > 0, ∀ n ∈ u.env.circuit.nodes, ∀ t ∈ Icc 0 (shot).P,
    (shot).site.program.bridgePoint (shot).site.shell.i n t ∉ l.tube (shot).site.shell ε

/-- Common observation window and individual phases. -/
structure Zone {ι : Type} (e : V 4) (l : ι → Pose)
    (Ω : Set (V 4)) (w : ι → Window) : Prop where
  event : e ∈ Ω
  isOpen : IsOpen Ω
  gap : ∀ x ∈ Ω, (shot).site.shell.sheet.gap x < 0
  cloud (a) : (w a).cloud = Ω
  ready (a) : Window.Ready (shot).site.shell (l a) 2 (w a)

structure Axis where
  vertex : Fin 2 → Hy (Params u.panel.B)
  carrier : Carrier
  T : M2

variable [Tracks] (c : Choir)

/-- Single probe transmission. -/
structure Tone (e : V 4) (l : Pose) (fr : Fin 2 → V 4)
    (w : Window) (ε : ℝ) (a : Axis u) : Prop where
  stretch : Stretch a.T
  tag : a.carrier.B = send a.T (u.tag p c e (sp (l.q (shot).site.shell e)))
  active : ∀ x ∈ w.cloud, a.carrier.Active x
  phase : ∀ x ∈ w.cloud, a.carrier.phase (0,x) = w.phase x
  muted : ∀ x ∈ w.cloud, x ∉ l.tube (shot).site.shell ε → a.carrier.Muted x
  flash : a.carrier.Flash c.r (shot).I (c.metric (shot).toTake) e fr

/-- Pair signal with realizations. -/
structure Chord (e : V 4) (l l' : Pose)
    (Ω : Set (V 4)) (ε : ℝ) (a a' : Axis u) (b : PairSignal) : Prop where
  active : ∀ x ∈ Ω, b.Active x
  muted : ∀ x ∈ Ω, x ∉ l.tube (shot).site.shell ε ∪ l'.tube (shot).site.shell ε → b.Muted x
  flash : b.Flash c.r a.carrier a'.carrier (shot).I (c.metric (shot).toTake) e
  realize (i j : Fin 2) :
    ∃ (q : HC (Params u.panel.B)) (v : HC (u.panel.Space × Tensor 0 u.panel.M)),
      Path (p,0) q ∧
      (∀ [UIdx], vertex {0} q = a.vertex i) ∧
      (∀ [UIdx], vertex {1} q = a'.vertex j) ∧
      u.panel.Extra u.G (u.choir c) p q v ∧
      Ev (OnCube duo (v.1.2 = (u.G (p,0)).2)) ∧
      Tube duo (shot).I (hush (shot).site.shell ε l l') (u.panel.metric v.1) ∧
      Tube duo (c.metric (shot).toTake) (hush (shot).site.shell ε l l') (unmask v.2) ∧
      Ev (OnCube duo
        (∀ x ∈ Ω,
          let metric : Sample → Mat 4 4 :=
            b.synthetic c.r a.carrier a'.carrier (shot).I (c.metric (shot).toTake) i j
          u.panel.metric v.1 x = metric (0,x) ∧
          unmask v.2 x = K ^ c.r • fderiv ℝ metric (0,x) (1,0)))

structure Sound {ι : Type} (e : V 4) (l : ι → Pose) (fr : ι → Fin 2 → V 4)
    (Ω : Set (V 4)) (w : ι → Window) (ε : ℝ) (a : ι → Axis u) : Prop where
  tone (i) : Tone u p c e (l i) (fr i) (w i) ε (a i)
  pair {i j} : Pose.Pair (shot).site.shell (l i) (l j) →
    Pose.SingleHit (cap true) (shot).site.shell (l i) (l j) →
    ∃ b, Chord u p c e (l i) (l j) Ω ε (a i) (a j) b

end

class GenAPI [Stadium] [Tracks] : Prop where
  generate {u : Arena} {p : Page} {c : Choir}
      {ι : Type} [Finite ι] {e : V 4} {l : ι → Pose} {fr : ι → Fin 2 → V 4}
      (hu : u.Good) (hp : u.Has p) (hc : c.OK (u.star p).toTake)
      (he : (u.star p).site.shell.sheet.gap e < 0)
      (hl : ∀ i, Eligible u p e (l i) (fr i)) :
    ∃ Ω w, Zone u p e l Ω w ∧
      ∀ ε > 0, ∃ a, Sound u p c e l fr Ω w ε a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves

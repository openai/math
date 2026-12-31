module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.PortControlPlayback
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Kernel
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control

/-!
# Installing the controller with pulses

Link between the singular kernel analysis and macro reconstruction.

After arranging nodes but still using the original base scope
(before any repetitions for controller design), we emit a single
pulse at one of the nodes. `PulseAPI` requires:

* a splitting at the node making the wave solve smooth;
* the correct unstable coefficient;
* the kernel identity of readings, including at this same node with
  the short reading of the singular piece.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open Branching.Stab.Laser SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray Laser.GlobalK SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Filter Set
open scoped Topology ContDiff SmoothBranching.FastInstances

local notation "G" => Ground (Ten ℝ)

variable {e : Cal.Env} {d : ℕ}
variable (b : Scope e d) (K : Key)

/-- A patch of labels good for direct kernel interactions. -/
structure Patch (J : Set Label) : Prop where
  large : J ∈ 𝓝 0
  labels : J ⊆ K.fleet.labels
  ordinary (i) {l} : l ∈ J → K.fleet.sky i l ∈ b.O
  free (i j) (k : ℕ) {l l'} : l ∈ J → l' ∈ J →
    (K.fleet.sky i l).t < (K.fleet.sky j l').t + k * K.fleet.P →
    Free b.shell b.O (K.fleet.sky i l) ((K.fleet.sky j l').shift (k * K.fleet.P))

/-- Playback geometry relative to the base scope. -/
structure Installed (N : ℕ) : Prop where
  core : K.Core
  framed : K.fleet.Framed
  base : K.base = b.s.u.uncurry
  param : K.param = (b.s.scene.env b.s.u).uncurry
  g : K.fleet.g = b.g
  pos : 0 < N
  period : K.fleet.P = N * b.P
  radius : K.fleet.radI = 0.134
  heart : b.heart ⊆ K.zone
  punctured : K.fleet.lanes ⊆ b.punctured
  diamond (i : Fin K.count) :
    K.fleet.diamond i K.fleet.maxT ⊆ b.heart \ b.s.setup.locus
  extra : ∃ U : Set (V 4), ({K with zone := U} : Key).Core ∧
    closure K.zone ∩ K.fleet.lanes ⊆ U
  patch : ∃ J, Patch b K J

/-- The axis exception within a hole. -/
def tip (i : Fin K.count) : Set (V 4) :=
  {x | x ∈ K.fleet.hole i ∧ sp (K.fleet.toChart i x) = 0}

variable [Tracks] (R : Responses d) (k : Kernel)

/-- A pulse from node `i`. The input is density `Z`, and `τ`
a time just at or near the node, up to which `Z` vanishes.
The output is singular piece `p` and smooth force `F`.
Kernel identities are for actual pulses (even at self).
Includes receiver shifted by arbitrarily many periods.
-/
structure Pulse (i : Fin K.count) (δ r τ : Hy ℝ) (Z : Hy (Label → ℝ))
    (p : Hy MeanFn) (F : Hy G) (A : Set Label) : Prop where
  pole : K.Pole i δ r p
  cd : Ev (∀ x ∈ K.zone \ tip K i, ContDiffAt ℝ ∞ p x)
  profile : Ev (Ha.Profile ⊤ F)
  tame : Tame K.ω.sub F.uncurry
  upper : ∃ t : ℝ, Ev (∀ s ≥ t, F s = 0)
  past : Ev (∀ x : V 4, x 0 ≤ τ → p x = 0 ∧ F.uncurry x = 0)
  eqn : Ev (∀ x ∈ K.zone \ tip K i, F.uncurry x + K.L p x = K.emission i Z x)
  unstable : Ev (b.B F = ∫ l, Z l • R.S (K.fleet.sky i l))
  readings : Ev (∀ j, ∀ l ∈ duty δ r, ∀ n : ℕ,
    let z := Sky.shift (n * K.fleet.P) (K.fleet.sky j l)
    b.read (b.ret F) z + (if j = i ∧ n = 0 then K.readShort i p l else 0)
      = ∫ l', Z l' * k (K.fleet.sky i l') z)
  readMore : Ev (∀ z ∈ b.recv, (∀ s ≤ z.t, (z.atTime b.g s).1 ∉ K.fleet.hole i) →
    (∀ l ∈ A, Free b.shell b.O (K.fleet.sky i l) z ∨ z.t < (K.fleet.sky i l).t) →
    b.read (b.ret F) z = ∫ l, Z l * k (K.fleet.sky i l) z)

/-- Pulses available in any compatible geometry. -/
def PulseAPI : Prop :=
  ∀ (K' : Key) (N : ℕ), Installed b K' N →
    ∀ (i : Fin K'.count) (δ r τ : Hy ℝ),
      Narrow K'.ω.sub δ → Narrow K'.ω.sub r →
      Near (𝓝 (K'.fleet.node i).time) τ →
    ∀ (Z : Hy (Label → ℝ)), Emits K'.ω.sub δ r Z →
      Ev (∀ l ∈ duty δ r, K'.fleet.clock i l.1 ≤ τ → Z l = 0) →
    ∀ A : Set Label, A ∈ 𝓝 0 →
    ∃ (p : Hy MeanFn) (F : Hy G), Pulse b K' R k i δ r τ Z p F A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control

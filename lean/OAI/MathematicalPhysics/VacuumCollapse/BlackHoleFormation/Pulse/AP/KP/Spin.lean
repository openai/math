module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketEpoch
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.HandoffNear
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Model

/-!
# The spin pulse

A parameter-free exact block from a stationary Schwarzschild face of mass m < 1,
taking the mass to 1, spinning up and preparing the handoff to Kerr.

Duration of the pulse itself is e². As e → 0 the family converges to an
instantaneous jump followed by Schwarzschild evolution, in the strong sense
specified below. At a finer scale the field after the jump matches Kerr,
with its intended Kerr parameter nonzero and of order e² (unless the input
axis was zero), to error of higher order. All this is done with *finite*
differentiability losses, using a family regular to high order in the
stretch parameter through zero and computing its jets via the field equations;
there is no expansion hypothesis. We ask for smooth persistence at each fixed
nonzero parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter Block
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

structure Shot extends Chest where
  T : ℝ
  top : ℝ → ℝ
  outFace : Face
  -- Auxiliary fields agreeing on the closed domains of both stages.
  -- This lets us work with two-sided extensions even at the seam.
  inside : Pt → State
  post : Pt → State

namespace Shot

def cue {P : Type} (s : Shot) : Cue P := ⟨s.T, Scri.level, fun _ => s.S⟩
def cell {P : Type} (s : Shot) : Cell P := ⟨s.top, fun _ => s.u⟩

def domain (T : ℝ) : Set Pt := (Box.mk 0 T 0 (fun _ => 0.65)).set

structure Good (s : Shot) (m Z e : ℝ) : Prop where
  sq_small : e ^ 2 < 0.01
  time : s.T = e ^ 2 + Z
  start : s.top 0 = 0.8
  width : ∀ v ∈ Icc 0 s.T, 0.7 ≤ s.top v
  small : ∀ v ∈ Icc 0 s.T, s.top v < 2
  quiet : ∀ v, v ≤ 0 ∨ e ^ 2 ≤ v → ∀ u, u ≠ 0 → s.S (v, u) = 0
  valid {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (k : ℕ) (K : Set P) :
    s.cell.Valid k K s.cue (fun _ => Sch.faceRest m) (fun _ => s.outFace)
  face {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (k : ℕ) (K : Set P) :
    Face.CD k K (s.top s.T) (fun _ => s.outFace)
  late : s.toChest.Late ∞ Z
  inside_eq : ∀ p ∈ domain 1,
    s.inside p = (s.u (Stretch.time e 0 p)).stretch e
  post_eq : ∀ p ∈ domain Z,
    s.post p = s.u ((e ^ 2 + p.v, p.w), p.u)
  mass (q) : q ≠ 0 → (∫ v in 0..s.T, Scri.flux Scri.level s.S (v, q)) = 1 - m

/-- Requested convergence at coarse (spherical) scale. -/
structure Converges (k : ℕ) (Z : ℝ) (s : ℝ → Shot) : Prop where
  inside : StrongNear k (𝓝[>] 0) (fun e => (s e).inside) (fun _ => flatState) (domain 1)
  post : StrongNear k (𝓝[>] 0) (fun e => (s e).post) (Sch.state 0 1) (domain Z)

end Shot

/-- Ideal fine templates can be made arbitrarily accurate *relative* to spin.
The chosen Kerr spin is a strictly positive scalar multiple of e² times
the requested axis. -/
class SpinTheory : Prop where
  make (k : ℕ) (axis : V 3) {m Z : ℝ} (hm : m < 1) (hZ : 1 < Z) :
    ∃ (c : ℝ) (_ : 0 < c) (s : ℝ → Shot), Shot.Converges k Z s ∧
      (∀ᶠ e in 𝓝[>] 0, (s e).Good m Z e) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[>] 0,
        let a := (e ^ 2 * c) • axis
        Chest.Near k Z (s e).toChest ⟨model 1 ((-3 : ℝ) • a), 0⟩ (δ * e ^ 2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP

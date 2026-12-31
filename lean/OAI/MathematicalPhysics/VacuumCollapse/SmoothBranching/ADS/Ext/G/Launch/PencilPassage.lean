module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Sure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoBooth

/-!
# Through the chord

The reflecting proof: see ADS ggeo pencil proposition and gend.
Here the pencil maps the family of rays with wall-cut and pulse labels
to spacetime in core coordinates. `true` for outgoing (as labelled by
the future direction). Outside pulse windows we smoothly join to give
global charts on our shell.

This file is the interface to the construction of the pencil in the
body coordinates. For example we control the radial derivative of
the pencil at all labels — convenient in transforming it across
a radius change. We only need this global interface for the single
rounded metric (`central Dress.z₀`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens]

/-- Label is within four pitches of a pulse center. -/
def Window (u : K) : Prop :=
  ∃ j, IntK j ∧ |u - (K.pi / 2 + j * K.pi)| ≤ 4 * mon ((s 800 : ℝ) - s 470)

namespace Passage

/-- Working shell (same in label space and spacetime). -/
def shell : Set (KV 4) :=
  Lab.shell (edge 6) (1 + mon (s 865))

/-- Leading Schwarzschild approximation to the label differential.
Use unit mass; compact radius is `2 * srad x / mon (s 800)`. -/
def approx (σ : Bool) (x : KV 4) : KV 4 :=
  dt - (KSph.sign σ * KSph.factor (ksp x) / (1 - mon (s 800) / srad x)) • dr x

end Passage

open Passage in
/-- The global pencil through the working shell for the rounded metric. -/
structure Passage (p : Pencil K) : Prop where
  p_regular (σ : Bool) : RegularZ (s 865) (p.P σ) shell
  q_regular (σ : Bool) : RegularZ (s 865) (p.Q σ) shell
  p_repeats (σ : Bool) : RepeatsOn (fun a => p.P σ a - a) shell
  q_repeats (σ : Bool) : RepeatsOn (fun x => p.Q σ x - x) shell
  p_size : ∀ σ a, a ∈ shell → Price 0 (p.P σ a - a)
  q_size : ∀ σ x, x ∈ shell → Price 0 (p.Q σ x - x)
  p_rad : ∀ σ a, a ∈ shell → srad (p.P σ a) = srad a
  q_rad : ∀ σ x, x ∈ shell → srad (p.Q σ x) = srad x
  qp : ∀ σ a, a ∈ shell → p.Q σ (p.P σ a) = a
  pq : ∀ σ x, x ∈ shell → p.P σ (p.Q σ x) = x
  wall (σ : Bool) (t : K) (n : KS2) :
    p.Q σ (ktx t n.val) = ktx (t + (K.pi / 2 - Lens.cut n)) n.val
  invt : ∀ σ x, x ∈ shell → p.q σ (parity x) = p.q σ x
  rough : ∀ σ x, x ∈ shell →
    Price 1000 (p.q σ x - x 0 + KSph.sign σ * (2 * K.arctan (srad x) - K.pi / 2))
  null : ∀ σ x, x ∈ shell → Window (p.q σ x) →
    p.defect (central Dress.z₀) σ x = 0
  gradient : ∀ σ x, x ∈ shell → Window (p.q σ x) →
    Price 1000 (p.dq σ x - approx σ x)
  dir : ∀ σ a, a ∈ shell → Window (a 0) → Price 1000 (sdir (p.P σ a) - sdir a)
  transverse : ∀ σ a, a ∈ shell → Window (a 0) →
    ∀ v : KV 3, Price 0 v → sdir a ⬝ᵥ v = 0 →
      Price 1000 (difZ (p.P σ) a (ktx 0 v) - ktx 0 v)
  radial : ∀ σ a, a ∈ shell → Price 0 (difZ (p.P σ) a (dr a))

/-- Pencil data, including local data for the pulse. -/
class Wire where
  /-- Global pencil. -/
  pen : Pencil K
  /-- Pencil chart on a single chord (at dial `z`, stamp `θ`).
  If `space` is `true`, convert an event to its label; if `false`,
  a label to the event. Local labels using pulse units. -/
  change (σ space : Bool) (z : Dial) (θ : Phase) (x : KV 4) : KV 4

/-- Interface to the global pencil at launch. -/
class WireCore [Wire] : Prop where
  passage : Passage Wire.pen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

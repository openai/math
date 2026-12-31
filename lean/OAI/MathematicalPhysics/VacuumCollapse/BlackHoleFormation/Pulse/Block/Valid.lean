module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Problem

/-!
# The exact AP blocks

Shear inputs stop just before and just after any seam we use. “Quiet” here means
zero shear and constant tilt; it does not mean the data are stationary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Face

/-- AP mixed characteristic problem driven by this face. -/
def problem (x : Face) (e : ℝ) (L : Tilt) (S : Beam) : Problem where
  e := e
  l z := tilt L (z.v, z.u)
  left z := x.psi (z.w, z.u)
  bot z := broadcast e L S 0 x.bill (z.v, z.u)

/-- In addition to propriety we require corner compatibility, as supplied
by a short outgoing germ. There is no requirement on the size of the germ,
and here only the corner matters (the ambient box is irrelevant). -/
structure Ready (x : Face) (k : ℕ) (e : ℝ) (b : Shift) : Prop extends x.Proper where
  corner : (x.problem e (fun _ => b) 0).Corner k ⟨0, 1, 0, 1⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Incoming approximation. Readiness is asked on some uniform neighborhood of
the parameter set, but is itself a pointwise (in parameters) condition.
There's no requirement that the *limit* be Ready. -/
structure Approximates (k : ℕ) (K : Set P) (W : ℝ) (b : Shift) {ι : Type} (l : Filter ι)
    (x : ι → P → Face) (x₀ : P → Face) : Prop where
  strong : Face.Strong k K W l x x₀
  ready : ∀ᶠ z in l ×ˢ 𝓝ˢ K, (x z.1 z.2).Ready k 1 b

end Face

variable {P : Type}

namespace Cue

def problem (d : Cue P) (p : P) (e : ℝ) (x : Face) : Problem :=
  x.problem e d.L (d.S p)

/-- Predicted charges at the end. -/
def payEnd (d : Cue P) (p : P) (e : ℝ) (x : Face) (u : Q) : Bill :=
  pay e d.L (d.S p) 0 x.bill (d.T, u)

end Cue

namespace Cell

/-- At one parameter: play the cue, solving slightly beyond the top
and right-hand boundaries by a margin `δ`. On the entering and exiting
faces, transfer the quiet data exactly (to physical depths for ψ₄). -/
structure Run (c : Cell P) (k : ℕ) (d : Cue P) (p : P) (e : ℝ) (x y : Face) (δ : ℝ) : Prop where
  solves : (d.problem p e x).Solves k ((c.box d).grow δ) (c.u p)
  left : x.Proper
  right : y.Proper
  paid : ∀ u : Q, u ≠ 0 → d.payEnd p e x u = y.bill u
  psi : ∀ w ∈ Icc 0 (c.top d.T + δ), ∀ u : Q, u ≠ 0 → (c.u p ((d.T, w), u)).ψ 4 = y.psi (w, u)

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Exact AP block family at angular scale `e`. Each run is exact even
for nearby parameters and through a uniform margin. -/
structure Plays (c : Cell P) (k : ℕ) (K : Set P) (e : P → ℝ)
    (d : Cue P) (x y : P → Face) : Prop where
  good : d.Good K
  box : (c.box d).Good
  out : c.Out d K
  cd : ∀ z ∈ K ×ˢ (c.box d).set, ContDiffAt ℝ k (Function.uncurry c.u) z
  margin : ∃ δ > 0, ∀ᶠ p in 𝓝ˢ K, c.Run k d p (e p) (x p) (y p) δ

/-- Exact block at standard angular scale. -/
abbrev Valid (c : Cell P) (k : ℕ) (K : Set P) :=
  c.Plays k K (fun _ => 1)

variable {c : Cell P} {d : Cue P} {k : ℕ} {K : Set P} {e : P → ℝ} {x y : P → Face}

lemma Plays.paid (h : c.Plays k K e d x y) :
    ∀ᶠ p in 𝓝ˢ K, ∀ u : Q, u ≠ 0 → d.payEnd p (e p) (x p) u = (y p).bill u :=
  let ⟨_, _, hr⟩ := h.margin
  hr.mono fun _ h => h.paid

lemma Plays.solves (h : c.Plays k K e d x y) :
    ∀ᶠ p in 𝓝ˢ K, (d.problem p (e p) (x p)).Solves k (c.box d) (c.u p) := by
  obtain ⟨_, ha, hb⟩ := h.margin
  exact hb.mono fun _ hp => hp.solves.ungrow ha.le

end Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

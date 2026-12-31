module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.PrescribingOutputHorizontalCurl
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PacketAmplitudeRecordsAndPrices

/-!
# Nominal programming

Specifies from the effective entrance impulse through all `Amp`-levels,
with a read-off at the last one. In particular, away from pilot rows
the final packet sum must give a field whose scalar curl after two
further ideal heats would be the requested signal up to a tiny error.
See `Purify.write` for realization.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify

open Set VortexLayer
open scoped FastVector

/-- Effective entrance impulse to be sampled. -/
structure Prelude (p : TierBudgets) (d : Port) (K : Set R3) (u : R3 → R3) : Prop where
  jet : JetBoundOn 1 1 1 u univ (p.D ^ (-0.001 : ℝ))
  supp : ∀ x, u x ≠ 0 →
    ∃ y ∈ K ∪ pilots p d, dist x y ≤ p.κ ^ (-0.9816 : ℝ)

/-- Ideal packets approximating the effective impulse after one scrub.
Each has a modulated Gevrey bound, as does its curl. -/
structure StartChord (p : TierBudgets) (d : Port) (k : ℝ) (M : Amp.Packet) : Prop where
  envelope (n) : JetBoundOn n 2 (p.κ ^ (-0.9815 : ℝ))
    (fun x => wave (-(carrier p 0 k)) x • M x) univ (p.tierBudget 227000)
  vortex (n) : JetBoundOn n 2 (p.κ ^ (-0.9815 : ℝ))
    (fun x => wave (-(carrier p 0 k)) x • curl M x) univ (p.tierBudget 227000)
  quiet (h : k ≠ 0) (x : R3) (hx : 1.7 * d.e ≤ d.h * x 0) :
    M x = 0 ∧ curl M x = 0

/-- Opening chord and fit to the nominal (scrubbed) codeword impulse. -/
structure StartPattern (p : TierBudgets) (d : Port) (K : Set R3) (Λ : Finset ℝ)
    (u : R3 → R3) (M : ℝ → Amp.Packet) : Prop extends Prelude p d K u where
  chord : ∀ k ∈ Λ, StartChord p d k (M k)
  impulse (x : R3) :
    ‖ofRealVec ℂ (p.scrub u x) - ∑ k ∈ Λ, M k x‖ ≤ p.b ^ 500
  vortex (x : R3) :
    ‖ofRealVec ℂ (curl (p.scrub u) x) - ∑ k ∈ Λ, curl (M k) x‖ ≤ p.b ^ 500

/-- Read-off functional: two ideal heats in Cartesian coordinates, then curl. -/
def chime (p : TierBudgets) (v : R3 → R3) :=
  curl (p.heatY (p.scrub v))

/-- Data part at the last beat (just before pilot slide). -/
structure FinalPattern (p : TierBudgets) (K : Set R3) (Λ : Finset ℝ)
    (f : Target) (M : ℝ → Amp.Packet) (v : R3 → R3) : Prop where
  jet : JetBoundOn 1 1 1 v univ (p.D ^ (0.95 : ℝ))
  supp : ∀ x, v x ≠ 0 → ∃ y ∈ K, dist x y ≤ p.κ ^ (-0.9815 : ℝ)
  sum : ∀ x, (∀ b, ¬ InRow p (pilotRow b) 0.03 x) →
    ∑ k ∈ Λ, M k x = ofRealVec ℂ (v x)
  chord (x : R3) :
    |chime p v x 2 - signal Λ f x| ≤ p.D ^ 2
  chord_pd (x : R3) (i : Fin 3) :
    |partialDeriv i (chime p v) x 2 - partialDeriv i (signal Λ f) x| ≤ p.D ^ 2

/-- Packet prediction at beat (j,i). The level i = p.modules
is full strength. Other levels also given in full-strength units. -/
abbrev NotationBook := ℕ → ℕ → ℝ → Amp.Packet

/-- Specification of a nominal program with the requested read-off.
`M` is indexed by round, amplifier level, and requested frequency.
In round 0 only level `p.modules` matters dynamically. -/
structure PatternOK {p : TierBudgets} (d : Port) (K : Set R3) (Λ : Finset ℝ)
    (s : Setting p) (f : Target) (u : R3 → R3) (M : NotationBook) : Prop where
  start : StartPattern p d K Λ u (M 0 p.modules)
  regular {j i} (hj : j ≤ p.rounds) (hi : i ≤ p.modules) (k) (hk : k ∈ Λ) :
    Amp.Regular p (M j i k)
  support {j i} (hj : j ≤ p.rounds) (hi : i ≤ p.modules) (k) (hk : k ∈ Λ) :
    ∀ x, p.tierBudget 32000 ≤ d.h * ‖x‖ → M j i k x = 0
  sort {j} (hj : j < p.rounds) (k) (hk : k ∈ Λ) :
    Amp.StorySort s (oddFlag j) (carrier p j k) (M j p.modules k) (M (j + 1) 0 k)
  amp {j i} (hj : j < p.rounds) (hi : i < p.modules) (k) (hk : k ∈ Λ) :
    Amp.StoryAmp s (oddFlag i) (carrier p (j + 1) k) (M (j + 1) i k) (M (j + 1) (i + 1) k)
  last : ∃ v, FinalPattern p K Λ f (M p.rounds p.modules) v

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes

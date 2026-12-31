module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Model
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Cross

/-!
# Tiled and untiled tests

For the aiming theorem we will prescribe a waveform on the slowest
axis (tone). A test with **two** axes will ask that the faster waveform
is matched to this slow waveform times a real window oscillating on the
tile. Here we define the window requirements and tile-axis requirements.
We work locally because of cutoffs in spacetime or phase space; for
instance, the actual window only needs to be specified near a test point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open OpticK (Phase)
open Set
open scoped Matrix

variable [Zoom] {ρ : Type}

/-- Nominal Hamiltonian. -/
def Backdrop.Q (B : Backdrop ρ) (v : ρ → K) : OH :=
  fun z => (z.2 ⬝ᵥ ((B.g (v, z.1))⁻¹ *ᵥ z.2) : K)

/-- The nearby cone. -/
def nearCone (w : ℝ) (Q : OH) (z : Phase 4) : Avg.Port :=
  disc w z ∩ {q | Q q = 0}

/-- Tile fast phase. -/
structure Pulse where
  pitch : ℝ
  phase : K4 → K

abbrev Pulse.room (P : Pulse) : ℝ := P.pitch / 1024

/-- Shift back by the phase (to dephase). -/
def Pulse.back (P : Pulse) (t : Clock Tick) (x : K4) : Clock Tick :=
  fun i => t i - P.phase x

/-- Tests for the generator on the tile axis. -/
structure TileSolves (P : Pulse) (Q : OH) (z : Phase 4) (W G : OP Tick) : Prop where
  solves : Solves (nearCone P.room Q z) Q W G
  periodic (q) : q ∈ disc P.room z → PeriodicZ (fun t => G (t, q))
  mean (q) : q ∈ disc P.room z → Clock.mean G q = 0
  strip (t) : Hol (fun q : Phase 4 => G (P.back t q.1, q)) (disc P.room z)

/-- Physical window (in particular it includes the phase). -/
abbrev Window := Clock Tick × K4 → K

variable [Request] [Design] [Forecast]

/-- Width for the test disc. -/
abbrev room (y : Year) (j : Year.Rank) : ℝ := y.aim j 300000

/-- Crude width or price cost for the waves on this disc. -/
abbrev crude (y : Year) : ℝ := y.x * c 165

/-- Check if launch is live near a point. -/
def Live (y : Year) (j : Year.Rank) (D : Demand ρ) (v : ρ → K) (x : K4) : Prop :=
  ∃ x' ∈ disc (room y j) x, D.η (v, x') ≠ 0

/-- Witness that a tile phase uses the given speed. -/
structure PulseFits (y : Year) (j : Year.Rank) (x : K4) (P : Pulse)
    (u : K4 → K4) : Prop where
  pitch : P.pitch ∈ Icc (y.aim j 900000) (y.x * c 160)
  hol : Hol P.phase (disc P.room x)
  grad : ∃ r : K, ExactPrice (-P.pitch) r ∧
    ∀ x' ∈ disc P.room x, ∀ i, difZ P.phase x' (Pi.single i 1) = r * u x' i

/-- Good window at a point. -/
structure WindowFits (y : Year) (j : Year.Rank) (x : K4) (P : Pulse)
    (win : Window) (noise : K) : Prop where
  budget : Budget (crude y) (-fee y j) (univ ×ˢ disc (room y j) x) win
  periodic (x') : x' ∈ disc P.room x → PeriodicZ (fun t => win (t, x'))
  mean (x') : x' ∈ disc (room y j) x → Clock.mean win x' = 1
  noise : Clock.mean ((win - 1) ^ 2) x = noise
  strip (t) : Hol (fun x' => win (P.back t x', x')) (disc P.room x)

/-- Tile-axis generation hypotheses for an encounter. Alternative:
the tile is inactive, the window is just one. -/
def TileOK (y : Year) (j : Year.Rank) (D : Demand ρ) (v : ρ → K)
    (z : Phase 4) (T : Tremor) (win : Window) : Prop :=
  (EqOn win 1 (univ ×ˢ disc (room y j) z.1) ∧ D.noise (v, z.1) = 0) ∨
  ∃ P : Pulse,
    PulseFits y j z.1 P (fun x => D.u (v, x)) ∧
    WindowFits y j z.1 P win (D.noise (v, z.1)) ∧
    ∀ σ θ, TileSolves P (D.Q v) z (freeze (T.tileW σ) θ) (freeze (T.tileG σ) θ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

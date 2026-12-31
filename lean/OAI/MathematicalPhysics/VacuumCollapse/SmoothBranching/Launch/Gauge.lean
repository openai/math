module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVacLambda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs

/-!
# Gauge completion at launch

Here we pass from the metric prototypes near the launching cut to the spliced
initial data, then for any nearby datum produce compatible wave initial data.
(Cf. Va and `Launch.Splice`.) Only the metric itself is normalized in
`Interior.Request`: the gauge is imposed on the physical metric. At the cut
their values agree; subtract twice the value from the normalized velocity for
the physical velocity.

We retain the prototype's time row in the gauge completion. By the explicit
Cauchy formulas this gives a fixed prescription `request` which, besides
passing the quantitative tests required for an exact interior launch, behaves
continuously when the launch profile is varied at fixed launch index.

Externally, use

* `SeamLow`, `SeamHigh` for the **input** metric estimates at the cut,
* `ReadyToSplice` for the **output** to be retained while choosing the
  reference exterior,
* `Matches` when this choice has been made; then obtain successful centers
  by `ReadyToSplice.centers`.

`GaugeLaw.launch` ties these together. It accounts for when the reference
metric and the sequence of spacetime prototypes can depend on earlier choices:
fix only a local patch first, with an interior adjoint witness; it determines a
small neighborhood and the derivative losses sufficient to reach a given high
precision at launch, for all prototypes having their limit in that neighborhood.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology PDE PDE.Ein Interior
open scoped ContDiff Matrix.Norms.Elementwise

def request [BaseStation] [BiGauge] [BiSeries] (n : ℕ) (d : Data) (Λ : ℝ) : Request :=
  let G := fun x => assemble (BiSeries.i n (tx 0 x) 0) (d.h x)
  let H := velocity (slice BiGauge.i 0) G d.k 0
  ⟨G, H + (2 : ℝ) • G, Λ⟩

/-- Datum launches successfully. -/
abbrev Fits [BaseStation] [BiGauge] [BiSeries] [Scene]
    (n : ℕ) (d : Data) (Λ : ℝ) : Prop :=
  WaveOK n Λ d (request n d Λ)

/-- Launch base slice needs to match the reference on the launching disk, be
vacuum with high regularity, and smooth outside the disk of radius 0.25. -/
class Matches [Target] [BaseStation] [LaunchBase] : Prop where
  cd : ContDiff ℝ (↑(Target.r + 11060 : ℕ)) LaunchBase.ref
  vac : ∀ x, LaunchBase.ref.VacAt x
  tail : ∀ x, 0.25 < rad x → ContDiffAt ℝ ∞ LaunchBase.ref x
  agree : EqOn LaunchBase.ref (Coord.sliceData BaseStation.gi 0) protoCore

/-- For any matching launch base, there are centers with neighborhoods
(in an entirely local sense) of successful launches. -/
class ReadyToSplice [Target] [BaseStation] [BiGauge] [BiSeries] [Scene] : Prop where
  witness : SpliceWitness (Coord.sliceData BaseStation.gi 0)
  centers [LaunchBase] [Matches] :
    ∃ c, Centers c ∧ (∀ᶠ n in atTop, SpliceWitness (c n)) ∧
      ∀ᶠ n in atTop, ∃ ε : ℝ, 0 < ε ∧ ∀ {d : Data} {Λ : ℝ},
        ContDiffOn ℝ ∞ d inputDisk →
        (∀ x ∈ inputDisk, d.VacAtΛ Λ x) →
        |Λ| ≤ ε →
        CBall (Scene.j0 + 1) inputDisk (d - c n) ε →
        Fits n d Λ

def seam : Set (V 4) := tx 0 '' {x | rad x ≤ 0.1323}

def protoPhys [BaseStation] [BiSeries] (n : ℕ) : V 4 → Mat 4 4 :=
  contracting 0 (BiSeries.i n)

/-- Low-order seam assumptions. -/
structure SeamLow [Target] [BaseStation] [BiGauge] [BiSeries] [Scene] : Prop where
  h_pos : ∀ᶠ n in atTop, 0 < Scene.h n
  h_tends : Tendsto Scene.h atTop (𝓝 0)
  gauge : ∀ p ∈ seam, ContDiffAt ℝ ∞ BiGauge.i p
  sliced : ∀ p ∈ seam, Sliced (BaseStation.gi p)
  tends : TendsCOn (↑(Target.r + 11061 : ℕ)) atTop protoPhys BaseStation.gi seam
  smooth : ∀ᶠ n in atTop, ∀ p ∈ seam, ContDiffAt ℝ ∞ (protoPhys n) p
  symm : ∀ᶠ n in atTop, ∀ p ∈ seam, ∀ᶠ x in 𝓝 p, (protoPhys n x).IsSymm

/-- High-order seam assumptions. Fix polynomial bound, ask for sufficiently
small polynomial residuals. -/
def SeamHigh [BaseStation] [BiGauge] [BiSeries] [Scene] (D Q : ℕ) : Prop :=
  ∀ᶠ n in atTop,
    CBall (Scene.j0 + 15) seam (protoPhys n) ((Scene.h n ^ D)⁻¹) ∧
    CBall (Scene.j0 + 15) seam (C BiGauge.i (protoPhys n)) (Scene.h n ^ Q) ∧
    CBall (Scene.j0 + 15) seam (F BiGauge.i (protoPhys n)) (Scene.h n ^ Q)

class GaugeLaw : Prop where
  launch {w : Data} (hw : SplicePatch w) :
    ∃ δ > 0, ∃ cost : ℕ → ℕ → ℕ → ℕ, ∀ [Target] [BaseStation] [BiGauge] [BiSeries] [Scene],
      SpliceWitness (Coord.sliceData BaseStation.gi 0) →
      CBall 9 protoCore (Coord.sliceData BaseStation.gi 0 - w) δ →
      SeamLow → ∀ {D}, SeamHigh D (cost Scene.j0 Scene.q D) →
      ReadyToSplice
  request_tendsto [BaseStation] [BiGauge] [BiSeries] [Scene]
      {n d Λ} (h : Fits n d Λ) {x} (hx : x ∈ inputDisk)
      {ι : Type} {l : Filter ι} {d' : ι → Data} {Λ' : ι → ℝ}
      (hd : TendsCAt 1 l d' d x) :
    Tendsto (fun i => (request n (d' i) (Λ' i)).d x) l (𝓝 ((request n d Λ).d x)) ∧
    Tendsto (fun i => (request n (d' i) (Λ' i)).e x) l (𝓝 ((request n d Λ).e x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch

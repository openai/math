module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Collect
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract.Smooth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Blurring

/-!
# The Trial API for horizontal stitching
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain Bill Replay
open Filter _root_.Topology MeasureTheory UpperHalfPlane

variable {W : Type} {X Y : Cast}

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {L : Sweep.Grid}

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

section
variable [Probe.PricingAPI]

/-- Verifiable bookings using given fixed booth, bridge. -/
def Airing (s : Climate G W) (K : Set W)
    (i : Poster W L.d X) (j : Poster W L.d Y) (last : Option (Partnering Y))
    (b : Booth W (Jordan μ) Y.base.toDial) (p : Bridge X.base.toDial b.cache) : Prop :=
  b.OK K j.house ∧ p.Fits i.house b.house ∧
  ∀ n, n < dawn L → ∀ f, ∀ hf : Floor f,
    ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (1 : G),
    ∀ Ω : Jordan μ, (Ω : Set G) ⊆ U → 0 < μ.real Ω →
    b.Avgs s Ω ∧ ∃ c : ℚ,
      ∀ᶠ a in 𝓝[>] (0 : ℚ), let t := L.label n; let y := t + c * a
        ∃ (o : Lotron L.d (Jordan μ) b.cache Y.base.toDial)
          (D : Duplex (Jordan μ) X Y t), ∃ fx fy, ∃ (ξ : ℝ),
          ξ ≤ ε ∧ b.Opens j.sonar ⟨a,t,Ω⟩ y ξ o ∧
          D.Matched Ω ∧ Collect j.house.home p Ω y o D fx fy ∧
          Photos last f hf Ω n D

/-- Bookings between fixed sides X,Y. -/
def Advert (L : Sweep.Grid) (s : Climate G W) (K : Set W) (μ : Measure G)
    (i : Poster W L.d X) (j : Poster W L.d Y) (last : Option (Partnering Y)) : Prop :=
  ∃ (b : Booth W (Jordan μ) Y.base.toDial) (p : Bridge X.base.toDial b.cache),
    Airing s K i j last b p

/-- Horizontal economic verdict: blurring on each side. -/
def Trial : Prop :=
  ∀ {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (L : Sweep.Grid) (s : Climate G W) (μ : Measure G) [μ.IsHaarMeasure]
    (l : G → ℝ) (K : Set W)
    {X Y : Cast} (i : Poster W L.d X) (j : Poster W L.d Y),
    IsOpen (connectedComponent (1:G)) → Extract.Gauge μ l → Plaid.Texture l μ →
    i.OK L → j.OK L →
    ∀ last, j.Finale last →
    Advert L s K μ i j (some last) →
    Advert L s K μ j i none →
    ∀ w, s.Booked w K →
      Orbit.Blurs (X.C.P I).mass (fun σ => i.chalk σ w) ∧
      Orbit.Blurs (Y.C.P I).mass (fun σ => j.chalk σ w)

end

/-- Export via Closure. -/
class TrialAPI [Probe.PricingAPI] : Prop where
  trial : Trial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

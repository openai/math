module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OTuningCore

/-!
# Aiming by the optical quadratic flux

Contract `InviteTheory`. Given a Hamiltonian target on the cone as in
`Tone.Model`, find prescriptions (a waveform and a neutral quadratic
polynomial) such that the target is attained, up to higher-price error,
by the polynomial plus a *crossed quadratic response* of the waveform.
This uses ADS breact, especially the angular aiming and the adjustment of
the normal jet; here the inputs at the last two averaging steps have already
been matched through their first jet, up to high price.

`InviteTheory` does not perform optical averaging, find vacuum waves to
produce these prescriptions, or deal with other contributions (e.g., due
to prior averaging steps). It is the aiming calculation in isolation.
It takes place in K, at a fixed zoom.

* `Chord`: the prescriptions.
* `Shaped`: good form and regularity of prescriptions.
* `Encounter`: a test in terms of the effective waves and generators
  which have the required match to the prescription, equations, and
  dephasing properties.
* `Solo`: a test with just the tone axis.
* `Accurate`: accuracy of the flux plus the neutral polynomial.
* `Issued`: certification of a slot allocation, giving prescriptions
  for all eligible demands.
* `InviteTheory.allocate`: one can allocate as desired.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open Set
open OpticK (Phase)
open Tuning
open scoped Matrix ComplexConjugate

section

variable [Zoom] {ρ ι : Type}

def complexify (m : KMat 4 4) : KM := m.map fun t => (t : KC)

/-- Evaluate a contravariant polynomial. -/
def quad (m : KMat 4 4) (p : K4) : K :=
  p ⬝ᵥ (m *ᵥ p)

def quadC (m : KM) (p : K4) : KC :=
  let P := fun i => (p i : KC)
  P ⬝ᵥ (m *ᵥ P)

/-- Carrier charge. The plus/minus labels of `Tremor` are dummy labels;
for compatibility with the other sign conventions we assign the negative
charge to `true` (the plus label in `Tone.Cross`) and positive to `false`. -/
def polarity : Bool → ℤ
  | true => -1
  | false => 1

/-- Prescriptions. -/
structure Chord (ρ : Type) where
  /-- Waveform. Given in demodulated form, as a contravariant matrix. -/
  wave : Bool → Clock Key × Base ρ → KM
  /-- Neutral polynomial. -/
  neutral : Base ρ → KMat 4 4

def Backdrop.scene (B : Backdrop ρ) (c : Scale) (v : ρ → K) : Tuning.Scene where
  scale := c
  nom x := B.g (v, x)
  map x := B.map (v, x)

/-- Physical waveform. -/
def Chord.phys (C : Chord ρ) (B : Backdrop ρ) (c : Scale) (σ : Bool) (θ : Clock Key)
    (s : Base ρ) : KM :=
  C.wave σ (θ + (B.scene c s.1).shift s.2, s)

/-- Hamiltonian waveform. -/
def Chord.ham (C : Chord ρ) (D : Demand ρ) (c : Scale) (v : ρ → K) (σ : Bool)
    (θ : Clock Key) : OH :=
  fun z => quadC (C.phys D.toBackdrop c σ θ (v, z.1)) z.2

variable [Request] [Design] [Forecast]

abbrev cost (y : Year) (j : Year.Rank) : ℝ := y.aim j 135000

/-- Requirements besides the aiming accuracy. -/
structure Shaped (y : Year) (j : Year.Rank) (b : Badge ι) (i : ι) (c : Scale)
    (D : Demand ρ) (C : Chord ρ) : Prop where
  symm (σ t) : (C.wave σ t).IsSymm
  trace (σ θ s) : (complexify (D.g s) * C.wave σ (θ, s)).trace = 0
  reality (σ t a d) : C.wave (!σ) t a d = conj (C.wave σ t a d)
  lifts (σ) : LiftsOn (C.wave σ) univ
  hol (σ θ s) : Hol (C.wave σ) (disc (cost y j) θ ×ˢ disc D.w s)
  price (σ t) : Price (D.d / 2 - cost y j) (C.wave σ t)
  support (σ θ s) : D.η s = 0 → C.wave σ (θ, s) = 0
  periodic (σ s) : PeriodicZ (fun θ => C.wave σ (θ, s))
  mean (σ) : Clock.mean (C.wave σ) = 0
  morph (σ T s a d) :
    Morph (D.scene c s.1) b {i} (mark i (polarity σ)) s.2 T
      (fun Y => C.wave σ (roll T Y, s) a d)
  rotated (s t m r) : D.Rotated s t m r → ∀ σ θ,
    C.wave σ (θ, t) = complexify m * C.wave σ (θ, s) * (complexify m)ᵀ
  symm_neutral (s) : (C.neutral s).IsSymm
  width_neutral : UniformZ D.w C.neutral
  price_neutral (s) : Price (D.d - cost y j) (C.neutral s)
  support_neutral (s) : D.η s = 0 → C.neutral s = 0
  rotated_neutral (s t m r) : D.Rotated s t m r →
    C.neutral t = m * C.neutral s * mᵀ

/-- Dephasing of the generator on the tone axis. Through a slot `k`,
keep the shifts frozen and multiply by minus the phase of the
corresponding carrier. -/
def ToneStrip (w : ℝ) (s : Tuning.Scene) (b : Badge ι) (i : ι) (σ : Bool)
    (z : Phase 4) (G : OP Key) : Prop :=
  ∀ θ k, (θ + s.shift z.1) 0 ∈ b.slot i k →
    Hol (fun q : Phase 4 => waveZ (-(polarity σ • k)) (back (s.shift q.1)) * G (θ, q)) (disc w z)

/-- Tone-axis conditions in tests. -/
structure ToneOK (y : Year) (j : Year.Rank) (b : Badge ι) (i : ι) (c : Scale)
    (D : Demand ρ) (v : ρ → K) (z : Phase 4) (W G : Bool → OP Key) : Prop where
  speed : Low (fee y j) (D.speed (v, z.1) z.2)
  solves (σ) : Solves (nearCone (room y j) (D.Q v) z) (D.Q v) (W σ) (G σ)
  strip (σ) : ToneStrip (room y j) (D.scene c v) b i σ z (G σ)

/-- Test for both axes. -/
structure Encounter (y : Year) (j : Year.Rank) (b : Badge ι) (i : ι) (c : Scale)
    (D : Demand ρ) (C : Chord ρ) (v : ρ → K) (z : Phase 4) (T : Tremor) : Prop where
  regular : T.Regular (crude y) (D.d / 2 - crude y) (disc (room y j) z)
  dormant : ¬ Live y j D v z.1 →
    ∀ σ θ t, Jet (D.d / 2 + y.Bwave) z (fun q => T.tileW σ (θ, t, q))
  tone : Live y j D v z.1 → ToneOK y j b i c D v z T.toneW T.toneG
  tile : Live y j D v z.1 →
    ∃ win : Window, TileOK y j D v z T win ∧
      ∀ σ θ t, ∀ q ∈ nearCone (room y j) (D.Q v) z,
        Jet (D.d / 2 + y.Bwave) q
          (fun r => T.tileW σ (θ, t, r) - (win (t, r.1) : KC) * C.ham D c v σ θ r)

/-- Test for just the tone axis. -/
structure Solo (y : Year) (j : Year.Rank) (b : Badge ι) (i : ι) (c : Scale)
    (D : Demand ρ) (C : Chord ρ) (v : ρ → K) (z : Phase 4) (W G : Bool → OP Key) : Prop where
  wave (σ) : Budget (crude y) (D.d / 2 - crude y) (Avg.over (disc (room y j) z)) (W σ)
  gen (σ) : Budget (crude y) (D.d / 2 - crude y) (Avg.over (disc (room y j) z)) (G σ)
  dormant : ¬ Live y j D v z.1 →
    ∀ σ θ, Jet (D.d / 2 + y.Bwave) z (freeze (W σ) θ)
  tone : Live y j D v z.1 → ToneOK y j b i c D v z W G
  noise : Live y j D v z.1 → D.noise (v, z.1) = 0
  target : Live y j D v z.1 → ∀ σ θ, ∀ q ∈ nearCone (room y j) (D.Q v) z,
    Jet (D.d / 2 + y.Bwave) q (freeze (W σ) θ - C.ham D c v σ θ)

abbrev gain (y : Year) (j : Year.Rank) : ℝ := y.aim j 100

/-- Accuracy on the nominal cone. -/
structure Accurate (y : Year) (j : Year.Rank) (b : Badge ι) (i : ι) (c : Scale)
    (D : Demand ρ) (C : Chord ρ) : Prop where
  flux (v z P T) : P ∈ sphere → z.2 = D.ray (v, z.1) P →
    Encounter y j b i c D C v z T →
    Price (D.d + gain y j)
      ((quad (C.neutral (v, z.1)) z.2 : KC) + T.flux z - (D.goal ((v, z.1), P) : KC))
  solo (v z P W G) : P ∈ sphere → z.2 = D.ray (v, z.1) P →
    Solo y j b i c D C v z W G →
    Price (D.d + gain y j)
      ((quad (C.neutral (v, z.1)) z.2 : KC) + crossed W G z - (D.goal ((v, z.1), P) : KC))

/-- Badge certification, inviting eligible aiming problems on all slots. -/
structure Issued (y : Year) (j : Year.Rank) (b : Badge ι) : Prop where
  good : Badge.Good y j b
  invite : ∀ {ρ : Type} [Finite ρ] (i : ι) (c : Scale) (D : Demand ρ),
    Scale.Good y j c → Eligible y j (b.aperture i) D →
    ∃ C : Chord ρ, Shaped y j b i c D C ∧ Accurate y j b i c D C

end

/-- Solvability with a finite family of apertures prescribed in advance. -/
class InviteTheory : Prop where
  allocate : ∀ [Zoom] [Request] [Design] [Forecast]
    (y : Year) (j : Year.Rank) {ι : Type} [Finite ι] (aperture : ι → ℝ),
    (∀ i, aperture i ∈ shelf y j) →
    ∃ b : Badge ι, b.aperture = aperture ∧ Issued y j b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

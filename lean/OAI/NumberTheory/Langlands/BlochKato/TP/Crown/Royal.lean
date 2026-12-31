module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Presents
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Dawn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Orb.Folio
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Thermal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Lamp.Rack

/-!
# The royal challenge

Signature for the heart of the arithmetic comparison (no saturation
hypothesis). Conclusions are at
universal pre-trial choices: rather like "for any such contraption,
with specified abilities." Of course, we also **assert existence**
of those choices.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CMP _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d}

/-- Tate trial, interlocking rates. -/
def HitZero {s : Stage K} {S : Finset VPlace} (a : Axes s.b)
    (e : Court s) (safe₂ : Armor.Safe 2 S) (safe : Armor.Safe p S)
    (t : Toy 2) (u : Toy p) : Prop :=
  score a e.B safe₂ t.ink = 0 → score a e.B safe u.ink = 0

/-- Marker source and visible rank (universal, not just the original Cargo rotor). -/
def Marker {A : Aura K} {h : A.Sound R} {S : Finset VPlace}
    (c : Cargo K p Δ ι d) (a : Axes A.b) (f : Orb h c.q S) : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (v : Rotor K p J) (C : Choir K d J),
    v.Sound → v.Lesser c.q → v.rate = 1 / 2 → C.Sound c.χ v.U →
      ∃ L : A.Lamp, (f.gaze a v).Claim (L.Rack C) C.rank

/-- Template for the goals. Shared witnesses and geometry, then work
at **arbitrary** admissible pre-trial choices. -/
structure Ceremony (R : Rates K) (c : Cargo K p Δ ι d) (t : Toy 2) (u : Toy p)
    (goal : ∀ {A : Aura K} {e : Court A.S} (z : Zenith R c.χ A e)
        {S : Finset VPlace} (tr : Routes c S), Axes A.b →
          Orb z.sound c.q S → Dress e tr → Prop) : Prop where
  zenith : ∃ A e, Zenith R c.χ A e
  trials :
    ∀ {A : Aura K} {e : Court A.S} (z : Zenith R c.χ A e),
      Nonempty (Axes A.b) ∧
        ∀ᶠ S in atTop, ∃ (tr : Routes c S) (s : Armor.Safe 2 S),
          Nonempty (Orb z.sound c.q S) ∧ Nonempty (Dress e tr) ∧
            ∀ (a : Axes A.b), HitZero a e s tr.safe t u ∧
              ∀ f d₀, goal z tr a f d₀

/-- Conclusions at any pre-trial choices. No saturation required. -/
structure Venture (acute : Prop) (r : ℕ) {A : Aura K} {e : Court A.S}
    (z : Zenith R c.χ A e) {S : Finset VPlace} (tr : Routes c S) (a : Axes A.b)
    (f : Orb z.sound c.q S) (d₀ : Dress e tr) : Prop where
  marker : Marker c a f
  offer : (d₀.main.gallery A.T a).Offer acute (f.gaze a c.R) Δ r (score a e.B tr.safe c.ink)

/-- Royal comparison. The `acute` flag indicates whether we also claim
fixed-depth sharpness of projection. The primary route doesn't need that. -/
def Royal (acute : Prop) : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid] {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
    [DecidableEq d] [Nonempty Δ] [Nonempty ι] (c : Cargo K p Δ ι d)
    (t : Toy 2) (u : Toy p) (r : ℕ),
    c.Legal.{0} → Header R c → Launch.Orbiter R c.χ → t.Legal.{0} → u.Legal.{0} →
      c.ink.Seed archSpot r → Ceremony R c t u (Venture acute r)

/-- Instantiate the asymptotic comparison. Uses the shared geometry
of the witnesses for the V score and both Tate tests. -/
theorem Royal.wins {acute : Prop} (h : Royal acute)
    (factory : ∀ (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
      [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
      [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
      (R : Rates K) [R.Valid], Production R) :
    Coronation := by
  intro K _ _ _ _ _ _ _ _ _ _ _ _ R _ p _ Δ ι d _ _ _ _ _ _ _ _ c hc wind orb t u r ht hu seed
  obtain ⟨⟨A, e, z⟩, trials⟩ := h R c t u r hc ((factory K R).go wind) orb ht hu seed
  obtain ⟨⟨a⟩, ev⟩ := trials z
  refine ⟨_, _, e.B, _, e.checked, e.benchmark 2 Fact.out, e.benchmark p Fact.out,
    Filter.Eventually.frequently ?_⟩
  filter_upwards [ev]
  rintro S ⟨tr, s, ⟨f⟩, ⟨d₀⟩, result⟩
  obtain ⟨coal, all⟩ := result a
  refine ⟨⟨_, _, throws a e.B s t.ink, throws a e.B tr.safe u.ink, coal⟩,
    _, throws a e.B tr.safe c.ink, ?_⟩
  have trial := all f d₀
  obtain ⟨_, claim⟩ := trial.marker c.R c.C hc.sound hc.lesser hc.rate hc.choir
  exact trial.offer.earns claim.mass_bound

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Royal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Solos

/-!
# Saturated royal comparison (challenge)

Use spanning clues: arch modes embedding (singly and together) into the rotor,
with intended multiplicities, and an arithmetic ceiling to match.
This signature asks for an **exact** rank recovery and splitting. As in `Royal`, an
`acute` flag would indicate sharp (fixed-depth) comparison.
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
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- Conclusions at any pre-trial choices, in case of saturation. -/
structure Triumph (acute : Prop) (r : ℕ) (m : I → Mode c J) {A : Aura K} {e : Court A.S}
    (z : Zenith R c.χ A e) {S : Finset VPlace} (tr : Routes c S)
    (a : Axes A.b) (f : Orb z.sound c.q S) (d₀ : Dress e tr) : Prop where
  venture : Venture acute r z tr a f d₀
  good (i) : (m i).Good
  multiplicity (i) : (m i).C.rank = 4 * (m i).order
  assembles : (f.gaze a c.R).Insertion (fun i ↦ f.gaze a (m i).R)
  seals : ∃ L : I → A.Lamp,
    (f.gaze a c.R).Seal (∀ i, (L i).Rack (m i).C) (total m) ∧
      ∀ i, (f.gaze a (m i).R).Seal ((L i).Rack (m i).C) (4 * (m i).order)
  prize : (d₀.main.gallery A.T a).Prize acute (f.gaze a c.R) Δ r (score a e.B tr.safe c.ink)
    (total m)

def Reigns (acute : Prop) (R : Rates K) (t : Toy 2) (u : Toy p) (r : ℕ)
    (m : I → Mode c J) : Prop :=
  Ceremony R c t u (Triumph acute r m)

def Regalia (acute : Prop) : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid] {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
    [DecidableEq d] [Nonempty Δ] [Nonempty ι] {c : Cargo K p Δ ι d}
    (t : Toy 2) (u : Toy p) (r : ℕ)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq I]
    (m : I → Mode c J),
    c.Legal.{0} → Header R c → Launch.Orbiter R c.χ → t.Legal.{0} → u.Legal.{0} →
      c.ink.Seed archSpot r → Solos m → Ceiling c t u r (total m) →
        Reigns acute R t u r m

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown

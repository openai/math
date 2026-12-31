module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Royal

/-!
# Royal assembly

Four performances, at universal choices as specified here. Combine
with the existence results to prove the royal assertion.

* Coal (D1): Tate bootstrapping
* Lights (CX-Horizontal): marker visibility
* Price tag (FIN): V upper bound, reflection and chart thermalization
* Delivery (CX-Archive): projection
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CMP

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (R : Rates K)

def Coal : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {A : Aura K} {e : Court A.S} {S : Finset VPlace}
    (_ : A.Sound R) (a : Axes A.b) (s : Armor.Safe 2 S) (s' : Armor.Safe p S)
    (t : Toy 2) (u : Toy p),
    t.Legal.{0} → u.Legal.{0} → HitZero a e s s' t u

-- Structures here and in Delivery keep projections (e.g. z.sound)
-- syntactically transparent in the interface.
structure Glint : Prop where
  gleam : ∀ {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
    [DecidableEq d] [Nonempty Δ] [Nonempty ι] {c : Cargo K p Δ ι d}
    {A : Aura K} {e : Court A.S} (z : Zenith R c.χ A e)
    {S : Finset VPlace} (_tr : Routes c S) (a : Axes A.b) (f : Orb z.sound c.q S),
    Marker c a f

def Tag : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
    [DecidableEq d] [Nonempty Δ] [Nonempty ι] {c : Cargo K p Δ ι d}
    {A : Aura K} {e : Court A.S} (_z : Zenith R c.χ A e)
    {S : Finset VPlace} (tr : Routes c S) (a : Axes A.b) (d₀ : Dress e tr) {r : ℕ},
    c.ink.Seed archSpot r → (d₀.main.gallery A.T a).Value r (score a e.B tr.safe c.ink)

structure Delivery (acute : Prop) : Prop where
  deliver : ∀ {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
    [DecidableEq d] [Nonempty Δ] [Nonempty ι] {c : Cargo K p Δ ι d}
    {A : Aura K} {e : Court A.S} (z : Zenith R c.χ A e)
    {S : Finset VPlace} (tr : Routes c S) (a : Axes A.b) (f : Orb z.sound c.q S) (d₀ : Dress e tr),
    Header R c → (d₀.main.gallery A.T a).Sends acute (f.gaze a c.R) Δ

structure Troupe (acute : Prop) : Prop where
  pixel : Pixel.Kit R
  morning : Morning K
  cafe : ENV.CafeAPI
  summit : Summit R
  coal : Coal R
  tag : Tag R
  delivery : Delivery R acute

theorem assembly {acute : Prop}
    (ensemble : ∀ (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
      [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
      [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
      (R : Rates K) [R.Valid], Troupe R acute ∧ Glint R) :
    Royal acute := by
  intro K _ _ _ _ _ _ _ _ _ _ _ _ R _ p _ Δ ι d _ _ _ _ _ _ _ _ c t u r hc header orb ht hu seed
  obtain ⟨cast, glint⟩ := ensemble K R
  refine ⟨cast.morning.dawn orb, ?_⟩
  intro A e z
  refine ⟨Axes.nonempty e.ready.rendered, ?_⟩
  filter_upwards [Routes.often cast.pixel.tax hc]
  rintro S ⟨tr, s⟩
  refine ⟨tr, s, cast.summit.ascend cast.pixel z.sound z.lights.face tr.taxed,
    Dress.nonempty cast.cafe e tr, ?_⟩
  intro a
  refine ⟨cast.coal z.sound a s tr.safe t u ht hu, ?_⟩
  intro f d₀
  exact ⟨glint.gleam z tr a f, cast.tag z tr a d₀ seed,
    cast.delivery.deliver z tr a f d₀ header⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown

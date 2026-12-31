module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Dawn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Orb.Folio
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Thermal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Carousel
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.OpenSupplyAPI

/-!
# Gifts at a mission

Comparison arrows from an X solution batch to the finite tests,
authenticated by vertex projections and preserving readings
with small loss.

Production takes place before discussing propagation, before
claiming delivery and before victory. It's the existence leg;
one can then quantify over gift arrows.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Filter TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CX

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d}
  {A : Aura K} {e : Court A.S} {S : Finset CMP.VPlace}

namespace Orb

variable {h : A.Sound R} {l : LieQuotient K} {J : Type} [Fintype J]
  (f : Orb h l S) (a : Axes A.b) (v : Rotor K p J) (D : Type)

/-- Single-site observation of solution batches. -/
abbrev look (δ : ↥a.J × NNReal) :=
  Carousel.listen S a.J (f.fleet.roll v) f.spin D δ.1.val δ.2

lemma look_ker (x : ℕ) (hx : x ∈ a.J) (d : NNReal) :
    ((f.eye a v x).batch D).ker d = (f.look a v D (⟨x,hx⟩,d)).ker :=
  Carousel.listen_ker x d

end Orb

section

variable {h : A.Sound R} {tr : Routes c S}
  (a : Axes A.b) (f : Orb h c.q S) (d₀ : Dress e tr) (b : FIN.Board)

abbrev Arrow :=
  Arc.ParcelMap A.T (d₀.main.bench a b 0) Δ (Δ → f.Folio a c.R)

abbrev Gift (α : Arrow a f d₀ b) : Prop :=
  Arc.Authentic A.T (d₀.main.bench a b 0) Δ (f.look a c.R Δ)
    Carousel.peek Carousel.mute
    (Carousel.coin (f.fleet.roll c.R)) Carousel.unit α

end

structure Presents (z : Zenith R c.χ A e) (tr : Routes c S) (a : Axes A.b)
    (f : Orb z.sound c.q S) (d₀ : Dress e tr) (b : FIN.Board) : Prop where
  get : ∃ α, Gift a f d₀ b α

/-- Production entitlement at a particular cargo. -/
structure Header (R : Rates K) (c : Cargo K p Δ ι d) : Prop where
  go : ∀ {A : Aura K} {e : Court A.S} (z : Zenith R c.χ A e)
    {S : Finset CMP.VPlace} (tr : Routes c S) (a : Axes A.b) (f : Orb z.sound c.q S)
    (d₀ : Dress e tr),
    ∀ᶠ b in FIN.boards, Presents z tr a f d₀ b

variable (R) in
/-- Production on input with direct wind. -/
structure Production : Prop where
  go : ∀ {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
    [DecidableEq d] [Nonempty Δ] [Nonempty ι] {c : Cargo K p Δ ι d},
    c.HasWind → Header R c

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Genuine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Presents
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Ferry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Yard

/-!
Constructing the tower of projections, at a fixed board.

We will activate the credentials elsewhere.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Crown Palace CX

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S} {S : Finset VPlace}
  {tr : Routes c S} {h : A.Sound R}
  {X : Type} [AddCommGroup X] [Module A.Z.R X]

section Bundles
-- Package the two heavy presentation modules. (For elaboration;
-- short instance terms.)
variable (a : Axes A.b) (f : Orb h c.q S)

@[instance_reducible] def car (x : ℕ) : Ob A.Z.R :=
  Ob.of _ (Carousel.seat S (Δ × ι) f.spin x)

@[instance_reducible] def book : Ob A.Z.R :=
  Ob.of _ (f.Folio a c.R)

abbrev Tuple := ∀ x, Δ → car f x

def unit : (Δ → book a f) →ₗ[A.Z.R] Tuple f :=
  Carousel.unit

def look (δ : ↥a.J × ℝ≥0) :
    (Δ → book a f) →ₗ[A.Z.R] (Δ × ι) × Δ →
      (((A.salt f.I).X.slot ∅ (Arc.float S δ.1 δ.2 0)).H 1) :=
  f.look a c.R Δ δ

def gaze : Gaze A.Z (book a f) :=
  f.gaze a c.R

end Bundles

/-- Match the gift bench to the finite-test shelves. -/
abbrev yard (a : Axes A.b) (d₀ : Dress e tr) (b : Board) :
    Marquetry.Yard A.S p (Δ × ι) :=
  ⟨⟨a.J, S, b⟩, d₀.main.tier⟩

/-- Fixed-board inputs for constructing the projection. -/
structure Visit (a : Axes A.b) (f : Orb h c.q S) (d₀ : Dress e tr) (b : Board)
    (m : Mooring A.Z (Seam K) X) where
  α : Arc.ParcelMap A.T ((yard a d₀ b).q 0) Δ (Δ → book a f)
  gift : Gift a f d₀ b α
  seat (x : ℕ) : m.cabin x →ₗ[A.Z.R] car f x
  listen : X →ₗ[A.Z.R] book a f
  floats : Floats a f c.R m seat listen

namespace Visit
variable {a : Axes A.b} {f : Orb h c.q S} {d₀ : Dress e tr}
    {b : Board} {m : Mooring A.Z (Seam K) X} (t : Visit a f d₀ b m)

lemma authentic : Arc.Authentic A.T ((yard a d₀ b).q 0) Δ
    (U := Tuple f) (W := Δ → book a f)
    (look a f) Carousel.peek Carousel.mute
    (Carousel.coin (f.fleet.roll c.R)) (unit a f) t.α :=
  t.gift

/-- Choose local lifting from the gift. -/
@[no_expose] def inlay := Classical.choice t.authentic.inlaid

def localize (x : ℕ) : (Δ → m.cabin x) →ₗ[A.Z.R] Δ → car f x :=
  LinearMap.piMap fun _ => t.seat x

/-- Enter the carousel at one seat only. -/
def enter (x : ℕ) : (Δ → m.cabin x) →ₗ[A.Z.R] Tuple f :=
  LinearMap.single _ _ x ∘ₗ t.localize x

lemma enter_here (x : ℕ) (z : Δ → m.cabin x) : t.enter x z x = t.localize x z :=
  Pi.single_eq_same ..

def tower : LinkTower m p Δ (yard a d₀ b).J where
  shelf := (yard a d₀ b).shelf
  link D := ⟨fun i => t.inlay.φ D i ∘ₗ t.enter i⟩

lemma coherent {D D'} (le : D ≤ D') (i x j k) :
    t.tower.rel le i ((t.tower.link D').via i x j k) = (t.tower.link D).via i x j k :=
  t.inlay.shorten _ _ le i (t.enter i x) j k

/-- Local computation. We can equally read the projection using any
carousel tuple giving the right seat. -/
lemma via (D) (i : ↥(yard a d₀ b).J) (z) (u : Tuple f)
    (eq : t.localize i z = u i) :
    t.inlay.φ D i u = (t.tower.link D).via i z := by
  have blank : Carousel.mute i (u - t.enter i z) := by
    change u i - t.enter i z i = 0
    rw [t.enter_here, eq, sub_self]
  have zero := t.inlay.kill D i _ blank
  rw [map_sub, sub_eq_zero] at zero
  exact zero

end Visit

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

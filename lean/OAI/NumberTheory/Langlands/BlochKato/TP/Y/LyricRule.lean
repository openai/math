module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Balcony

/-!
# The local rule for solving cancelling rows

Parameterized by the low ball; used also for the upgraded Y.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

def lyricCost (n : ℕ) : ℕ := 16*(64*n + 192)

theorem lyricCost_large (n) : 8 ≤ lyricCost n := by unfold lyricCost; omega

def bridgeCost (n : ℕ) := lyricCost (n+2)

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable {W : World (Chart.little K) w χ.weight}
variable {m : ℕ}

variable (W m) in
abbrev Tint := (ℕ →₀ Pole K) → ℝ → Set (Pulse W.B (J m))

variable (R z) in
def tinted (low : Tint W m) :=
  { podium R W z m with low := fun D A x => x ∈ low D.1 A }

variable (W m) in
def natTint : Tint W m :=
  fun d A => {x | W.B.Gauge (bench d) A x}

def Seat.Remit (s : Seat R w z) (low : Tint W m) (A : ℝ)
    (a : Pulse W.B (J m)) : Prop :=
  Floor s.box → ∃ c ∈ queue W m s.box, c ∈ low s.box.1 A ∧ a-c ∈ s.kernel W m s.box

variable [ActorLaws]

variable (R) in
def LyricRule (low : Tint W m) (car : Carol W m z) : Prop :=
  ∀ (s : Seat R w z) {T H : ℝ}, 1 ≤ T → 2 ≤ H →
  ∀ {l : dial W m}, W.B.Bounded 0 T l.val →
  ∀ {ι : Type} [Fintype ι]
    {p : ι → (d → GaussRat) × (d → GaussRat)}
    {a : ι → Pulse W.B (J m)},
    (∀ i : ι, s.Reply car (p i) l (a i)) →
    ∀ {n : ι → ℤ} {u : ℝ}, 1 ≤ u → (∀ i, |(n i : ℝ)| ≤ u) → (∑ i, n i • p i = 0) →
    let C := lyricCost (Fintype.card ι)
    W.E.Force (C * s.e.moment * (s.h/H)) fun g =>
      s.Remit low (T*u*H^C) (g • ∑ i, n i • (a i - car.base l))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y

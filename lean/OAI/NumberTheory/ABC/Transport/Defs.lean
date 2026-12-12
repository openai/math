module

public import OAI.NumberTheory.ABC.Transport.Core
public import OAI.NumberTheory.ABC.Decoder.Packet

/-!
# Transport interfaces

Definitions for Section 7 of "Witt jets, the abc conjecture, and uniform heights
on marked curves". A `Trip` asserts existence of an integer transport matrix from
one list of masks to another, valid simultaneously at all sufficiently large primes,
with bounds on log row sums and on leakage (= relative rank of the discrepancy). We
ask for the latter bound also after any simultaneous left translation: this stronger
invariant will let us bypass equivariance considerations in reversing box expansions.

A `Ride` is a bidirectional `Trip`, between two specific lists. A `Shuttle` is flexible
as to the indexing of the lists: one can realize given empirical laws on any common
index set of cardinality divisible by a given number.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

open Decoder OAI.NumberTheory.Transcendence.MatrixApprox Filter

variable {G ι κ : Type} [Mul G] [Fintype ι] [Fintype κ]

/-- Transport estimates at a single prime (relative-rank bound). -/
def Leaks {p : ℕ} [Fact p.Prime] (P : Packet G p) (x y : ι → G)
    (R : Matrix ι ι ℤ) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) (red p R))

/-- Transport estimates between fixed lists. -/
structure Good (P : PacketSys G) (x y : ι → G)
    (R : Matrix ι ι ℤ) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : R.det ≠ 0
  row : RowCost R h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G), Leaks (P p) (g * x ·) (g * y ·) R ℓ

/-- Existence of a transport between two fixed lists. -/
def Trip (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop :=
  ∃ R, Good P x y R h ℓ

/-- Existence of transports in both directions between two fixed lists. -/
structure Ride (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop where
  forward : Trip P x y h ℓ
  backward : Trip P y x h ℓ

/-- Existence of transports between expanded lists of any length divisible by `D`. -/
structure Shuttle (P : PacketSys G) (x : ι → G) (y : κ → G) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride P (x ∘ f) (y ∘ g) h ℓ

end OAI.NumberTheory.ABC.Transport

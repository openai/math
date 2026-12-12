module

public import OAI.NumberTheory.ABC.Effective.Fold.IdentityTransport
public import OAI.NumberTheory.ABC.Effective.Params
public import OAI.NumberTheory.ABC.Transport.BoxSpec

/-!
# Padded transports between congruent masks

The buffer list `Pad` supplies an independent index for reconnecting
consecutive layers of a folded path. For small masks `x` and `y`
congruent modulo `ℓ^s`, `Pad.repair` transports the list of products
`g * x` to the list of products `g * y`. Its matrix reduces to the
identity modulo `ℓ`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

/-- Reduction of a mask to the unitriangular group mod ℓ^s. -/
def reduceHom (s ℓ : ℕ) : G s ℤ →* G s (ZMod (ℓ^s)) :=
  Unitriangular.map (Int.castRingHom _)

/-- An integer mask of small entries with the same reduction. -/
def reduce {s : ℕ} (ℓ : ℕ) (x : G s ℤ) : G s ℤ :=
  G.ofEntry fun r => Decoder.entry x r % (ℓ^s : ℕ)

/-- All entries bounded in absolute value by exp W. -/
def Tiny {s : ℕ} (W : ℝ) (x : G s ℤ) : Prop :=
  ∀ i j, |(x i j : ℝ)| ≤ exp W

/-- A repeated box list at log scale L serving as buffer. -/
structure Pad (p : Params) (P : PacketSys (G p.s ℤ)) (L : ℝ) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  box : I → Box p.s L
  even : EvenFibers box
  log_card : log (Fintype.card I) ≤ p.X ^ 200
  match_small {x : G p.s ℤ} : Tiny (p.X ^ 10) x →
    Match (fun i => (box i).val) (fun i => (box i).val * x) (1 / p.X ^ 50)
  repair (ℓ : p.primes) {x y : G p.s ℤ} :
    Tiny (p.X ^ 10) x → Tiny (p.X ^ 10) y → reduceHom p.s ℓ x = reduceHom p.s ℓ y →
    IdTrip P ℓ (fun i => (box i).val * x) (fun i => (box i).val * y)
      (p.q * p.X ^ 200) (1 / p.X ^ 50)

attribute [instance] Pad.finite Pad.nonempty

/-- The repeated mask list. -/
abbrev Pad.mask {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ} (b : Pad p P L)
    (i : b.I) : G p.s ℤ :=
  (b.box i).val

end OAI.NumberTheory.ABC.Effective.Fold

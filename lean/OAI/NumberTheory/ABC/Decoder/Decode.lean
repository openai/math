module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs

/-!
# Decoder contract

Matrix formulation of the decoder identities in Definition "Transport data"
of §8. Inputs in good channels are tested on the images of the section,
inputs in bad channels are arbitrary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {k : Type*} [CommRing k]
  {n : ℕ} {L A R D B V M : Type*}
  [Fintype R] [DecidableEq D] [Fintype V]

/-- Robust decoding (§6 and §8), tested on input matrices of fixed shape. -/
def HasDecode (β : ℝ) (S : L → A → Matrix R D k) (first : A)
    (proj : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ (target : L) (mask : Fin n → M),
    ∃ dec : Matrix ((Fin n → B) × D) ((Fin n → V) × R) k,
      ∀ (i : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
        (J.card : ℝ) ≤ β * n →
        (∀ j ∉ J, P j = F i j (mask j)) →
        (∀ a, dec * (piKronecker P ⊗ₖ (S i first - S i a)) = 0) ∧
        (i = target → dec * (piKronecker P ⊗ₖ S i first)
          = piKronecker (fun j => proj * P j) ⊗ₖ (1 : Matrix D D k))

end OAI.NumberTheory.ABC.Decoder

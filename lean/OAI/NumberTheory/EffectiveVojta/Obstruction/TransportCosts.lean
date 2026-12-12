module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.CertifiedProbes
public import OAI.NumberTheory.ABC.Transport.Core
public import OAI.NumberTheory.ABC.Cost.TailSplit

/-!
# The transport-price interface

A `Stage` records characteristic zero probes and transport data at one degree
parameter `T`. At arbitrarily large certificate primes `p`, we also want a
`Residue`: the decoder at the target, the split leakage bounds and ambient/packet
space coordinates. The price argument will show that with polynomial size control
this is impossible at arbitrarily large `T`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Transport Filter
open Real (log exp)
open Fintype (card)

section
open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {k : Type} [CommRing k]
  {n : ℕ} {L R D B V M : Type}
  [Fintype R] [DecidableEq D] [Fintype V]

/-- Decoding the target and annihilating probe differences,
even with unrestricted inputs on a few channels. -/
def CanDecode (β : ℝ) (S : L → Bool → Matrix R D k) (target : L)
    (proj : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ mask : Fin n → M,
    ∃ dec : Matrix ((Fin n → B) × D) ((Fin n → V) × R) k,
      ∀ (i : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
        (J.card : ℝ) ≤ β * n →
        (∀ j ∉ J, P j = F i j (mask j)) →
        dec * (piKronecker P ⊗ₖ (S i false - S i true)) = 0 ∧
        (i = target → dec * (piKronecker P ⊗ₖ S i false)
          = piKronecker (fun j => proj * P j) ⊗ₖ (1 : Matrix D D k))

end

/-- Probes with transport data. -/
structure Stage (P : ProbeParameters) (T : ℕ) extends Probes P T where
  /-- Transport coordinates. -/
  D : Type
  /-- Input masks. -/
  Minus : Type
  /-- Output masks. -/
  Plus : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [inhD : Nonempty D]
  [finMinus : Fintype Minus]
  [decMinus : DecidableEq Minus]
  [inhMinus : Nonempty Minus]
  [finPlus : Fintype Plus]
  [decPlus : DecidableEq Plus]
  [inhPlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  even_minus : EvenFibers minus
  even_plus : EvenFibers plus
  size_minus : log (card Minus) ≤ P.σ.B
  size_plus : log (card Plus) ≤ P.σ.cmask * P.σ.B
  /-- Transport matrices. -/
  R : Fin P.σ.N → Fin P.σ.n → Matrix D D ℤ
  det_ne (j) : (R P.star j).det ≠ 0
  small_R (j y x) : |(R P.star j y x : ℝ)| ≤ exp (P.σ.zeta * (T * P.H) / 4 / P.σ.n)
  tiny_R (i) (hi : i ≠ P.star) (j y x) :
    |(R i j y x : ℝ)| ≤ exp (exp (-160 * P.X) * (T * P.H) / P.σ.n)
  sim_R (i) (hi : i ≠ P.star) (j) :
    red (P.prime i ^ P.prec T) (R i j) =
      red (P.prime i ^ P.prec T) (R P.star j)

namespace Stage

attribute [instance] finD decD inhD finMinus decMinus inhMinus finPlus decPlus inhPlus

variable {P : ProbeParameters} {T : ℕ}

/-- Residue evidence for a stage at a single prime. -/
structure Residue (d : Stage P T) (p : ℕ) [Fact p.Prime] where
  /-- Ambient space coordinates. -/
  V : Type
  /-- Packet coordinates. -/
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  aspect : log (card V) ≤ P.σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin P.σ.N → Fin P.σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : Cost.HasSplit P.σ.lam P.σ.kappa P.σ.B (fun i j =>
    discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus) (red p (d.R i j)))
  decode : CanDecode P.σ.beta (fun i a => red p (d.probe i a)) P.star π Fplus

attribute [instance] Residue.finV Residue.finB Residue.decV Residue.decB Residue.inhV Residue.inhB

/-- Residue evidence at arbitrarily large primes with polynomial growth. -/
def Decodable (d : Stage P T) : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e

end Stage

/-- No polynomial-size family of decodable stages. -/
def EventuallyUndecodable : Prop :=
  ∀ (P : ProbeParameters) (u v : ℕ), ∀ᶠ T : ℕ in atTop, ∀ d : Stage P T,
    card d.Row ≤ T ^ u → card d.Col ≤ T ^ u → card d.D ≤ T ^ v →
      ¬ d.Decodable

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters
public import OAI.NumberTheory.ABC.Transport.BoxSpec
public import OAI.NumberTheory.ABC.Transport.Defs
public import OAI.NumberTheory.ABC.Decoder.PacketStrong

/-!
# Transport networks at the simulation primes

The first integral transport is common to all labels. The second has
a smaller leakage allowance. At each helper its matrix must agree
with the target matrix modulo a power of the simulation prime.

After fixing the parameters, including the height `P.H`, the degree
parameters `T` and `q` grow in bounded proportion. The list length
is polynomial in `q` with an exponent that may depend on `P`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

variable (P : ProbeParameters)

theorem s_ne_zero : NeZero P.s :=
  ⟨ne_of_gt (lt_of_lt_of_le (by positivity) P.s_lo)⟩

attribute [local instance] s_ne_zero

/-- Target height scale vs. helper height allowance. -/
def height (T : ℕ) (i : Fin P.σ.N) : ℝ :=
  if i = P.star then T * P.H else exp (-210 * P.X) * (T * P.H)

/-- Two legs with controlled height per label, congruences and leakage.
Uniform over all channels (`Fin P.σ.n`). -/
structure Network (T : ℕ) (W : PacketSys (G P.s ℤ)) (y : Fin P.σ.N → Fin P.σ.n → ℤ) where
  start : ℝ
  hub : ℝ
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  size_minus : log (Fintype.card (Box P.s start)) ≤ P.σ.B
  size_plus : log (Fintype.card (Box P.s hub)) ≤ P.σ.cmask * P.σ.B
  minus : D → Box P.s start
  plus : D → Box P.s hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  via : Matrix D D ℤ
  leg : Fin P.σ.N → Fin P.σ.n → Matrix D D ℤ
  via_good (i : Fin P.σ.N) :
    Good W (fun x => (minus x).val) (fun x => (plus x).val)
      via (P.σ.zeta * height P T i / (8 * P.σ.n)) (exp (-P.σ.lam * P.σ.B))
  leg_good (i j) :
    Good W (fun x => (plus x).val) (fun x => (plus x).val * central P.s (y i j))
      (leg i j) (P.σ.zeta * height P T i / (8 * P.σ.n)) (exp (-P.σ.kappa * P.σ.B))
  leg_cong (i) (hi : i ≠ P.star) (j) :
    red (P.prime i ^ P.prec T) (leg i j) =
    red (P.prime i ^ P.prec T) (leg P.star j)

attribute [instance] Network.fin Network.dec Network.nonempty

/-- Simultaneously transport the target and all its helpers. -/
def NetworksExist : Prop :=
  ∀ P : ProbeParameters, ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ (T : ℕ)
    (W : PacketSys (G P.s ℤ)) (y : Fin P.σ.N → Fin P.σ.n → ℤ),
    P.σ.gamma * P.σ.n * q ≤ T →
    (T : ℝ) ≤ 2 * P.σ.gamma * P.σ.n * q →
    W.Strong P.σ.a q →
    (∀ j, |(y P.star j : ℝ)| ≤ exp (3 * P.H / P.K)) →
    (∀ i, i ≠ P.star → ∀ j, |(y i j : ℝ)| ≤ exp (exp (-388 * P.X) * P.H)) →
    (∀ i, i ≠ P.star → ∀ j, (P.prime i : ℤ) ^ P.s ∣ y P.star j - y i j) →
      ∃ net : Network P T W y, Fintype.card net.D ≤ q ^ e

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

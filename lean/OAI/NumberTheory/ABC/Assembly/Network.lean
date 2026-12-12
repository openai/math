module

public import OAI.NumberTheory.ABC.Assembly.Estimates
public import OAI.NumberTheory.ABC.Transport.ExpansionSpec

/-!
# Two-stage networks of packet transport matrices

In §8 these are the matrices `P₀` (to the hub) and `Qᵢⱼ` (from the
hub on). We store their cost and leakage estimates as given by box
expansion and by our plan.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Assembly

open Decoder Transport Real

variable {σ : Scale} {seed : Seed σ}

/-- Two-stage network. Use `Good` to speak about all sufficiently
large primes at once. -/
structure Network (r : Plan seed) (q : ℕ) (P : PacketSys (G seed.s ℤ)) where
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  minus : D → Box seed.s r.start
  plus : D → Box seed.s r.hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  via : Matrix D D ℤ
  leg : Fin σ.N → Fin σ.n → Matrix D D ℤ
  via_good : Good P (fun x => (minus x).val) (fun x => (plus x).val) via
    (q * r.hub * exp r.start) (exp (-σ.lam * σ.B))
  leg_good : ∀ i j,
    let c := q * r.far i * exp r.hub
    Good P (fun x => (plus x).val) (fun x => (plus x).val * central seed.s (r.y i j))
      (leg i j) (c + 0 + c) (exp (-σ.kappa * σ.B))

attribute [instance] Network.fin Network.dec Network.nonempty

open Filter

/-- Networks of polynomial size exist for sufficiently large `q`, for
any system of strong packets. -/
def NetworksExist : Prop :=
  ∀ {σ : Scale} {seed : Seed σ} (r : Plan seed),
    ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G seed.s ℤ),
      P.Strong σ.a q → ∃ n : Network r q P, Fintype.card n.D ≤ q ^ e

end OAI.NumberTheory.ABC.Assembly

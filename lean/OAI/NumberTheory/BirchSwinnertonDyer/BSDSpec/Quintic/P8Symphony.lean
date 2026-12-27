module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Theta.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.StatementsP8LawQuintic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Packet.Examples
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Norm.Norm

/-!
# Joint theorem on the quintic example

Use with background results (well-definedness, compatibility, etc.).
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic

open Abelian P8

/-- Together the results give, in particular, the following outcomes. -/
structure Scenes (c : Case) : Prop where
  /-- On the overlap, common test. -/
  matchPlay (win) : Norm.Tower Law.five c.F c.P c.y win →
    ∀ q ∈ Norm.eligible Law.five 5, (q ∈ win ↔ Law.Minimal c.F Law.five q)
  hit : eleven ∈ Norm.eligible Law.five 5 ∧ Law.Minimal c.F Law.five eleven
  miss (q : Nat.Primes) : q.val = 191 ∨ q.val = 241 → ¬ Law.Minimal c.F Law.five q

structure Performance (c : Case) : Prop where
  exhibit : Theta.Claim c
  obstruction : Obstruction c
  law : Law.Quintic c.F c.P c.y
  examples : Packet.Examples c.F
  norm : Norm.Result c.F c.P c.y
  scenes : Scenes c

def Symphony : Prop := ∃ c, Performance c

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Words


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open Plan

variable {p : Plan} {n : ℕ}
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Source p n Y} {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}

/-- The initial certificate: auxiliary observations encoded using
`r+1` disjoint slot sets in a common prefix-frame. The initial observation
determines `aux` and list-determines `rowObs z` on edges. -/
def Near.InitialCert (_ : Near S g) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (base : Obs.DigitCode (p.Active n) ι p.q) (time : ι → ℕ)
      (sels : Option (Fin p.r) → Finset ι)
      (aux : Obs (p.Active n)) (rowObs : Fin p.r × Z → Obs (p.Active n)),
    Fintype.card ι = p.T n ∧
    (Pairwise (fun i j => Disjoint (sels i) (sels j))) ∧
    (sels none).card = p.hiSum n + p.u * p.b n ∧
    (∀ i, (sels (some i)).card = p.M n - p.low n) ∧
    Obs.DigitEncoded base time aux (sels none) ∧
    (∀ z, Obs.DigitEncoded base time (rowObs z) (sels (some z.1))) ∧
    (∀ y, aux.ListBound (S.initial y) 1) ∧
    (∀ y z, 0 < g.f y z → (rowObs z).ListBound (S.initial y) (p.cap n))

/-- Final certificate: a second frame in which the ideal final observations
all have a prefix encoding, with omitted slot sets pairwise disjoint on
different sides. -/
def Near.IdealCert (G : Near S g) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (base : Obs.DigitCode (p.Active n) ι p.q) (time : ι → ℕ)
      (sels : Fin p.N → Finset ι),
    Fintype.card ι = p.T n ∧
    (Pairwise (fun i j => Disjoint (sels i) (sels j))) ∧
    (∀ i, (sels i).card = p.short n) ∧
    ∀ y, Obs.DigitEncoded base time (G.ideal y) (sels y.1)ᶜ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarsPath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.ReadyImpl


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open Common

/-- For a split marked one-motive, path columns on any unary bead
at simple or double leg multiplicity. -/
public theorem path_ready {C : Context} (B : Bead C)
    {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)
    (p : Nat.Primes) {τ} (h : τ = 1 ∨ τ = 2) :
    (B.path M.primary p τ).Ready M.labelRules := by
  exact ReadyImpl.path_ready B M p h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

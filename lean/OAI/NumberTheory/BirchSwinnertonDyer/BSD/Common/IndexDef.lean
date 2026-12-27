module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CompletionLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.splitTorus.LieSplitTorus

/-!
# Local-index property
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open GS

/-- Local count divided by the prime to the dimension power. -/
def AV.countFactor (A : AV ℚ) (p : Nat.Primes) : ℚ :=
  Nat.card ((A.locAV p).special.pts (LocalRes ℚ_[p])) / (p : ℚ) ^ A.dim

/-- Similarly for a split torus. -/
def torCountFactor (n : ℕ) (p : Nat.Primes) : ℚ :=
  (1 - (p : ℚ)⁻¹) ^ n

variable (p : Nat.Primes) (G : GS ℚ_[p]) [G.IsSemiAV]
  {ι : Type}

/-- v(count factor) is the weight of the completion of the bounded subgroup,
for the logarithm and the given basis (at p) or for the empty basis (away from p). -/
structure GS.HasLocalIndex (b : Module.Basis ι ℚ_[p] G.Lie) (c : ℚ) : Prop where
  pos : 0 < c
  off (ℓ : Nat.Primes) : ℓ ≠ p →
    (alog ℓ (PadicCompletion ℓ G.bounded) : ℤ) = padicValRat ℓ c
  diag : ZWeight.weight p (G.completionLog p) b = padicValRat p c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.SectorData
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankCone
public import OAI.NumberTheory.HeckeWeil.AR.Arith

/-!
# Sector reduction data from arithmetic registers
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.C04.Lift
open scoped BigOperators

namespace OAI.NumberTheory.BSD.RADCOM.AV

/-- Places (embeddings) above a sector, when the field is available. -/
def fiber {p : Nat.Primes} {F : NF} (s : Sector F (some p)) (K : NF) : Finset (FinPlace K) := by
  classical
  exact if h : F ≤ K then
    (Finset.univ.filter fun σ : Emb K (some p) => σ.av.down h = s).map (.sigmaMk p)
  else ∅

end OAI.NumberTheory.BSD.RADCOM.AV

namespace OAI.NumberTheory.HeckeWeil.AR.Arith

variable {K : NF} {ν : FinPlace K → ℝ}

/-- Average reduced intersection length in sector. Use with constant weight
per embedding at each prime. Sector field should be inside K. -/
def delta (A : Arith ν) : SectorData A.L :=
  fun _ _ s t x y =>
    𝔼 v ∈ s.fiber K, len (A.spec v x t ⊓ A.spec v y t)

end OAI.NumberTheory.HeckeWeil.AR.Arith

namespace OAI.NumberTheory.BSD.RADCOM.RankCone

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ}
variable {L : ι → Type*} [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)]
variable {M : Type*} [RankLat M]

/-- Sector data by limits. Scales by rank multiplier of the cone. -/
def delta (c : RankCone l L M r) (δ : ∀ i, SectorData (L i)) : SectorData M :=
  let g := Function.invFun c.lim
  fun p F s t x y =>
    limUnder l (fun i => r i * δ i p F s t (g x i) (g y i))

end OAI.NumberTheory.BSD.RADCOM.RankCone

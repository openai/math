module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Cert

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Hop
open Wind

variable {ι : Type} [Fintype ι]

/-- Diagonal edge matches with Y reuse subject to a mass bound; `K`
picks the activated sub-sector on X in each match. -/
structure Cert (A : Problem ι) where
  q : ℝ
  δ : ℝ
  I : Type
  [finite : Finite I]
  x : I → A.X
  y : I → A.Y
  z : I → A.Z
  K : I → Sector ι

attribute [instance] Cert.finite

variable {A : Problem ι}

def Cert.claim (C : Cert A) : ℝ :=
  (1 - 10^4 * C.q) * Real.log 2 * ∑ᶠ i, (C.K i).mass

structure Cert.Valid (C : Cert A) (M : ℝ) : Prop where
  δ_pos : 0 < C.δ
  δ_le : C.δ ≤ C.q
  q_le : C.q ≤ 1 / 10^6
  range : A.Range ((1-C.q)*C.δ) ((1+C.q)*C.δ)
  match_edge (i) : A.edge (C.x i) (C.y i) (C.z i)
  diagonal (i j y) : A.edge (C.x i) y (C.z j) → i = j ∧ C.y i = y
  subset (i) : C.K i ≤ A.sx (C.x i)
  mix (i) : ∀ u ∈ C.K i, ∀ v ∈ A.sy (C.y i),
    (1-C.δ) • u + C.δ • v ∈ interior (A.sz (C.z i) : Set (Slope ι))
  load (y) : M * (∑ᶠ i : {i // C.y i = y}, (C.K i.1).mass) ≤ C.q * (A.sy y).mass / C.δ

/-- Scalar activation certificate (units and multiplicity as for ACT). -/
def Activates (A : Problem ι) (M claim : ℝ) : Prop :=
  ∃ C : Cert A, C.Valid M ∧ claim ≤ C.claim

end Hop
end OAI.NumberTheory.EllipticRank.Apex

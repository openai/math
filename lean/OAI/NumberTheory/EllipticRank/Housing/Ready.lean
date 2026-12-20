module

public import OAI.NumberTheory.EllipticRank.Housing.Region
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Cert

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank Wind Apex

variable (e : Env) (S : Stock e.d)

/-- Sector problem after repeating slots with shared fuel, and recentering tag 0. -/
def activation (G : S.Table) {D : Type} [Finite D] (h : D → ℝ) :
    Problem (Axis e.d) where
  X := S.slot × D
  Y := S.Y
  Z := S.slot × D
  sx x := cellSector e ((S.place x.1).withH (h x.2))
  sy y := brickSector e (S.brick y)
  sz z := cellSector e ((S.place z.1).withH (h z.2))
  edge x y z := x.2 = z.2 ∧ G z.1 x.1 y ≠ 0

def Env.repeatCap : ℝ := 1 / e.s ^ 10

def activationMass {D : Type} [Finite D] (h : D → ℝ) : ℝ :=
  ∑ᶠ x : S.slot × D, (cellSector e ((S.place x.1).withH (h x.2))).mass

/-- Criterion for when `Geo.Active` will demand a gate's monicity. Requires
near-full ACT claims even on repetition, within a budget also tracking N. -/
structure Ready (tol : ℝ) (G : S.Table) : Prop where
  gate : Gate S G
  nonneg (z x y) : 0 ≤ G z x y
  activates {D : Type} [Finite D] (h : D → ℝ) (N : ℝ) :
    (∀ i, |h i| ≤ 1) → 1 ≤ N → Nat.card D * N ≤ e.repeatCap →
      ACT.Activates (activation e S G h) N
        ((1 - tol) * Real.log 2 * activationMass e S h)

end OAI.NumberTheory.EllipticRank.Housing

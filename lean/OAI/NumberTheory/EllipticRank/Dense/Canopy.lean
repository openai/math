module
public import OAI.NumberTheory.EllipticRank.Dense.Grid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
set_option synthInstance.maxSize 4096

@[internal] def logUnit (n : ℕˢ) : ℕˢ := ★(⌊n / Real.log 2⌋₊)

@[internal] def base (n : ℕˢ) : ℕˢ := 2 ^ logUnit n

/-- The strut for `d`. Used with powers of base. -/
def GridMotor.slide {z : Chassis} (g : GridMotor z) (d : ℕˢ) :
    z.sigX.Arr z.w z.w :=
  g.strut (d • 1)

/-- Canopy conditions. -/
structure Canopy {z : Sheets true} (g : GridAction z) (W : ℕˢ) : Prop where
  large : 1 ≺ₐ[z.d.v] (W : ℝˢ)
  mod : z.G.Mod W
  zero : g.slide (base z.n ^ W) = 0
  last : (z.v 1).ker (g.slide (base z.n ^ (W-1))) = ⊥
  cap (X : z.C.Zone z.w) : X.dim ≤ z.G.res W * z.unit

end OAI.NumberTheory.RankCircuits.Square

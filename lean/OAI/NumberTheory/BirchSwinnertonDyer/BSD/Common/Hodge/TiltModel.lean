module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp

/-!
# The tilt of Cp

Characterization by the compatible-system equivalence and the usual
limit formula for addition. The existence input is standard background
on perfectoid fields.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Filter Topology

/-- A model for the tilt. Coordinates indexed starting at zero.
Addition is completely specified. -/
structure TiltModel (p : Nat.Primes) where
  carrier : Type
  [field : NontriviallyNormedField carrier]
  [ultra : IsUltrametricDist carrier]
  [complete : CompleteSpace carrier]
  [char : CharP carrier p]
  [algClosed : IsAlgClosed carrier]
  [action : MulSemiringAction (Gp p) carrier]
  coord (n : ℕ) : carrier →*₀ Cp p
  compat (x : carrier) (n : ℕ) : coord (n+1) x ^ (p : ℕ) = coord n x
  classify (x : ℕ → Cp p) (hx : ∀ n, x (n+1) ^ (p : ℕ) = x n) :
    ∃! y : carrier, ∀ n, coord n y = x n
  norm_spec (x : carrier) : ‖coord 0 x‖ = ‖x‖
  add_spec (x y : carrier) (n : ℕ) :
    Tendsto (fun m : ℕ => (coord (n+m) x + coord (n+m) y) ^ ((p : ℕ)^m))
      atTop (𝓝 (coord n (x+y)))
  smul_spec (g : Gp p) (x : carrier) (n : ℕ) :
    coord n (g • x) = g • coord n x

attribute [instance] TiltModel.field TiltModel.ultra TiltModel.complete TiltModel.char
  TiltModel.algClosed TiltModel.action

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

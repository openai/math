module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Menu
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Compass: the Gaussian circle torus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSDSpec.Ports

open SAC

/-- Cyclotomic character. -/
def cyclotwist (p : Nat.Primes) (g : G) : ℤ_[p] :=
  (cyclotomicCharacter Qbar p (MulSemiringAction.toRingAut _ _ g)).val

open Classical in
/-- The coefficient of the norm-one torus for ℚ(i)/ℚ.
Indeed, split the torus over Qbar by choosing i: descent on
the multiplicative group twists the usual action by inversion
for elements moving i. Thus its action on Tate modules
is cyclotomic times this sign. The integral Betti axis may
simply be read as a positive circle around zero (exponential
period `2π` in basis i); its Galois formula is insensitive
to a change of sign of that axis. Thus the fields characterize
the based coefficient fully. -/
structure Compass (M : Menu) where
  north : Qbar
  point : M.j north = Complex.I
  circle : M.Primary
  axis : (M.repr circle.obj).ι
  unique (x) : x = axis
  act (p g) :
    (M.repr circle.obj).act p g axis axis =
      if g north = north then cyclotwist p g else -cyclotwist p g
  entry (S) : Guard S → M.entry S circle

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer

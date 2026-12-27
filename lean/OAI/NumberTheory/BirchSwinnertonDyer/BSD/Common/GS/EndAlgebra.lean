module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic
public import Mathlib.Algebra.Algebra.Basic

/-!
# Instance for endomorphism rings tensored with the coefficients

Import when using `C ⊗[ℤ] End G` with `G` a commutative group scheme.

Mathlib diamond: on `End G`, between `Algebra ℤ` via `CategoryTheory.Linear`
and via `Ring.toIntAlgebra`. Both are canonical; there is at most one ℤ-algebra
structure. But defeq matters. This file ensures that in this case we use
`Ring.toIntAlgebra`, regardless of whether `CategoryTheory.Linear.Basic` was
also imported. This also makes the module component definitionally match (at the
instances transparency setting) the independently inferred module structure,
enabling instance synthesis for the tensor product algebra.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

instance (priority := 1100) intEndAlgebra {R : Type} [CommRing R] (G : GS R) :
    Algebra ℤ (End G) := Ring.toIntAlgebra _

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer

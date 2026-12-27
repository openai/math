module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Etale.Etale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale.Stage

/-!
# H¹ comparison theorem

Let X be the geometric fiber of an abelian variety over a number field K.
On the big étale site, the inverse limit of H¹(X, ℤ/ℓⁿ) is finite free over
ℤℓ. For any embedding ℚℓ → ℂ, `comparison` identifies its scalar extension
to ℂ with the representation `H1` used in the L-function. This identification
respects the Galois action and pullback by K-endomorphisms.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale

theorem comparison : BSDSpec.Abelian.Etale.Comparison := result

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale

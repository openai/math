module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SpotImpl.SpotImpl

/-!
# Single-place surjectivity onto top cohomology

For finite discrete admissible modules:

* Any family in H² at S-places can be realized by a global class, up
  to possible discrepancy at any single chosen finite S-place.
* Equivalently, that single local term surjects onto Hc³.

For the proof, reduce to abelian coefficients. Then a character
on Hc³ killing the image corresponds by duality to a coefficient
map into roots of unity. Since (for roots of unity) local H² maps
injectively to Hc³, and trace is injective, our coefficient map is
zero on this local H²; thus zero by local duality.
-/
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
namespace CRep
open Function

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes}

variable {R : Type} [CommRing R]
  (M : CRep R (GalS K S)) [DiscreteTopology M]
  (h : Admissible S M) (r : Ref K) (v : FPlace K) (hv : v.p ∈ S)
include h

lemma exists_global_away (y : ∀ u : SPlace K S, (M.loc r u).H 2) :
    ∃ x, ∀ u : SPlace K S, u ≠ SPlace.finite v hv → M.locAtH r u 2 x = y u := by
  exact SpotImpl.exists_global_away M h r v hv y

lemma surjective_toCompactAt_two :
    Surjective (M.toCompactAt r (SPlace.finite v hv) 2) := by
  exact SpotImpl.surjective_toCompactAt_two M h r v hv

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

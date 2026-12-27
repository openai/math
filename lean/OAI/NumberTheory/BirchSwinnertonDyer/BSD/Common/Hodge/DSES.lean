module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Filtered

/-!
# Exactness for periods of admissible representations
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function

namespace BSD.Common.Hodge

variable {p : Nat.Primes} {k : Kind} {K : Base p}
    {V W : CRep ℚ_[p] (GalAbs K)} {f : V ⟶ W}

lemma IsAdm.map_surjective (h : IsAdm k K V) (hf : Surjective f.hom) :
    Surjective (D.map k K f) := by
  exact h.surjective_map hf

lemma IsDR.fil_surjective (h : IsDR K V) (hf : Surjective f.hom)
    {i : ℤ} {x : DR K W} (hx : x ∈ DR.fil K W i) :
    ∃ y ∈ DR.fil K V i, DR.map K f y = x := by
  exact h.lift_fil hf hx

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer

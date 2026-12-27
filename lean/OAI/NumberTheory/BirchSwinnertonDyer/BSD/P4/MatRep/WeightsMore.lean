module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Weights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightModel

/-!
# Isomorphism invariance and Artin representations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open BSD.Common CategoryTheory

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section General
variable {R G : Type} [CommRing R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
    {X : MatRep R G ι} {Y : MatRep R G κ} (A : MIso κ ι R)

lemma IsEquivariant.inv (h : X.IsEquivariant Y A.val) : Y.IsEquivariant X A.inv := fun g => by
  apply A.val_mul_cancel
  rw [← Matrix.mul_assoc, ← h, A.mul_val_inv, A.val_inv_mul]

variable [IsTopologicalRing R]

/-- Equivariant isomorphism as an isomorphism of representations. -/
def isoOfEquivariant (h : X.IsEquivariant Y A.val) : X.toCRep ≅ Y.toCRep where
  hom := h.hom
  inv := (h.inv A).hom
  hom_inv_id := by
    ext x i
    exact congrFun (A.inv_val_mulVec x) i
  inv_hom_id := by
    ext x i
    exact congrFun (A.val_inv_mulVec x) i

end General

variable {p : Nat.Primes} {X : LocalRep p ι} {Y : LocalRep p κ}
    {lo hi : ℤ}

lemma transport_weights (e : X.V ≅ Y.V) :
    (X.IsDR → Y.IsDR) ∧
    (X.IsCris → Y.IsCris) ∧
    (∀ {lo hi}, X.DRWeights lo hi → Y.DRWeights lo hi) ∧
    (X.IsDR → X.totalWeight = Y.totalWeight) := by
  exact isoFacts e

/-- Integral isomorphism as a rational isomorphism. -/
def isoVOfEquivariant (A : MIso κ ι ℤ_[p]) (h : X.IsEquivariant Y A.val) :
    X.V ≅ Y.V :=
  isoOfEquivariant (A.map (algebraMap ℤ_[p] ℚ_[p])) h.rational

lemma IsDR.of_iso (h : X.IsDR) (A : MIso κ ι ℤ_[p]) (hA : X.IsEquivariant Y A.val) :
    Y.IsDR :=
  (transport_weights (isoVOfEquivariant A hA)).1 h

lemma IsCris.of_iso (h : X.IsCris) (A : MIso κ ι ℤ_[p]) (hA : X.IsEquivariant Y A.val) :
    Y.IsCris :=
  (transport_weights (isoVOfEquivariant A hA)).2.1 h

lemma DRWeights.of_iso (h : X.DRWeights lo hi)
    (A : MIso κ ι ℤ_[p]) (hA : X.IsEquivariant Y A.val) :
    Y.DRWeights lo hi :=
  (transport_weights (isoVOfEquivariant A hA)).2.2.1 h

lemma IsDR.totalWeight_of_iso (h : X.IsDR)
    (A : MIso κ ι ℤ_[p]) (hA : X.IsEquivariant Y A.val) :
    X.totalWeight = Y.totalWeight :=
  (transport_weights (isoVOfEquivariant A hA)).2.2.2 h

lemma drWeights_artin (h : (Set.range X.act).Finite) : X.DRWeights 0 0 := by
  exact artinWeights h

lemma isCris_artin (h : (Set.range X.act).Finite) (hu : ∀ g ∈ localInertia ℚ_[p], X.act g = 1) :
    X.IsCris := by
  exact artinCris h hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

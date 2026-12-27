module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Primitive

/-!
# Tangent and absence of fixed vectors travel across isomorphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Common

namespace Hodge

variable {p : Nat.Primes} (K : Base p)
    {V W : CRep ℚ_[p] (GalAbs K)}

lemma Tangent.map_iso_pair (e : V ≅ W) (x : Tangent K V) :
    Tangent.map K e.inv (Tangent.map K e.hom x) = x := by
  rw [← LinearMap.comp_apply, ← Tangent.map_comp, e.hom_inv_id,
    Tangent.map_id, LinearMap.id_apply]

def Tangent.mapIso (e : V ≅ W) : Tangent K V ≃ₗ[K] Tangent K W where
  __ := Tangent.map K e.hom
  invFun := Tangent.map K e.inv
  left_inv := Tangent.map_iso_pair K e
  right_inv := Tangent.map_iso_pair K e.symm

variable {K} in
lemma NoCrisFixed.iso (h : NoCrisFixed K V) (e : V ≅ W) : NoCrisFixed K W := by
  intro d hd
  have hi := h (Cris.map K e.inv d) (by rw [Cris.phi_map, hd])
  apply (D.mapIso .cris K e.symm).injective
  rw [map_zero]
  exact hi

end Hodge

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import Mathlib.Data.Finset.Preimage

/-!
# Shrinking decompositions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Limits

namespace BSD.SharedCat.Parts

variable {I J : Type*} {C : Type*} [Category* C] [Preadditive C]
  {X : I → C} {A : C} (p : Parts X A)

/-- Reindex and discard zero summands. -/
@[simps!]
def shrink (e : J → I) (he : Function.Injective e)
    (hs : ∀ i, i ∉ Set.range e → IsZero (X i)) :
    Parts (fun j => X (e j)) A :=
  ofEpi (fun j => p.ι (e j)) (fun j => p.π (e j)) (fun _ => p.ι_π _)
    (fun h => p.ι_π_ne (he.ne h))
    ⟨p.support.preimage e he.injOn, fun _ h =>
      p.isZero (fun w => h (Finset.mem_preimage.mpr w))⟩
    (fun _ _ w => p.ι_ext (fun i => by
      by_cases h : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := h; exact w j
      · exact (hs i h).eq_of_src _ _))

end BSD.SharedCat.Parts

end OAI.NumberTheory.BirchSwinnertonDyer

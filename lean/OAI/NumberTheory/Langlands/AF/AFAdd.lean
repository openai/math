module

public import OAI.NumberTheory.Langlands.AF
public import OAI.NumberTheory.Langlands.RelA.RelAdd

/-!
# Exact functors preserve addition of linear relations
-/

public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac
open RelA bip

variable {C D : Ac} [Abel C] [Abel D] {X Y : C} {F : AF C D}

@[simp] theorem relMap_zero (F : AF C D) : F.relMap (0 : RelA X Y) = 0 := by
  rw [← zero_asRel, relMap_asRel, map_zero, zero_asRel]

theorem Exact.relMap_add (h : F.Exact) (R S : RelA X Y) :
    F.relMap (R + S) = F.relMap R + F.relMap S := by
  have e : F.map (desc (aid Y) (aid Y)) =
      (F.bipIso Y Y).hom ≫ₐ desc (aid _) (aid _) := by
    have k := F.bipIso_desc (aid Y) (aid Y)
    rw [map_aid] at k
    rw [← k, IsoA.hom_inv_seq]
  rw [add_eq, h.relMap_seq, h.relMap_seq, relMap_asRel, relMap_asRel, e, seq_asRel,
    ← RelA.seq_assoc (F.relMap (R.prod S)), h.relMap_prod_natural, RelA.seq_assoc,
    ← RelA.seq_assoc, ← seq_asRel, bipIso_lift, map_aid, ← add_eq]

theorem Exact.relMap_sum (h : F.Exact) {ι : Type*} (s : Finset ι) (r : ι → RelA X Y) :
    F.relMap (∑ i ∈ s, r i) = ∑ i ∈ s, F.relMap (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, h.relMap_add, ih]

end OAI.NumberTheory.Langlands.AF

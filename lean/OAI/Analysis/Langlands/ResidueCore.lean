module

public import OAI.Analysis.Langlands.Scale
public import Mathlib.Algebra.Ring.Subring.Order
import OAI.RingTheory.Langlands.ConvexIdeal.OrderedQuot
import Mathlib.Algebra.Field.IsField

/-! The residue field of moderates at a scale. -/

noncomputable section

universe u

namespace OAI.Analysis.Langlands

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (s : K)

@[expose] public def moderateRing : Subring K where
  carrier := {x | Moderate s x}
  zero_mem' := moderate_zero
  one_mem' := moderate_one
  add_mem' := Moderate.add
  mul_mem' := Moderate.mul
  neg_mem' := Moderate.neg

namespace ScaleRes

open RingTheory.Langlands

def ideal : Ideal (moderateRing s) where
  carrier := {x | Negligible s (x : K)}
  zero_mem' := negligible_zero
  add_mem' := Negligible.add
  smul_mem' x _ := Moderate.mul_negligible x.2

lemma convex : ConvexIdeal (ideal s) :=
  fun _ _ hx h hy => Negligible.mono hy (leO_of_le hx h)

lemma isField : IsField (moderateRing s ⧸ ideal s) := by
  let m := Ideal.Quotient.mk (ideal s)
  refine ⟨⟨m 1, 0, fun h => ?_⟩, mul_comm, ?_⟩
  · have h' := Ideal.Quotient.eq_zero_iff_mem.mp h
    exact not_negligible_one h'
  · intro a ha
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hx : ¬ Negligible s x := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    let y : moderateRing s := ⟨(x : K)⁻¹, moderate_inv hx⟩
    have xy : x * y = 1 := Subtype.ext (mul_inv_cancel₀ (show (x : K) ≠ 0 from fun e =>
      hx (e ▸ negligible_zero)))
    refine ⟨m y, ?_⟩
    change m x * m y = 1
    rw [← map_mul, xy, map_one]

end ScaleRes

/-- Residue field: moderate scalars modulo negligibles. -/
public def ScaleRes : Type u := moderateRing s ⧸ ScaleRes.ideal s

namespace ScaleRes

@[no_expose] public instance : Field (ScaleRes s) := (isField s).toField
@[no_expose] public instance : LinearOrder (ScaleRes s) := (convex s).order
public instance : IsStrictOrderedRing (ScaleRes s) := by
  let : IsOrderedRing (ScaleRes s) := (convex s).orderedRing
  infer_instance

/-- The residue homomorphism. -/
public def map : moderateRing s →+* ScaleRes s := Ideal.Quotient.mk (ideal s)

public lemma map_mono : Monotone (map s) := (convex s).monotone_mk

public lemma map_surjective : Function.Surjective (map s) := Ideal.Quotient.mk_surjective

public lemma map_eq_zero (x : moderateRing s) : map s x = 0 ↔ Negligible s x :=
  Ideal.Quotient.eq_zero_iff_mem

end ScaleRes
end OAI.Analysis.Langlands

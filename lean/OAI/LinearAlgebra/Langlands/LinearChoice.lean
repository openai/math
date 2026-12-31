module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Linear choice helper -/

public section

namespace OAI.LinearAlgebra.Langlands

variable (K : Type*) {E F : Type*} [DivisionRing K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- Given a linear relation, one can choose witnesses using a linear map.
Also all outputs of the map are in the range of the relation. -/
theorem linear_choice (p : E → F → Prop) (h0 : p 0 0)
    (add : ∀ {x y a b}, p x a → p y b → p (x + y) (a + b))
    (smul : ∀ (c : K) {x a}, p x a → p (c • x) (c • a)) :
    ∃ L : E →ₗ[K] F, (∀ x a, p x a → p x (L x)) ∧ ∀ x, ∃ y, p y (L x) := by
  let R : Submodule K (E × F) := {
    carrier := {x | p x.1 x.2}
    zero_mem' := h0
    add_mem' := add
    smul_mem' := fun c _ => smul c }
  let q := (LinearMap.fst ..).comp R.subtype
  obtain ⟨s, hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  obtain ⟨t, rfl⟩ := s.exists_extend
  refine ⟨(LinearMap.snd ..).comp (R.subtype.comp t), ?_, fun x => ⟨_, (t x).property⟩⟩
  intro x a h
  have ha : x ∈ LinearMap.range q := ⟨⟨(x, a), h⟩, rfl⟩
  have he : q (t x) = x := congrArg Subtype.val (DFunLike.congr_fun hs (⟨x, ha⟩ : LinearMap.range q))
  nth_rw 1 [← he]
  exact (t x).property

end OAI.LinearAlgebra.Langlands

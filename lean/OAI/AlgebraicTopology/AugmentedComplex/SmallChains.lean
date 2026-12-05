module

public import OAI.AlgebraicTopology.AugmentedComplex.Subcomplex

namespace OAI

@[expose] public section

/-!
# Approximates-chain inclusion condition
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedComplex.Subcomplex
open Function LinearMap
universe u v
variable {k : Type u} [CommRing k] {C : AugmentedComplex.{u, v} k} {T U : C.Subcomplex}

structure Approximates (T U : C.Subcomplex) : Prop where
 le : ContainedIn T U
 reduce_cycle : ∀ {n} {x : C.M n}, x ∈ U.S → T.RelativeCycle x → ∃ y ∈ U.S, x-C.d y ∈ T.S

lemma Approximates.quasiIso (w : Approximates T U) : (inclusionMap w.le).QuasiIso := by
 intro n; refine ⟨(inclusionMap _).injective_iff.mpr ?_, (inclusionMap _).surjective_iff.mpr ?_⟩
 · intro x _ h; obtain ⟨y, hy⟩ := h
   have e : C.d y.val = x.val := congrArg (fun u => U.inclusion.f u) hy
   obtain ⟨z, hz, u⟩ := w.reduce_cycle y.2 ((T.relativeCycle_iff y.val).2 (show C.d y.val ∈ T.S from e.symm ▸ x.2)); exact ⟨T.term _ u, Subtype.ext (show C.d (y.val-C.d z) = x.val by rw [map_sub, C.sq, sub_zero, e])⟩
 intro x hx; have a : C.Cycle (U.inclusion.f x) := U.inclusion.cycle hx
 obtain ⟨y, hy, b⟩ := w.reduce_cycle (show U.inclusion.f x ∈ U.S from x.2) (RelativeCycle.of a)
 refine ⟨T.term _ b, (T.cycle b).2 (a.sub (Cycle.d _)), ⟨-U.term y hy,?_⟩⟩
 apply Subtype.ext; change C.d (-y) = x.val-C.d y-x.val; rw [map_neg]; abel

end AlgebraicTopology.AugmentedComplex.Subcomplex

end

end

end OAI

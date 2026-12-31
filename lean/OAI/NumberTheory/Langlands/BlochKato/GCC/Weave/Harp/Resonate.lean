module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp.Generation
public import OAI.NumberTheory.Langlands.LieAlg.LieTangent

/-!
# Group generation by the real pinning directions
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)
open LinearAlgebra.Langlands.Complexif

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  {T : SubTor G} {C : T.Chamber}

namespace Harp
variable [RootGeometry.{0}] (p : Harp C)

theorem generates_real (S : LieSubalgebra ℝ (LieAlg G))
    (h : ∀ x : T.h, x.val ∈ S)
    (r : ∀ a, (p.e a).re ∈ S) (i : ∀ a, (p.e a).im ∈ S) : S = ⊤ := by
  let D : LieSubalgebra ℂ (Alg G) := {
    carrier := {v | v.re ∈ S ∧ v.im ∈ S}
    zero_mem' := ⟨S.zero_mem,S.zero_mem⟩
    add_mem' := fun x y => ⟨add_mem x.1 y.1,add_mem x.2 y.2⟩
    smul_mem' := fun c _ x =>
      ⟨sub_mem (S.smul_mem _ x.1) (S.smul_mem _ x.2),
       add_mem (S.smul_mem _ x.2) (S.smul_mem _ x.1)⟩
    lie_mem' := fun x y =>
      ⟨sub_mem (S.lie_mem x.1 y.1) (S.lie_mem x.2 y.2),
       add_mem (S.lie_mem x.1 y.2) (S.lie_mem x.2 y.1)⟩
  }
  have top : D = ⊤ := by
    refine p.generates D ?_ (fun a => ⟨r a,i a⟩) ?_
    · intro x
      rw [p.h_eq]
      exact D.smul_mem _ ⟨h x,S.zero_mem⟩
    · intro a
      rw [p.f_eq]
      exact D.neg_mem ⟨r a,neg_mem (i a)⟩
  refine top_unique fun x _ => ?_
  have : incl x ∈ D := by rw [top]; trivial
  exact this.1

open LieAlg

theorem generates_group [ConnectedSpace G]
    (S : Subgroup G) (c : IsClosed (S : Set G))
    (h : ∀ x : T.h, exp x.val ∈ S)
    (r : ∀ a (t : ℝ), exp (t • (p.e a).re) ∈ S)
    (i : ∀ a (t : ℝ), exp (t • (p.e a).im) ∈ S) :
    S = ⊤ := by
  have eq := p.generates_real (tangent S)
    (fun x => mem_tangent_iff.mpr fun t => h (t • x))
    (fun a => mem_tangent_iff.mpr (r a))
    (fun a => mem_tangent_iff.mpr (i a))
  apply top_unique
  rw [← generated_exp_eq_top]
  exact S.closure_le.mpr (Set.range_subset_iff.mpr fun x => exp_mem (by rw [eq]; trivial))

end Harp
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

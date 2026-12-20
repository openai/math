module

public import OAI.NumberTheory.BSD.AG.Widths.Restrict

/-!
# Adjoint substitution of a renaming
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

set_option maxSynthPendingDepth 4

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}
variable {i j k : Axis}

variable {f : Axis → Axis}

lemma star_graphW (h : Set.InjOn f J) :
    star (graphW J f) = graphW (J.image f) (Function.invFunOn f J) := by
  ext1 i j
  rw [star_apply, graph_apply, graph_apply]
  by_cases hi : i ∈ J.image f
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    rw [h.leftInvOn_invFunOn hk]
    by_cases e : j = k
    · subst j
      rw [ite_eq_left ⟨hk, rfl⟩, ite_eq_left ⟨Finset.mem_image_of_mem f hk, rfl⟩, star_one]
    · rw [ite_eq_right (fun z => e (h z.1 hk z.2)), ite_eq_right (fun z => e z.2.symm), star_zero]
  · rw [ite_eq_right (fun z => hi (Finset.mem_image.mpr ⟨j, z⟩)), ite_eq_right (fun z => hi z.1), star_zero]

namespace Renames

lemma star_graph (h : Renames J f) :
    star (graphW J f) = graphW (J.image f) (Function.invFunOn f J) :=
  star_graphW h.inj

lemma graph_mul_star (h : Renames J f) :
    graphW J f * star (graphW J f) = projW J :=
  graph_mul_adj_self h.inj

lemma star_mul_graph (h : Renames J f) :
    star (graphW J f) * graphW J f = projW (J.image f) := by
  simpa only [← h.star_graph, star_star] using h.inv.graph_mul_star

lemma star_goodSubst (h : Renames J f) : GoodSubst (star (graphW J f)) :=
  h.star_graph.symm ▸ h.inv.goodSubst

lemma star_realSubst (h : Renames J f) : RealSubst (star (graphW J f)) :=
  h.star_goodSubst.toRealSubst

lemma star_agSubst (h : Renames J f) : AGSubst t t (star (graphW J f)) :=
  h.star_graph.symm ▸ h.inv.agSubst

lemma star_pullOK (h : Renames J f) : PullOK s t (star (graphW J f)) W :=
  h.star_graph.symm ▸ h.inv.pullOK

end Renames
end OAI.NumberTheory.BSD

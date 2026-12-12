import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import OAI.RepresentationTheory.Graded.AlgebraGenerators

/-!
Ordered monomials in a basis of generators form a basis of the exterior algebra.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts.ExteriorWords
open OAI.RepresentationTheory.Graded Module ExteriorAlgebra

variable {V A I : Type} [AddCommGroup V] [Module ℂ V] [Ring A] [_root_.Algebra ℂ A] [LinearOrder I]
  {α : V →ₗ[ℂ] A}

lemma wedge_sort (b : Basis I ℂ V) (s : Finset I) :
    b.ExteriorAlgebra s = (s.sort.map fun i => (ι ℂ) (b i)).prod := by
  rw [basis_apply_ofCard b (show s.card = s.card from rfl), ιMulti_family, ιMulti_apply,
    List.ofFn_eq_map, ← s.listMap_orderEmbOfFin_finRange rfl, List.map_map]; rfl

def equiv (h : FreeFormAlgebra True α) : ExteriorAlgebra ℂ V ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom ((exteriorFreeFormAlgebra V).lift α h.sq)
    (h.lift _ (exteriorFreeFormAlgebra V).sq)
    (by apply h.gen.ext; simp)
    (by apply (exteriorFreeFormAlgebra V).gen.ext; simp)

lemma equiv_ι (h : FreeFormAlgebra True α) (v : V) :
    equiv h (ι ℂ v) = α v := (exteriorFreeFormAlgebra V).lift_apply α _ v

def wedges (h : FreeFormAlgebra True α) (b : Basis I ℂ V) : Basis (Finset I) ℂ A :=
  b.ExteriorAlgebra.map (equiv h).toLinearEquiv

variable (h : FreeFormAlgebra True α) (b : Basis I ℂ V)

lemma wedges_sort (s : Finset I) :
    wedges h b s = (s.sort.map fun i => α (b i)).prod := by
  rw [wedges, Basis.map_apply, AlgEquiv.toLinearEquiv_apply, wedge_sort, map_list_prod,
      List.map_map]
  simp [Function.comp_def, equiv_ι]

lemma wedges_empty : wedges h b ∅ = 1 := by simp [wedges_sort]

lemma wedges_insert {i : I} {s : Finset I} (low : ∀ j ∈ s, i < j) :
    wedges h b (insert i s) = α (b i) * wedges h b s := by
  rw [wedges_sort, wedges_sort, Finset.sort_insert _ (fun j hj => (low j hj).le)
    (fun hi => lt_irrefl _ (low i hi)), List.map_cons, List.prod_cons]

end JetCharts.ExteriorWords

end

end OAI.Geometry.ExoticSphere

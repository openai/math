module

public import OAI.NumberTheory.Langlands.FRep.Defs
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Descending density
-/

namespace OAI.NumberTheory.Langlands.FRep

open Module Submodule Set

variable {k l : Type} [Field k] [Field l]

private theorem span_semilinear
    {A B : Type*} [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module l B] {σ : k →+* l} (f : A →ₛₗ[σ] B) {s : Set A}
    (h : finrank k A = finrank l B) (hs : span l (f '' s) = ⊤) :
    span k s = ⊤ := by
  let b := finBasis k (span k s)
  have hb : span l (range fun i => f (b i)) = ⊤ := by
    refine top_unique (hs.ge.trans (span_le.mpr ?_))
    rintro _ ⟨x, hx, rfl⟩
    have hv := congrArg (fun y : span k s => f y) (b.sum_repr ⟨x, subset_span hx⟩)
    simp only [coe_sum, coe_smul_of_tower, map_sum, map_smulₛₗ] at hv
    rw [← hv]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  apply eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  have hh := finrank_range_le_card (R := l) (fun i => f (b i))
  rw [Set.finrank, hb, finrank_top, Fintype.card_fin, ← h] at hh
  exact hh

public section

variable {G I : Type*} [Group G] [Finite I]

theorem span_range_of_baseChange (X : I → FRep k G) [Algebra k l]
    (hs : span l (range fun g i => ((X i).baseChange l).ρ g) = ⊤) :
    span k (range fun g i => (X i).ρ g) = ⊤ := by
  let := Fintype.ofFinite I
  let f : (∀ i, End k (X i)) →ₛₗ[algebraMap k l] (∀ i, End l ((X i).baseChange l)) := {
    toFun := fun x i => LinearMap.baseChangeHom k l _ _ (x i)
    map_add' := fun x y => funext fun i => map_add _ (x i) (y i)
    map_smul' := fun a x => funext fun i =>
      (map_smul _ a (x i)).trans (algebraMap_smul l a (LinearMap.baseChangeHom k l _ _ (x i))).symm
  }
  refine span_semilinear f ?_ ?_
  · have hd (i : I) : finrank l ((X i).baseChange l) = finrank k (X i) := dim_baseChange ..
    simp only [finrank_pi_fintype, Module.End, Module.finrank_linearMap, hd]
  · rw [← range_comp]
    exact hs

theorem span_range_of_map (X : I → FRep k G) (σ : k →+* l)
    (hs : span l (range fun g i => ((X i).map σ).ρ g) = ⊤) :
    span k (range fun g i => (X i).ρ g) = ⊤ :=
  letI := σ.toAlgebra
  span_range_of_baseChange (l := l) X hs

omit [Finite I] in
theorem span_range_of_iso {X Y : I → FRep k G} (h : ∀ i, (X i).Iso (Y i))
    (hs : span k (range fun g i => (X i).ρ g) = ⊤) :
    span k (range fun g i => (Y i).ρ g) = ⊤ := by
  let e (i : I) := Classical.choice (h i)
  let f : (∀ i, End k (X i)) ≃ₗ[k] ∀ i, End k (Y i) :=
    .piCongrRight (fun i => (e i).toLinearEquiv.conj)
  have he : (fun g i => (Y i).ρ g) = f.toLinearMap ∘ fun g i => (X i).ρ g := by
    funext g i
    change (Y i).ρ g = (e i).toLinearEquiv.conj ((X i).ρ g)
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (e i).toLinearEquiv.surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact (LinearMap.congr_fun ((e i).isIntertwining' g) x).symm
  rw [he, range_comp, ← map_span, hs, Submodule.map_top, LinearEquiv.range]

end
end OAI.NumberTheory.Langlands.FRep

module

public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs

import OAI.NumberTheory.Langlands.MultivectorAnnihilator
import OAI.NumberTheory.Langlands.FRep.Det
import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Clearing a dual by the determinant
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

local infix:50 " ≅ " => Iso

variable {k : Type} [Field k] {G : Type*} [Group G] (X : FRep k G)

theorem dual_twist_det (h : 0 < X.dim) : (X.dual.twist X.det).Iso (X.exterior (X.dim - 1)) := by
  let n := X.dim - 1
  have hn : n + 1 = X.dim := Nat.sub_add_cancel h
  calc
    _ ≅ X.dual.tensor (line X.det) := (tensor_line ..).symm
    _ ≅ X.dual.tensor (X.exterior (n + 1)) :=
      .tensor (.refl _) (by rw [hn]; exact X.exterior_dim.symm)
    _ ≅ X.linHom (X.exterior (n + 1)) := dual_tensor_hom ..
    _ ≅ X.exterior n := by
      symm
      refine Embeds.iso_of_dim ?_ ?_
      · refine ⟨Hom.mk' _ _ (exteriorPower.wedge k n).flip ?_, ?_⟩
        · intro g x
          apply LinearMap.ext
          intro v
          have hnat := LinearMap.congr_fun
            (exteriorPower.map_comp_wedge k n (X.ρ g) (X.ρ g⁻¹ v)) x
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at hnat
          exact hnat.symm
        · apply (injective_iff_map_eq_zero _).mpr
          intro x hx
          by_contra hne
          have := (exteriorPower.finrank_mem_of_wedge_eq_zero x hne ⊤
            fun v _ => LinearMap.congr_fun hx v).1
          rw [finrank_top] at this
          change X.dim ≤ n at this
          omega
      · rw [← (dual_tensor_hom ..).dim, dim_tensor, dim_dual, dim_exterior, dim_exterior, hn,
          Nat.choose_self, mul_one, Nat.choose_symm h, Nat.choose_one_right]

end OAI.NumberTheory.Langlands.FRep

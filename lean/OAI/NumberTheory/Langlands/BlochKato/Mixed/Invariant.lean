module

public import OAI.NumberTheory.Langlands.FRep.Strict
public import OAI.NumberTheory.Langlands.FRep.Invariants
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Invariants of semisimple representations

Invariants preserve surjections and commute with dual. In particular,
after applying invariants, dim(coker f) = dim(ker transpose(f)).
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open Module FRep

variable {k G : Type} [Field k] [Group G] {X Y : FRep k G}

/-- A fixed element in the image has a fixed preimage. -/
public theorem lift_inv (h : X.Semisimple) (f : X.Hom Y) (x : X)
    (hx : f x ∈ Y.ρ.invariants) :
    ∃ y ∈ X.ρ.invariants, f y = f x := by
  obtain ⟨s,hs⟩ := h.exists_rightInverse f.rangeRestrict f.rangeRestrict_surjective
  let z := f.rangeRestrict x
  exact ⟨s z, (s.pushH0 ⟨z, fun g => Subtype.ext (hx g)⟩).prop,
    congrArg Subtype.val (hs z)⟩

private def restrict (X : FRep k G) :
    X.dual.ρ.invariants →ₗ[k] Dual k X.ρ.invariants :=
  X.ρ.invariants.subtype.dualMap ∘ₗ X.dual.ρ.invariants.subtype

private theorem inj (h : X.Semisimple) : Function.Injective (restrict X) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let f : X.Hom 1 := ⟨x.val, fun g => by
    have fix := x.prop g⁻¹
    change Dual.transpose (X.ρ g⁻¹⁻¹) x.val = _ at fix
    rw [inv_inv] at fix
    exact fix⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  obtain ⟨z,hz,e⟩ := lift_inv h f y (fun _ => rfl)
  change f y = 0
  rw [← e]
  exact LinearMap.congr_fun hx ⟨z,hz⟩

private def equiv (h : X.Semisimple) :
    X.dual.ρ.invariants ≃ₗ[k] Dual k X.ρ.invariants :=
  LinearEquiv.ofInjectiveOfFinrankEq _ (inj h) (by
    rw [Subspace.dual_finrank_eq, ← homDim_one, ← homDim_one,
      ← dual_one.homDim (.refl _), homDim_dual, h.homDim_comm semisimple_one])

public theorem transpose_dim (hx : X.Semisimple) (hy : Y.Semisimple) (f : X.Hom Y) :
    finrank k (Y.ρ.invariants ⧸ f.pushH0.range) =
      finrank k ↥(Y.dual.ρ.invariants ⊓ f.toLinearMap.dualMap.ker) := by
  have c : (equiv hx).toLinearMap ∘ₗ f.dualMap.pushH0 =
      f.pushH0.dualMap ∘ₗ (equiv hy).toLinearMap :=
    LinearMap.ext fun l => LinearMap.ext fun x => rfl
  have h := f.dualMap.pushH0.finrank_range_add_finrank_ker
  rw [← (equiv hx).finrank_map_eq, ← LinearMap.range_comp, c,
    LinearMap.range_comp_of_range_eq_top _ (equiv hy).range,
    LinearMap.finrank_range_dualMap_eq_finrank_range,
    (equiv hy).finrank_eq, Subspace.dual_finrank_eq] at h
  unfold Hom.pushH0 at h
  erw [LinearMap.ker_restrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  apply Nat.add_left_cancel (n := finrank k f.pushH0.range)
  rw [add_comm, f.pushH0.range.finrank_quotient_add_finrank]
  exact h.symm

end OAI.NumberTheory.Langlands.BlochKato.Mixed

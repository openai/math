module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BSD

def HasPoints (E : Type) [AddCommGroup E] (n : ℕ) : Prop :=
  ∃ P : Fin n → E, ∀ v : Fin n → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0

namespace HasPoints

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {m n : ℕ}

theorem iff_independent :
    HasPoints E n ↔ ∃ P : Fin n → E, LinearIndependent ℤ P := by
  constructor
  · rintro ⟨P, h⟩
    refine ⟨P, Fintype.linearIndependent_iff.mpr ?_⟩
    intro v h0 i
    rw [h v (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, by rw [one_smul, h0]⟩)]
    rfl
  · rintro ⟨P, h⟩
    refine ⟨P, fun v hfin => ?_⟩
    obtain ⟨k, hk, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    have h0 : ∑ i, ((k : ℤ) * v i) • P i = 0 := by
      simpa only [mul_smul, natCast_zsmul, ← Finset.smul_sum] using hz
    funext i
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp h _ h0 i)).resolve_left
      (by exact_mod_cast hk.ne')

theorem of_no_relation (P : Fin n → E)
    (h : ∀ v : Fin n → ℤ, ∑ i, v i • P i = 0 → v = 0) : HasPoints E n :=
  iff_independent.mpr
    ⟨P, Fintype.linearIndependent_iff.mpr fun v h0 i => congrFun (h v h0) i⟩

theorem subgroup {G : AddSubgroup E} (P : Fin n → E) (mem : ∀ i, P i ∈ G)
    (h : ∀ v : Fin n → ℤ, ∑ i, v i • P i = 0 → v = 0) : HasPoints G n := by
  refine of_no_relation (fun i => ⟨P i, mem i⟩) (fun v hv => h v ?_)
  simpa only [map_sum, map_zsmul, map_zero] using! congrArg G.subtype hv

theorem zero (E : Type) [AddCommGroup E] : HasPoints E 0 :=
  iff_independent.mpr ⟨Fin.elim0, linearIndependent_empty_type⟩

theorem mono (h : HasPoints E n) (le : m ≤ n) : HasPoints E m := by
  obtain ⟨P, hp⟩ := iff_independent.mp h
  exact iff_independent.mpr ⟨_, hp.comp _ (Fin.castLE_injective le)⟩

theorem transport (h : HasPoints E n) (e : E ≃+ E') :
    HasPoints E' n := by
  obtain ⟨P, hp⟩ := iff_independent.mp h
  let f : E ≃ₗ[ℤ] E' := e.toIntLinearEquiv
  exact iff_independent.mpr ⟨_, hp.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)⟩

theorem le_rank (h : HasPoints E n) : (n : Cardinal) ≤ Module.rank ℤ E :=
  Module.le_rank_iff.mpr (iff_independent.mp h)

end HasPoints

end OAI.NumberTheory.BSD

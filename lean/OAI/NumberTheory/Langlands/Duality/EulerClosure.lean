module

public import OAI.NumberTheory.Langlands.Duality.GlobalEuler.GlobalAPI
import OAI.NumberTheory.Langlands.Duality.Decomposition
import OAI.NumberTheory.Langlands.SUnit

/-! Closing the global Euler formula input. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open Module

private theorem rk (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    finrank ℤ (A × ℤ) = finrank ℤ A + 1 := by
  rw [← (LinearMap.fst ℤ A ℤ).ker.finrank_quotient_add_finrank,
    (LinearMap.quotKerEquivOfSurjective _ Prod.fst_surjective).finrank_eq,
    ← LinearMap.range_inr, LinearMap.finrank_range_of_inj LinearMap.inr_injective, finrank_self]

private theorem lattice : UnitLattice := by
  intro L _ _ T ft h
  let := ft.fintype
  have : Nonempty T := ⟨⟨_, h (Classical.ofNonempty)⟩⟩
  have card : 0 < Fintype.card T := Fintype.card_pos
  have := sUnits.finite h
  let i : Additive (sUnits T) × ℤ →+ (T → ℝ) := {
    toFun z := sUnits.log T z.1 + z.2 • 1
    map_zero' := by simp
    map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
  }
  refine ⟨this, ?_, i, ?_, ?_⟩
  · rw [rk, sUnits.finrank h, Nat.card_eq_fintype_card, Nat.sub_add_cancel card]
  · let S := Submodule.span ℝ (Set.range i)
    have one : (1 : T → ℝ) ∈ S := Submodule.subset_span ⟨(0,1), by simp [i]⟩
    have ker : (sUnits.sumLinear T).ker ≤ S := by
      rw [← sUnits.span_log h]
      apply Submodule.span_mono
      rintro _ ⟨x,rfl⟩
      exact ⟨(x,0), by simp [i]⟩
    apply top_unique
    intro x _
    have hne : sUnits.sumLinear T 1 ≠ 0 := by
      simpa [sUnits.sumLinear_apply] using card.ne'
    let c := sUnits.sumLinear T x / sUnits.sumLinear T 1
    have hm : x - c • 1 ∈ S := by
      apply ker
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]
    exact sub_add_cancel x (c • 1) ▸ S.add_mem hm (S.smul_mem c one)
  · intro e x y hxy n w v hw
    exact congrArg (· + _) (sUnits.log_map_equiv e (Units.ext hxy) hw)

public theorem globalEuler : GlobalEuler := globalEuler_of lattice decomposition

end OAI.NumberTheory.Langlands.Duality

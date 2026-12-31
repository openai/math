module

public import OAI.NumberTheory.Langlands.Param.ArchWeights
public import OAI.NumberTheory.Langlands.UnitaryDefs
import OAI.NumberTheory.Langlands.Param.TimeUnitary

/-!
# Unitarity by archimedean weights
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArchBlock HasTime LocalWeil

theorem ArchBlock.norm_weightChar (a) (z : ℂˣ) :
    ‖weightChar a z‖ = Real.exp (a.2.re * (2 * Real.log ‖(z : ℂ)‖)) := by
  simp [weightChar, Complex.norm_exp]

namespace Param

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] (P : Param (LocalWeil K)) (σ : K →+* ℂ)

@[simp] theorem time_complexIn (z : ℂˣ) :
    time (complexIn σ z) = 2 * Real.log ‖(z : ℂ)‖ := by
  unfold complexIn
  split <;> simp

theorem unitary_iff_weights : P.Unitary ↔ ∀ a ∈ P.weights σ, a.2.re = 0 := by
  let z := Units.mk0 (2 : ℂ) (by norm_num)
  have ht : 2 * Real.log ‖(z : ℂ)‖ ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.log_pos (by norm_num [z])).ne'
  rw [P.unitary_iff (complexIn σ z) (by rwa [time_complexIn]), roots_complexIn]
  have hiff (a) : ‖weightChar a z‖ = 1 ↔ a.2.re = 0 := by
    rw [norm_weightChar, Real.exp_eq_one_iff, mul_eq_zero, or_iff_left ht]
  constructor
  · exact fun h a ha => (hiff a).mp (h _ (Multiset.mem_map.mpr ⟨_, ha, rfl⟩))
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    exact (hiff a).mpr (h a ha)

theorem unitary_iff_archBlocks : P.Unitary ↔ ∀ b ∈ P.archBlocks, b.Unitary := by
  rw [unitary_iff_weights P (archEmb K), weights_archEmb]
  constructor
  · intro h b hb
    obtain ⟨a, ha⟩ := weights_nonempty b
    unfold ArchBlock.Unitary
    rw [← snd_of_mem_weights b ha]
    exact h a (Multiset.mem_bind.mpr ⟨_, hb, ha⟩)
  · intro h a ha
    obtain ⟨b, hb, ha⟩ := Multiset.mem_bind.mp ha
    rw [snd_of_mem_weights b ha]
    exact h b hb

theorem Unitary.of_mem_archBlocks {P : Param (LocalWeil K)} (h : P.Unitary)
    {b} (hb : b ∈ P.archBlocks) : b.Unitary :=
  P.unitary_iff_archBlocks.mp h b hb

end Param

theorem ArchBlock.unitary_param {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    {b : ArchBlock} (hd : b.degree = absDegree K) :
    (b.param K).Unitary ↔ b.Unitary := by
  simp [Param.unitary_iff_archBlocks, Param.archBlocks_param hd]

end OAI.NumberTheory.Langlands

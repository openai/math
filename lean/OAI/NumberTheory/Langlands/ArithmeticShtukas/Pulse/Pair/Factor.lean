module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Ballot
public import OAI.NumberTheory.Langlands.Digit.DepthRing
import OAI.NumberTheory.Langlands.LatticeModifications.MatrixLocal

/-! Factor a reading through a sufficiently fine digit label. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open LatticeModifications Period Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField}
  {L : Lines ι E} {i : ι}

open Digit Fr
variable {Λ : Period ι} {p : Nat.Primes}
local notation "Q" => ℚ_[p.val]
local notation "Ω" => Cp p.val
local notation "g" => Λ.fin p.val

open Topology

private lemma tiny {s : Set (ι → Q)} (h : s ∈ 𝓝 0) :
    ∃ b : GL ι Q, ∀ x ∈ lat b, x ∈ s := by
  obtain ⟨ε, hp, hs⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨z, hz, hlt⟩ := NormedField.exists_norm_lt (α := Q) hp
  let b : GL ι Q := gdiag (fun _ => Units.mk0 z (norm_pos_iff.mp hz))
  refine ⟨b, fun x hx => hs ?_⟩
  obtain ⟨x, rfl⟩ := (lin b).surjective x
  rw [mem_lat, LinearEquiv.symm_apply_apply] at hx
  have e : lin b x = z • x := by ext; simp [lin_apply, b, val_gdiag]
  rw [Metric.mem_ball, dist_zero_right, e, norm_smul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hz.le hx) hlt

lemma Scale.factor (s : Scale Λ.rat L i) (κ : s.F →+* Ω) (u : ℝ) (b₀ : GL ι Q) :
    ∃ b, lat b ≤ lat b₀ ∧ ∃ d : Rel g b →+ DepthRing p u,
      ∀ x, d (digit g b x) = depthMk p u (s.signal κ x) := by
  have e : {x | ‖s.wave κ x‖ < Real.exp (-u)} ∈ 𝓝 0 :=
    (isOpen_lt (s.wave κ).continuous_of_finiteDimensional.norm continuous_const).mem_nhds
      (by simp [Real.exp_pos])
  obtain ⟨b, h⟩ := tiny (Filter.inter_mem e ((isOpen_lat b₀).mem_nhds (zero_mem _)))
  refine ⟨b, fun x hx => (h x hx).2, ?_⟩
  let f := (depthMk p u).toAddMonoidHom.comp (s.signal κ)
  let k := ((lat b).comap (lat g).subtype).toAddSubgroup
  have le : k ≤ f.ker := by
    intro x hx
    change depthMk p u (s.signal κ x) = 0
    rw [depthMk_eq_zero]
    exact le_of_lt (h x hx).1
  exact ⟨QuotientAddGroup.lift k f le, fun _ => rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

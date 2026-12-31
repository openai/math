module

public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Cardinal indices

A scale for saturation is a strong limit cardinal of cofinality exceeding
the continuum (as in Definition `amb:ec`). We also provide some elementary
facts about the ordinal index type of a cardinal.
-/

@[expose] public section

noncomputable section

open Set Function Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation

abbrev Idx (κ : Cardinal.{0}) := κ.ord.ToType

theorem mk_idx (κ : Cardinal.{0}) : #(Idx κ) = κ := by simp [Idx]

variable {κ : Cardinal.{0}}

/-- Boundedness criterion via cofinality. -/
theorem idx_bound {α : Type} (h : #α < κ.ord.cof) (f : α → Idx κ) :
    ∃ b, ∀ a, f a < b := by
  by_contra! hn
  have hcf : IsCofinal (range f) := fun b => by
    obtain ⟨a, ha⟩ := hn b
    exact ⟨f a, mem_range_self a, ha⟩
  rw [← Ordinal.cof_toType] at h
  exact h.not_ge ((Order.cof_le hcf).trans mk_range_le)

theorem idx_cofinal (κ : Cardinal.{0}) :
    ∃ f : Idx κ.ord.cof → Idx κ, ∀ b, ∃ j, b ≤ f j := by
  obtain ⟨s, hs, hsz⟩ := Order.exists_cof_eq (Idx κ)
  have he : #(Idx κ.ord.cof) = #s := by
    rw [hsz, mk_idx, Ordinal.cof_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  refine ⟨fun j => e j, fun b => ?_⟩
  obtain ⟨i, hi, h⟩ := hs b
  exact ⟨e.symm ⟨i, hi⟩, by simpa⟩

/-- Parameters for the EC construction. -/
structure Scale where
  val : Cardinal.{0}
  strong : val.IsStrongLimit
  high : 𝔠 < val.ord.cof

namespace Scale

variable (s : Scale)

abbrev I := Idx s.val
abbrev J := Idx s.val.ord.cof

theorem continuum_lt : 𝔠 < s.val :=
  s.high.trans_le (by simpa using s.val.ord.cof_le_card)

theorem inf : ℵ₀ ≤ s.val := aleph0_lt_continuum.le.trans s.continuum_lt.le

theorem neI : Nonempty s.I := by
  have : 0 < #(Idx s.val) := by rw [mk_idx]; exact aleph0_pos.trans_le s.inf
  exact mk_ne_zero_iff.mp this.ne'

theorem gt (i : s.I) : ∃ j, i < j := by
  have : #Unit < s.val.ord.cof := lt_of_le_of_lt (by simp) (aleph0_lt_continuum.trans s.high)
  obtain ⟨j, hj⟩ := idx_bound this (fun _ => i)
  exact ⟨j, hj ()⟩

end Scale
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation

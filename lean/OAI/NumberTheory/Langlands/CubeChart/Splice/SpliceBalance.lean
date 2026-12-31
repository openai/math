module

public import OAI.NumberTheory.Langlands.CubeChart.Splice

/-!
# Balancing leftovers
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.CubeChart.Splice

open Finset MeasureTheory Topology Filter
open scoped Finset Classical Pointwise


variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

private theorem distribute (α : Type) [Fintype α] (hn : 0 < n) :
    ∃ c : α → Fin n, ∀ v,
      (#{x | c x = v} : ℝ) ≤ (Fintype.card α : ℝ) / n + (if n = 1 then 0 else 1) := by
  let m := Fintype.card α
  let k := (m + (n-1)) / n
  have lo : m ≤ k * n := by
    have := Nat.mod_add_div (m + (n-1)) n
    have := Nat.mod_lt (m + (n-1)) hn
    rw [mul_comm]
    unfold k
    omega
  obtain ⟨e⟩ : Nonempty (α ↪ Fin k × Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  refine ⟨fun x => (e x).2, fun v => ?_⟩
  have h : #{x | (e x).2 = v} ≤ k := by
    apply le_trans _ (show #(univ : Finset (Fin k)) ≤ k by simp)
    apply card_le_card_of_injOn (fun x => (e x).1) (by simp [Set.MapsTo])
    exact fun _ hx _ hy eq => e.injective <| Prod.ext eq
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  refine (Nat.cast_le.mpr h).trans ?_
  have hi : k * n ≤ m + (n-1) := Nat.div_mul_le_self ..
  have hir : (k : ℝ) * n ≤ (m : ℝ) + (n - 1 : ℝ) := by
    simpa [Nat.cast_sub (show 1 ≤ n from hn)] using (Nat.cast_le (α := ℝ)).mpr hi
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : (0:ℝ)<n)]
  split
  · rename_i he
    have hr : (n : ℝ) = 1 := by simp [he]
    linarith
  · linarith

public theorem balance (hn : 0 < n) (g : α → Fin n) (f : α ↪ β) :
    ∃ h : β → Fin n, (∀ x, h (f x) = g x) ∧
      ∀ v, |(#{y | h y = v} : ℝ) - #{x | g x = v}| ≤
        ((Fintype.card β : ℝ) - Fintype.card α) / n + (if n = 1 then 0 else 1) := by
  let γ := {y : β // y ∉ Set.range f}
  let e : α ⊕ γ ≃ β :=
    ((Equiv.ofInjective f f.injective).sumCongr (.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range f))
  obtain ⟨c,hc⟩ := distribute γ hn
  let h := Sum.elim g c ∘ e.symm
  refine ⟨h, ?_, ?_⟩
  · intro x
    change h (e (.inl x)) = _
    simp [h]
  intro v
  have eq := (e.sum_comp (fun y => if h y = v then (1:ℝ) else 0)).symm
  rw [Fintype.sum_sum_type,sum_boole] at eq
  simp only [h, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    sum_boole] at eq
  change (#{y | h y = v} : ℝ) = _ at eq
  rw [eq, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _),
    ← Fintype.card_congr e, Fintype.card_sum, Nat.cast_add, add_sub_cancel_left]
  exact hc v

end OAI.NumberTheory.Langlands.CubeChart.Splice

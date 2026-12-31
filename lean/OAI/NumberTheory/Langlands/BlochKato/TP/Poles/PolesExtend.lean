module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.ScriptPoles

/-!
# Volume of a plug extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Poles

variable {α β P : Type} [Finite α] [Finite β] [AddCommGroup P] [Lattice P]
  [Module ℝ P] [Poles P]

theorem vol_const_H : vol (fun _ : α => H P) = 1 := by
  cases nonempty_fintype α
  simp [vol_eq_prod]

theorem vol_extend (i : α ↪ β) (p : α → P) (q : β → P) :
    vol (Function.extend i p q) =
      vol p * vol (fun k : {k // k ∉ Set.range i} => q k) := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  simp only [vol_eq_prod]
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range i)]
  apply congrArg₂
  · symm
    let e : α ≃ {k // k ∈ Set.range i} := Equiv.ofInjective i i.injective
    let := Subtype.fintype (· ∈ Set.range i)
    apply Fintype.prod_equiv e
    intro k
    change _ = max (width (Function.extend i p q (i k))) 0
    rw [i.injective.extend_apply]
  · exact Finset.prod_congr rfl fun k _ => by rw [Function.extend_apply' _ _ _ k.2]

theorem vol_extend_H (i : α ↪ β) (q : β → P) :
    vol (Function.extend i (fun _ => H P) q) =
      vol (fun k : {k // k ∉ Set.range i} => q k) := by
  rw [vol_extend, vol_const_H, one_mul]

end OAI.NumberTheory.Langlands.BlochKato.TP.Poles

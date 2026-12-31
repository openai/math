module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

/-!
# Panel facts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

variable {F : Type} [Field F] [NumberField F] (g : Config F)

theorem panels : Nonempty g.clock.Panel :=
  ⟨.inl (.inr ⟨0,g.N_pos⟩)⟩

theorem dim_pos (i : g.clock.Panel) : 0 < g.clock.dim i := by
  cases i with
  | inr j => exact Fin.elim0 j
  | inl _ =>
      change 0 < g.n - 1
      have := g.hn
      omega

theorem total_dim_pos : 0 < g.clock.totalDim := by
  have := panels g
  exact Finset.sum_pos (fun i _ => dim_pos g i) Finset.univ_nonempty

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

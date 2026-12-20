module

public import OAI.NumberTheory.RankCircuits.Square.RowPrice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

theorem baskets (K ι κ σ : Type*) [Field K] [NumberField K]
    [Finite ι] [Finite κ] [Finite σ] (r : ℝ) :
    {A : σ → Matrix ι κ K | commonPrice A < r}.Finite := by
  let := Fintype.ofFinite κ
  have s := NumberField.Embeddings.finite_of_norm_le K ℂ (Real.exp r)
  have t := Set.Finite.image2 (· / ·) s s
  refine (Set.Finite.pi' fun _ : σ => Set.Finite.pi' fun _ : ι =>
    Set.Finite.pi' fun _ : κ => t).subset ?_
  intro A h j i a
  obtain ⟨d,b⟩ := commonPrice_exists (F := A) h
  refine ⟨(d • A j : Matrix ι κ K) i a, ⟨(b j).integral _ _, ?_⟩,
    d, ⟨(b j).whole, ?_⟩, mul_div_cancel_left₀ _ (b j).ne⟩
  · intro v
    exact (Finset.single_le_sum (f := fun x => ‖v ((d • A j) i x)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans
        ((le_rowHt _ v i).trans (Real.exp_le_exp.mpr (b j).row))
  · exact fun v => (le_house v d).trans (Real.exp_le_exp.mpr (b j).house)

end OAI.NumberTheory.EllipticRank.Casting

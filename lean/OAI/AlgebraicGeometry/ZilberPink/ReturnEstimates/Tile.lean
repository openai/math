module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Complexity
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Tile
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.EquationSize
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Output for tiles
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Set AG OAI.NumberTheory.Transcendence

theorem cheap_of_size {ι : Type} {p : MvPolynomial ι ℤ} {n m : ℕ}
    (hp : Arith.IntMvSize n n p) (hle : 3^n ≤ m) :
    Tile.Cheap m p := by
  have h : Real.exp n ≤ m := by
    refine le_trans ?_ (Nat.cast_le.mpr hle)
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    push_cast
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  refine ⟨Nat.cast_le.mp (hp.1.trans (le_trans ?_ h)), fun i => ?_⟩
  · exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  · apply (Nat.cast_le (α := ℝ)).mp
    simpa [Int.norm_eq_abs] using (hp.2 i).trans h

theorem intOutput {T : Tile} {r} {J} {Z : Set (T.Ext r J)} (h : Z ⊆ T.space r J)
    (hc : ZC Z) (hi : ZI Z) (hd : Defined Z)
    {m} (hle : 3 ^ complexity Z ≤ m) : T.IntOutput m Z := by
  obtain ⟨p,⟨x,hx,rfl⟩,hs⟩ := exists_represents hc hi hd
  have eq : p.zeros = Tile.zeros (range p.raw) := by
    simp only [Root.zeros,Tile.zeros,forall_mem_range]
  have comp := p.comp_zeros hx
  refine ⟨T.space r J ∩ p.zeros, ⟨range p.raw,?_,by rw [eq]⟩,
    comp.restrict (subset_inter h comp.subset) inter_subset_right⟩
  exact forall_mem_range.mpr fun i => cheap_of_size (hs.raw i) hle

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Bridge

/-! Uniform bound at a fixed lattice; constructing the short pieces. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open LatticeModifications Period Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField}
  {K : AddSubgroup (ι → ℚ)} {L : Lines ι E}

open ArithmeticIntersections Meters Real

open EN Digit

variable {B : Base} {N : Sky finiteKit B.R} {T : PlaceTower} {w : ℝ}
    {M : Sky.Screen B N (Physical.script T)}

private lemma bound (s : ∀ i, Scale K L i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (σ : (s i).F →+* ℂ), ‖σ (s i).c‖ ≤ exp C := by
  let f (p : Σ i, (s i).F →+* ℂ) := ‖p.2 (s p.1).c‖
  obtain ⟨C, h⟩ := (Set.finite_range f).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun i σ =>
    (h (Set.mem_range_self (⟨i, σ⟩ : Σ i, (s i).F →+* ℂ))).trans
      ((le_max_left _ _).trans (le_trans (le_add_of_nonneg_right zero_le_one)
        (add_one_le_exp _)))⟩

lemma pieces [B.Valid] [B.R.GroupingKit] [N.Good] [Narrow] (hp : Patches)
    (h : M.Valid Set.univ Physical.rate w) (hE : ∃ n, E = T.K n) :
    PieceAPI B N E T (fun _ ω => Physical.model (M.eval ω)) w where
  piece {ι} _ _ L K := by
    by_cases hk : ∃ Λ : Period ι, Λ.rat = K
    swap
    · exact ⟨0, fun Λ h => False.elim (hk ⟨Λ, h⟩)⟩
    obtain ⟨s⟩ : Nonempty (∀ i, Scale K L i) := by
      obtain ⟨Λ, rfl⟩ := hk
      exact ⟨fun i => (scale T Λ L i).some⟩
    obtain ⟨C, hc, he⟩ := bound s
    refine ⟨w * (C + 100), ?_⟩
    rintro Λ rfl A z hz k hk' i l u hpos hsmall
    let W : Band := ⟨l, u, hpos, hsmall⟩
    refine ⟨M.shot ((s i).read hz W), ?_, ?_, broadcast h hE (s i) hz W (hp T _ _)⟩
    · exact (norm h _).trans (congrArg (w * ·) ((s i).width hz W))
    · obtain ⟨d, hd, b⟩ := (s i).budget hz W (he i) hc hk'
      refine (h.height _ d hd).trans (EReal.coe_le_coe_iff.mpr
        ((mul_le_mul_of_nonneg_left b h.pos.le).trans ?_))
      dsimp [W]
      exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

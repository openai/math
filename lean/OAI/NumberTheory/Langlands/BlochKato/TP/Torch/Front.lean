module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge.Meet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.BlendIff
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Triangle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge.Match.Fee

/-!
# Literal scene front end

Imports the API, core transfer laws and tests, affine and triangle
principles for matches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

variable {L ι : Type*} [CompleteLattice L] [Ranked L] [Finite ι]

/-- Handy after affine transfer: allow output pieces to be approximated
arbitrarily well from above. -/
lemma fan_fit {x : L} (y : ι → L)
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : ι → L, x ≤ (⨆ i, z i) ∧ ∀ i, gap (z i) (y i) ≤ ε) :
    x ≤ ⨆ i, y i := by
  classical
  let := Fintype.ofFinite ι
  apply gap_nonpos.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (Fintype.card ι + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨z,hz,hg⟩ := h δ hδ
  have hi (s : Finset ι) : gap (s.sup z) (s.sup y) ≤ s.card * δ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.cast_add,
        Nat.cast_one]
      linarith [hg i, gap_sup_add_gap_inf (z i) (s.sup z) (y i) (s.sup y),
        gap_nonneg (z i ⊓ s.sup z) (y i ⊓ s.sup y)]
  specialize hi Finset.univ
  simp only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_true, Finset.card_univ] at hi
  refine (gap_mono_left hz _).trans (hi.trans ?_)
  have eq : δ * (Fintype.card ι + 1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch

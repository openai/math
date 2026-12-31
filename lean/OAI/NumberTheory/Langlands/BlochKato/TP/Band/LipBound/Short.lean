module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Lip

/-!
# Sandwich a profile on short bands
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Band.LipBound
variable {U : Type} [AddCommGroup U] [Module ℝ U] [PartialOrder U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {I : Band} {p : ℝ → U} {e : U} {ε : ℝ}

theorem upper (hp : I.LipBound p e) (h : I.span ≤ ε / 2) :
    ∃ d, (∀ r ∈ I.range, p r ≤ d) ∧ (∀ r ∈ I.range, d ≤ p r + ε • e) := by
  refine ⟨p I.lo + (ε / 2) • e, fun r hr => hp.small h hr I.lo_mem, fun r hr => ?_⟩
  refine (add_le_add (hp.small h I.lo_mem hr) le_rfl).trans ?_
  rw [add_assoc, ← add_smul, add_halves]

theorem lower (hp : I.LipBound p e) (h : I.span ≤ ε / 2) :
    ∃ d, (∀ r ∈ I.range, p r + (-ε) • e ≤ d) ∧ (∀ r ∈ I.range, d ≤ p r) := by
  obtain ⟨d, h1, h2⟩ := hp.upper h
  rw [neg_smul]
  exact ⟨d - ε • e, fun r hr => by
    rw [← sub_eq_add_neg]; exact sub_le_sub (h1 _ hr) le_rfl,
    fun r hr => sub_le_iff_le_add.mpr (h2 _ hr)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Band.LipBound

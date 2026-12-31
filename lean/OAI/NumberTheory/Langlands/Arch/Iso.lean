module

public import OAI.NumberTheory.Langlands.Arch.Crude
public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerTransfer
public import OAI.NumberTheory.Langlands.HilbRep.IsIso.Iso

/-!
# Isomorphic representations have the same Whittaker functions
-/

public section

namespace OAI.NumberTheory.Langlands.Arch

open HilbRep

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

section

variable [IsMatrixLie (MGL n K)] {π σ : HilbRep (MGL n K)} (ψ : AddCharacter K)

lemma whittaker_of_iso (h : π.IsIso σ) :
    Whittaker ψ π = Whittaker ψ σ := by
  obtain ⟨e, he⟩ := h
  exact le_antisymm
    (whittaker_of_surj (f := (smoothIso e he).symm) (smoothIso_symm_sρ e he)
      (smoothIso e he).symm.surjective)
    (whittaker_of_surj (f := smoothIso e he) (smoothIso_sρ e he) (smoothIso e he).surjective)

lemma generic_iff_of_iso (h : π.IsIso σ) : Generic π ↔ Generic σ := by
  simp_rw [Generic, ne_eq, ← whittaker_eq_bot_iff, whittaker_of_iso _ h]

end

variable [LocalFld K] [IsArch K] {π σ : HilbRep (MGL n K)}

lemma WhDecay.iso {b : ℝ} (h : WhDecay b π) (hi : π.IsIso σ) : WhDecay b σ := by
  intro ψ hψ
  rw [← whittaker_of_iso ψ hi]
  exact h ψ hψ

end OAI.NumberTheory.Langlands.Arch

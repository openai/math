module

public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.HilbRep.SmoothTo

/-!
# Inducing a map on smooth vectors

Existence by Frobenius reciprocity. Preservation of dense quotients
is a separate properties interface.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

namespace IndSpec

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] [IsMatrixLie G] [IsMatrixLie M]
  (s : IndSpec G P M) [s.Sound] {τ τ' : HilbRep M}

/-- Induce a smooth intertwiner. -/
lemma exists_map (T : τ.Smooth →L[ℂ] τ'.Smooth)
    (h : ∀ m v, T (τ.sρ m v) = τ'.sρ m (T v)) :
    ∃ S : (s.ind τ).Smooth →L[ℂ] (s.ind τ').Smooth,
      (∀ g v, S ((s.ind τ).sρ g v) = (s.ind τ').sρ g (S v)) ∧
      ∀ v, s.eval τ' (S v) = T (s.eval τ v) := by
  obtain ⟨S, h₁, h₂⟩ := s.frobenius τ' (s.ind τ) (τ'.sVal.comp (T.comp (s.eval τ))) (by
    intro p v
    change (T (s.eval τ _)).val = _
    rw [eval_emb, map_smul, h]
    rfl)
  exact ⟨S, h₁, fun v => HilbRep.Smooth.ext (h₂ v)⟩

end IndSpec

/-- Preservation of the smooth dense quotient relation. -/
class HasArchMap : Prop where
  lowerInd_smoothTo {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    {τ τ' : HilbRep (∀ i, MGL (s.size i) K)} (h : τ.SmoothTo τ') :
    (s.lowerInd τ).SmoothTo (s.lowerInd τ')

namespace Blocks

export HasArchMap (lowerInd_smoothTo)

end Blocks

end OAI.NumberTheory.Langlands

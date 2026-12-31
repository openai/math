module

public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.DG.Left.FF
import OAI.NumberTheory.Langlands.DG.Left.Pivot
import OAI.NumberTheory.Langlands.DG.Pad

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open _root_.OAI.NumberTheory.Langlands.DG.Left

theorem moritaLawProof : MoritaLaw where
  morita := morita_ff
  envelope K := by
    obtain ⟨L,f,r⟩ := row_exists K
    obtain ⟨H,G,m,g,q,rfl⟩ := Pad.small f
    exact ⟨H,m,g,criterion (r.repPull q) (builds_generates _ g)⟩

end OAI.NumberTheory.Langlands.DG

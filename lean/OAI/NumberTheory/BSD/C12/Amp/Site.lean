module

public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.C12.Amp.VB

public section

namespace OAI.NumberTheory.BSD.AG.Line.Setup

variable {X : Space} {P I : Type} {S : Setup X P}

theorem IsSite.hasLines {L : I → Line X} (h : S.IsSite L) :
    X.HasLines := by
  intro V
  obtain ⟨i,⟨n,f,hf⟩⟩ := h.embed V
  exact ⟨L i, n, f, hf⟩

theorem Good.hasLines (h : S.Good) : X.HasLines := by
  let L : List P → Line X := fun l => (l.map S.d).sum
  have hs : S.Stable L := {
    nonempty := ⟨[]⟩
    add l p := ⟨p::l, by change Nonempty (Iso _ (S.d p + L l)); rw [add_comm]; exact ⟨.refl _⟩⟩ }
  exact (h L hs).hasLines

end OAI.NumberTheory.BSD.AG.Line.Setup

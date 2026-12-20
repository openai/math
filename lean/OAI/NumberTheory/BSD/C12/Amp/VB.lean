module

public import OAI.NumberTheory.BSD.AG.VB.More

/-! # HasLines -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

/-- Cofinal embeddings into powers of lines. Automatic if the space has
any line site (`Line.Setup.IsSite.hasLines`, see Amp.Site). -/
def Space.HasLines (X : Space) : Prop :=
  ∀ V : VB X, ∃ (L : Line X) (n : ℕ) (f : V ⟶ᵥ VB.pi (fun _ : Fin n => L.vb)), f.Inj

end OAI.NumberTheory.BSD.AG

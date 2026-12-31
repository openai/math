module

public import OAI.NumberTheory.Langlands.UFrame.Reindex.Spreads

/-!
# Bijection after adding a fixed factor on the right.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

variable {I M N : Type} {J : M → Type} {U : UFrame I} {X : UFrame M}
    {V : ∀ k, UFrame (J k)} {f : (X.bind V).Reindex U}

lemma spray_bij (Y : UFrame N) (hf : Function.Bijective f) :
    Function.Bijective (f.spreadsSample (fun _ => Y)) := by
  constructor
  · rintro ⟨i, x, n⟩ ⟨j, y, m⟩ e
    have e' : (⟨i, x⟩ : Sigma J) = ⟨j, y⟩ := hf.1 (congrArg Sigma.fst e)
    cases e'
    have e'' : n = m := congrArg (fun z : Sigma (fun _ : I => N) => z.2) e
    cases e''
    rfl
  · rintro ⟨i, n⟩
    obtain ⟨⟨k, j⟩, rfl⟩ := hf.2 i
    exact ⟨⟨k,j,n⟩, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas

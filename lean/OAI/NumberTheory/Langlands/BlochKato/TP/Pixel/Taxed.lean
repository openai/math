module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Tax

/-!
# Pixel: taxed exceptional sets

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

def Taxed (l : LieQuotient K) (S : Finset (Place ℚ)) : Prop :=
  ∀ v : Place ℚ, v ∉ S → ∃ w : FinPlace ℚ, v = w.toPlace ∧ Good l w.p

variable (K) in
structure TaxAPI : Prop where
  exists_taxed (l : LieQuotient K) : ∃ S, Taxed l S

lemma Taxed.mono {l : LieQuotient K} {S T} (h : Taxed l S) (le : S ⊆ T) :
    Taxed l T := fun v hv => h v fun m => hv (le m)

lemma Taxed.good {l : LieQuotient K} {S} (h : Taxed l S) {q : Nat.Primes}
    (hq : (FinPlace.ratEquiv.symm q).toPlace ∉ S) : Good l q := by
  obtain ⟨w,e,g⟩ := h _ hq
  have e' : w = FinPlace.ratEquiv.symm q := Place.finite.inj e.symm
  rw [e'] at g
  simpa using g

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


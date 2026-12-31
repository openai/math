module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

/-!
# Enlarging the exceptional set
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

variable {F : Type} [Field F] [NumberField F]

/-- Enlarge by any finite set. -/
def Config.Data.big {ι : ClosureHom ℚ F} {n b : ℕ} (d : Config.Data ι n b)
    (S : Finset Nat.Primes) : Config.Data ι n b where
  S₀ := d.S₀ ∪ S
  good := fun h => d.good (fun hp => h (Finset.mem_union_left _ hp))
  __ := d

def Config.big (g : Config F) (S : Finset Nat.Primes) : Config F :=
  (g.data.big S).config

/-- Trivial once the exceptional set is large enough (depending on other parameters). -/
def Commonly (P : Config F → Prop) :=
  ∀ g : Config F, ∃ S : Finset Nat.Primes, ∀ S', S ⊆ S' → P (g.big S')

namespace Commonly

variable {P Q : Config F → Prop}

lemma and (h : Commonly P) (h' : Commonly Q) : Commonly (fun g => P g ∧ Q g) := by
  intro g
  obtain ⟨S, h⟩ := h g
  obtain ⟨T, h'⟩ := h' g
  exact ⟨S ∪ T, fun _ hst => ⟨h _ (Finset.union_subset_iff.mp hst).1,
    h' _ (Finset.union_subset_iff.mp hst).2⟩⟩

lemma mono (h : Commonly P) (hpq : ∀ g, P g → Q g) : Commonly Q := by
  intro g
  obtain ⟨S, h⟩ := h g
  exact ⟨S, fun S' hs => hpq _ (h S' hs)⟩

lemma data (h : Commonly P) (he : ConfigsExist)
    (ι : ClosureHom ℚ F) (n b : ℕ) (hn : 2 ≤ n) (hb : 0 < b) :
    ∃ d : Config.Data ι n b, P d.config := by
  obtain ⟨d⟩ := he ι n b hn hb
  obtain ⟨S, h⟩ := h d.config
  exact ⟨d.big S, h S Finset.Subset.rfl⟩

end Commonly
end OAI.NumberTheory.Langlands.ArithmeticShtukas

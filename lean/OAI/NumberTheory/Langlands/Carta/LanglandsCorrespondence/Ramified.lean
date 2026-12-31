module

public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Full
public import OAI.NumberTheory.Langlands.Carta.Stamp.Book

/-!
# Simultaneous correspondence

Concluding page after `Surface` and `Full`. Closure target in `RamifiedClosure`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open NumberField

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

variable {F : Type} [Field F] [NumberField F] (G : Scene F)

def FiniteComparison (v : FinPlace F) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ (π : Global F n) (ρ),
    Matches G.atlas G.frob π ρ →
    ∀ σ, (G.atlas n).Component π v σ →
      ∃ (b : Stamp.Book v.Comp) (c : LocalWeil v.Comp → ℂ),
        b.Issued σ c ∧ WeilTrace G v ρ c

def Certified : Prop :=
  Sound G.toWorld ∧
  (∀ v, FiniteGeometry G v ∧ FiniteComparison G v) ∧
  (∀ v, InfiniteGeometry G v ∧ InfiniteComparison G v)

def Simultaneous : Prop :=
  Stamp.Foundation ∧
  ∃ (D : Ground) (g : ∀ (F : Type) [Field F] [NumberField F], Placed D F),
    ∀ (F : Type) [Field F] [NumberField F],
      Certified (g F).toScene ∧ Embedding (g F) ∧
      ∀ (E : Type) [Field E] [NumberField E] (f : F →+* E),
        Relative (g F) (g E) f

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

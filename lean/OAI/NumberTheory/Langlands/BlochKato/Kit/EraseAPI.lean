module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Flywheel
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Invoice

/-!
# API for mask erasure

Handles warming over finite dials and passing from lower
bounds for step insertion to the exact tests. Only need the reel
stencil (and its coarse regularity).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Kit

open Section

class EraseAPI : Prop where
  result {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
      {C : Reel G} {k : ℕ} {B : Surface (C.G k)}
      {F : Fam B.D} [Scene F] [Gates F] {K : Kit F}
      (h : K.Valid) [Fintype B.Bad] (t : K.Tandem) :
    K.engine.Insertion (C.stencil k) ∧
      ∀ {ℓ : Nat.Primes} {D : ℕ → C.Encoder ℓ} {ρ : ℕ → ℝ} {L : ℝ}
        {i} {V : K.remote.Tank i},
        K.Flywheel D ρ L V → K.engine.Refuels D ρ L V

end Kit
end OAI.NumberTheory.Langlands.BlochKato

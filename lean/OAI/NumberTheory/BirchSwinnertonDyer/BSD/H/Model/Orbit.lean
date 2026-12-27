module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Warm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HUL

/-!
# Ornament input for finite data

Ornaments may depend on active places. For example calibration required
only at those places becomes full calibration after ultralimiting.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open H2 P2 Count _root_.Filter Filter

def Closes {F : Level} (o : Set (FPlace F) → Ornament (places F)) : Prop :=
  ∀ (u : Ultrafilter ℕ) (s : ℕ → Set (FPlace F)) (_hs : ∀ v, ∀ᶠ n in u, v ∈ s n)
    {G : ℕ → Rig} (S : ∀ n, HSystem (places F) (G n)),
    (∀ n, (o (s n)).On (S n)) → (o Set.univ).On (HSystem.ul u S)

/-- Family of finite data sufficient to assemble the simultaneous theorem. -/
def Input : Prop :=
  ∃ t : Tariff, ∀ F : Level,
    ∃ o : Set (FPlace F) → Ornament (places F),
      Approx.Warm (o Set.univ).theory ∧
      (∀ {G : Rig} (S : HSystem (places F) G),
        (o Set.univ).On S → Sync.Markable Set.univ S.toSystem S.h) ∧
      Closes o ∧
      ∀ (σ : Scale) (s : Finset (FPlace F)), s.Nonempty → FD t σ F s (o s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model

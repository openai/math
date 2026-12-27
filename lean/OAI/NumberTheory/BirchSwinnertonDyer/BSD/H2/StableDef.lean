module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MaxDefs

/-!
# Stability under cylindrical extension

We specify exactly the prox and indicator optimization interface used
downstream. The spectator here is **arbitrary**.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT

open CategoryTheory MonoidalCategory

variable {P : Places} {G : Rig}

structure Stable (S : HSystem P G) : Prop where
  /-- The optimizer with a quadratic penalty survives cylindrical extension. -/
  prox_ten {A : G} (B : G) (T : Finset P) (z : ∀ v, (S.loc v).pt A)
    {ι : Type} [Fintype ι] (f : ι → S.gen.pt A) :
    prox (expenses P.weight (S.solar (A ⊗ B)) S.h T
        (fun v => z v ⊗ₛ 0) (fun i => f i ⊗ₛ 0)) =
      prox (expenses P.weight (S.solar A) S.h T z f) ⊗ₛ 0
  /-- Prox thresholds furnish base indicators competing with *every*
  extended indicator, for homogeneous cost with linear volume term. -/
  indicator {A : G} (B : G) (T : Finset P) (z : ∀ v, (S.loc v).pt A)
    {ι : Type} [Fintype ι] (f : ι → S.gen.pt A) (t : ℝ) :
    ∃ y : S.gen.pt A, IsInd y ∧ ∀ x : S.gen.pt (A ⊗ B), IsInd x →
      expenses P.weight (S.solar A) S.h T z f y + ↑(t * vol y : ℝ) ≤
      expenses P.weight (S.solar (A ⊗ B)) S.h T
        (fun v => z v ⊗ₛ 0) (fun i => f i ⊗ₛ 0) x + ↑(t * vol x : ℝ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

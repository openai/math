module

public import OAI.NumberTheory.BSD.C11.B.Starter.Initial
public import OAI.NumberTheory.BSD.C10.Top.Available
public import OAI.NumberTheory.BSD.C11.H.Spect.Script
public import OAI.NumberTheory.BSD.C11.A.Twin.Available
public import OAI.NumberTheory.BSD.C05.Sep.Tests

/-!
# Start: one initial series in arithmetic variation

For positive a. The category/shop and realized slate can change with
the term of the sequence. They retain realization and are based on the
**same story**.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11

class Start : Prop where
  obtain {G : PhaseGroup} {D : Deck G} (story : D.Story) (a : ℕ) (ha : 0 < a)
    (sep : Sep.Admissible story.M) (v : C10.Available story a)
    (β : Set.Ioc (0 : ℝ) 1) (hb : β.val = (a : ℝ)⁻¹) :
    ∃ (I : ℕ → Type) (shop : ∀ n, D.Shop (I n))
      (S : InitialSeries (fun n => (shop n).M)),
      S.Good (fun n => (shop n).kM) a β ∧
      ∀ n, Nonempty ((shop n).Flashback story) ∧
        (S.stage n).slate.toScript.Spect ∧
        Twins.Available (shop n) β (S.stage n).slate

end OAI.NumberTheory.BSD.C11

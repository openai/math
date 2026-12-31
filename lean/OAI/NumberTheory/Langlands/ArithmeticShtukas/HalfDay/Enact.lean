module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

/-! Realizing late dates for every tower -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

namespace HalfDay

/-- A goal about any base and tower. -/
abbrev Goal := (B : Base) → [B.Valid] → (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) → [T.Valid] → Prop

/-- Closure obligation: extend any base and tower to this world. -/
def Ubiquitous : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (g : Config F) [g.ValidBig],
    ∀ P : Goal, (∀ (W : Hanger g) [W.toOlympus.Remarkable], P W.B W.T) →
    ∀ (B : Base) [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid], P B T


/-- If we can populate worlds, a theorem on all large dates implies
the theorem on any external parameters. -/
theorem enact (P : ∀ {F : Type} [Field F] [NumberField F] (_ : Config F), Goal)
    [Wall.Reservoir.wellspring.full.NeBot]
    (haveWorlds : Ubiquitous)
    (h : ∀ᶠ t in season, P t.g t.W.B t.W.T) :
    ∀ {F : Type} [Field F] [NumberField F] (g : Config F) [g.ValidBig],
      ∀ (B : Base) [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid], P g B T := by
  intro F _ _ g _ B _ T _
  refine haveWorlds g (P g) ?_ B T
  intro W _
  obtain ⟨r,hr⟩ := (eventually_iff.mp h).exists
  obtain ⟨_, h⟩ := (hr _ g W).exists
  exact h

end HalfDay
end OAI.NumberTheory.Langlands.ArithmeticShtukas

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Graft
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cargo

/-!
# Broad support at the chosen twist and Lie level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {p : ℕ} [Fact p.Prime] {D J d : Type} [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J]

def Advent (c : Cargo K p D J d) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
    (R' : Rotor K p (D × I)) (W : Wind I)
    (x : Matrix I J ℝ) (π : Matrix J I ℤ_[p]),
    Graft c.R R' x π ∧
    R'.Sound ∧ R'.rate = 1/2 ∧ R'.Awake ∧ R'.Lesser c.q ∧
    (∀ q ∉ c.bad, R'.Unram (Wind.place q)) ∧
    W.Blow (R'.twist c.n) c.q c.bad

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo

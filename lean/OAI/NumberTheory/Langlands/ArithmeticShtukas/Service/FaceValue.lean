module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Direct
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.StarPower
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit

/-!
# Actual unary nominality at a lag terrain
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission Rush

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]
variable [Serre.Available.{0}]

/-- Entry nominality needed from actual services. Only fixed lag,
unary visibility covering the *entire* campaign, with colors
containing a literal star. Pure solo chamber. -/
def Service.FaceValue (g : Config F) {p : Nat.Primes}
    (Q : Service g.setup L p) (D : Depot L) : Prop :=
  ∀ (f : Face) (i : ℕ) (k : g.d.High → ℤ) (X : Col → g.clock.Color) (w : ℝ),
    f.slots = {i} → (∀ a, 0 ≤ k a) →
    (∃ (s : g.clock.Star), ∃ t, s.face i ⊆ f ∧ StarPower.Has X s i t) →
    Terrain.Fits f (g.plainLag Q.scope k X) → 1 ≤ w →
    (Q.film.terminal D f f (g.plainLag Q.scope k X) w).P.Nominal (StarPower.polar X f)

end OAI.NumberTheory.Langlands.ArithmeticShtukas

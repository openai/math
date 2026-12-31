module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Blends

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BenchSurvey
public import OAI.NumberTheory.Langlands.Resonant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Dense

/-!
# Paired restriction (interface)

Recover simultaneously all tests of one survey on one neutral bundle
in the base. Bill identities at every tower level.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

variable {o : OrdFrame} {T : PlaceTower} (M : Machine o T)
    (B : Base) [B.R.Coherent] [B.R.Complete]
    (k : ℕ) (m : o.Axes) (W : o.Width)

/-- Desired pair properties for the scalar case. -/
structure Return (r : ℝ) (X : B.R.Bundle) (P : ScorePair (M.Slab (T.K k) m W) X.Cut) :
    Prop where
  neutral : X.Neutral
  ratio : P.ratio = r
  admits : (M.reed (T.K k) m W).Admits P
  resonant (n) : ScorePair.Resonant (M.ar n) (tape (T.K k) m W) (B.pal (T.K n)) X P
  blends : P.Blends (M.d (tape (T.K k) m W))
  dense : P.Dense (M.d (tape (T.K k) m W))

/-- Supply of pairings before the price upgrade. -/
structure Offer : Prop where
  medium : M.Medium
  primed : M.Primed
  scalar (k : ℕ) (m : o.Axes) (W : o.Width) (H : 0 < m.ρ) (h : 0 < W.w) (r : ℝ) (hr : 0 < r) :
    ∃ X P, M.Return B k m W r X P
  survey {k : ℕ} {m : o.Axes} {W : o.Width} {g : ℕ}
      (S : Survey M (T.K k) m W g) (H : 0 < m.ρ) (h : 0 < W.w) (hs : S.Valid)
      (r : ℝ) (hr : 0 < r) :
    ∃ X P, M.Return B k m W r X P ∧ ∀ f, S.Tested f → ∃ y, P.rel f y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

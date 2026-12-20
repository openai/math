module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Fiber

/-!
# Once powered, there is a quadratic degree expansion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

variable {T : Tower} {W : Coh} (F : Pen T W.C)

/-- Expansion conclusions needed for conservation. -/
structure Expansion (m u : Finset ℕ) : Prop where
  /-- Free-block increments depend only on the marker block. -/
  free {X} : Lex F X → ∀ ⦃y : HMat ℕ⦄, y.Width u →
    FibreConst F.dom (shifts m u) (fun b => diff (F.cutDeg X) b y)
  /-- Quadratic on fibres. The quadratic part with sign reversed is `q`. -/
  quad {X} : Lex F X → Quadratic F.dom (shifts m u) (F.cutDeg X)
  /-- Quadratic form monotonicity. -/
  mono {L H} : Pair F L H → ∀ ⦃b⦄, b ∈ F.dom → ∀ ⦃x⦄, x ∈ shifts m u →
    q (F.cutDeg L) b x x ≤ q (F.cutDeg H) b x x
  /-- Flat cuts: on decomposable cross terms, the form equals a unit finite difference
  of the free-block increment. -/
  cross {X} : Flat F X → ∀ ⦃b⦄, b ∈ F.dom → ∀ ⦃c p v⦄, Row m c p → Row u c v →
    q (F.cutDeg X) b (p.cross v) (p.cross v) =
      diff (F.cutDeg X) (b+p.sq) v.sq - diff (F.cutDeg X) b v.sq

  /-- Step second differences for flat cuts depend only on the marker blocks. -/
  second {X} : Flat F X → ∀ ⦃b⦄, b ∈ F.dom → ∀ ⦃x⦄, Step (m ∪ u) x →
    d2 (F.cutDeg X) b x x =
      d2 (F.cutDeg X) (b.onSet m) (x.onSet m) (x.onSet m)

class ExpansionService : Prop where
  expand {T : Tower} [T.Laws] {W : Coh}
      [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
      {F : Pen T W.C} {m u t} :
    Mixed F m u t → Powered F m u → Expansion F m u

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation

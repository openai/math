module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Runs
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Response
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Profile

/-!
# Splitting and finite tests: major subgoals

From these (and the linear algebra side) we will deduce the asymptotic formula.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05
namespace Couple

/-- Splitting estimates on grids in the form used by numerical arguments.
`Response` notably has the bounds for a split width in terms of the two
slots' separate responses. -/
class SplitTheory : Prop where
  response {T : Tower} [T.Laws] {C : Sheet} [Ambient C] (W : Grid T C) (k : Kinds) :
    Response (fun L : Slot k => W.Runs L) (fun L R => W.response L R)
  grid_after {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
      {W : Grid T C} {k : Kinds} {L R : Slot k} :
    W.Sound (L+R) → (W.after L).Sound R
  pad_after {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
      {W Y : PadGrid T C} {p} {k : Kinds} {L R : Slot k} :
    W.Sound p Y (L+R) → (W.after L).Sound p Y R
  padding {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
      {W Y : PadGrid T C} {p} {k : Kinds} {L : Slot k} :
    W.Runs p Y L → ∀ a ⊆ p, (W.grid a).response L (Slot.bare (k.coord a)) = W.ground.dens L
  vol_zero {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
      {W : Grid T C} {k : Kinds} {L : Slot k} (hw : W.Sound L)
      {A} (ha : L.shape.Valid false A) (hz : L.shape.cap ∅ A = 0) :
    W.vol L.shape ∅ A = 0

/-- Finite extraction: uniform bounds and witnesses for each round.
The diagonal estimate may use any of the test points (per axis).
The uniform profile gap from 1 at argument 1 forces the limiting
parameter to be strictly positive. -/
class FiniteWitness : Prop where
  get {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
      {k pool} {p : Pairs} (hp : p.Valid k pool)
      {col : Color} (hc : ∀ i ∈ pool, k i = true → color i = col)
      {Y : PadGrid T C} (hy : Y.Trailing k p.pad)
      (hout : GridOutput k p Y) {b : ℕ} (hb : 2 ≤ b) :
    ∃ (M : ℝ), ∃ η > (0 : ℝ), ∀ r : Round,
      ∃ (W : PadGrid T C) (h : ℚ → ℝ),
        W.Runs p.pad Y (p.run k 0 b) ∧
        Profile h ∧ r.Flat h ∧ gap h r.stress ≤ M ∧ h 1 ≤ 1 - η ∧
        ∀ a : Fin b → AtomPair k, (p.run k 0 b).Same (∑ i, (a i).slot 1) →
        ∀ t : Fin b → ℚ, (∀ i, t i ∈ r.tests) →
          |W.ground.dens (∑ i, (a i).slot (t i)) - ∏ i, h (t i)| ≤ b * r.err

end Couple
end OAI.NumberTheory.BSD.RADCOM.C05

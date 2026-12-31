module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Flashes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DistantGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Invoiced.Invoice
public import OAI.NumberTheory.Langlands.Resonant
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Away
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Reed

/-!
# First prices via resonant pairing (statements)

Main transfer. Hypothesis `Paired` at one level and width suffices for
the spectral result. To sharpen the machine, suppose pairing available
for *all* levels and widths.

* `ScoutTheory` contains preliminary digit and pre-price estimates,
  needed to procure resonant pairs.
* `EarlyTheory`: spectral result.
* `WidthTheory`: sharpened slots and exact prices; Hub laws in simultaneous systems.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Mixed

section
variable {o : OrdFrame} {T : PlaceTower}

/-- At unramified places, sharp through-depth pitch inclusions. -/
def Machine.Pitch (M : Machine o T) : Prop :=
  ∀ {F n} (h : F ≤ T.K n) (v : FinPlace (T.K n)) (m : o.Axes) (W : o.Width)
    (x y : ℝ) (g : F.G) (j : ℤ) (u t a b : ℝ),
    let w := v.restrict (GField.incl h)
    let L := logPrime v.p
    let z := j * L
    w.ramIdx ℚ = 1 → y - x ≤ L → 0 ≤ u → u ≤ t → a ≤ b →
    b - a ≤ (t - u) * Real.exp (min x (x + z)) * L →
    M.sp n v (M.slot F m W (.colored x y {g} u)) a b ≤
      M.sp n v (M.slot F m W (.colored (x+z) (y+z) {g * w.arFrob ℚ ^ j} t)) a b

/-- Exact split across colors at unramified places. -/
def Machine.ColorSplit (M : Machine o T) : Prop :=
  ∀ {F n} (h : F ≤ T.K n) (v : FinPlace (T.K n)) (m : o.Axes) (W : o.Width)
    (x y : ℝ) (s t : Set F.G) (u a b : ℝ),
    (v.restrict (GField.incl h)).ramIdx ℚ = 1 → y - x ≤ logPrime v.p → Disjoint s t →
    (Profile.colored x y (s ∪ t) u).mass ≤ W.w → a ≤ b →
    M.sp n v (M.slot F m W (.colored x y s u)) a b ⊓
      M.sp n v (M.slot F m W (.colored x y t u)) a b = ⊥

end

/-- Preliminary estimates. -/
class ScoutTheory : Prop where
  pitch {o T} {M : Machine o T} : M.Full → M.Pitch
  colorSplit {o T} {M : Machine o T} : M.Full → M.ColorSplit
  flashes (o T) : Flashes o T
  distantGap {o T} {M : Machine o T} : M.Medium → M.DistantGap
  period {o T} {M : Machine o T} : M.Medium → M.Period

section
variable {o : OrdFrame} {T : PlaceTower}

/-- Resonant pairing with a neutral bundle, covering the ramps. -/
def Machine.Paired (M : Machine o T)
    (B : Base) [B.R.Coherent] [B.R.Complete] (n : ℕ) (m : o.Axes) (W : o.Width) : Prop :=
  ∃ (X : B.R.Bundle) (P : ScorePair (M.Slab (T.K n) m W) X.Cut),
    X.Neutral ∧ (M.reed (T.K n) m W).Admits P ∧
      P.Resonant (M.ar n) _ (B.pal (T.K n)) X

def Machine.Supplied (M : Machine o T)
    (B : Base) [B.R.Coherent] [B.R.Complete] : Prop :=
  ∀ n (m : o.Axes) (W : o.Width), 0 < m.ρ → 0 < W.w → M.Paired B n m W

end

class EarlyTheory : Prop where
  spectrum {o T} {M : Machine o T} {B : Base} [B.Regular] [B.R.Full]
    {n} {m : o.Axes} {W : o.Width} :
    M.Medium → 0 < m.ρ → 0 < W.w → M.Paired B n m W →
    IsSpectrum (ramPrimes (T.K n)) (frobLaw (T.K n))

class WidthTheory : Prop where
  upgrade {o T} {M : Machine o T} {B : Base} [B.Regular] [B.R.Full] :
    M.Medium → M.Primed → M.Supplied B →
    M.Full ∧ M.Invoiced

  works {o T} {M : Machine o T} {B : Base} [B.Regular] [B.R.Full]
    {n} {m : o.Axes} {W : o.Width} {x : Hub B.R}
    {P : ScorePair (M.Slab (T.K n) m W) x.X.Cut} :
    M.Full → 0 < m.ρ → 0 < W.w → x.X.Neutral →
    P.Resonant (M.ar n) _ (B.pal (T.K n)) x.X →
    x.Covers (T.K n) →
    (x.reed (T.K n)).Full (P.ratio * m.r (T.K n)) W.w →
    (M.reed (T.K n) m W).Sync (x.reed (T.K n)) P →
    x.Works B.pal (Set.Iic (T.K n)) (P.ratio * m.r (T.K n)) W.w ∧
    x.Away (B.pal ⊥).P (Set.Iic (T.K n)) W.w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

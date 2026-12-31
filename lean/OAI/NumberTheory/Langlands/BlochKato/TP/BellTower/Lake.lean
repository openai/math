module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BellTower

/-!
# Coherent low radii in a tower

`lake` is the revised ball predicate upstairs in the full module. `shore`
is the revised predicate on a finite floor, requiring the existence of
an upstairs lift satisfying that predicate. The use below is for the
`Creek` setting: estimates on a single sufficiently large finite floor
manage any finite conjunction of the predicate's conjuncts, up to
a fixed slack; one then uses compactness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace BellTower

variable {E : Point} (T : BellTower E)

abbrev Banks := ∀ m [NeZero m], ℝ → Set (T.V m)

def lake (low : T.Banks) (r : ℝ) : Set T.Full :=
  {x | ∀ m [NeZero m], T.proj m x ∈ low m r}

def shore (low : T.Banks) : T.Banks :=
  fun m _ r => T.proj m '' T.lake low r

structure Creek (low : T.Banks) : Prop where
  stone (m) [NeZero m] : E.Stone (T.V m)
  onto (m) [NeZero m] : Function.Surjective (T.proj m)
  compact (m) [NeZero m] {r : ℝ} (hr : 1 ≤ r) : E.Compact (low m r)
  fee {m n} [NeZero m] [NeZero n] (h : m ∣ n) {r : ℝ} (hr : 1 ≤ r) :
    Set.MapsTo (T.red h) (low n r) (low m (2*r))

end BellTower

end OAI.NumberTheory.Langlands.BlochKato.TP

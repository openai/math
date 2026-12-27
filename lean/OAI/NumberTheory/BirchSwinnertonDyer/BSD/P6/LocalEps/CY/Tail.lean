module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.TailDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Gauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Part

/-!
# Vanishing of vertical cohomology on the tail
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}

open Filter Common S

lemma S.nondegen {x : S p J} (h : ∀ y, residue (y*x)=0) : x=0 := by
  exact nondeg h

lemma S.split_tail (p : Nat.Primes) (J : Band) :
    ∀ᶠ n : ℕ in atTop, ∀ x : S p J, ∃ y ∈ level p J n, IsTail n (x-y) := by
  exact split_frequency p J

lemma vertical_tail {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]
    (c : Coord V) (hc : c.Integral) (J : Band) :
    ∃ u : Gauge c J, ∀ᶠ n : ℕ in atTop, ∀ x : c.D J, (∀ i, S.IsTail n (u.read x i)) →
      ∃ y : c.D J, c.gal (gamma p) y - y = x := by
  exact tail_descent hc J

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

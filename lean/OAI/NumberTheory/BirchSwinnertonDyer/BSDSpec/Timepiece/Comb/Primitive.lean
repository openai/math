module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Verdict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Calculus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.TurnsImpl

/-!
# Upgrade mask loss to the full expansion theorem, and obtain transitivity
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open _root_.CategoryTheory CategoryTheory BSD.SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {X : C}
  {G : Grid (End X)} {P : G.Pair} {p : Nat.Primes} {r B : ℝ} {U : Slot P r}

theorem Paint.primitive_of_loss (D : Paint p U) (hk : ((p : ℕ) : End X) = 0)
    (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hm : Loss P D.mask (B * (r / (p : ℝ)))) :
    D.Primitive len B := by
  exact Energy.primitive D hk hm hr hb

theorem Weft.turns (W : Weft G) (T : G.Frame Tri) (h : ℝ) (hh : 0 < h)
    (ex : Excellent len p W (phase p h)) (ab : Abundant len p W T ((p : ℝ) * h)) :
    W.Turns T h := by
  exact Weft.turnsImpl W T h hh ex ab

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

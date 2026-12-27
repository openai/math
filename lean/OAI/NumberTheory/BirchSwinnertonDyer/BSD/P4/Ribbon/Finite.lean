module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Repay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Refrain


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open _root_.CategoryTheory CategoryTheory

variable {X : Ribbon} {C : Context} {a b : ℝ}

lemma primary_le_finite (hx : X.Valid C) (le : a ≤ b) (A : Primary)
    (p : Nat.Primes) (k l : ℝ) :
    let v : Place ℚ := .finite (ratPlace p)
    let h := primary_le_fits hx le A v
    let f := ((res C (X.prim A a) (X.prim A b)).localMap v).app (h.refl k) (h.refl l)
    let n := (p : ℕ)^(repay p a b (max (l-k) 0) * A.height)
    ∃ g, f ≫ g = n • 𝟙 _ ∧ g ≫ f = n • 𝟙 _ ∧ g.over (C.inBlock (X.axes C)) := by
  exact primary_le_finite_refrain hx le A p k l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

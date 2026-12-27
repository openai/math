module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EchoCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Broadcast

/-!
# Initial reductions of the trace formula

Used for the scalar case on curves.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TraceFormula

open CategoryTheory
variable {k : Type} [Field k] [Finite k] {p : Nat.Primes}
  {X Y Z : Land} {f : X ⟶ spec k}
  {A : Box X} {t : A ⟶ A}

theorem cnst_iff (v : (spec k).Inv p) (hf : Compact f) :
    TraceFormula p f (𝟙 (U p X)) ↔
      chi p (𝟙 (K! f (U p X))) = (Nat.card (Moon.Sections f) : ℚ_[p]) := by
  exact Echo.cnst_iff v hf

theorem open_iff (v : (spec k).Inv p) (hf : Compact f) (hA : Adic p A) (ht : Deg 0 t)
    {j : Y ⟶ X} {i : Z ⟶ X} (hj : Op j) (hi : Cl i) (e : Set.range i = (Set.range j)ᶜ)
    (h : TraceFormula p (i ≫ f) (pb i t)) :
    TraceFormula p (j ≫ f) (pb j t) ↔ TraceFormula p f t := by
  exact Echo.open_iff v hf hj hi e hA ht h

theorem of_connected (v : (spec k).Inv p) (hf : Compact f) (hA : Adic p A) (ht : Deg 0 t)
    (h : ∀ {Y : Land} (g : Y ⟶ X), Op g → Cl g → ConnectedSpace Y.scm →
      TraceFormula p (g ≫ f) (pb g t)) :
    TraceFormula p f t := by
  exact Echo.of_connected v hf hA ht h

theorem of_finMap (v : (spec k).Inv p) (hf : FinMap f) (hA : Adic p A) (ht : Deg 0 t) :
    TraceFormula p f t := by
  exact Echo.of_finMap v hf hA ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TraceFormula

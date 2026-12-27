module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Pulse.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lengths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Principal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Scene.Price

/-!
# Detecting the local Laurent contribution
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

variable {C : Context} {S : Finset Nat.Primes}

open Filter Topology

theorem price (C : Context) (M : FRep (GalS ℚ S)) (q : SPlace ℚ S)
    (P : Pulse) (fit : 2*P.U < Node.reach S)
    (J : Finset ℝ) (axes : ↑J ⊆ C.model.axes)
    (k : ℕ) (many : k+3 ≤ J.card) :
    ∃ T : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (D : Sheet C) (X : PIP C)
      (ρ : ((((rational S).M M).complexYC .b D J).homology (k-1 : ℤ)) ⟶ X),
      FinLen X ∧
      flen X ≤ D.volume * Real.log (Nat.card M.obj) * P.bill k T ε ∧
      kernelSubobject ρ ≤ imageSubobject (homologyMap
        ((rational_partitions S).quotAtWeak .b D J M q) (k-1 : ℤ)) := by
  exact Scene.price C M q P fit J axes k many

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

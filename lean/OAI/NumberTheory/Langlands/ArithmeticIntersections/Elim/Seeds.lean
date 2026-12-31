module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Connector
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator
public import OAI.NumberTheory.Langlands.WireSys.Discrepancy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-!
# Eliminating the common spectator: statement

Here `O` is a sufficiently rich old arithmetic. In an extension,
fix a neutral spectator `H` of rank one. Suppose we have seeds
`K` (cuts on `H ⊗ A` for neutral old bundles `A`):

* clear;
* semiflat (nonpositive discrepancy) against arbitrary cuts on
  `H ⊗ B` where `B` may be **any** old bundle;
* with pairwise independent intersection ranks, including self
  (zero discrepancy).

Then there is a solution with **no spectator**: in a strong extension of
`O`, clear cuts continuing the diagram of seeds (`Continues`, and also
respecting old cuts).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

/-- Resources for arithmetic elimination. -/
structure Resources (O : Arith) : Prop where
  places : ∃ v : ℕ → O.Place, Pairwise fun i j => (v i).Coprime (v j)
  ranks : ∀ r : ℝ, 0 < r → ∃ A : O.Bundle, A.Neutral ∧ A.rank = r

variable {O R S : Arith} {I : O.B → Type}
variable (m : Map O R) (H : R.Spectator)

/-- Conditions on seeds in presence of the spectator. -/
structure GoodSeeds (s : Seeds I (H.wire m.bundleT)) : Prop where
  neutral {A} (i : I A) : Bundle.Neutral A
  clear {A} (i : I A) : (H.obj.tensor (m.bundle A)).Clear (s i)
  flat {A} (i : I A) : (H.wire m.bundleT).Semiflat (s i)
  independent {A B} (i : I A) (j : I B) :
    (H.wire m.bundleT).discrepancy (s i) (s j) = 0

/-- Solution in `S` under `O`, without spectator. -/
structure Solves (s : Seeds I (H.wire m.bundleT)) (n : Map O S)
    (t : Seeds I (S.wireOver n.bundleT)) : Prop extends Continues s t where
  strong : n.Strong
  clear {A} (i : I A) : (n.bundle A).Clear (t i)
  old {A} (i : I A) (p : Bundle.Cut A) :
    H.broadcast m.bundleT (X := A) (m.g.sub p) = s i → n.g.sub p = t i

/-- The arithmetic elimination theorem. -/
class SeedAPI : Prop where
  eliminate {O R : Arith} [Full O] [Trimmed O] [Full R] [Trimmed R]
    (h : Resources O) {I : O.B → Type}
    (m : Map O R) (hm : m.Strong) (H : R.Spectator)
    (s : Seeds I (H.wire m.bundleT)) (hs : GoodSeeds m H s) :
    ∃ (S : Arith) (_ : Full S) (_ : Trimmed S) (n : Map O S)
      (t : Seeds I (S.wireOver n.bundleT)), Solves m H s n t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

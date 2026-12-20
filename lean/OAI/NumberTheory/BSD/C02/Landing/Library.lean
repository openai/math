module

public import OAI.NumberTheory.BSD.C02.Compare.Path
public import OAI.NumberTheory.BSD.C02.Transfer.Shoe
public import OAI.NumberTheory.BSD.C02.Compare.Slim

/-!
# Library predicates

Test and promise predicates for assignment enlargement, using the reeds and
plays themselves. The laws of the predicates are verified separately.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02

/-- Admissible rows. -/
def slimRoster : Roster Time where
  allows := Slim
  slot := Slim.constant
  mul := Slim.prod

namespace Shoe
open Assign

variable {B : Bench} {R : Run B} {C : Catalog Arena2} {A : Row Time}
variable (s : Shoe R C)

/-- Family of paths, indexed by sample. -/
abbrev trail (x : Duo B A) : Paths s.web A :=
  fun ω t => (s.trial ω).path (s.coda ω) x t

/-- A test is a family from a single neat reed. -/
def test : TestPred s.web :=
  fun p => ∃ m : Reed _, m.Neat ∧ p = s.trail (m.duo B)

/-- A ray with promised price is a family from a single play. -/
def vow (P : Album B) : VowPred s.web :=
  fun p c => ∃ x, P.plays x c ∧ p = s.trail x

end Shoe
end OAI.NumberTheory.BSD.C02

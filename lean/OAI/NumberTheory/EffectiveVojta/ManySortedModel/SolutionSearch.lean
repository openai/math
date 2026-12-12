module

public import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Validity
public import Mathlib.Computability.Partrec

/-!
# Uniform search through outputs and certification stages

For fixed first-order theory, query and clock, `Config.step` decodes a
candidate and a stage and applies `HerbrandSearch.check`. `Config.solve`
returns the candidate at the first successful step.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Encodable

structure Config where
  clock : Clock
  theory : Fm
  query : Fm

namespace Config

variable {I O : Type} [Primcodable I] [Primcodable O]

/-- One step of the search. Decode a pair (possible output, stage) and run the
validity test for the input/output pair with that stage. -/
def step (cfg : Config) (i : I) (n : ℕ) : Option O :=
  (decode n).bind fun p : O × ℕ =>
    cond (check cfg.clock cfg.theory cfg.query (encode i, encode p.1) p.2) (some p.1) none

/-- Run steps 0, 1, 2, ... until one succeeds; return the output of that step. -/
def solve (cfg : Config) : I →. O :=
  fun i => Nat.rfindOpt (cfg.step i)

end Config
end OAI.NumberTheory.EffectiveVojta.ManySortedModel

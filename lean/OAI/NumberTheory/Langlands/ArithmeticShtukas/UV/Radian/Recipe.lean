module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Radian.Cooked
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Fare

/-!
# Unary fee and URI recipe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Supply Emission Cuisine Tide

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {T : Theme I} {x : Years K T}
variable [Serre.Available.{0}]

namespace Radian

variable (r : Radian x) (U : UFrame I) (m : T.Records)

open Classical in
def recipe : Recipe U (x.lamp m) (Set Unit) where
  k w a s := if () ∈ s then r.portion U m w a else ⊤

lemma recipe_univ (w a) :
    (r.recipe U m).k w a Set.univ = r.portion U m w a :=
  ite_eq_left (Set.mem_univ ())

lemma recipe_empty (w a) : (r.recipe U m).k w a ∅ = ⊤ :=
  ite_eq_right (Set.notMem_empty ())

end Radian

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

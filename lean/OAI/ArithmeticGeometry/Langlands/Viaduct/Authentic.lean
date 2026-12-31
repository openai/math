module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Exhibit
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Terms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Proj

/-!
# Genuine law of the comparison experiment

Coordinates on the exhibit record, jointly:

* Rank readings from all mixed PP calculations on the inputs.
* Motion as seen at each straight Lie level.
* Any desired extra readings (`Film`).

The coordinates separate points. See `Traces` for the joint limiting
law; `Exhibit` provides full support and Radon probability.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {c : Camera}

open Classical in
def heading {B : Base} {G : Type} [Group G]
    (m : PrimeMotion B.P G) (q : PPoint B.P) : G :=
  if q.1 ∈ m.retained then m.h q.1 q.2 else 1

namespace Exhibit

def stat (E : Exhibit T c) {X} (t : MixedTerm E.N X) (ω) :=
  rk (t.eval (E.J.left ω) (E.J.right ω))

structure Authentic (E : Exhibit T c) (F : Film B c) where
  value (j : F.Index) : E.Ω → F.Target j
  traces : Traces B c E.law
  mixed {X} (t : MixedTerm E.N X) : traces.reads (E.stat t) t.readout
  motion {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] {m : PrimeMotion B.P G} (hm : m.IsLevel)
    {f} (hf : T.Proj m (TimeGroup.map f)) :
      traces.reads (f ∘ E.g) (fun _ => heading m)
  extra (j) : traces.reads (value j) (F.draw j)
  separates (x y : E.Ω) :
    (∀ {X} (t : MixedTerm E.N X), E.stat t x = E.stat t y) →
      E.g x = E.g y → (∀ j, value j x = value j y) → x = y

end Exhibit

end OAI.ArithmeticGeometry.Langlands.Viaduct

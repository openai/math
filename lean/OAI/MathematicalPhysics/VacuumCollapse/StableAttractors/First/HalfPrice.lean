module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FirstHalfPacket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Run
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatTone

/-!
# Priced packet fields

`PriceT K a b m e f` (torus): spacetime packet band `[a, b]` and estimate
in mode `m` of expense ≤ `e`, at scale `K`. Fields indexed by parameters `P`
and two labels (`A`, `B`). For use with nonempty parameter and label
types; label types finite with a polynomial bound.

`Price`: punctured-space analog in a Run, including echo condition.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Stat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]

/-- A priced family (torus version). -/
structure PriceT (K : Scale) (a b : ℝ) (m : Mode) (e : ℝ)
    (f : ℋ (P → A → B → X 4 → E)) : Prop where
  band (p : ℋ P) (i : ℋ A) (j : ℋ B) : K.BandT a b (f p i j)
  tone : ToneT K m e f

variable [Run]
attribute [local instance] Run.curr

/-- Single global packet field. -/
structure Packet (a b : ℝ) (f : ℋ (X 4 → E)) : Prop where
  band : N.Band a b f
  echo : Ev (DSS.Per per f)
  zero : Ev (f 0 = 0)

/-- A priced family (global version). -/
structure Price (a b : ℝ) (m : Mode) (e : ℝ)
    (f : ℋ (P → A → B → X 4 → E)) : Prop where
  packet (p : ℋ P) (i : ℋ A) (j : ℋ B) : Packet a b (f p i j)
  tone (s : ℋ ℤ) : ToneT N m e (fun p i j => DSS.loc DSS.χ s (f p i j))

/-- Unlabelled and without parameters. -/
def Cost (a b : ℝ) (m : Mode) (e : ℝ) (f : ℋ (X 4 → E)) :=
  Price a b m e (fun (_ _ _ : Unit) => f)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

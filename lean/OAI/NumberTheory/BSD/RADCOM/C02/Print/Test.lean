module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Printer
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Hand
public import OAI.NumberTheory.BSD.RADCOM.C02.Ruler

/-!
# Printer Test

The normalization and pricing formulas, on raw inputs. We include both

* `Tested.Q` in any layout, on marked pricing;
* `Tested.bare` on ordinary arrays (right as well as left), with no
  marking modification. The price in this formula uses the actual `pin`
  on a finite tensor (along the given spectrum).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print
open Filter Stamp OAI.NumberTheory.HeckeWeil.T

variable {I : Type 1} {τ K : Type} [Field K] [CharZero K] {S : Setup K I}

/-- Ordinary q. -/
def simpleQ (s : Spec S) (D : Decor τ) (A : Rows I) (J : ℝ)
    (x y : ∀ i, Gen K (A i)) : WithBot (Money s.u) :=
  Money.bill s.u (fun t =>
    Gen.pin t.2 ((x t.1).move (· - J • D.dir)) (y t.1)) + ↑(-s.rowPrice J A)

variable [Nonempty I] {D : Decor τ} {s : Spec S}

/-- Raw Q formulas on near inputs. -/
structure Printer.Tested (F : Printer S D) (r : Ribbon s D) : Prop where
  Q {A L J} (hJ : 0 < J) {x y} (hx : Near S.u x) (hy : Near S.u y) :
    (F.desk A L).Q (F.deck A x) (F.deck _ y) J = Money.ruler J ((r.hand J).q J x y)
  bare {A J} (hJ : 0 < J) {x y} (hx : Near S.u x) (hy : Near S.u y) :
    (F.bare A).Q (F.deck A x) (F.deck A y) J = Money.ruler J (simpleQ s D A J x y)

end OAI.NumberTheory.BSD.RADCOM.Print

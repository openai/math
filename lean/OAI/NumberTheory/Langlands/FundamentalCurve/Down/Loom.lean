module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Equipped.Vest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Display
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atlas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Paycheck

/-!
# The loom

A Ward meter on invariant families, enough for later vistas. Prices tested at
integer marks for all first-column probes. We separately keep the resulting
Atlas on Clear.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Var Spindle ED
open scoped Ac

set_option autoImplicit false

section
variable [Division] {M : ModeAlg} {w : Tree} {Λ : Type} [MeasurableSpace Λ]
variable {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}
    {F : Cloth S A} [F.Still]

/-- Price tests at rational multiples of wall widths. -/
def Charges (m : Meter F.Pool (Ward M Λ w.pos)) : Prop :=
  ∀ k x (q : ℚ), Rated m.measure (fun E => m.cell E (q • wall x))
    (F.val (aim k) (q • wall x)) (fun a => q * Ward.read k x a)
end

open ArithmeticIntersections Arith

variable [Division] [TorsionData] [Code.Phases] [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [U.CI]
    {M : ModeAlg} {w : Tree} {Λ : Type} [MeasurableSpace Λ]
    {X : Clear U R}

variable (s : Studio M (amber U R X)) (p : Pigment (Raw U R))
  (c : Compass (amber U R X)) (y : Yaw (amber U R X))

def Row (n : Meter (Sb (w.eval X)) (Ward M Λ w.pos)) : Prop :=
  ∃ (G : Ac.{0}) (_ : Abel G) (_ : Measured G)
    (S : Atelier G (Ticket M w)) (A : Diagram w.channel G)
    (F : Cloth S A) (_ : F.Still) (g : AF G (Clear U R))
    (i : Lens g (A 0) (w.eval X))
    (m : Meter F.Pool (Ward M Λ w.pos)),
    TightAF g ∧ Equipped F s p c y (i.seq (amberLens X w)) ∧
      Charges m ∧ (∀ E, n.cell E = i.cut (m.cell E 0))

/-- Woven, flush, steady and all rows. -/
structure Loom (a : Atlas M Λ X) : Prop extends a.Woven where
  cash : ∃ τ, Measurable τ ∧ a.Flush τ
  steady : c.Steady
  row (w : Tree) : Row s p c y (a.n w)

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

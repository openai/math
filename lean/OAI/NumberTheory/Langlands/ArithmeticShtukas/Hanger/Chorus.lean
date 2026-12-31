module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Tip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.AccoladeLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts

/-!
# World acclaim
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

/-- Humming the regular and donor years along neutral actors. -/
structure Chorus : Prop where
  solo : W.Rgov.year.Hum (.id W.B.R.N.op)
  team (d hd w) : ((W.Q d hd).film.year w).Hum (.id W.B.R.N.op)

variable {W}

theorem acclaim [AccoladeLaw W.B.R.N.op] (s : W.street.Sunny)
    (h : W.Chorus) {b : Estate W.street} (t : W.Tip b)
    (c : b.Comfort) {o : b.Payroll} (a : b.NearAccounts o) :
    Payroll.Accolade (R := W.Rgov) (m := .direct) o (.id W.B.R.N.op) := by
  refine AccoladeLaw.award (q := W.street.q) ?_ a.fair h.solo ?_
  · exact ⟨s.rUp, fun {p} ok _ U => s.rRad (U := U) (c := County.absolute p) ok, s.law, s.plus⟩
  · intro d hd
    exact ⟨_, _, _, s.rOvation d hd, s.theta d hd, c d hd, a.cash d hd, h.team d hd, t d hd⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

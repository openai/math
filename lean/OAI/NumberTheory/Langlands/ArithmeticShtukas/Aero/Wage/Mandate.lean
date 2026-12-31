module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Budget
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pilot.Tenderloin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wide

/-!
# Broadcast at a paired pad through wide payrolls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Depot L} {R : RGov g K L}
variable {q p : Pole g K} {a : Pilot q p} {b : Spark g}

/-- A payroll and its galaxy, with multiplier. One per side. -/
structure Wage (D : Depot L) (R : RGov g K L) where
  G : Galaxy g K
  o : Payroll D R G
  c : Multiplier

namespace Wage

abbrev dues (w : Wage D R) := budget w.o w.c

variable (y x : Wage D R) (b : Spark g) (d : Dial)
  (h : ℚ) (n : ℕ) (M : ℝ) (a : Pilot q p) (i : R.Pad mainU)
  (u : (q.orbit y.G).V) (k j : R.Pad mainU)

/-- A pair of wages furnished on one paired pad and funded at ray prices.
These tested states yield a signal for any safe venue pairing. -/
structure Commission : Prop where
  valid : a.Valid b
  full : a.Full y.G x.G
  left : R.Exercise a.v b.slot (a.xPal b) (a.xy b) i j
  right : R.Exercise a.v b.twin.slot (a.yPal b) (a.xy b) i k
  signal : Signal (y.dues h) (x.dues h) b d a u (p.z x.G a.s.k)
  left_funds : (R.hub D b.face i).Funds (fare b.face h n) M
    (x.o.wide a.v x.c (a.xPal b) (a.xy b) i j p.d p.good (p.z x.G a.s.k))
  right_funds : (R.hub D b.twin.face i).Funds (fare b.twin.face h n) M
    (y.o.wide a.v y.c (a.yPal b) (a.xy b) i k q.d q.good u)

/-- A charge approved for broadcasting at prices (`h`,`n`), budget `M`. -/
def Mandate (χ : (R.hub D b.face i).C.Obj → ℂ) : Prop :=
  ∃ u k j, Commission y x b d h n M a i u k j ∧
    χ = x.o.wide a.v x.c (a.xPal b) (a.xy b) i j p.d p.good (p.z x.G a.s.k)

end Wage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

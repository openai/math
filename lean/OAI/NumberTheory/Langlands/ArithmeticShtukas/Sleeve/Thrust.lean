module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Escort
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Tighten
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Antenna
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Inboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Showing

/-!
# Thrust from a nozzle

A nozzle supplies an attachment L to panel the courier leg of a task
across the two chambers of the station. The thrust principle turns
this local attachment into both kinds of passage needed.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears

section
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M] [U.CI]
variable {b : Bronze K S A U M}

namespace Bronze.Spiral

open PIT Supply DG

variable (a : b.Spiral) (p : b.Socket)

abbrev grant (w) := b.g w a.τ

abbrev kite (w) (l : Aglet ι) := b.o.kite (b.h w) (a.grant w) a.τ l

abbrev sOp (D : p.X.Antenna b.o.d) (w) (l : Aglet ι) (u : ℚ) :=
  (a.kite w l).rack.SAt (D.wave w u)

abbrev xD := p.X.davit a.w
abbrev yD := p.Y.davit a.w

/-- The cargo for a single passage.
`fuse`: the cash presentation identifies our attachment
with the year-pulse inputs, for every sonic query. -/
structure Nozzle where
  DX : p.X.Antenna b.o.d
  DY : p.Y.Antenna b.o.d
  moon : Aglet ι
  L : (a.xD p).Coef ⥤ (a.yD p).Act
  fuse (u : ℚ) :
    (DX.Γ a.w u ⋙ L) ⋙ (a.yD p).enter ≅
      (a.xD p).enter ⋙ (a.sOp p DX a.w moon u).src.h

namespace Nozzle

variable {a p} (n : a.Nozzle p)

abbrev leg := a.sOp p n.DX a.w n.moon a.t

abbrev lift : Dispatch (a.xD p) (a.yD p) a.t where
  readX := n.DX.Γ a.w
  readY := n.DY.Γ a.w
  S := n.leg.tgt.h
  L := n.L
  β := (n.fuse a.t).hom ≫ Functor.whiskerLeft _
    ((underlying _ _).map (n.leg.cash a.τ.mask))

structure Full : Prop where
  satellite : b.o.Satellite (b.h a.w) a.τ n.moon
  carries : Fanfare.Carries (b.o.trolley (b.h a.w) (a.grant a.w) a.τ n.moon)
  board : Inboard (a.xD p).Q ((a.yD p).home a.t) (n.L ⋙ (a.yD p).enter)
  enamel : n.lift.Enamel a.s
  seeded {F : (a.yD p).Act ⥤ (a.yD p).Act} {z r} :
    Auric.Inertial.Whirl F (p.Y.ribbon a.w z) r →
      Seeded (X := (a.xD p).slot n.lift.readX) (Y := (a.yD p).slot n.lift.readY)
        (n.L ⋙ F) a.y

end Nozzle

def Vented : Prop :=
  b.o.Showing (b.h a.w) (a.grant a.w) a.τ ∧
    ∃ n : a.Nozzle p, n.Full

end Bronze.Spiral
end

open Filter

def ThrustLaw : Prop :=
  ∀ [WaterLaw] [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
    {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
    {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι} [U.CI]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {b : Bronze K S A U M} (p : b.Socket),
    ∀ᶠ a in Bronze.Spiral.field b, a.Vented p → a.Glows p

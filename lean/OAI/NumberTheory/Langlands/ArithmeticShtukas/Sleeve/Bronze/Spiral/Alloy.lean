module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Thrust
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Temper

/-! # Socket preparations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M] [U.CI]
variable {b : Bronze K S A U M}

namespace Bronze.Spiral

open Supply PIT DG Probe

variable (a : b.Spiral) (p : b.Socket)

abbrev trolley (w) := b.o.trolley (b.h w) (a.grant w) a.τ

omit [U.CI] in
include a p in
lemma valid (w) : (b.h w).ValidAt b.p b.s := ((a.offers p).permit w).validAt

/-- One setup for working the reactor nozzle. -/
structure Alloy where
  cool : a.Temper
  DX : p.X.Antenna b.o.d
  DY : p.Y.Antenna b.o.d
  moon : Aglet ι
  pinned : ∀ᶠ i in U.f, (moon.w i).width = moon.width
  satellite (w) : b.o.Satellite (b.h w) a.τ moon
  showAt (w) : b.o.Showing (b.h w) (a.grant w) a.τ
  carries : Fanfare.Carries (a.trolley a.w moon)

namespace Alloy

variable {a p} (r : a.Alloy p)

abbrev cart (w) := a.trolley w r.moon
abbrev kite (w) := a.kite w r.moon

lemma earns (w) :
    Nonempty ((r.cart w).Voucher (r.cart w).hull) ∧
    (r.cart w).Realizes (r.cart w).rack :=
  (r.showAt w).drum (r.satellite w)

lemma flies (w) :
    (r.kite w).Flies b.o.d b.r.meter a.t a.τ.a (a.grant w).rate :=
  ((a.offers p).released w).flies (r.satellite w)

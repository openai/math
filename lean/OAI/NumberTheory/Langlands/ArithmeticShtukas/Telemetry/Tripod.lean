module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Lane
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Panel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Beam

public section

noncomputable section

/-! # Tripod

The two horizontal stations and flight for pin descent.
Only data needed to equip as rooms are the two trip
(stock step) choices, to calibrate coefficients
on the rooms.
-/

@[expose] section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Podium _root_.Filter
open Supply
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {g : Config F}

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K] in
abbrev Backdrop.panel (α : Backdrop g K) (d : Bool) : Panel :=
  ⟨(α.side d).slot,(α.side d).face,(α.side d).pin⟩

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {I : Type} {U : UFrame I} {α : Preamble W}

structure Tripod (b : Hop α U) where
  depart : Arch.Trip (W.gdress g.S₀ α.s) mainU
  arrive : Arch.Trip W.rdress U

lemma tripods [Stock.StepLaw] (b : Hop α U) : Nonempty (Tripod b) :=
  ⟨⟨(Stock.StepLaw.exists_step _ _ _).some, (Stock.StepLaw.exists_step _ _ _).some⟩⟩

namespace Tripod

variable {b : Hop α U} (t : Tripod b)

abbrev a : Room W.bg.N.op W.routes :=
  ⟨_,mainU,_,_,Arch.outlet W.hall _ t.depart,α.hall.data,α.G.coupon _⟩

abbrev o : Room W.bg.N.op W.routes :=
  ⟨_,U,_,_,Arch.outlet W.hall _ t.arrive,b.pad.data,W.Rgov.coupon _⟩

abbrev link : Link t.a t.o := ⟨b.f,b.shift⟩

end Tripod

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

end

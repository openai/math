module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Aim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Matinee.Welcome

/-!
# Absolute hours of access
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade
open AbsPlan _root_.CategoryTheory

variable [Serre.Available.{0}] {D : Depot L} {r : Q.RHitch R} {q : Fuel}

variable {p p' : AbsPlan g K} {x y : Palette g.clock mainU}
    {n : ℕ} {i j : R.Pad mainU} {t t' : Ray g d}
    {l f : Fold g.d.Leg} {X : Col → g.clock.Color}

structure Hours (D : Depot L) (R : RGov g K L) (q : Fuel) : Prop where
  law : D.Law
  plus : D.Plus
  day {p : AbsPlan g K} : p.OK → R.Matinee D mainU q (County.absolute p).district

variable [Theme.GrowLaw]

theorem Hours.iso (h : Hours D R q)
    (a : R.Salaried p n x i) (b : R.Salaried p n y j) (le : x ≤ y) :
    IsIso (R.absInc D p x y i j) :=
  (h.day a.ok).inc_iso h.law.toBasicLaw h.plus a.toAt b.toAt le (a.tempo.trans b.tempo.symm)

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas

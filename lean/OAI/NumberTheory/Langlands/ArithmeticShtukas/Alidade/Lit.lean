module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Hours
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Lantern.Lit.Lantern
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Doors

/-!
# Access and lit hours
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

variable {w : Street g K L}

theorem hours (h : w.Sunny) : Hours w.D w.R w.q where
  law := h.law
  plus := h.plus
  day {p} hp := (h.rRad (c := County.absolute p) hp).matinee
    h.law.toBasicLaw (p.noon h.rUp hp mainU)

theorem primed (h : w.Sunny) (hd) (f : (w.Q d hd).Funded w.q) :
    Primed (w.r d hd) w.q :=
  ⟨h.rUp,⟨f,h.theta d hd⟩,h.rOvation d hd⟩

variable [Theme.GrowLaw]

theorem Hours.firm {Ξ : Galaxy g K} {lamp : Lantern D R Ξ}
    (h : Hours D R q) (l : lamp.Lit) : lamp.cap.Firm :=
  l.firm fun a b le => h.iso a b le

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas

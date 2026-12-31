module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Plan.Burn.Locker.Sextant

/-! # One late test to challenge them all -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Confluence Bench

variable {x : Plan s} {q : Budget} {j : x.Battery} {P B : x.Cargo}
  {z : Chart x} {a : x.Flag}

namespace Chart

def Flame {C : Ac.{0}} {H : AF K C} (l : z.Live a) (f : z.Fees)
    {c : Plan.Burn q j P B} (lock : c.Locker) (floor : s.Floor H) : Prop :=
  ∃ (Z : z.late.C.Obj) (t : l.late.obj B.late ⟶ Z),
    (∃ b < 1 / 8, z.late.price.Ioc (-(1 / 8)) b Z) ∧
    ∀ w : j.Lights, lock.Flight w floor → ∀ hl hr,
      Challenge q f l B t P c.portLine (c.starboard w) hl hr

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

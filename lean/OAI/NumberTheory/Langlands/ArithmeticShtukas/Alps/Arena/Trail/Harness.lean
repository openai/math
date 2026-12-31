module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Axes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Gimbal.Cruise
public import OAI.CategoryTheory.Langlands.ActionRealization.DenseAction
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Swivel

/-! EP left spectator coherence. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT Jetstream
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι} {n : ℕ}


namespace Arena.Trail

open CategoryTheory.Langlands

variable (k : a.Trail) (i : I)

theorem zeroes : k.gimbal.Zeroes i := fun _ _ =>
  (k.takes i _ _).mpr ((k.twins i).fleet.taking_zero (a.j.level i) _)

variable (z : a.engine.N i)

private theorem flag_side (b : (k.twins i).fleet.Belting (a.j.level i) z)
    (P : Plate a.office.lamp) (u : Atom (a.engine.N i) Grade) :
    (b.axle u.aux u.g).hom.push (b.F.sub (k.flag i P u)) =
      k.flag i P (side z u) := by
  rw [flag_stake, flag_stake]
  exact b.price u.aux _



theorem ready [ActionRealization.{0}] : k.gimbal.Ready i := by
  intro z
  obtain ⟨b⟩ := (k.twins i).fleet.belting (a.j.level i) z
  exact ⟨{
    F := b.F
    exactF := b.scaleD.exact
    scale := b.scaleD.len_mul
    belt u := b.axle u.aux u.g
    high u d := flag_side k i z b (a.office.duo.hi d) u
    low u d := flag_side k i z b (a.office.duo.lo d) u
    shift h := (k.takes i _ _).mpr (b.shift ((k.takes i _ _).mp h))
  }⟩

end Arena.Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

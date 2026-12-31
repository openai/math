module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prairie
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Convey

/-!
# Login via dawn
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Wall Mitten Lander Teller Custodian

variable {Flt : Fleet B.rates p} {d : Deck U}
variable {μ : Mist l y t}
variable {c : t.DayRights s l y Flt} {w : m.Warranty s l Flt}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

open Rise Rise.Season
variable [JacketKit]

namespace Prairie
variable (P : Prairie μ c)
include P

variable {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid)
    {k : Maze.Floor z U} {r : k.x.Forms t} (h : k.Tower μ f r)

theorem canopy (u : k.x.Reads) : Nonempty (pay.Canopy k h u) := by
  let a := pay.paid k h
  let b := h.stay.thin c
  let z := k.x.pose a.v u
  have e : b.j.level ≤ a.j.level := (pay.paid_ground k h).width
  have t := P.paid pay h
  refine a.vase.convey a.rd z b.vase e 0 t.buoyant.taut
    (P.thin h.stay).buoyant.taut ?_ fun p v => t.calm u p v _
  intro p v w b
  erw [P.bare_ridge h.stay v b]
  exact Vase.sunrise_reach a.rd _ (t.aurora _ w rfl) e b

end Prairie
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

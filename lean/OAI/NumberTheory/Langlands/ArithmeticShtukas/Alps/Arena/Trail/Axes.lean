module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Act
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fund
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Price
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-! EP assay syntax at a Trail. -/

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
variable (k : a.Trail) (i : I)

/-- Each grade fee, seen in EP. -/
def crest (P : Plate a.office.lamp) (d : Grade) : Sb ((k.twins i).fleet.Plain (a.j.level i) d) :=
  (k.twins i).fleet.priceD (a.j.level i) d (P.fund i d (Office.file a.engine i (undeg d)))

theorem crest_deg (P : Plate a.office.lamp) (A : Tokens) :
    k.crest i P (deg A) =
      (k.twins i).fleet.priceD (a.j.level i) (deg A) (P.signed i A (Office.file a.engine i A)) := by
  rw [crest, Plate.fund_deg, undeg_deg]


def flag (P : Plate a.office.lamp)
    (u : Atom (a.engine.N i) Grade) : Sb ((k.twins i).fleet.Room (a.j.level i) u.aux u.g) :=
  (k.twins i).fleet.wash (a.j.level i) _ (((k.twins i).fleet.plateD (a.j.level i) u.aux u.g).q.pull
    (P.atom i u (Office.file a.engine i (word u))))

theorem flag_stake (P : Plate a.office.lamp)
    (u : Atom (a.engine.N i) Grade) :
    k.flag i P u = (k.twins i).fleet.stake (a.j.level i) u.g u.aux (k.crest i P u.g) := by
  let core : (k.twins i).fleet.FareD (a.j.level i) u.g :=
    P.fund i u.g (Office.file a.engine i (undeg u.g))
  refine Eq.trans ?_ ((k.twins i).fleet.priceDs_eq (a.j.level i) u.g u.aux core)
  exact congrArg
    (fun z => (k.twins i).fleet.wash (a.j.level i) _ (((k.twins i).fleet.plateD (a.j.level i) u.aux u.g).q.pull z))
    (P.atom_eq_lcyl i ((k.twins i).fleet.D.socket (a.j.level i)).fit ((k.twins i).fleet.D.rich (a.j.level i))
      u.aux u.g (Office.file a.engine i (undeg u.g)))


theorem high (u : Atom (a.engine.N i) Grade) (d : D) :
    k.gimbal.high d u = k.flag i (a.office.duo.hi d) u := rfl

theorem low (u : Atom (a.engine.N i) Grade) (d : D) :
    k.gimbal.low d u = k.flag i (a.office.duo.lo d) u := rfl

theorem takes {u v : Atom (a.engine.N i) Grade}
    (e : Ent (a.engine.R i) (a.engine.bench i).A u v)
    (f : Mor (k.gimbal.room u) (k.gimbal.room v)) :
    k.gimbal.takes e f ↔ (k.twins i).fleet.Taking (a.j.level i)
      (show u.g + (v.g-u.g) = v.g from add_sub_cancel ..) e f := Iff.rfl


end Arena.Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

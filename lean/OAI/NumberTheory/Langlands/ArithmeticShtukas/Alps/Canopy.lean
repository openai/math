module

public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slider
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# The width-change comparison canopy

From one season to another, changing the width.
E.g. login, the bare season to the paid season.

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

namespace Rise.Season.Vase

variable {E κ : Type} [AddCommGroup D] [AddCommGroup E] {j' : x.Season}

variable (a : j.Vase s r U f D ι) (b : j'.Vase s r U f E κ)
variable (rd : x.RawD s r) (z : x.Pose v)
variable (φ : D →+ E)

abbrev jewel := Valuable (M := x.engine s r) a.old.st a.old.head
abbrev gate := (a.office.lease a.old.st).pass false

/-- Direct comparison into the wider-width reading.
In naturality, the same literal packet arrow on both sides.
Legality required at wide. -/
structure Foil where
  af : AF (a.read rd z).heart.C (b.read rd z).heart.C
  scales : af.Scales 1
  iso {p : _} : a.jewel p → b.jewel (p.relabel φ) →
    IsoA ((b.read rd z).obj (p.relabel φ)) (af ((a.read rd z).obj p))
  natural {p q : _} (hp : a.jewel p) (kp : b.jewel (p.relabel φ))
      (hq : a.jewel q) (kq : b.jewel (q.relabel φ)) {f : _} :
    a.gate p q f →
    b.gate (p.relabel φ) (q.relabel φ) f →
    (rd.guard v j'.L).OK U f →
    (b.read rd z).map (p.relabel φ) (q.relabel φ) f ≫ₐ (iso hq kq).hom =
      (iso hp kp).hom ≫ₐ af.map ((a.read rd z).map p q f)

end Rise.Season.Vase

namespace Maze.Finance

open Wall Mitten Lander Teller Custodian

variable {Flt : Fleet B.rates p} {d : Deck U}
variable {μ : Mist l y t}
variable {c : t.DayRights s l y Flt} {w : m.Warranty s l Flt}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

variable [JacketKit]
variable {M : Maze t w z L Q} (pay : M.Finance v)
variable (k : Floor z U) {r : k.x.Forms t} (h : k.Tower μ f r)

/-- Login canopy. Witnessed directly by a Foil.
Source is the reading for the bare companion, target the paid reading.
Natural assuming paid guard OK and both leases. Compare Wage at bare yaw
(any input yaw; idle) with Wage at paid yaw zero. -/
abbrev Canopy (u : k.x.Reads) :=
  let a := pay.paid k h
  (k.x.mug s r U f).Foil a.vase a.rd (k.x.pose a.v u) 0

end Maze.Finance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

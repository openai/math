module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Static.Workshop
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Line.Flight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Hem
public import OAI.NumberTheory.Langlands.Casting

/-!
# The line on a rise

Given jackets for D, use static drums. Open ports for any page
with jackets to match.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft

open LatticeModifications PIT Supply Place Display Alps
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
variable {x : Rise l y I}
variable {m : Actual B p} {g : Foundry B S} {t : Timbral m}
    {s : g.Shop} {hp : m.Polished} {r : x.Forms t} {n : x.Pages m}

abbrev drums (t : Timbral m) (z : Host l y) :
    Drum (t.here z).armor.B m.toPodium.armor.B z.2.J :=
  letI := (t.here z).minusQ
  letI := m.toPodium.minusQ
  Static.drum ((t.slide z.1.a).rig z.2.V)

variable (s r) in
abbrev engine : Machine I where
  bench i := (t.here (x.host i)).armor.B
  R i := (t.costume s (x.host i)).gear (r i)

@[instance_reducible]
def line (h : x.RawD s r) :
    Line (engine s r) m.toPodium.armor.B (fun _ => x.cabin.J) where
  drum i := drums t (x.host i)
  ambient i := (h.jD i).coat.B.v
  trim i := hem (h.jD i).coat

@[instance_reducible]
def ports (h : x.RawD s r) (k : x.RawEp s hp r n) :
    (line h).Ports where
  gear j := (m.costume hp s).gear (n j)
  cuts i j := hem (k.jA i j).coat

theorem full (v : t.Valid) (c : m.toPodium.Charter s) (h : x.RawD s r) :
    (line h).Full (x.cabin.constV I) := by
  intro i
  let := (t.here (x.host i)).minusQ
  let := m.toPodium.minusQ
  exact Static.full ((t.slide (x.host i).1.a).rig x.cabin.V)
    (((v.valid _).holds x.cabin.V).static_move) c.rent.supply

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft

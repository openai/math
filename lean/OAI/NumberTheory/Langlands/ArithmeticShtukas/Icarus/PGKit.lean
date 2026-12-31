module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Patron
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Relay

/-!
# Patrons stable for cabin reindexing

We supply literal carriage on both peg and numerator, not just `Trades`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace Icarus

open Place Display Alps PIT Supply
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [JacketKit]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}

namespace Atlas
variable {c d : Cabin}

abbrev form (x : Atlas F B U V) (c : Cabin) := (x.rise c).Forms x.t

abbrev repainted (n : x.Fleet) (ρ : d.Reindex c) : x.form d :=
  fun j => x.t.recore x.valid (x.host c j) ρ (n c j)

abbrev passEntry (x : Atlas F B U V) {c : Cabin} {j} (r : (x.t.script (x.host c j)).Record)
    (g h : Grade) :=
  Ent ((x.actor c j).gear r) (x.actor c j).B.A (pearl _ g) (pearl _ h)

abbrev passSlip (r : x.form c) (a b : Aglet J) :=
  (j : J) → x.passEntry (c := c) (j := j) (r j) (a.grade j) (b.grade j)

namespace Cache
variable (z : Cache k n T) (ρ : d.Reindex c) (hc : x.m.toPodium.Charter x.s)

set_option backward.isDefEq.lazyProjDelta false in
def speed (j) (r : (x.t.script (x.host d j)).Record)
    (yr : (x.actor d j).Garbed r r.tray)
    (e : r = repainted n ρ j) {g h : Grade} :
    x.passEntry (c := c) (j := j) (n c j) g h → x.passEntry (c := d) (j := j) r g h := by
  subst r
  exact (x.t.courier x.valid x.s (x.host c j) ρ (n c j) ((z.raw c).jD j)
    yr.jacket hc (z.sound c j)).car

-- On literal repainted this sends by literal courier.car.
abbrev send (y : x.form d) (yd : (x.rise d).RawD x.s y) (e : y = repainted n ρ)
    {a b : Aglet J} (p : Slip (x.ship n c) a b) : passSlip y a b :=
  fun j => z.speed ρ hc j (y j) (yd j) (congrFun e j) (p j)

abbrev trade (e : n d = repainted n ρ) {a b : Aglet I}
    (p : DPost n c a b) : DPost n d a b where
  peg := z.send ρ hc (n d) (z.raw d) e (a := x.onwards a) (b := x.onwards a) p.peg
  num := z.send ρ hc (n d) (z.raw d) e (a := x.onwards a) (b := x.onwards b) p.num

variable {z} [Horizon]

def Patron.Stable {f : Face} (m : z.Patron f) : Prop :=
  ∀ {c d : Cabin} (ρ : d.Reindex c) (hc : x.m.toPodium.Charter x.s) (e : n d = repainted n ρ)
    {a b : x.Guest f} {g : Index a b} {p : DPost n c a b},
    m.accepts g p → m.accepts g (z.trade ρ hc e p)

end Cache
end Atlas

variable [Horizon]

class PGKit : Prop where
  stable
    {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
    (z : Atlas.Cache k n T) (f : Face) : ∃ m : z.Patron f, m.Stable

end Icarus
end OAI.NumberTheory.Langlands.ArithmeticShtukas

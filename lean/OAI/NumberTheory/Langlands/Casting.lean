module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Header
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter

/-!
# Casting for a rise

Minimal wardrobe credentials, independent of the deck and the status of
the header. And the resulting jackets and twins.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume

open scoped Ac

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
variable {S : Script} {x : Costume E S} {a : S.Record}

theorem Ready.garbed [JacketKit] (r : x.Ready) (e : E.On)
    (h : a.Sound) {T} (ha : a.tray = T) : x.Garbed a T := by
  subst T
  exact JacketKit.garbed rfl h.names (e.mill h.names).valid (r.valid a h)

end OAI.NumberTheory.Langlands.LatticeModifications.Costume

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

open LatticeModifications LatticeModifications.Place Supply Timbral

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
variable (x : Rise l y I)
variable {m : Actual B p} {g : Foundry B S} {t : Timbral m}

def RawD (s : g.Shop) (r : x.Forms t) : Prop :=
  ∀ i, (t.costume s (x.host i)).Garbed (r i) (r.tray i)

def RawEp (s : g.Shop) (p : m.Polished) (r : x.Forms t) (n : x.Pages m) : Prop :=
  ∀ i j, (m.costume p s).Garbed (n ⟨i,j⟩) (r.tray i)

variable {x} {s : g.Shop} {hp : m.Polished} {r : x.Forms t} {n : x.Pages m}

def RawD.jD (rd : x.RawD s r) (i) := (rd i).jacket

def RawEp.jA (re : x.RawEp s hp r n) (i j) := (re i j).jacket

variable (x) in
def twins (v : t.Valid) (rd : x.RawD s r) (re : x.RawEp s hp r n)
    (z : ∀ i, (x.isle i).v.a.Ends x.cabin.J)
    (i) : t.Twin s (x.host i) where
  valid := v
  polished := hp
  T := r.tray i
  d := r i
  n j := n ⟨i,j⟩
  z := z i
  JD := rd.jD i
  JA := re.jA i

variable [VelocityKit.{0}]
variable {U : UFrame I} {f : Face} {e : Bool} {d : Deck U}

namespace Status

theorem rawD (h : x.Status t f d r)
    (s : g.Shop) [JacketKit] (c : m.toPodium.Charter s) : x.RawD s r :=
  fun i => ((t.charter _ c).key _).shiny.toReady.garbed c.ready.on (h.sound i) rfl

theorem rawEp (h : x.Status t f d r) (k : x.PageOK m e d n)
    (s : g.Shop) [JacketKit] (c : m.toPodium.Charter s) (p : m.Polished) :
    x.RawEp s p r n :=
  fun _ _ => (c.key _).shiny.toReady.garbed c.ready.on (k.sound _) (h.tray_ep k _)

end Status

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

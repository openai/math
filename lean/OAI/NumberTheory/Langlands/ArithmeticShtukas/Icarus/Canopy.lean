module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Vault
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sunday
public import OAI.NumberTheory.Langlands.Casting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Elbow

/-!
# From Elbow raw cargo to the annual price hypotheses

Here we activate the raw cached data used for ambient-wash receipts (`Vault`) and
the PG peg supply (`Patron`). We do not yet activate the actual
Era poses needed for the price evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac
open PIT Supply Place Display Alps Coat

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}
structure Packed (k : x.Voyages) (n : x.Fleet) (T : I → Tray) : Prop
    extends x.Welcome where
  sound : ∀ᶠ i in U.f, (x.old.recs i).Sound
  tray : ∀ᶠ i in U.f, x.old.tray i = T i
  cargo : Cargo k n
  trayD (c j) : (n c j).tray = x.secondTray T j
  trayA (e j) : (x.pages e j).tray = x.secondTray T j
  soundD (c j) : (n c j).Sound
  soundA (e j) : (x.pages e j).Sound
  helix (e) : (k e).Valid

variable (x)

structure Welkin : Prop where
  charter : x.m.toPodium.Charter x.s
  sep (a) : Display.Separable a x.t.pod

variable {x} (w : x.Welkin)

namespace Welkin

include w

theorem on : x.g.costumer.On := w.charter.ready.on

theorem key (c j) : (x.tailor c j).Key x.s :=
  (x.t.charter _ w.charter).key _

theorem readyD (c j) : (x.actor c j).Ready := (w.key c j).shiny.toReady

theorem readyA (e j) : ((x.finish e).actor j).Ready :=
  (w.charter.key _).shiny.toReady

theorem ports : x.Ports where
  staffed c j := (w.readyD c j).toStaffed
  sep _ := w.sep _

end Welkin

theorem still (x : Atlas F B U V) (c j) : Still (x.actor c j) (x.dye c j) where
  map f := x.t.wire_ok _ _ _ _ f
  join := x.t.wire_mul_ok _ _ _ _
  one := x.t.wire_unit_ok _ _ _ _

namespace Packed

variable [JacketKit] (h : Packed k n T)

include w h

theorem loft :
    ∀ᶠ i in U.f, Nonempty (Loft x i (T i)) := by
  filter_upwards [h.sound, h.tray] with i hi ht
  have nt : (T i).Names := ht ▸ hi.names
  exact ⟨{
    names := nt
    valid := JacketKit.cols nt (w.on.mill nt).valid
    tray := ht
    coat := ((h.ready i).garbed w.on hi ht).jacket }⟩

theorem fuel : ∀ᶠ i in U.f, Nonempty (Fuel k n i (T i)) := by
  filter_upwards [h.cargo, h.loft w] with i hi ht
  exact hi.elim fun s hs => ⟨⟨ht.some, s, hs⟩⟩

theorem garbD (c j) : (x.actor c j).Garbed (n c j) (x.secondTray T j) :=
  (w.readyD c j).garbed w.on (h.soundD c j) (h.trayD c j)

theorem cached : Nonempty (Cache k n T) :=
  ⟨{ ports := w.ports
     good i := Nonempty (Fuel k n i (T i))
     ae := h.fuel w
     fuel _ := Nonempty.some
     tray := h.trayD
     sound := h.soundD
     key := w.key
     still := x.still
     caps c j := (h.garbD w c j).jacket
     garbD := h.garbD w
     caps_eq _ _ := rfl
     garbA e j := (w.readyA e j).garbed w.on (h.soundA e j) (h.trayA e j)
     trayA := h.trayA
     helix := h.helix }⟩

end Packed
end Atlas

namespace Elbow
open Supply Place Rush Tyrol Alps
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Channel l y U V} {f : Face} {b : Elbow t hp s x f}
variable {dim : ℕ → ℕ} {M : Model t hp s l y}
variable {k : b.atlas.Voyages} {n : b.atlas.Fleet}

theorem tray (b : Elbow t hp s x f) (j) :
    (x.deck b.i).tray j = b.atlas.secondTray b.d.tray j := by
  simp only [Atlas.secondTray, d, Channel.deck, Deck.tray, Finset.image_singleton]
  rfl

theorem Equipped.packed (h : b.Equipped dim) (g : b.Loaded M k n) :
    Atlas.Packed k n b.d.tray where
  ci := h.tempo.ci
  ready := h.ready
  sound := h.age.sound
  tray := h.tray
  cargo := g.cargo
  trayD c j := ((g.status c).tray j).trans (b.tray j)
  trayA e j := ((h.wings e).tray j).trans (b.tray j)
  soundD c := (g.status c).sound
  soundA e := (h.wings e).sound
  helix e := (g.hoist e).floats.valid

theorem welkin (b : Elbow t hp s x f)
    {H : Fleet B.rates p} (c : t.DayRights s l y H)
    (sep : ∀ a, Separable a t.pod) : b.atlas.Welkin where
  charter := c.mood.charter
  sep := sep

end Elbow

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

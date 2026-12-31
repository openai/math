module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Cargo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Winter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Hoist

/-!
# Elbow joint for a Year-station transition

A seam between Cargo in the raw supply sense and a Tyrol Bronze motion.
Given a chamber (channel and old pad), wings and a fleet with
stipulated recopy behavior, ask that raw cargo and hoist comparisons
give the simultaneous Bronze motion on both wings.
This states an issuance property of a model; not asserting it for
arbitrary models.

The old years satisfy area lighting on the singleton deck, readiness of actors,
and a scale crossover (toward the channel) on tokens.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter
open scoped Ac
open LatticeModifications Place Supply Rush Tyrol Alps

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {x : Channel l y U V} {f : Face}

structure Elbow (t : Timbral m) (hp : m.Polished) (s : g.Shop) (x : Channel l y U V)
    (f : Face) where
  valid : t.Valid
  T : Theme I
  old : Ketch.Deck g.costumer T U
  i : T.Pad U
  wing : Bool → Wing hp s f x old.years i

namespace Elbow

variable (b : Elbow t hp s x f)

abbrev d : Deck U := {b.i.card}

abbrev atlas : Atlas F B U (stage V) where
  S := S
  g := g
  s := s
  p := p
  m := m
  polished := hp
  t := t
  valid := b.valid
  l := l
  y := y
  z := x.isle ∘ Sigma.fst
  b := x.oldLeg
  story := b.T
  old := b.old.reload b.i.data
  pages e := (b.wing e).n

structure Equipped (dim : ℕ → ℕ) : Prop where
  alpine : x.Alpine f
  area (c) : (x.hall c).Area f (x.deck b.i)
  pal : b.i.pal = f
  tempo : b.i.tempo.Valid
  wings (e) : (b.wing e).Valid e
  ready (j) : (b.old.actor j).Ready
  age : b.old.years.Age U b.old.buttons dim b.d f b.i.data
  tray : ∀ᶠ j in U.f, b.i.data.tray j = b.d.tray j
  crossover : ∀ᶠ j₀ in U.f, ∀ c (j : StageIdx J), ∀ a ∈ (b.i.data.tray j₀).kit.tokens,
    (b.i.data j₀).scale.factor a = ((((x.hall c).patch t) j).scale (b.i.data.tray j₀)).factor a

structure Loaded (M : Model t hp s l y) (k : b.atlas.Voyages) (n : b.atlas.Fleet) :
    Prop where
  cargo : Atlas.Cargo k n
  hoist (e) : (k e).Hoist .direct f (b.wing e).go
  status (c) : (x.hall c).Status t f (x.deck b.i) (n c)
  scale (c j) : (n c).scale j = b.i.data.scale (x.oldLeg.base j)
  pairs (c c' : Cabin) (ρ : c'.Reindex c) :
    M.paint (x.hall c) ρ (n c) = n c'

abbrev Delivered (M : Model t hp s l y) : Prop :=
  ∃ z : Bronze M f x b.old.years b.i, z.Lifts b.wing

variable {b} {dim : ℕ → ℕ}

/-- Episode-wing pages also fit after a cabin burst. -/
lemma Equipped.page (h : b.Equipped dim) (c : Cabin) (e : Bool) :
    (x.hall c).PageOK m e (x.deck b.i) ((b.wing e).n.pull Sigma.fst) := by
  have r := (h.wings e).pull (c.fstBurst (stage V)) (h.area c).sync
  exact ⟨r.ok, r.tray, r.sound⟩

end Elbow

/-- Issuance hypothesis for Bronze from raw cargo. -/
def Yields (M : Model t hp s l y) (dim : ℕ → ℕ) : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    {x : Channel l y U V} {f : Face} {b : Elbow t hp s x f},
    b.Equipped dim →
    ∀ {k n}, b.Loaded M k n →
    b.Delivered M

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

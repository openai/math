module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Orchestra
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Barque

/-!
# Carousel pass ⇒ raw lift
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open PIT Supply Place Display Lander Alps Coat

set_option backward.isDefEq.lazyProjDelta false

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable [JacketKit]
variable {Fl : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Fleet B.rates x.p} (day : x.t.DayRights x.s x.l x.y Fl)

abbrev Paints (n : x.Fleet) : Prop :=
  ∀ (c d : Cabin) (ρ : d.Reindex c), (x.rise c).paint x.valid ρ (n c) = n d

namespace Cache

abbrev route (z : Cache k n T) (f : Face) : z.Carousel f where
  ep c e w := (z.raw c).ferry day V f e w (x.finalPages c e)
  recore {c d} ρ w v _ :=
    (z.raw c).swirl ρ (z.raw d) x.valid V f (x.rise c).W₀ w v

def Delivery (z : Cache k n T) {f} (g : x.Crossing f) : Prop :=
  ∃ p, (z.route day f).Rides g p

end Cache
end Atlas

namespace Elbow
open Rush Tyrol

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
variable [JacketKit] {Fl : Fleet B.rates p}
variable {day : t.DayRights s l y Fl}

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Channel l y U V} {f : Face} {b : Elbow t hp s x f}
variable {k : b.atlas.Voyages} {n : b.atlas.Fleet}

lemma lift (z : Atlas.Cache k n b.d.tray)
    (h : z.Delivery day b.crossing) (raw : ∀ c, (x.hall c).RawD s (n c)) :
    (inlay day b n raw).Lift b.wing := by
  obtain ⟨a,h⟩ := h
  exact ⟨1, a, h.passport,
    fun c => ⟨_, _, h.padded, h.pass c⟩,
    h.ep, fun _ _ => h.recore⟩

end Elbow
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

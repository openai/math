module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.OpenAir.Law
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Wake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Lawn

/-!
# End assembly

Putting together the run. Here we have resonance receipts from the
crossing and launch credentials from Day. Across EP it's refrain at
any patron; across recore we need a stable patron. That single patron
then works everywhere.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open _root_.CategoryTheory DG Emission Lab Probe
open PIT Supply Place Display Lander Alps Coat

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable [JacketKit] [Dust.ChartKit]

variable [Horizon] [CairnKit] [OpenAir] [PlazaKit] [VaultKit]
variable [DayLaw] [Bare.Hand] [BareLaw] [WickKit]
variable [Cart.Design.VintageLaw] [Cart.Design.AnvilLaw] [PGKit]
variable [PricingAPI] [PrismLaw] [SealLaw] [MintLaw]

namespace Atlas
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {Fl : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Fleet B.rates x.p} (day : x.t.DayRights x.s x.l x.y Fl)

lemma Orchestra.delivery {μ : Mist x.l x.y x.t} (snow : Snowman day μ)
    (sep : ∀ a, Separable a x.t.pod)
    {f} {g : x.Crossing f} {D : Deck V}
    (h : Orchestra k n T g) (pa : Paints n)
    (stay : ∀ a, (x.rise a).Stay x.t f D (n a))
    (z : Cache k n T) : z.Delivery day g := by
  obtain ⟨m,st⟩ := PGKit.stable z f
  obtain ⟨s,w⟩ := Cart.Design.AnvilLaw.sound ⟨f,dims x.S⟩
  let p : Program x.S f := ⟨s,w⟩
  have half (c : Cabin) : z.Halfway p ((z.route day f).ep c) :=
    OpenAir.halfway sep snow z p (h.stage c).some
  have b := h.bound p z
  have spr : Cache.Carousel.Spring p (z.route day f) m g :=
    ⟨h.tuned.resonance,h.taper,b,(h.frost p b).dawn b,
      m.ripple z (CairnKit.cairn snow sep) st pa stay (fun c => (half c).small)⟩
  exact (spr.runs half (h.vault z)).rides

end Atlas

variable {S : FieldSetup F} {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop} {Fl : Fleet B.rates p}
variable {day : t.DayRights s l y Fl}

theorem finale {μ : Mist l y t}
    (snow : Snowman day μ) (sep : ∀ a, Display.Separable a t.pod) :
    Barque day := by
  intro I J U V x f b M k n h w pa raw
  have o := h.orchestra day w sep
  obtain ⟨z⟩ := o.cache
  exact Elbow.lift z
    (o.delivery day snow sep pa (D := x.deck b.i) (fun c => (h.showtime w c).stay) z)
    raw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

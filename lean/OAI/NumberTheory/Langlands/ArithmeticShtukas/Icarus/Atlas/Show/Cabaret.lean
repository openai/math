module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Festival
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Bank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FerryLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenSummons.Agen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PorcelainSummons.Porcelain
import OAI.NumberTheory.Langlands.ArithmeticShtukas.FerryTrip
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Domestic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GlassStone

/-!
OpenAir: activate a single D cabin of the annual crossing.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open LatticeModifications
open scoped Ac
open _root_.CategoryTheory DG Emission Lab Probe
open PIT Supply Place Display Alps Coat
open Atlas

-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

namespace Atlas.Show

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {Fl : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Fleet B.rates x.p} {day : x.t.DayRights x.s x.l x.y Fl} {μ : Mist x.l x.y x.t}
variable (z : Atlas.Cache k n T) {f : Face} {c : Cabin} (p : Program x.S f) (s : Show n f c)

/-- Florin silver at the *exact* note represented in the D folio. -/
theorem admission (b : Florin.Bank μ day) :
    Florin.Silver μ day s.stay (x.rise c).W₀ (s.thin day).note :=
  b.silver _ _ (.thin s.stay) (EventuallyEq.refl _ _)

section Sunshine
variable [Forge.DialLaw] [PlazaKit]
include s

/-- Calibrate on D itself, using the Minting contract on the full graph of seeds. -/
theorem sunny (b : Florin.Bank μ day) (w : x.ways c) :
    z.ClearDay p.tablet w ∧ (z.carriage f w).Small := by
  have cash := (s.admission b).cash w
  have ready := cash.ready (.id _)
  obtain ⟨_, polish⟩ := ready.polished
  have v := cash.valid (.id _)
  exact Atlas.Cache.season p.tablet w polish v (ready.clutch _ _ _ v)

end Sunshine

/-- Porcelain's D-side glass mechanism; compare its use on the EP side
in `Arena.cast_retail` (`../../../../Pour`). -/
theorem green [Bare.Hand] (m : (s.thin day).Manor) (v : (s.thin day).Vitrified) :
    Verdant n f c := by
  let a := s.thin day
  have dock : Bare.Dock a.old.st a.office.lamp :=
    ⟨m.key.aboard, fun _ _ => rfl, fun _ => rfl⟩
  have ready := Bare.Hand.ready (v := a.office.toViewer) dock
  exact {
    glass := dock.clearGlass
    tight := fun hp => (v.stout (v.valuable hp)).toTight
    full := fun hp => ready.fullWindow (v.valuable hp)
  }

open Atlas.Cache
variable [Horizon] [Forge.DialLaw] [Cart.SailLaw] [SealLaw]

/-- Rehearse a refrain on a D-EP trip. Any Royal seat (in particular, any
episode shop) can be used for the post. -/
theorem encore (b : Florin.Bank μ day) (ferry : FerryLaw day)
    (h : z.Splendor p.tablet) (v : Vault z) (m : z.Patron f)
    (e : Bool) (w : x.spin c) (royal : (s.manor day z).Royal e w) :
    m.Refrain (z.carriage f (x.epi e w)) e
      ((z.raw c).ferry day V f e w (x.finalPages c e)) := by
  let trail := s.trail day e w
  obtain ⟨r, sea, tr⟩ := ferry s.stay trail
  refine Patron.refrain h m _ royal v _ ?_ ?_
  · exact (UnitPrice.iff_passport sea.left.bounded sea.right.bounded).mpr tr.fare
  -- Minting between D and EP for the *same* crossing.
  have rig := Arena.Trail.Rigging.of_wire (k := trail) (r := r) (u := .id _)
    ((s.admission b).epic trail trail.policy) (fun _ => rfl)
    (fun _ _ g => g.1) (fun _ _ g => g)
  have fair := royal.route.fair_trip royal.porcelain royal.shop rig
  -- Reroute: this trip too can deliver that enhanced map, the ferry.
  have play := Cart.Market.setup (m := trail.cross r (.id _))
    fair sea.opens sea.dense sea.left sea.right tr
  -- Here the post is definitionally the one to be used in Icarus's concord.
  exact ⟨r, royal.route.trip royal.porcelain royal.shop rig, rfl, _, play⟩

variable [PlazaKit] [Bare.Hand] [AgenSummons] [PorcelainSummons] [FlorinLaw]
include s

theorem halfway (sep : ∀ a, Display.Separable a x.t.pod) (snow : Snowman day μ)
    (ferry : FerryLaw day) :
    z.Halfway p (c := c) (fun e w => (z.raw c).ferry day V f e w (x.finalPages c e)) := by
  have run : Story μ day (s.thin day) := Tale.story (.thin s.stay)
  have b := FlorinLaw.bank sep snow
  have v := PorcelainSummons.porcelain sep snow run
  exact {
    verdant := s.green (AgenSummons.manor run) v.toVitrified
    day w := (s.sunny z p b w).1
    small w := (s.sunny z p b w).2
    ep h vault m e w :=
      let k := s.trail day e w
      s.encore z p b ferry h vault m e w
        ⟨k.airmail, (v.retail k).some, v⟩
  }

end Atlas.Show

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

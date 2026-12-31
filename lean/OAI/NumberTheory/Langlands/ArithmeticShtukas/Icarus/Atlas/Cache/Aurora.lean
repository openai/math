module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Vellum
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Spruce

/-!
# Launch a Bronze motion at a native pose

Here "native" means an epic pose or a slot pose with identity
reindex and Cool data.

The Broadcast launch proceeds at such a pose via OLD pricing in
a common target heart with D's pricing. One arm (Epic or Slot) suffices
for this. For the Epic triangle, the chosen Epic pose therefore plays
two roles — as well as launching via the Old→D peg ratio yoke on that
pose, we'll turn to a comparison between D and Actual (in the extension
of that Epic receipt to the Actual side). Thus launch alone doesn't yet
give that triangle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac
open _root_.CategoryTheory DG Emission Lab Probe
open PIT Supply Place Display Alps Coat

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}
namespace Cache

variable (z : Cache k n T) (b : Tablet)

abbrev window (b : Tablet) := b.d.f.window b.d.f

structure Dawn : Prop where
  source : Source (S := x.east b.d.f) (x.gate b.d.f)
  plays : Airplay (S := x.east b.d.f) (window b) (x.gate b.d.f) _
    (((x.folioO b).count.roll (x.plot b.d.f)).pre (x.gate b.d.f))
  cover : (window b).Covers b.d.f.cone
  clear : x.clear
  gentle : Gentle b.d.f (x.folioO b)

abbrev noonScene (f : Face) (w : x.ways c) :=
  (z.lawn f w).scene f.cone

structure ClearDay (w : x.ways c) : Prop where
  plays : Airplay (S := z.noonScene b.d.f w) (window b) (.id _) _
    ((folioD n b c).count.roll (z.lawn b.d.f w))
  seat : Seated (z.noonScene b.d.f w)
  safe : (z.left b.d.f w (folioD n b c)).Safe

structure Splendor : Prop where
  bound : Bound z b
  dawn : Dawn (x := x) b
  verdant (c : Cabin) : Verdant n b.d.f c
  day (c : Cabin) (w : x.ways c) : z.ClearDay b w

variable [Horizon] {z b}
variable [PricingAPI] [PrismLaw] [SealLaw] [MintLaw]

namespace Patron

abbrev Launch {f} (m : z.Patron f) (w : x.ways c) :=
  ∃ p, Broadcast (S := x.east f) (T := z.noonScene f w)
    (x.gate f) (.id _) (m.signal c) p

theorem launch (m : z.Patron b.d.f) (w : x.ways c) (r : z.Receipt w) (hr : r.Pays)
    (h : z.Splendor b) : m.Launch w := by
  let g := h.dawn.clear
  let a := h.bound.binding c
  let d := h.day c w
  let dg : Day w a (f := b.d.f) := ⟨h.dawn.gentle,lush (h.verdant c) d.safe⟩
  apply Broadcast.launch h.dawn.source d.seat h.dawn.cover
    (h.dawn.plays.post (f := r.money g) (r.haze g).scales) d.plays ((m.pigeon c).full _)
  exact (m.stripes g r dg hr).yoke

theorem launch_epi (m : z.Patron b.d.f) (v : Vault z)
    (h : z.Splendor b) (e) (s : x.spin c) :
    m.Launch (x.epi e s) := by
  obtain ⟨r,hr,-⟩ := v.ep c e s
  exact m.launch _ r hr h

theorem launch_slot (m : z.Patron b.d.f) (v : Vault z)
    (h : z.Splendor b) (e) (p : x.pack c) (hp : x.Cool p) :
    m.Launch (x.slot e p) := by
  obtain ⟨r,hr⟩ := v.slot c e p hp
  exact m.launch _ r hr h

end Patron
end Cache
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

module

public import OAI.NumberTheory.Langlands.WireSys.Crystal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Freight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Chandler.Pigeon

/-!
# Freight for licensed cases

The passive launches prescribe the plans through the hatch.
Use passive facets also through that hatch. The needed plan comparison
for Icarus is at the junction level, so the ae prescription suffices.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)

namespace Chandler

open ArcRY Rush

variable {W S s} [W.Reception] [(W.T.levelLock S).CanFold]
variable (c : Chandler W) (h : c.d.p ∉ S) (z : Skipper W S s)
variable {y : s.Packet} (r : Passage c.d.p y U V)
variable (p : Spark g) (i : (W.G S s).Pad U)

namespace Case

open Icarus WireSys

variable {c z r p i} (b : c.Case z r p i)

abbrev hold : Hold b.atlas (W.gsys S s) :=
  fun j => c.hatch h r j.1

abbrev bill (j : I) : Bill b.atlas (W.gsys S s) j :=
  ⟨i.data j, z.sticker⟩

abbrev cell (C : Cabin) (j : StageIdx J) := b.hold h j C

/-- Plan prescription at all w, even unrestricted. -/
def Declared (n : b.atlas.Fleet) : Prop :=
  ∀ᶠ i₀ in U.f, ∀ᶠ j in (b.atlas.b.over i₀).f, ∀ C w,
    (n C).plan j w = (b.cell h C j).sp (i.data.plan i₀ w)

abbrev belay (i₀ : I) : Hold.Belay b.atlas (W.gsys S s) :=
  fun C => facet (b.atlas.b.over i₀) (b.cell h C)

variable {b h} [RankQuotients.{0}] [W.T.SecantLaws]

lemma Valid.passive (a : b.Valid h) :
    ∀ᶠ i₀ in U.f, ∀ C, Crystal (b.atlas.b.over i₀) (b.cell h C) := by
  filter_upwards [a.path.escape] with i₀ esc
  intro C
  have raw : Crystal (r.leg.over i₀) (fun j => c.hatch h r j C) :=
    fun x z => W.dist_hatch c.d c.away S h y esc (fun j => (r.band j).a) (fun _ => C) x z
  intro X x y
  exact raw.reindex (tendsto_tail r.leg i₀) x y

theorem Valid.loadable (a : b.Valid h)
    {n : b.atlas.Fleet} (decl : b.Declared h n) :
    ∀ᶠ j in U.f, (b.hold h).Secure j (i.data j) n (b.belay h j) := by
  filter_upwards [decl, a.passive] with i₀ set clear
  have hv (C) : (b.belay h i₀ C).Valid (b.atlas.b.over i₀) :=
    Crystal.valid (f := b.cell h C) (clear C)
  refine ⟨hv, ?_, ?_⟩
  · intro C X z
    exact facet_own _ (b.cell h C) z
  intro C w _
  exact (hv C).congr (facet_own _ _ _) (set.mono fun _ h => (h C w).symm)

/-- Delivery after ae old year. The case Soundings justify both twist
validities that the milk requirement is allowed to request. -/
theorem Valid.cargo (a : b.Valid h) (light : z.Lamp)
    {n : b.atlas.Fleet} (decl : b.Declared h n) :
    Atlas.Cargo b.voyages n := by
  have blow (e) : ∀ᶠ j in U.f, ((b.k e).twist j).Valid ((Service.tail r.leg).over j) :=
    (b.tip e).hoist.floats.valid.blow
  filter_upwards [a.full, a.loadable decl, (light.age a.short a.active).sound,
    eventually_all.mpr blow] with j give hκ hs hv
  have he : (b.bill j).Valid := ⟨rfl, imprint_key light.key z.v hs⟩
  exact (b.hold h).opens he hκ (give hv)

end Case
end Chandler

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

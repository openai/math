module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Festival

/-!
# Credentials of a loaded Elbow

Any cabin's Era enters the Show. In particular Age before and
after the repetition prescribed by the endpoint.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac
open PIT Supply Place Display Alps Coat

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {f : Face}

structure Tuned (k : x.Voyages) {f} (g : x.Crossing f) : Prop where
  old : Wick.Prime x.old f
  fresh (e) : Wick.Prime (x.finish e) f
  ready (i) : (x.old.actor i).Ready
  steady (e j) : ((x.finish e).actor j).Ready
  hoist (e) : (k e).Hoist .direct f (g e)
  echo (e) (c : Cabin) : ∃ n, (x.finish e).years.Again (c.fstBurst V)
    (x.finish e).buttons n f (x.pages e)

/-- Logical ingredients on a fleet assembled before linking to the three Era legs. -/
structure Orchestra [VelocityKit.{0}] (k : x.Voyages) (n : x.Fleet) (T : I → Tray)
    {f} (g : x.Crossing f) : Prop where
  packed : Packed k n T
  welkin : x.Welkin
  taper : x.Taper
  tuned : Tuned k g
  concordant : Concordant x n ⟨f,dims x.S⟩
  stage (c : Cabin) : Nonempty (Show n f c)

namespace Orchestra
variable [VelocityKit.{0}] {g : x.Crossing f} (h : Orchestra k n T g)
include h

theorem cache [JacketKit] : Nonempty (Cache k n T) :=
  Packed.cached h.welkin h.packed

theorem bound [JacketKit] [Dust.ChartKit] [Cart.Design.VintageLaw]
    (p : Program x.S f) (z : Cache k n T) : Bound z p.tablet :=
  concord z h.packed h.welkin h.concordant

theorem vault [Horizon] [VaultKit] (z : Cache k n T) : Vault z :=
  VaultKit.honors z h.packed.toWelcome

end Orchestra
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

variable {Fl : Fleet B.rates p} (day : t.DayRights s l y Fl)

abbrev crossing (b : Elbow t hp s x f) : b.atlas.Crossing f :=
  fun e => (b.wing e).go

namespace Equipped
variable (h : b.Equipped dim)
include h

lemma taper : b.atlas.Taper :=
  have j : ∀ᶠ i in V.f, (x.isle i).Span :=
    h.alpine.open'.filled.mono h.alpine.open'.span
  (V.bindFst _).tendsto.eventually j

lemma wide (c : Cabin) : (x.hall c).Wide (stage V) :=
  h.taper.mono fun _ hz => hz.wide

abbrev showtime (g : b.Loaded M k n) (c : Cabin) : Atlas.Show n f c where
  deck := x.deck b.i
  stay := ⟨g.status c, fun e => ⟨_, h.page c e⟩, h.wide c⟩
  page := h.page c

include day

lemma finale (e : Bool) :
    (b.atlas.finish e).years.Age (stage V) (b.atlas.finish e).buttons (dims S)
      (x.deck b.i) f (b.atlas.finish e).recs :=
  letI := h.tempo.ci
  have j := h.area U.cabin
  ((day.house.hearth (j.permit.outer.season e) (h.wide U.cabin)).lights j.under
    ((j.permit.atCard _ (j.valid.first_mem j.nonempty)).mono fun _ u => u.season e))
      (h.wings e).ok j.face j.covers

lemma tuned (g : b.Loaded M k n) (w : b.atlas.Welkin) : Atlas.Tuned k b.crossing where
  old := ⟨_,_,h.age⟩
  fresh e := ⟨_,_,h.finale day e⟩
  ready := h.ready
  steady := w.readyA
  hoist := g.hoist
  echo e c := ⟨_, ⟨_, h.finale day e⟩, _,
    (h.page c e).age day (h.wide c) (h.area c)⟩

end Equipped

include day in
lemma Equipped.orchestra (h : b.Equipped (dims S)) (g : b.Loaded M k n)
    (sep : ∀ a, Separable a t.pod) : Atlas.Orchestra k n b.d.tray b.crossing :=
  let w := b.welkin day sep
  { packed := h.packed g
    welkin := w
    taper := h.taper
    tuned := h.tuned day g w
    concordant := h.concordant g
    stage c := ⟨h.showtime g c⟩ }

end Elbow

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

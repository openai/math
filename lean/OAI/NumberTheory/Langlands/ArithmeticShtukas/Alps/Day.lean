module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sunday

/-!
# D year age

Status with Sunday rights gives a D age, and each EP episode also
an Actual age. No story requirement. The key geometry is that the
corner seasons hold through every deck epoch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}


open Lander

abbrev dims (S : FieldSetup F) (_ : ℕ) := S.clock.totalDim

variable {Flt : Fleet B.rates p} {d : Deck U}

namespace Rise

variable (x) in
abbrev Wide (U : UFrame I) := ∀ᶠ i in U.f, 1 ≤ x.W₀ i

abbrev dButtons (x : Rise l y I) (t : Timbral m) (s : g.Shop) :=
  (x.run t s x.W₀).buttons

abbrev epButtons (x : Rise l y I) (s : g.Shop) (hp : m.Polished) :=
  (x.replica s hp).buttons (fun i => Cloud.normalize (x.W₀ i.1))

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
lemma Area.sunshine (h : x.Area f d) :
    Timbral.Sunshine U f x.host d :=
  ⟨fun i => (x.isle i).z false, fun i => (x.isle i).venue false,
    ⟨h.permit.outer.balmy, h.permit.outer.stays _,h.permit.outer.season _⟩,
    fun a ha => (h.permit.atCard a ha).mono fun _ j => ⟨j.balmy,j.stays _,j.season _⟩⟩


section year

variable (c : t.DayRights s l y Flt)
variable (wide : x.Wide U)
include c wide

lemma Area.sunday [SundayKit] (h : x.Area f d) :
    t.Sunday s U x.host d x.W₀ :=
  SundayKit.holiday c h.sunshine h.singleton.le h.under wide

lemma Status.age [SundayKit] (h : x.Status t f d r) :
    (x.dYears t s).Age U (x.dButtons t s) (dims S) d f r :=
  (h.sunday c wide).lights h.ok h.face h.covers

variable {n : x.Pages m} {e : Bool}

lemma Area.burst_lights (h : x.Area f d) :
    Lights (B.fuel S) (x.replica s c.mood.polished)
      (fun i => Cloud.normalize (x.W₀ i.1)) (x.deck d) (x.book m e) :=
  have b := h.burst
  (c.house.hearth (b.permit.outer.season e)
    ((x.cabin.fstBurst U).tendsto.eventually wide)).lights b.under
      ((b.permit.atCard _ (b.valid.first_mem b.nonempty)).mono fun _ j => j.season e)

lemma PageOK.age (a : x.Area f d) (h : x.PageOK m e d n) :
    (x.epYears s c.mood.polished).Age (x.burst U) (x.epButtons s c.mood.polished)
      (dims S) (x.deck d) f n :=
  (a.burst_lights c wide) h.ok a.face a.burst.covers

lemma Area.burst_sunlit [CableKit] (h : x.Area f d) :
    Sunlit (B.fuel S) (x.replica s c.mood.polished)
      (fun i => Cloud.normalize (x.W₀ i.1)) (x.deck d) (x.book m e)
      (fun i => (x.yaw e i).sched) :=
  have b := h.burst
  (c.cafe.day c.house.toWarm (b.permit.outer.season e)
    ((x.cabin.fstBurst U).tendsto.eventually wide)).lights b.under
      ((b.permit.atCard _ (b.valid.first_mem b.nonempty)).mono fun _ j => j.season e)

end year
end Rise

namespace Arena
variable {a : Arena x t s U f D ι}

structure Ages (a : Arena x t s U f D ι) : Prop where
  year : (x.dYears t s).Age U (x.dButtons t s) (dims S) a.deck f a.r
  trail (p : a.Trail) :
    (x.epYears s a.hp).Age (x.burst U) (x.epButtons s a.hp) (dims S) (x.deck a.deck) f p.n

lemma Ground.ages [SundayKit] (c : t.DayRights s l y Flt) (h : a.Ground) : a.Ages where
  year := h.status.age c h.span
  trail p := (h.ok p.seen).age c h.span h.status.toArea

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

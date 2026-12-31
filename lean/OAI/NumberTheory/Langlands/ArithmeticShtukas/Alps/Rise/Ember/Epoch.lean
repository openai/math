module

public import OAI.NumberTheory.Langlands.Years
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.DayRights.Wake

/-! Fix an epoch across the two record files. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

noncomputable section

namespace Ember

open Timbral DayRights

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m} {x : Rise l y I}
variable {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}


abbrev venues (x : Rise l y I) (e : Bool) :=
  fun i => (x.isle i).venue e

abbrev turns (e : Bool) (s : x.Orbit) : Host.Posts x.host :=
  fun j => x.turns e s j.1 j.2

abbrev atmo {U : UFrame I} (d : Deck U) (i : I) := d.epoch.inn i

structure Solvent (f : Face) (d : Deck U) (r : x.Forms t) (e : Bool) (n : x.Pages m)
    (i : I) (b : Terrain l y) : Prop where
  status : x.Status t f d r
  page : x.PageOK m e d n
  corner : x.base.Good (atmo d i) f
  bill : Manifest (atmo d i) f x.host (fun _ => 1) r
    (fun j => (x.isle j).z e) (venues x e) (d.tray i) d.tray b
  checks : Agenda.Checks (x.book m e).agenda (x.burst (atmo d i))
    (fun j => (d.tray j.1).sigils) n.plan
  rated : ∀ᶠ j in (atmo d i).f, ∀ a ∈ (d.tray j).kit.tokens,
    (r.scale j).factor a = ((x.patch t).scale j (d.tray j)).factor a

theorem solvent (h : x.Status t f d r) (k : x.PageOK m e d n) :
    ∀ᶠ i in U.f, ∃ b, Solvent f d r e n i b := by
  filter_upwards [h.permit.inner h.valid h.nonempty, h.valid.race, h.under.race_on,
    h.ok.checks d Finset.Subset.rfl h.nonempty,
    d.epoch.eventually_iff.mp h.ok.scale, k.years h.toArea] with i c race o g rate g'
  obtain ⟨b,fb,cb⟩ := (c.season e).limit
  exact ⟨b, h, k, c,
    { fair := ⟨c.balmy,c.stays e,c.season e⟩
      climate := cb
      fits := fb
      one := h.singleton.le
      wide := .of_forall (fun _ => le_rfl)
      race := race
      on := o.2
      sound := .of_forall fun j => ⟨h.sound j,h.tray j⟩
      checks := g },
    g', rate⟩

namespace Solvent
variable {i : I} {b : Terrain l y} (z : Solvent f d r e n i b)
include z

theorem guest (s : x.Orbit) :
    Host.Welcomes (atmo d i) f x.host (turns e s) (wv _ (venues x e)) b := by
  exact ⟨(z.corner.reindex (x.cabin.fstBurst (atmo d i))).turn e (fun j => s j.1 j.2),
    z.bill.ep.climate⟩

variable {A : Badges}

theorem chosen (sa : A ⊆ (d.tray i).badges) (ne : A.Nonempty) :
    PaidOut (atmo d i) x.host A (liveZoom d.tray) m (wv _ (venues x e))
      (fun j => (n j).plan _) := by
  have se : ∀ᶠ j in (x.burst (atmo d i)).f, A.withZoom (liveZoom d.tray j.1) ⊆ (d.tray j.1).sigils :=
    (x.cabin.fstBurst (atmo d i)).tendsto.eventually
      (z.bill.badges.mono fun _ g => Badges.withZoom_mono (sa.trans g.le))
  exact Tender.pass_iff.mp (z.checks.pass se) (z.bill.rate sa ne).single

variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}

theorem stamps (R : t.DayRights s l y H) (o : x.Orbit) (sa : A ⊆ (d.tray i).badges) (ne : A.Nonempty)
    (w : I → ℝ) (pos : ∀ j, 0 < w j) (wide : ∀ᶠ j in (atmo d i).f, 1 ≤ w j) :
    t.Arrives R.amber.valid (atmo d i) x.host (turns e o) (dues x.host (liveZoom d.tray) A B)
      (t.coins x.host g (liveZoom d.tray) A w pos
        (t.submit x.host A _ (fun j => (r j).plan _)))
      (wages x.host g (liveZoom d.tray) A w pos (fun j => (n j).plan _)) :=
  R.amber.arrives z.corner.balmy (z.bill.rate sa ne) (z.guest o) R.mood z.bill.fits
    (z.bill.year_pass sa ne) (z.chosen sa ne) wide pos

end Solvent

end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

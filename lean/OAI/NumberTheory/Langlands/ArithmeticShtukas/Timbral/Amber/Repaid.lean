module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Recore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Calendar
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Hull
public import OAI.NumberTheory.Langlands.LatticeModifications.Sprint

/-!
# Rehousing D calendars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)

open Supply
variable [VelocityKit.{0}]
variable {I : Type} (U : UFrame I) (f : Face) (x : I → Host l y)


variable {b : I → Cabin} (j : ∀ i, (b i).Reindex (x i).2)

namespace Amber
variable {t U f x}

theorem replays
    (h : t.Amber l y) (fair : FairDays U f x)
    {A : Badges} {z}
    (r : Tender.Rate U f A z) (p : t.Pot x A z) (paid : t.Passes U x A z p) :
    t.Passes U (rehouseAll x b) A z (fun i => t.rehouse h.valid _ (j i) (p i)) := by
  let y := rehouseAll x b
  apply (h.passes (x := y) fair r _).mpr
  refine (h.calendar fair r).replays j (.of_forall ?_) ((h.passes fair r _).mp paid)
  intro i e _ k u
  exact t.rehouse_floor h.valid _ (j i) (p i) u

theorem recopy_checks
    (h : t.Amber l y) (fair : FairDays U f x)
    {k : (t.theme x).Records} {w} (r : Tender.Fast U f w)
    (ok : Agenda.Checks (t.patch x).agenda U w k.plan) :
    Agenda.Checks (t.patch (rehouseAll x b)).agenda U w (t.recopy h.valid x j k).plan := by
  obtain ⟨A,z,r,hz⟩ := r
  refine (Tender.checks_iff (p := t.purse _) hz _).mpr fun a ha s =>
    replays j h fair ⟨r.sub ha,s⟩ (fun i => k.plan i _) ?_
  exact (Tender.checks_iff (p := t.purse _) hz k.plan).mp ok a ha s


omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
lemma fast {d : Deck U} (u : d.Under f) :
    ∀ᶠ i in U.f, Tender.Fast (d.epoch.inn i) f (fun j => (d.tray j).sigils) := by
  filter_upwards [u.race_on, u.valid.race] with i r q
  exact ⟨_,_,r.2, q.sync.mono fun _ k => congrArg (Badges.withZoom · _) k.badges.symm⟩

theorem recopy_ok
    (h : t.Amber l y) {d : Deck U} (u : d.Under f)
    (fair : ∀ a ∈ d, ∀ᶠ i in U.f, FairDays (a.tempo.regime.lo.inn i) f x)
    {k : (t.theme x).Records} (ok : (t.patch x).OK d k) :
    (t.patch (rehouseAll x b)).OK d (t.recopy h.valid x j k) where
  on := ok.on.mono fun i => t.repost_on h.valid _ (j i)
  tray := ok.tray
  scale := ok.scale
  checks d' s n := by
    have v := u.subset s n
    filter_upwards [fast v, ok.checks d' s n, fair _ (s (v.valid.first_mem n))]
      with i r q c using recopy_checks j h c r q

end Amber
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral


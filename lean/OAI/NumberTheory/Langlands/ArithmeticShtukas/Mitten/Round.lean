module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Day


/-!
# Racing records at fixed tray
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

section
open Lander Supply Costume Emission

variable {I : Type} (U : UFrame I) {S : Theme I} (P : S.Patch)
    (f : Face) (n : S.Records) (T : Tray)

/-- One racing day, at exactly the tray recorded. Cf. Lander.Day,
without terrain and allowing every year a different script. -/
structure Round : Prop where
  ci : U.CI
  race : T.Race U n.tray
  face : T.badges.face ⊆ f
  sound : ∀ᶠ i in U.f, (n i).Sound
  checks : Agenda.Checks P.agenda U (fun i => (n.tray i).sigils) n.plan

namespace Round
abbrev zoom := fun i => (n.tray i).badgeZoom
variable {P U f n T}
variable (h : Round U P f n T)
include h

lemma on : Terrain.On U f T.badges (zoom n) :=
  ⟨h.face,h.race.flight⟩

lemma packs :
    ∀ᶠ i in U.f, (n i).Sound ∧ T.badges ⊆ (n.tray i).badges :=
  (h.sound.and h.race.sync).mono (fun _ a => ⟨a.1,a.2.badges.le⟩)

lemma behind {A M} (a : A ⊆ T.badges) (m : M ⊆ T.badges)
    (lag : lags T M A) :
    Terrain.Behind U (zoom n) M A := by
  intro j jmem
  obtain ⟨b,bmem,fast⟩ := (h.on.flight.mono m).fastest jmem
  obtain ⟨hb,be⟩ := Badges.mem_atSlot.mp bmem
  obtain ⟨c,hc,ce,g⟩ := lag b hb
  have over := (h.race.lags (m hb) (a hc)).mp g
  refine ⟨c,Badges.mem_atSlot.mpr ⟨hc,ce.trans be⟩,?_⟩
  intro b' mem
  rcases eq_or_ne b' b with rfl | ne
  · exact over
  · exact over.trans (fast b' mem ne)

end Round

variable {P U f n T}

theorem rounds {d : Deck U} (ok : P.OK d n) (under : d.Under f)
    (ne : d.Nonempty) (tray : ∀ i, (n i).tray = d.tray i) :
    ∀ᶠ i in U.f, Round (d.epoch.inn i) P f n (d.tray i) := by
  have trays : n.tray = d.tray := funext tray
  filter_upwards [under.race_on, under.valid.race,
    d.epoch.eventually_iff.mp (ok.sound under.valid), ok.checks d (Finset.Subset.refl _) ne]
    with i on race sound checks
  refine ⟨on.1, ?_, on.2.face, sound, ?_⟩
  · rwa [trays]
  · rw [trays]; exact checks

variable {F : Type} [Field F] [NumberField F] {S₀ : FieldSetup F} {p : Nat.Primes}
  {l : S₀.Scope p} {y : ℕ → S₀.QuakeShape}

lemma Round.rates [SprintKit] (h : Round U P f n T)
    {q : Fuel} (pos : 0 < q.d) (d : q.d = S₀.clock.totalDim)
    {g : Terrain l y} (cl : Terrain.Climate U f (fun _ => g) g)
    {A} (a : A ⊆ T.badges) :
    ∀ᶠ i in U.f, (q.rates g.sched (n.tray i)).unit A = g.bounty q (zoom n i) A := by
  have hue : Schedule.Hues U T.badges (fun _ => g.sched) := (cl.valid h.on).s.hues
  filter_upwards [h.race.sync, (SprintKit.sprint h.race pos hue).2] with i sync align
  rw [align.unit d (sync.badges ▸ a), Terrain.bounty, Terrain.unit_withZoom]
  rfl

lemma Round.passes (h : Round U P f n T) {A : Badges}
    (a : A ⊆ T.badges) :
    Agenda.Pass P.agenda U (fun i => A.withZoom (zoom n i))
      (fun i => n.plan i (A.withZoom (zoom n i))) := by
  apply h.checks.pass
  exact h.packs.mono (fun _ hi => Finset.image_subset_image (a.trans hi.2))

end

open Lander Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m}

variable {I : Type} {U : UFrame I} {x : I → Host l y}
  {n : (t.theme x).Records} {T : Tray} {f : Face}

namespace Round
abbrev proposal (n : (t.theme x).Records) (A : Badges) : t.Pot x A (zoom n) :=
  fun i => n.plan i (A.withZoom (zoom n i))

abbrev seeds (n : (t.theme x).Records) (A : Badges) :=
  t.submit x A (zoom n) (proposal n A)

set_option linter.unusedSectionVars false

lemma approved (h : Round U (t.patch x) f n T) {A} (a : A ⊆ T.badges)
    (card : A.slots.card = 1) :
    t.Passes U x A (zoom n) (proposal n A) :=
  Tender.pass_iff.mp (h.passes a) card

lemma authorizes (amb : t.Amber l y)
    (d : Timbral.FairDays U f x) (h : Round U (t.patch x) f n T)
    {A} (a : A ⊆ T.badges) (card : A.slots.card = 1) :
    t.Credible U x A (zoom n) (seeds n A) :=
  (amb.passes d ⟨h.on.sub a,card⟩ (proposal n A)).mp (h.approved a card)

end Round

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

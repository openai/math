module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.DayRights.Jet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twilight
public import OAI.NumberTheory.Langlands.LatticeModifications.Sprint

/-!
# Flight at one epoch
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
open Lander Costume
variable [QLinear B.N] {g : Foundry B S} (s : g.Shop) {H : Fleet B.rates p}
variable {I : Type} (U : UFrame I) (f : Face)

namespace DayRights
variable {t s} (h : t.DayRights s l y H)
variable (x : I → Host l y) (w : I → ℝ) (r : (t.theme x).Records)
variable (z : Vesper.Ends (Host.env x)) (v : I → Venue l y)

abbrev fieldAt := Vesper.floors (Host.env x) v

abbrev liveZoom (b : I → Tray) (i : I) := (b i).badgeZoom

structure Manifest (bag : Tray) (b : I → Tray) (g₀ : Terrain l y) : Prop where
  fair : FairEnd U f x z v
  climate : Terrain.Climate U f (fieldAt x v) g₀
  fits : Terrain.Fits f g₀
  one : f.slots.card ≤ 1
  wide : ∀ᶠ i in U.f, 1 ≤ w i
  race : bag.Race U b
  on : Terrain.On U f bag.badges (liveZoom b)
  sound : ∀ᶠ i in U.f, (r i).Sound ∧ (r i).tray = b i
  checks : Agenda.Checks (t.patch x).agenda U (fun i => (b i).sigils) r.plan

namespace Manifest
variable {U f x w r z v} {bag : Tray} {b : I → Tray} {g₀ : Terrain l y}
variable (d : Manifest U f x w r z v bag b g₀)
include d

omit [QLinear B.N] in
lemma ep : Host.Welcomes U f x (ad x z) (wv x v) g₀ :=
  (show Vesper.Welcomes _ _ _ _ _ _ from
    (Vesper.Welcomes.reindex ⟨d.fair.stays,d.climate⟩ (Host.fst U x)))


omit [QLinear B.N] in
lemma badges : ∀ᶠ i in U.f, bag.badges = (b i).badges :=
  d.race.sync.mono fun _ k => k.badges

variable {A : Badges}

omit [QLinear B.N] in
lemma rate (sa : A ⊆ bag.badges) (ne : A.Nonempty) :
    Tender.Rate U f A (liveZoom b) where
  toOn := d.on.sub sa
  single := by
    have lt : 0 < A.slots.card := Finset.card_pos.mpr (ne.image _)
    have sub : A.slots ⊆ f.slots := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image_of_mem _ (d.on.face (Finset.mem_image_of_mem _ (sa ha)))
    exact le_antisymm ((Finset.card_le_card sub).trans d.one) lt

omit [QLinear B.N] in
lemma year_pass (sa : A ⊆ bag.badges) (ne : A.Nonempty) :
    t.Passes U x A (liveZoom b) (fun i => (r i).plan _) :=
  Tender.pass_iff.mp
    (d.checks.pass (d.badges.mono fun _ e => Badges.withZoom_mono (sa.trans e.le)))
    (d.rate sa ne).single

include h

lemma end_checks (sa : A ⊆ bag.badges) :
    Agenda.Checks (Tender.agendas (Tender.actual m.outpost (land x v))) (Host.era U x)
      (Tender.lot A (fun j => liveZoom b j.1)) (fun j => (fill x r v m j).plan) := by
  have o := d.on.sub sa
  exact h.mood.checks d.ep.climate d.fits ⟨o.face,o.flight.reindex (Host.fst U x)⟩ _


lemma end_pass (sa : A ⊆ bag.badges) (ne : A.Nonempty) :
    PaidOut U x A (liveZoom b) m (wv x v) (fun j => (fill x r v m j).plan _) :=
  Tender.pass_iff.mp ((d.end_checks h sa).pass (.of_forall fun _ => Finset.Subset.rfl))
    (d.rate sa ne).single

lemma arrives (sa : A ⊆ bag.badges) (ne : A.Nonempty) :
    Tendsto (fun i =>
      h.fare x w r z v i (A.withZoom (liveZoom b i)) /
       (e w i * dues x (liveZoom b) A B i)) U.f (𝓝 0) := by
  have wide : ∀ᶠ i in U.f, 1 ≤ (e w i).val := d.wide.mono fun i k => by
    rw [e, Cloud.normalize_pos (one_pos.trans_le k)]
    exact k
  exact h.amber.arrives d.fair.balmy (d.rate sa ne) d.ep h.mood d.fits
    (d.year_pass sa ne) (d.end_pass h sa ne) wide (fun _ => (e w _).property)


variable [SprintKit]

lemma payeq (sa : A ⊆ bag.badges) :
    ∀ᶠ i in U.f,
      ((B.fuel S).rates (agendaRates x i) (r i).tray).unit A = dues x (liveZoom b) A B i := by
  have aligns : ∀ᶠ i in U.f, (B.fuel S).Aligned (agendaRates x i) (b i) :=
    (SprintKit.sprint d.race h.pos (d.climate.valid d.on).s.hues).2
  filter_upwards [aligns,d.sound,d.badges] with i a hs hb
  rw [hs.2, a.unit rfl (sa.trans hb.le), dues, Terrain.bounty, Terrain.unit_withZoom]
  rfl

variable {h}

lemma small (k : h.Fueling x w r z) (sa : A ⊆ bag.badges) (ne : A.Nonempty) :
    Tendsto (fun j => (jet v k).distErr A j / w j.1 /
      ((B.fuel S).rates (agendaRates x j.1) (r j.1).tray).unit A) (Host.era U x).f (𝓝 0) := by
  refine (tendsto_rows ?_).mp (d.arrives h sa ne)
  filter_upwards [d.wide,d.sound,d.badges,d.payeq h sa] with i hw hs hb pay
  have sub : A ⊆ (r i).tray.badges := by rwa [hs.2, ← hb]
  have shade_eq : A.withZoom (liveZoom b i) = shade (r i) A := by rw [shade,hs.2]
  have ew : (e w i).val = w i := by rw [e, Cloud.normalize_pos (one_pos.trans_le hw)]
  rw [← pay, shade_eq, ew, ← div_div]
  exact ((row_lim v k i A hs.1 sub).div_const _).div_const _


theorem fly (k : h.Fueling x w r z) :
    (jet v k).Excursion (B.fuel S) U bag.badges f f (agendaRates x) 1 g₀ where
  wide := (Host.fst U x).tendsto.eventually d.wide
  sound := ((Host.fst U x).tendsto.eventually d.sound).mono fun _ i => autofill_sound _ i.1.names
  climate := d.ep.climate
  fits := d.fits
  target := (Host.fst U x).tendsto.eventually d.fair.season.fits
  checks :=
    (d.end_checks h Finset.Subset.rfl).mono
      ((Host.fst U x).tendsto.eventually ((d.sound.and d.badges).mono fun i ⟨s,hb⟩ => by
        exact (show (r i).tray.sigils ⊆ bag.badges.withZoom (liveZoom b i) by
          rw [hb,s.2]; exact Finset.Subset.rfl)))
  rate := by
    refine ⟨fun _ => 1, ⟨fun _ _ => one_pos, fun a _ => tendsto_const_nhds.congr ?_⟩, by simp⟩
    exact fun j => (div_self ((agendaRates x j.1).ratio_pos {(default : Badge) with col := a}).ne').symm
  docked := .of_forall (docked v k)
  small _ := d.small k

end Manifest
end DayRights
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral


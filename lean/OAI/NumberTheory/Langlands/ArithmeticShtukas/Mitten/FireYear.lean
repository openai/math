module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Receipt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Coffer.Stove
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.LanderKit.Pack
import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Advance

/-!
# A year of receipts on actual terrain.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open Lander Place Cabinet Supply Emission Chief FieldSetup.Scope
set_option linter.unusedSectionVars false
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    (w : m.Warranty s l H)
variable {Z : Finset ℕ} {σ : Type} (L : Legend l y Z σ)
    (z : Island l y)
    {I : Type} {U : UFrame I}
    {P : Legend.Patch l} {ω : FrostCode S.clock.totalDim} {f r : Face}
variable {w L z}

abbrev zoom (d : Deck U) := fun i => (d.tray i).badgeZoom
abbrev zRecord {T : Theme I} (n : T.Records) := fun i => (n i).tray.badgeZoom

lemma zoom_eq (d : Deck U) {T : Theme I} (n : T.Records)
    (tray : ∀ i, (n i).tray = d.tray i) :
    zRecord n = zoom d :=
  funext fun i => congrArg Tray.badgeZoom (tray i)

namespace Season
variable (h : Season t w L z P ω f)
include h

lemma honest : L.Honest := (h.mild.atEP true).honest

variable (slots : r.slots = Z)
include slots

lemma card : r.slots.card = 1 := slots.symm ▸ h.zone

lemma dim : L.O.dim = r.light (fun _ => S.clock.totalDim) := by
  rw [h.honest.dim]
  simp [Face.light, slots, Nat.mul_comm]

lemma nonempty : r.Nonempty := by
  by_contra hn
  have e : r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have eq := h.card slots
  simp [e, Face.slots] at eq

lemma episodes {d : Deck U} (under : d.Under f) :
    ∀ᶠ i in U.f, (d.epoch.inn i).CI ∧
      ∀ A, payOK r (d.tray i) A →
        Episode t w L z (d.epoch.inn i) (zoom d) A P ω f :=
  under.race_on.mono fun _ hi =>
    ⟨hi.1, fun _ ok => ⟨h, hi.2.sub ok.subset, ok.slots.trans slots⟩⟩

end Season

lemma cover_sub {d : Deck U} (under : d.Under f) (covers : d.Covers r) :
    r ⊆ f := by
  obtain ⟨a,ha⟩ := under.nonempty
  exact (covers a ha).trans (under.sub a ha)


lemma deep_ci {e : I → ℝ} (deep : Tendsto e U.f atTop) : U.CI :=
  ⟨_, tendsto_nat_floor_atTop.comp deep⟩

lemma fixed_season {T : I → Terrain l y} {T₀} (fits : Terrain.Fits f T₀)
    (eq : ∀ᶠ i in U.f, T i = T₀) : Terrain.Season U f T :=
  ⟨eq.mono fun _ e => e.symm ▸ fits, T₀, fits, fits.legal.climate eq⟩

variable (w P ω) in
abbrev Pack := w.tape.Packed H P ω.suit

variable (t L z P ω f r)

structure FireYear (u : Bool) (a : Shooting w.tape U y) : Prop where
  season : Season t w L z P ω f
  pack : Pack w P ω
  atT : a.T = fun _ => z.T u
  wide : 1 ≤ a.W
  booked : a.Booked f
  covers : a.d.Covers r
  slots : r.slots = Z
  tray (i) : (a.m i).tray = a.d.tray i

namespace FireYear

variable {t L z P ω f r} {u : Bool} {a : Shooting w.tape U y}
    (h : FireYear t L z P ω f r u a)
include h

lemma wages : a.Wages H P ω.suit f := h.pack.licenses.wages h.booked

lemma lit : a.run.Lit := h.wages.ground.lit

lemma receipt :
    (foot w L a r (z.T u) h.lit).period = a.period H r L (z.T u) h.lit :=
  foot_period _ _ _ _ _ _ fun i => (h.booked.back i).trans (h.tray i).symm

lemma loc : ∀ᶠ i in U.f, a.T i = z.T u :=
  Eventually.of_forall (congrFun h.atT)


lemma good : (foot w L a r (z.T u) h.lit).period.Good := by
  rw [h.receipt]
  exact h.wages.good (Shooting.palette_of_fixed (h.season.mild.fits u) h.loc
    (h.season.nonempty h.slots) (cover_sub h.booked.under h.covers)
    h.slots.symm (h.season.mild.atEP u))

lemma stove : (foot w L a r (z.T u) h.lit).Stove where
  ci := deep_ci h.booked.deep
  single := h.season.card h.slots
  ground := h.wages.ground
  ready _ := h.pack.house.ready
  deep := h.booked.deep
  printing := h.good.printing
  age :=
    (h.pack.house.hearth (fixed_season (h.season.mild.fits u) h.loc)
      (Eventually.of_forall fun _ => h.wide)).lights h.booked.under
        h.booked.winter h.booked.ok (h.season.nonempty h.slots) h.covers
  tray := h.tray
  sound := h.booked.ok.sound h.booked.under.valid
  width _ := rfl
  flat _ _ := rfl
  dim := h.season.dim h.slots
  orchard := h.good.sound
  mix := h.season.mix
  free := h.good.free
  debit := h.good.debit
  extensive := h.good.extensive
  trusted := h.good.trusted
  hourly := h.good.imprint.alignment.mono fun _ hi A ok =>
    (hi A ok).2.2.mono fun _ hj => hj.2


lemma pigment (i A) (ok : payOK r (a.d.tray i) A) :
    (foot w L a r (z.T u) h.lit).period.pigment A = hue L z A :=
  L.paint_width (z.T u) ok.face

/-- Quote for all accounts at drawer zoom (instead of the back of the page). -/
lemma quoted :
    ∀ᶠ i in U.f, ∀ A, payOK r (a.d.tray i) A →
      Quote L.O (hue L z A) (East.crate w L (a.year i) a.T a.e (zoom a.d) A) := by
  obtain ⟨_,t⟩ := h.good.trusted
  filter_upwards [t] with i hi A ok
  rw [← zoom_eq _ _ h.tray, ← h.pigment i A ok]
  exact quote_of_promising (hi.promising ok)

lemma worth (k : East.Kiosk w L a.e)
    (pay : ∀ᶠ i in U.f, ∀ A, payOK r (a.d.tray i) A →
      East.Clear w L (a.year i) a.e (zoom a.d) A a.T (hue L z A) k) :
    (foot w L a r (z.T u) h.lit).TrueWorth k := by
  rw [← zoom_eq _ _ h.tray] at pay
  filter_upwards [pay] with i hi A ok fee live
  rw [h.pigment i A ok] at live
  exact hi A ok fee live


open Pillar PIT
variable [PrintingKit] [PeriodKit] [SpringKit]

lemma operating : Operating (a.period H r L (z.T u) h.lit) := by
  rw [← h.receipt]
  exact h.stove.operating

lemma earned (k : East.Kiosk w L a.e) (hedged : (foot w L a r (z.T u) h.lit).Hedged k)
    (pay : ∀ᶠ i in U.f, ∀ A, payOK r (a.d.tray i) A →
      East.Clear w L (a.year i) a.e (zoom a.d) A a.T (hue L z A) k) :
    Earned (r := a.run) k (a.period H r L (z.T u) h.lit) := by
  rw [← h.receipt]
  obtain ⟨_,b⟩ := Coffer.backed (foot w L a r (z.T u) h.lit) k hedged (h.worth k pay)
  exact (Coffer.trusted h.good h.stove.single h.stove.flat
    (fun i => h.pack.civil.rank (a.e i)) b).earned


lemma native {β : Pouch t w L} {v : t.Valid} (hv : β.Valid v) :
    (β.chief z).NativeEarnings u a r := by
  refine ⟨h.lit,h.operating,h.earned _ (hv.hedged_native z u a r h.lit) ?_⟩
  filter_upwards [h.quoted,h.season.episodes h.slots h.booked.under]
    with i pr episodes A ok
  have quote_ := pr A ok
  have up := episodes.2 A ok
  rw [h.atT] at quote_ ⊢
  exact East.clear hv quote_ (fun _ => rfl) up.on up.ne

end FireYear

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

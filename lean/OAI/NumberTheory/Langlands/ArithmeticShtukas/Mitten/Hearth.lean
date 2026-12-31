module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Hour
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Furnace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sunday
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GroundKit.Ground
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Pressing

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.LanderKit.Pack
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Advance
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty.Stock

/-!
# Lighting the D Stove
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open Lander Place Cabinet Supply Emission Chief FieldSetup.Scope
set_option linter.unusedSectionVars false
section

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

lemma Season.sunshine (h : Season t w L z P ω f) (c : I → Cabin) (d : Deck U) :
    Timbral.Sunshine U f (rows z c) d := by
  have q (V : UFrame I) : Timbral.FairEnd V f (rows z c)
      (fun _ => z.z true) (fun _ => z.venue true) :=
    ⟨(h.islet V).balmy,(h.islet V).stays true,(h.islet V).season true⟩
  exact ⟨_,_,q U,fun _ _ => Eventually.of_forall fun _ => q _⟩

namespace Lodge

variable {c : I → Cabin} {e : I → ℝ} {W : ℝ} {d : Deck U}
    {n : (t.theme (rows z c)).Records} (h : Lodge t w L z P ω f r c e W d n)
include h

lemma rights : t.DayRights s l y H := by
  refine ⟨w,?_,?_,?_,h.season.pos,h.season.gold.toAmber⟩
  · rw [← East.fuel w]
    exact h.pack.house
  · rw [← East.fuel w]
    exact h.pack.cafe
  · exact h.pack.auth.general

lemma wide : 1 ≤ W := h.req.width.symm ▸ le_max_left _ _

lemma open_ : (run t s z c e W).Open where
  pos _ := zero_lt_one.trans_le h.wide
  le i := h.req.tall i

lemma sunday [SundayKit] :
    t.Sunday s U (rows z c) d (fun _ => W) :=
  SundayKit.holiday h.rights (h.season.sunshine c d) (h.season.card h.season.slots).le
    h.req.under (.of_forall fun _ => h.wide)

lemma hours :
    ∀ᶠ i in U.f,
      Hour t w L z (d.epoch.inn i) P ω f r c e n (d.tray i) := by
  filter_upwards [rounds h.ok h.req.under h.req.under.nonempty h.tray] with i k
  exact ⟨h.season,k,h.req.slots, .of_forall fun j => h.wide.trans (h.open_.le j)⟩

lemma deposited [SprintKit] :
    Deposited d (B.fuel S) (fun _ => z.v.base.sched) :=
  Deposited.of_season (T := fun _ => z.T true) h.season.pos
    (.of_forall fun _ => (h.season.islet _).season true) h.req.under

variable [SundayKit] [GroundKit]

lemma ground : (run t s z c e W).Ground :=
  GroundKit.ground (fun i => (h.sunday.ready i).toStaffed)
    (fun _ => d_civil t w _) h.open_

lemma stove [PrintedKit] [SprintKit] [SemiRotorKit.{0,0}] :
    (till t w L z r c e W d n h.ground.lit).Stove where
  ci := deep_ci h.req.high.deep
  single := h.season.card h.req.slots
  ground := h.ground
  ready := h.sunday.ready
  deep := h.req.high.deep
  printing := (run t s z c e W).printing h.sunday.fueled h.deposited h.req.under.valid h.ok
    (.of_forall h.sunday.ready) r
  age := h.sunday.lights h.ok (h.season.nonempty h.req.slots) h.req.covers
  tray := h.tray
  sound := h.ok.sound h.req.under.valid
  width _ := rfl
  flat _ _ := rfl
  dim := h.season.dim h.req.slots
  orchard := h.season.honest.sound
  mix := h.season.mix
  free := h.season.honest.free
  debit := h.season.honest.no_credit
  extensive {x u} white le := by
    apply h.season.honest.paint
      ((h.season.mild.fits true).mono (cover_sub h.req.under h.req.covers)).legal
    rw [← h.req.slots]
    exact focused (n.station U r) white le
  trusted := ⟨ω.suit Z, h.hours.mono fun _ g => g.trusted⟩
  hourly := by
    filter_upwards [h.hours] with i g A ok
    have q := g.round.rates (q := B.fuel S) h.season.pos rfl
      ((h.season.mild.fits true).legal.climate (Eventually.of_forall fun _ => rfl)) ok.subset
    refine q.mono fun j hi => ?_
    have eq := goods_unit t w L (rows z c j) (e j) (aim n j A) A.slots
    rw [show n.tray j = d.tray j from h.tray j] at hi
    exact eq.trans hi.symm

end Lodge

theorem oven [SundayKit] [GroundKit] [PrintedKit] [SprintKit] [SemiRotorKit.{0,0}] :
    Oven (y := y) t w P ω :=
  fun h => ⟨h.ground.lit,h.stove⟩

end

theorem thaw [SundayKit] [GroundKit] [PrintedKit] [SprintKit] [SemiRotorKit.{0,0}]
    [PrintingKit] [PeriodKit] [Pillar.SpringKit] [LanderKit] :
    ThawKit where
  market h := by
    rename_i w
    exact launch_market oven (recycle w)
      (LanderKit.pack ⟨w.stock h.bright,w.civil,w.clear⟩ h.pos h.perennial h.winter) h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

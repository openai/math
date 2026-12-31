module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Round
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Breathe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.FireYear
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel
import OAI.NumberTheory.Langlands.LatticeModifications.Palettes

/-!
# Wallet at a D racing hour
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

lemma Season.fair (h : Season t w L z P ω f) (U : UFrame I) (c) :
    Timbral.FairDays U f (rows z c) :=
  (h.mild.palm U).balmy (fun _ a => a.1)

variable (t w L z U P ω f r)
    (c : I → Cabin) (e : I → ℝ)
    (n : (t.theme (rows z c)).Records)

abbrev mold (s : g.Shop) (i : I) :=
  (t.issuer (rows z c i)).chart s (n i)

abbrev craft (s : g.Shop) (i : I) := (mold t z c n s i).book

abbrev pouchBills : Wallet U (fun i => (hearth t z c e i).gear) L.O.S (craft t z c n s) :=
  fun A => ⟨fun i => ⟨_, (mold t z c n s i).π A,
    goods t w L (rows z c i) (e i) (aim n i A) A.slots⟩⟩

structure Hour (T : Tray) : Prop where
  season : Season t w L z P ω f
  round : Round U (t.patch (rows z c)) f n T
  slots : r.slots = Z
  wide : ∀ᶠ i in U.f, 1 ≤ e i

namespace Hour

variable {t w L z U P ω f r c e n}
    {T : Tray} (h : Hour t w L z U P ω f r c e n T)
    {A M C : Badges}
include h

lemma episode (a : payOK r T A) :
    Episode t w L z U (Round.zoom n) A P ω f :=
  ⟨h.season, h.round.on.sub a.subset, a.slots.trans h.slots⟩

lemma weather : Weather U L.O (g := fun i => (hearth t z c e i).gear) (dStack t z c e) where
  sound := h.season.honest.sound
  debit := h.season.honest.no_credit
  stock := Eventually.of_forall fun i => (d_civil t w (rows z c i)).stock _

lemma shaped (i : I) (sound : (n i).Sound) :
    (mold t z c n s i).Quotient (n i).tray.badges :=
  (((t.charter _ w.charter).key (t.issuer _)).shiny.valid _ sound).quotient

lemma salary (a : payOK r T A) :
    (pouchBills t w L z U c e n A).Fiscal (L.O.gross (hue L z A)) := by
  let := h.round.ci
  constructor
  · filter_upwards [h.round.packs] with i k
    have split := (h.shaped i k.1).split (a.subset.trans k.2)
    let P := (mold t z c n s i).base A
    let F := (hearth t z c e i).g.ev
    change (F.map P.down).Epic
    refine Mor.Epic.of_seq (f := F.map P.up) ?_
    have eq : P.up ≫ₐ P.down = aid _ := split
    erw [← AF.map_seq, eq, AF.map_aid]
    exact (Mor.IsIso.aid _).epic
  have ep := h.episode a
  have fair := h.season.fair U c
  obtain ⟨vol,aura⟩ := h.season.gold.season fair ⟨ep.on,ep.card⟩
  have gross : L.O.gross (hue L z A) = Timbral.harvest U (rows z c) A :=
    (h.season.honest.harvest _ ep.mask).trans (tendsto_nhds_unique tendsto_const_nhds vol)
  refine special_swap (ep.special_bank c e gross aura.sky
    (h.round.authorizes h.season.gold.toAmber fair a.subset ep.card)) ?_
  filter_upwards [h.round.packs] with i k
  exact ((t.issuer _).kernel (t.charter _ w.charter)
    k.1 (a.subset.trans k.2) (t.hereBack _) (span_pos (e i))).symm

lemma blend (a : payOK r T A) (b : payOK r T M) (d : payOK r T C)
    (cat : CatWords A M C) :
    (pouchBills t w L z U c e n A).Blend
      (pouchBills t w L z U c e n M) (pouchBills t w L z U c e n C)
      (fun i => (craft t z c n s i).mul A M C)
      (dPair t z c (Round.zoom n) A M C w) where
  square := h.round.packs.mono fun i k => (h.shaped i k.1).mul cat (d.subset.trans k.2)
  blend := twisted t w L z U c e _ cat (a.slots.trans d.slots.symm) (b.slots.trans d.slots.symm)

lemma par (a : payOK r T A) (b : payOK r T M) (d : payOK r T C)
    (cat : CatWords A M C) (k : lags T M A) :
    Custodian.Par (pouchBills t w L z U c e n A).money (pouchBills t w L z U c e n C).money :=
  bank_par t w L z U c e _ cat (h.round.behind a.subset b.subset k) (h.episode d).on

lemma tone (a : payOK r T A) : L.paint z.v.base r (A.dyes r) = hue L z A :=
  L.paint_width _ a.face

lemma air (a : payOK r T A) : Air U f n.tray e A where
  on := (h.episode a).on
  tags := h.round.packs.mono (fun _ k => ⟨k.1.names,a.subset.trans k.2⟩)
  wide := h.wide

theorem trusted [SemiRotorKit.{0,0}] :
    (pouchBills t w L z U c e n).Trusted L.O (dStack t z c e) (ω.suit Z)
      (fun A => L.paint z.v.base r (A.dyes r)) (payOK r T) (lags T) where
  weather := h.weather
  dimmer := ω.pos _
  promising a := by
    let := h.round.ci
    rw [h.tone a]
    exact money_earned ((h.episode a).copies_bank c e) ((h.episode a).gilt c e) (h.salary a)
  add a b d cat := by
    rw [h.tone d, h.tone a, h.tone b]
    exact L.width_cat _ cat
  blend a b d cat := ⟨_,h.blend a b d cat⟩
  par a b d cat := h.par a b d cat
  warm a b d cat k := by
    let := h.round.ci
    rw [h.tone a,h.tone b]
    refine Glow.warm ?_ (h.salary a) (h.salary b) (h.blend a b d cat)
      h.weather (h.par a b d cat k)
    exact bright (h.episode d) (h.air d) cat (h.episode a).mask (h.episode b).mask
      (h.round.behind a.subset b.subset k)
      h.weather.sound h.weather.debit (East.Alarm.dawn (East.alarm y w) h.season.winter)

end Hour

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Warrant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Hearing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.SlotLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Bill
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.LanceLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Kiosk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Sight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.AirAt
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Focus
import OAI.NumberTheory.Langlands.LatticeModifications.MintPost

/-!
# The bank and its intercom

* A drawer with its fee and occupied cottages, a shuttle ferry between
  big and cache dials via resize.
* Intercom at either drawer: request a rod whose waves are the tick
  packets in our larger stencil. At big, our sonar is such an intercom —
  audible there for poster use.

MS P5 detec:pinEq strategy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

set_option autoImplicit false

open _root_.CategoryTheory DG Filter
open LatticeModifications Supply Emission
open Galley Mountain Stitch Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {S : Store} {r : S.Routes} {a o : Room K r}

section -- The fixed shuttle

open UpperHalfPlane

/-- The big drawer, with literal diagonal prices. -/
abbrev drawer (o : Room K r) (x : Panel) : Sweep.Dial where
  C := (o.dock x.F (big r)).D
  price z := (o.dock x.F (big r)).price (fun _ => z)

/-- Probe dial on a layout. -/
abbrev marked (o : Room K r) (x : Panel) (L : Layout S) :=
  x.beam.dial ((o.years L).venue o.U .direct x.F o.recd)

abbrev annexe (o : Room K r) (x : Panel) :=
  marked o x (cache r)

abbrev alcove (o : Room K r) (x : Panel) (L : Layout S) :=
  x.beam.home (o.years L) o.U o.recd

abbrev shuttle (o : Room K r) (x : Panel) :
    Bridge (drawer o x) (annexe o x) :=
  ferry (Pelican.Bill.shrink o x.F) (Pelican.Bill.grow o x.F)

lemma drawer_price (o : Room K r) (x : Panel) :
    (drawer o x).price = (marked o x (big r)).price := by
  funext z
  have i : x.beam.slice z = fun _ => (z : ℂ) := by
    funext c
    simp [Beam.slice_eq, Panel.beam, Lab.rc, Lab.qr]
  exact congrArg (o.dock x.F (big r)).price i.symm

variable {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {σ : ℕ → ℕ} {x : Panel} {d : ℕ}

lemma cabin (h : o.Good σ x.F) :
    (o.years (cache r)).Shrinks o.U (fun _ => cache r) (fun _ => big r)
      o.btn σ x.F o.recd (fun _ => boost r) where
  roles := .of_forall fun _ => .rfl
  region := .of_forall fun _ => cache_seed r
  common := by
    refine ⟨8, .of_forall fun _ n => ?_⟩
    obtain ⟨j, m, h⟩ := Layout.frequent₀ n
    exact ⟨j, ⟨m, m⟩, h⟩
  back := .of_forall fun _ => .rfl
  small := h.atLayout (cache_valid r)
  large := h.atLayout (big_valid r)
  fits := .of_forall fun _ => (boost_seed r).le

theorem shuttle_fits [Db.Law] [Probe.PricingAPI] [SlotLaw] [S.Pulls] [a.U.CI] [o.U.CI]
    [LanceLaw] [EnlargeLaw] [ShrinkLaw] [RoundLaw] [DayLaw]
    {ax : u.Arch σ d x} (h : ax.Paso) (wx : u.Crew x.F)
    {W : Type} {fee : Table W o x}
    (pay : ∀ w, IsCharge (C := (o.dock x.F (big r)).D.triCat) (fee w)) :
    (shuttle o x).Fits
      ⟨fee, alcove o x (big r)⟩
      ⟨cached x fee, alcove o x (cache r)⟩ := by
  have c := cabin (Link.Air.right h.seat.air)
  have salary := h.salary wx
  have lance := o.port.lanced o.recd x.F .direct (cache r) (big r)
  exact fits_ferry c x.positive (drawer_price o x)
    (lance.down c _ _ salary.shrink.right)
    (lance.up c.enlarges _ _ salary.grow.right)
    pay

end

/-! ## Intercom
-/

section

variable {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {Λ : Type} {p : SSP.Prize Λ g e.b.base (core r)}
    {σ : ℕ → ℕ} {x y : Panel} {d : ℕ}

open Sweep Probe

abbrev deskTuner (o : Room K r) (x : Panel) (L : Layout S) :=
  x.beam.tuner (o.port.bill o.recd x.F L).studio

structure Intercom (ax : u.Arch σ d x) (L : Layout S) where
  good : ax.rightCup.Good L
  rod : (deskTuner o x L).Rod d
  wave (t : ℚ) : (deskTuner o x L).wave rod t =
    good.tick (Glyph.pixel (x.deg σ d) t)

variable [Db.Law] [Probe.PricingAPI] [MintLaw] [RoofLaw]

variable {ax : u.Arch σ d x}

abbrev Intercom.sonar (i : Intercom ax (big r)) : Sonar d (drawer o x) :=
  sound x.beam _ i.rod (drawer o x).price

def Audible (wx : u.Crew x.F) (cx : Win e p σ d x) (i : Intercom ax (big r)) : Prop :=
  (Glyph.pin (o.dock x.F (big r)) (Glyph.typeface cx (ax.leg wx)).N).berth.Reporting i.sonar

end

omit [Serre.Available] in
private lemma sample {A B C : DGCat.{0}} (f : A ⟶ B) (g : Strict B C) :
    Nonempty ((g.enh.comp f.rep).h ≅ (f ≫ g.arr).h) := by
  have h : DMap.mk (g.enh.comp f.rep) = f ≫ g.arr := by
    rw [DMap.mk_comp, DMap.mk_rep]
    rfl
  rw [← h]
  exact ⟨(DMap.hMk _).symm⟩

open Sweep Probe PIT

variable [Db.Law] [Probe.PricingAPI] [MintLaw] [RoofLaw]

variable [DayLaw] [CastLaw] [CanvasLaw] [SealLaw] [BrewLaw]
    [InkLaw] [Rollout.Tools] [PrismLaw] [S.Pulls]

lemma align {I : Type} {U : UFrame I} [U.CI] {x : Brine K S U} {T : Theme I} {p : Galley.Port x T}
    {m : T.Records} {F : Face} {L : Layout S} {σ : Type} [Fintype σ]
    {s : Lab.Stencil σ F} {d : σ → ℕ} {a : Cup p m F s d}
    (g : a.Good L) (age : p.Ripe m F L) (wash : Wash s)
    {n : S.Move} (bay : Bay L n) :
    let z := (p.bill m F L).studio.heart.mint
    ∃ f : x.metal.C ⟶ z.metal.C, f.Shows x.metal.price z.metal.price 1 ∧
      a.aperture.light (p.dock m F L .direct) n ≫ f.diag (shape ℚ d) = g.lamp .direct z := by
  let H := (p.bill m F L).studio.heart
  intro z
  obtain ⟨q, shows, ⟨sq⟩⟩ := into_master H
  refine ⟨DMap.mk (x.haul n).stir ≫ q, one_mul (1:ℝ) ▸ (x.shows_haul n).trans shows, ?_⟩
  erw [DMap.diag_comp, ← Category.assoc]
  have y := InkLaw.good x
  obtain ⟨l⟩ := (age.brewed .direct).sightline y
  obtain ⟨f⟩ := g.focus l age wash
  let t := (g.opens age wash .direct).ticket (age.brewed .direct).ready bay
  have i := DMap.mk_eq.mpr ⟨t.iso ≪≫ f.iso⟩
  rw [DMap.mk_comp, ← DMap.diag_mk, Aperture.lamp, DMap.mk_rep, DMap.mk_rep] at i
  rw [i]
  obtain ⟨_, _, _, v⟩ := age
  exact v.prod.valid.lamp_post y H.master.toGood shows sq .direct g.pencil

variable {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {Λ : Type} {p : SSP.Prize Λ g e.b.base (core r)}
    {σ : ℕ → ℕ} {x y : Panel} {d : ℕ}

theorem audible [o.U.CI] [Test.PianoLaw]
    {ax : u.Arch σ d x} (wx : u.Crew x.F) (cx : Win e p σ d x)
    (i : Intercom ax (big r))
    (h : ax.Paso) (wash : Wash ((x.day σ d).stencil x.F)) :
    Audible wx cx i := by
  obtain ⟨_, age⟩ := (Link.Air.right h.seat.air).atLayout (big_valid r)
  have read := Beam.reads x.positive age.prod.valid ⟨i.rod⟩
  have bay : Bay (big r) (squeeze r) := (squeeze_top r).ge
  obtain ⟨f, shows, aligned⟩ := align i.good ⟨_, _, _, age⟩ wash bay
  refine reports_via_light x.beam _ i.rod (drawer o x).price i.good.pencil
    (fun t => (Glyph.pixel (x.deg σ d) t).level)
    read (drawer_price o x) (fun t => (i.wave t).symm)
    (M := o.br.metal)
    (Glyph.typeface cx (ax.leg wx)).N.eval _ (fun _ => sample ..) f shows aligned

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

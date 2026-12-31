module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Bank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Manifest
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Chromatic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Fledge
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# The lot received at the desk

Terms with the seller for pickup, cable line, purity, posted charges.
The desk license leaves room for exactly the lot we receive.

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

variable {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {σ : ℕ → ℕ} {x y : Panel} {d : ℕ}

/-! ## Delivery

Pure cargo in Y delivered to a fixed home, still pure through pickups
above the Y stop. Through pickup, an intercom supplies reports of
visibility (Reports) so this is just reading fees on the lands.
-/
section

open Pelican Probe UpperHalfPlane

variable {M : Type} [GeneralizedBooleanAlgebra M]

abbrev bias (x : Panel) (v : ℚ) : Unit ⊕ x.F → ℚ :=
  Sum.elim (fun _ => v) 0

omit [Serre.Available] in
lemma bias_mono (x : Panel) : Monotone (bias x) :=
  fun _ _ h => (Sum.rec (fun _ => h) (fun _ => le_refl 0))

variable [Db.Law] [Probe.PricingAPI] [SlotLaw] [S.Pulls] [a.U.CI] [o.U.CI]

abbrev pickup (ay : u.Arch σ d y) (v : ℚ) :=
  ay.rightA.snapshot (o.dock y.F (big r)) (squeeze r) (bundle (y.deg σ d) (bias y v))

abbrev cargo (o : Room K r) (y : Panel) :=
  o.br.C.Obj ⥤ (drawer o y).C.Obj

structure Delivery (ay : u.Arch σ d y) (t v : ℚ) (D : cargo o y) : Prop where
  pure (q) : v ≤ q → ∀ X, o.br.metal.price.Icc 0 0 X →
    o.br.metal.price.Icc 0 0 ((pickup ay q).obj (D.obj X))
  bare : ∃ m, ∀ X, o.br.metal.price.Icc 0 0 X →
    ((drawer o y).price I).mass (D.obj X) ≤ m * o.br.metal.price.mass X
  home (X) : o.br.metal.price.Icc 0 0 X →
    ∃ Z ∈ alcove o y (big r) t, Nonempty (D.obj X ≅ Z)

variable {ax : u.Arch σ d x} {ay : u.Arch σ d y} {wx : u.Crew x.F} {wy : u.Crew y.F}
  {b : Booking M e x y} {h : Offer M e g σ d x y}

theorem delivery [WinchLaw] {t v : ℚ} {D : cargo o y}
    (hy : ay.Paso) (i : Intercom ay (big r)) (rpt : h.Reports b ax ay wx wy)
    (stop : b.ystop = bias y v)
    (width : b.moon.width = y.beam.width (-t))
    {f : (drawer o y).C ⟶ (drawer o y).C} {ρ}
    (shows : (drawer o y).Shows (drawer o y) f ρ)
    (fees : ∀ v w, Lands (o.dock y.F (big r)) v (f.obj ((o.dock y.F (big r)).cell v w)))
    (line : Nonempty (D ≅ (wy.lead b.main).o.h ⋙ f.h)) :
    Delivery ay t v D := by
  obtain ⟨d⟩ := line
  obtain ⟨radar⟩ := hy.radar wy
  have pay := ((hy.salary wy).hand b.main).right
  have lands := lands (D := D) (f := f.h) d pay (fees _)
  constructor
  · intro q gt X pure
    have le := stop.le.trans (bias_mono _ gt)
    have sees := (rpt.right i.good _ le).1
    exact (lands X pure).snap radar.ε sees
  · have := (drawer o y).stable
    have toll := bounded (D := D) (f := f.h) (fun _ => Complex.I) d pay (shows I).bounded
    obtain ⟨m, h⟩ := toll.mass
    exact ⟨m, fun X _ => h X⟩
  · intro X pure
    exact ⟨D.obj X, (lands X pure).home _ width, ⟨.refl _⟩⟩

end

/-! ## Scan

The A-part of the lot line reads from X on this same delivery (there
at the cache). It is a source diagram reading pickups at levels in
a whole interval above the X stop, including the range necessary for
polynomial control.
-/
section

open Sweep Cache Probe Pelican

section
variable {M : Type}
  {X Y : DGCat.{0}} {ι κ : Type} {U : Test ι} {V : Test κ}
  {D : Dial} {C : DGCat.{0}} [RoofLaw]

omit [Serre.Available] in
lemma glance (t : Tuner D U C) (k : Rack M X Y U V) (p : t.Rod d) (v : ℚ) (a : X.Obj) :
    (k.SAt (t.wave p v)).src.ob a = (tap d Y v).obj ((k.SOn p.arm).src.ob a) :=
  congrArg (k.S.src.ob a).ob (p.arm_ob (pt v)).symm

end

variable [Db.Law] [RoofLaw]
variable {M : Type} [GeneralizedBooleanAlgebra M] {b : Booking M e x y}
  {ax : u.Arch σ d x} {ay : u.Arch σ d y}
  {wx : u.Crew x.F} {wy : u.Crew y.F}

abbrev scan (b : Booking M e x y) (i : Intercom ax (cache r)) (v : ℚ)
    (X : (drawer o x).C.Obj) : (drawer o y).C.Obj :=
  (tap d (drawer o y).C v).obj ((b.two.rack.SOn i.rod.arm).src.ob ((shuttle o x).send.obj X))

theorem scan_source {D : cargo o y} (h : Offer.Source b ax wx wy)
    {f : (drawer o y).C ⟶ (drawer o y).C}
    (line : Nonempty (D ≅ (wy.lead b.main).o.h ⋙ f.h))
    (i : Intercom ax (cache r)) (v : ℚ) (le : b.xstop ≤ bias x v) (X : (drawer o x).C.Obj) :
    Nonempty (D.obj ((pickup ax v).obj X) ≅ f.obj (scan b i v X)) := by
  obtain ⟨l⟩ := line
  obtain ⟨w⟩ := h.right i.good _ le
  refine ⟨l.app _ ≪≫ f.h.mapIso ?_⟩
  change (Offer.header b ax wx wy (bias x v)).o.ob X ≅ _
  refine (underlyingIso w).app X ≪≫ ?_
  let shrink := Pelican.Bill.shrink o x.F
  change (b.two.rack.SAt (i.good.tick (Glyph.pixel (x.deg σ d) v))).src.ob (shrink.ob X) ≅ _
  erw [← i.wave v, glance]
  exact (tap d (drawer o y).C v).mapIso ((b.two.rack.SOn i.rod.arm).src.h.mapIso
    (DMap.objMk shrink X).symm)

abbrev intercomTick {L} (i : Intercom ax L) (v : ℚ) :=
  (deskTuner o x L).wave i.rod v

omit [Db.Law] [RoofLaw] in
lemma Intercom.tick {L} (i : Intercom ax L) (v : ℚ) {t} (stop : t = bias x v) :
    i.good.tick (bundle _ t) = intercomTick i v := by
  subst t
  exact (i.wave v).symm

/-- How the realized booking supplies the desk lot:
the same two fixed wave packets, and same X rod for the cable.
Only claims at the original mask. -/
structure Receives (b : Booking M e x y)
    (i : Intercom ax (cache r)) (j : Intercom ay (big r)) (t v : ℚ)
    (L : Lotron d M (annexe o x) (drawer o y)) : Prop where
  width : b.moon.width = y.beam.width (-t)
  xstop : b.xstop = bias x t
  ystop : b.ystop = bias y v
  S : L.S b.Ω = b.two.rack.SAt (intercomTick i t)
  T : L.T = b.two.rack.T (intercomTick j v)
  A : L.line.A = (b.two.rack.SOn i.rod.arm).src.ob

namespace Receives

variable {i : Intercom ax (cache r)} {j : Intercom ay (big r)} {t v : ℚ}
  {L : Lotron d M (annexe o x) (drawer o y)}
  (recpt : Receives b i j t v L)

include recpt

theorem source {D : cargo o y} (h : Offer.Source b ax wx wy) (ht : t ≤ -1)
    {f : (drawer o y).C ⟶ (drawer o y).C}
    (line : Nonempty (D ≅ (wy.lead b.main).o.h ⋙ f.h))
    (w : ℚ) (hw : |(w : ℝ)| ≤ 1) (X : (drawer o x).C.Obj) :
    Nonempty (D.obj ((pickup ax w).obj X) ≅
      f.obj ((tap d (drawer o y).C w).obj (L.line.A ((shuttle o x).send.obj X)))) := by
  rw [recpt.A]
  have : -1 ≤ w := by exact_mod_cast (abs_le.mp hw).1
  exact scan_source h line i w (recpt.xstop.le.trans (bias_mono _ (ht.trans this))) X

variable {h : Offer M e g σ d x y}

omit [Db.Law]
theorem coupon (hb : h.Billed b ax ay) :
    Offer.Pays h.cashTO ((L.T.pre (Pelican.Bill.shrink o x.F)).post (Pelican.Bill.grow o x.F)) := by
  rw [recpt.T, ← j.tick _ recpt.ystop]
  exact hb.to_pin j.good

theorem edge (hb : h.Billed b ax ay) :
    Offer.Pays h.cashSO ((L.S b.Ω).pre (Pelican.Bill.shrink o x.F)) := by
  rw [recpt.S, ← i.tick _ recpt.xstop]
  exact hb.so i.good

end Receives

end

/-! ## Registration

A lot License by credentialed fare class and terms of sale: in
particular, satellite width, both stops. We're free to choose rods —
the intercoms — upon which we read precisely that lot.
-/

open _root_.Topology MeasureTheory Cache Replay Clearance

variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}
variable [MintLaw] [RoofLaw]

open Pelican Sweep

abbrev Prices (D : Dial) := UpperHalfPlane → Price D.C.triCat

abbrev rackPrice (o : Room K r) (y : Panel) : Prices (drawer o y) :=
  (marked o y (big r)).price

abbrev shelf (x y : Panel) (d : ℕ) (c : TariffCard) (A : Counter μ o) :
    Spot d (Jordan μ) (annexe o x) (tuned (drawer o y) (rackPrice o y)) :=
  A.spot (x.thermo y d c) (o.perch x.F y.F)

abbrev token (b : Booking (Jordan μ) e x y) : PIT.Aglet o.I :=
  ⟨b.moon.w ∘ e.b.base, b.moon.width⟩

variable {ax : u.Arch σ d x} {ay : u.Arch σ d y} (c : TariffCard)
    (A : Counter μ o) (τ : Mountain.Task (Jordan μ))
    (b : Booking (Jordan μ) e x y)

/-- Receipt terms. -/
structure Stamp : Prop where
  member : (x.thermo y d c).Satellite (o.perch x.F y.F) τ (token b)
  booking : b.two = (x.thermo y d c).trolley (o.perch x.F y.F) (A.grant τ) τ (token b)
  mask : b.Ω = τ.mask
  xstop : b.xstop = bias x τ.label
  ystop : b.ystop = bias y (A.y τ)

abbrev coin (i : Intercom ax (cache r)) (j : Intercom ay (big r)) :
    Lotron d (Jordan μ) (annexe o x) (tuned (drawer o y) (rackPrice o y)) :=
  A.lot (x.thermo y d c) (o.perch x.F y.F) τ (token b) i.rod (intercomTick j (A.y τ))

def LitCoin {C Y : Dial} (Ω : Jordan μ) (L : Lotron d (Jordan μ) C Y) : Prop :=
  Nonempty (Mizzle.Glow (fun ω => ω ≤ Ω ∧ 0 < μ.real ω) L.S Ω)

namespace Stamp

variable {c A τ b}
    (st : Stamp (d := d) c A τ b)
    (i : Intercom ax (cache r)) (j : Intercom ay (big r))

include st

lemma license :
    (shelf x y d c A).license τ (hears (rackPrice o y) j.sonar) (coin c A τ b i j) :=
  ⟨token b, i.rod, intercomTick j (A.y τ), j.rod, st.member, (deskTuner o y _).tuned .., rfl, rfl⟩

lemma receives :
    Receives b i j τ.label (A.y τ) (stripped (coin c A τ b i j)) where
  width := st.member.2
  xstop := st.xstop
  ystop := st.ystop
  S := by rw [st.booking, st.mask]; rfl
  T := by rw [st.booking]; rfl
  A := by rw [st.booking]; rfl

lemma lit (l : LitTap x y d c A τ) (p : 0 < μ.real τ.mask) :
    LitCoin b.Ω (stripped (coin c A τ b i j)) := by
  rw [st.mask]
  exact (l _ st.member (intercomTick i τ.label)).glow _ ⟨le_rfl, p⟩

end Stamp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Packing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Wire.Flash
public import OAI.NumberTheory.Langlands.ScenePack

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.DelayArrow
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Narrow

/-!
# The deferred testing bench
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

variable (d p)

abbrev home (a : d.feasible p) := (d.slipbook p a).till.home

abbrev catalog (a : d.feasible p) :=
  (d.home p a).deferCat d.F.cone d.Q.dir.old

abbrev stand (a : d.feasible p) : BUP UFrame.omega (fun _ => d.paid p) :=
  (d.catalog p a).bup

theorem tube (a : d.feasible p) : (d.stand p a).rollTube (d.showRep p a).h :=
  ((d.home p a).exec_delay ..).rollTube

theorem Ready.stand [Teller.AngleLaw] [BookLaw] {d : Day S x} {p : Pass x} (u : d.Ready p)
    (a : d.feasible p) : (d.stand p a).Valid :=
  (u.license a).stock.inPrint.valid

abbrev core := d.mint.metal

abbrev casebook := Metal.bup UFrame.omega (fun _ => d.core)

abbrev paper := Metal.pack UFrame.omega (fun _ => d.core)

abbrev page : d.core.C ⟶ d.paper.C := d.casebook.diagonal

variable [MintLaw] [BUP.Law]

lemma paper_good : d.paper.Good :=
  Metal.pack_good (fun _ => d.heart.master.metal)

lemma view_page : d.core.price.Display d.paper.price d.page.h :=
  DMap.shows_one.mp d.heart.master.metal.shows_pack

omit [MintLaw] [BUP.Law] in
lemma tube_page : d.casebook.rollTube d.page.h :=
  (Metal.matchesNow ..).exec_diagonal.rollTube

abbrev pad : Sweep.Drum d.paper.C :=
  ⟨d.paper.price, d.paper_good.complete⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

/-- Width direction in label space (horizontal). -/
abbrev beam (d : Day S x) : d.Q.ι → ℚ :=
  d.Q.ledger.label d.boost 0

abbrev unwind (d : Day S x) (a : d.Q.E) : d.Q.ι → ℚ :=
  d.Q.ledger.label 0 (-a.val)

abbrev labels (X : d.Pack p) :=
  (d.tester p).label X

omit [Serre.Available] in
lemma labels_eq (X : d.Pack p) {v : ℚ} {a}
    (l : labels X = d.Q.ledger.label (v • d.boost) a) :
    X.val.tag.width = v • d.boost ∧ X.val.tag.yaw = a := by
  change d.Q.ledger.label X.val.tag.width X.val.tag.yaw = _ at l
  have s := ((d.ed p).packet_parcel X).approaches.supports
  have f := congrArg d.Q.ledger.width l
  rw [Ledger.width_label _ s,Ledger.width_label _ (boost_supports _)] at f
  exact ⟨f,by simpa using congrArg d.Q.ledger.yaw l⟩

omit [Serre.Available] in
lemma labels_slant (e : d.Q.E) (X : d.Pack p) (v j : ℚ)
    (l : labels X = v • d.beam - j • d.unwind e) :
    X.val.tag.width = v • d.boost ∧ X.val.tag.yaw = j • e.val :=
  labels_eq X (by simp only [l,beam,unwind,← Ledger.label_smul,← Ledger.label_sub,
    smul_neg,smul_zero,sub_zero,zero_sub,neg_neg])

omit [Serre.Available] in
lemma labels_level (X : d.Pack p) (v : ℚ) (l : labels X = v • d.beam) :
    X.val.tag.width = v • d.boost ∧ X.val.tag.yaw = 0 :=
  labels_eq X (by simp only [l,beam,← Ledger.label_smul,smul_zero])

variable {R v : ℚ} {y : d.Seed p} {X : d.Pack p}

lemma Thick.width (h : Thick R v y) :
    (R-v) • d.boost ≤ y.grain.width := by
  rw [← (show d.F.supports y.grain.width from y.grown.width.supports).extend_pack]
  rw [boost,← map_smul]
  intro i
  rw [Face.extend_apply,Face.extend_apply]
  split
  · rename_i m
    exact h ⟨i,m⟩
  · exact le_rfl

lemma Thick.big (h : Thick R v y) (w : X.val.tag.width = v • d.boost) :
    R • d.boost ≤ breadth y X := by
  rw [breadth_eq,w,← sub_le_iff_le_add,← sub_smul]
  exact h.width

open _root_.Filter

lemma Ready.thick (u : d.Ready p) (R : ℚ) (y : d.Seed p) :
    ∀ᶠ v in atTop, Thick R v y :=
  eventually_all.mpr fun i =>
    (eventually_ge_atTop (R - y.grain.width i / d.H i)).mono fun _ g =>
      (le_div_iff₀ (u.1 i)).mp (by linarith)

lemma Ready.awake (u : d.Ready p) (h : Thick 1 v y) (l : labels X = v • d.beam) :
    d.awake p y X := by
  obtain ⟨w,z⟩ := labels_level X v l
  have b := h.big w
  rw [one_smul] at b
  change d.Q.ledger.live (breadth y X) (wx y X).tag.yaw
  rw [yaw_eq,z]

  have g := u.window.toPosted.healthy
  refine g.live_hor (breadth_supports y X) (u.nonneg.trans b) ?_
  intro f
  rw [f] at b
  obtain ⟨i⟩ := g.nonempty
  exact (u.1 i).not_ge (by simpa [boost,Face.extend_apply] using b i)

abbrev cell (X : d.Pack p) := (d.tester p).gen.obj X

variable [CastLaw] [RoofLaw] [CoinLaw] [MintLaw] [Teller.DepositLaw]

lemma Ready.white (u : d.Ready p) (h : Thick 1 v y) (l : labels X = v • d.beam) :
    d.core.ok (((d.unary p).obj y).ob (cell X)) := by
  obtain ⟨n⟩ := u.polar
  exact Metal.ok.iso (d.mint.lift _).2 (n.i y X (u.awake h l))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Testing the width direction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

open Sweep Probe UpperHalfPlane

variable [MintLaw] [BUP.Law] [PricingAPI]

/-- One width probe at a chosen scale. -/
structure Slit (a : d.feasible p) (k : ℕ) (u : ℚ) where
  g : (d.face p a).C.Obj ⥤ (axle k d.paper.C).Obj
  display (z) : (ascend (d.face p a) d.hd (swell u z)).Display (d.pad.sound k z) g
  pkt : ℚ → d.Pack p
  hit t : Pump.At (d.tester p) d.beam (pkt t) (u*t)
  visits t : Wire.atWire (d.stand p a) d.casebook (cell (pkt t)) (g ⋙ tap k d.paper.C t)

/-- Arbitrarily scaled width probes with a common arity. -/
def Ear (a : d.feasible p) :=
  ∃ k, ∀ u, 1 ≤ u → Nonempty (Slit a k u)

namespace Slit

variable {a : d.feasible p} {k : ℕ} {u : ℚ} (s : Slit a k u)

abbrev read (t) := s.g ⋙ tap k d.paper.C t

abbrev point (t) := cell (s.pkt t)

variable {L : d.C p ⟶ (d.face p a).C}
    [Teller.AngleLaw] [BookLaw] [Shuttle.TicketLaw]
    [CastLaw] [RoofLaw] [CoinLaw] [Teller.DepositLaw]
    (hp : d.Ready p) (l : d.Ticket p a L)

include hp l

set_option backward.isDefEq.lazyProjDelta false


private lemma peeks {y t} (h : Thick 1 (u*t) y) :
    d.paper.ok ((s.read t).obj (L.obj ((d.stock p).obj y))) := by
  obtain ⟨e,-⟩ := BUP.Wires.transmit (hp.stand a) (d.tube p a) d.tube_page
    (s.visits t) (s.visits t)
  let i : L.obj ((d.stock p).obj y) ≅ (d.showRep p a).obj ((d.unary p).obj y) :=
    Graph.Rep.isoAt (ticket_stock hp l).some y
  apply Metal.ok.iso _ ((s.read t).mapIso i ≪≫ e.app ((d.unary p).obj y))
  have w := hp.white h (s.hit t).1
  exact ⟨d.view_page.high_iff.mpr w.1,d.view_page.low_iff.mpr w.2⟩

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Ear.slim (e : Ear a) : d.Slim p := by
  obtain ⟨_,v⟩ := e
  obtain ⟨s⟩ := v 1 le_rfl
  intro y
  refine slim_probe d.pad _ _ (G := L.h ⋙ s.g) (fun z => ?_) ?_
  · have z₀ := s.display z
    rw [Rat.cast_one, show swell 1 z = z by
      apply UpperHalfPlane.ext
      rw [swell_coe le_rfl,one_smul]] at z₀
    exact (ticket_truck l (wet_ray hp.hd z)).trans z₀
  exact (hp.thick 1 y).mono fun t h =>
    d.paper.ok_zero d.paper_good (peeks s hp l (by simpa using h))

end Slit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Freshness from current readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

open Sweep Probe

abbrev Hole (d : Day S x) (q) := Collapse.Mark (d.tester q).T

namespace Festival

variable (t : d.Festival p q K)

abbrev Motor (m : ℚ≥0 → d.Hole q) (k : ℚ) :=
  Pump.Motor (S := d.tester q) m d.beam (d.unwind t.e) k

abbrev flash (y : d.Seed q) := t.R.h.map (t.β.β.app ((d.stock q).obj y))

/-- Current on flashed arrows, with enough credit to move k to the left. -/
def Power (m : ℚ≥0 → d.Hole q) (k : ℚ) :=
  ∃ R, ∀ v y, Thick R v y →
    Wire.Current (K := d.stand q t.b) (L := d.casebook) (S := d.tester q)
      d.paper.price d.page.h (d.showRep q t.b).h m d.beam (d.unwind t.e)
      (v-k) v (t.flash y)

def Released (m : d.Hole q) (W : Enh t.src.C t.tgt.C) :=
  ∀ X, Wire.Free (K := d.stand q t.b) m (W.ob X)

variable {t} {J : Enh (d.C p) (d.C q)} {W : Enh t.src.C t.tgt.C}

private lemma release {m} (g : Tied t.α t.β t.L.rep t.R.rep J W) (h : t.Released m W)
    (X) : Wire.Free (K := d.stand q t.b) m (t.R.obj (t.β.T.obj (J.ob X))) := by
  obtain ⟨Y,⟨e⟩,r⟩ := h (t.L.obj (t.α.T.obj X))
  exact ⟨Y,⟨e ≪≫ (g.2.some.T.app X ≪≫ g.1.some.app _).symm⟩,r⟩

variable [MintLaw] [BUP.Law] [PricingAPI] [RoofLaw]
    [Teller.AngleLaw] [BookLaw]
    [DayLaw] [SealLaw] [Price.InitialAPI] [Shuttle.TicketLaw]
    {m : ℚ≥0 → d.Hole q} {k : ℚ} {a : ℚ≥0}

set_option backward.isDefEq.lazyProjDelta false

theorem audible (sl : d.Slim q) (e : Ear t.b)
    (motor : t.Motor m k)
    (pw : t.Power m (2*(a : ℚ)*k))
    (h : t.Released (m a) W) : t.Audible W := by
  obtain ⟨n,z⟩ := e
  obtain ⟨R,c⟩ := pw
  obtain ⟨l,r⟩ := t.twin.rhs.generate sl R
  intro J g
  refine ⟨_,_,d.pad,d.paper_good.integral,n,l,fun u hu _ => ?_⟩
  obtain ⟨s⟩ := z u hu
  refine ⟨_,s.g,s.display,r u hu,?_⟩
  intro b endExact
  let w := (u*b - (a:ℚ) * k)/u
  have hit := s.hit w
  rw [show u*w = u*b - (a:ℚ) * k by
    unfold w
    rw [mul_div_cancel₀ _ (by linarith)]] at hit
  refine Wire.fresh (t.twin.rhs.stand t.b) (d.tube q t.b) d.tube_page
    (s.visits w) (s.visits b) (release g h) ?_ ?_ endExact
  · rintro _ ⟨y,v,rfl⟩
    exact (c _ y v).fresh d.view_page.exact motor a hit (s.hit b)
  · exact ((t.display (center 0)).exact.comp (s.display (center 0)).exact).comp (eval_exact ..)

end Festival
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

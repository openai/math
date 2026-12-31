module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Pitch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Germ
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Conditions on the venues
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

abbrev hd (d : Day S x) : d.F → ℝ := qr d.H

abbrev site (d : Day S x) (p) := d.bare p .direct

omit [Serre.Available] in
lemma Ready.hd (h : d.Ready p) : d.F.cone.Pos d.hd := by
  intro i
  change (0 : ℝ) < (d.H i : ℝ)
  exact_mod_cast h.1 i

lemma ticket_truck {a : d.feasible p} {L} (t : d.Ticket p a L) :
    Truck (d.site p) (d.face p a) L.h :=
  fun _ z => DMap.shows_one.mp (t.shows z)

namespace Ready

variable (h : d.Ready p)
include h

section
variable [DayLaw]

theorem lights :
    (p.years.stage d.U).Lights .direct d.F d.m := by
  obtain ⟨-,_,_,k⟩ := h
  exact k.age.choose_spec.lights _

lemma scene : (d.scene p).Ready := h.lights.ready

lemma site [SealLaw] : Equipped (d.site p) where
  desk := h.lights.staffed
  complete _ z := (h.scene.complete .direct z).direct trivial

end

section

variable [Teller.AngleLaw]

theorem sends : ∃ k, (d.deposit p).Sends k := by
  obtain ⟨-,_,_,v⟩ := h
  exact ⟨_,v.sends⟩

theorem passbook (a : d.feasible p) :
    (d.deposit p).passbook = d.slipbook p a := by
  obtain ⟨_,v⟩ := h.sends
  exact v.passbook

theorem valid (a : d.feasible p) :
    ∃ k, (d.slipbook p a).Valid .direct k := by
  obtain ⟨_,v⟩ := h.sends
  rw [← h.passbook]
  exact ⟨_,v.valid _⟩

lemma license (a : d.feasible p) :
    (d.slipbook p a).till.home.License d.F.cone d.Q.dir.old := by
  obtain ⟨_,v⟩ := h.valid a
  exact v.license

lemma face [BookLaw] (a : d.feasible p) :
    Equipped (d.face p a) where
  desk := (h.license a).staffed
  complete _ z := ((h.license a).stock.inPrint.complete z).directComplete

end

end Ready

open Shuttle

private def drop (d : Day S x) (p) : (d.net p).Map (d.hedge p).grove.graph :=
  ⟨index,fun f => f⟩

private def raise (d : Day S x) (p) : (d.hedge p).grove.graph.Map (d.net p) :=
  ⟨fun y => ⟨y.1,y.2⟩,fun f => f⟩

set_option backward.isDefEq.lazyProjDelta false

private theorem nose {V : Venue d.F.cone}
    {xg : (d.scene p).seed.Rep V.C.Obj}
    (f : Fitter V (xg.row (0 : Idle))) :
    Fitter V (xg.pre (d.front p)) :=
  f.pre (drop d p) (raise d p) rfl rfl

variable [DayLaw] [SealLaw] [TicketLaw]

lemma Ready.fitter (h : d.Ready p) :
    Fitter (d.site p) (d.stock p) := by
  obtain ⟨_,g⟩ := h.gift
  exact Fitter.iso (nose (Fitter.row (Fitter.of_scene h.scene) (0 : Idle) g.rest)) h.front.some.symm

def Slim (d : Day S x) (p) :=
  ∀ i, (scope (d.site p) d.hd).Tiny ((d.stock p).obj i)

theorem Ready.cast [RoofLaw] (h : d.Ready p) (x : d.Slim p) :
    (scope (d.site p) d.hd).Cast (d.stock p) := by
  obtain ⟨_,g⟩ := h.gift
  let s : Zoom.Span (d.Seed p) := ⟨d.Air p,catchEdge _ _,fun f => g.hinged.split f⟩
  exact s.cast (d.matrix p) (h.site.ready h.hd)
    ((pole_inside h.hd).mono fun _ hz => g.whole hz) x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Sealing a bid
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG _root_.Filter LatticeModifications Lab Cube Cache Day

variable {ι : Type} {L : Lab ι} {n : ℕ} {K : Type}

/-- Van convoy. -/
def Fleet (U V : Venue L) (x : Vtx n → ι → ℝ) (f : Footage (Vtx n) U.C V.C) :=
  ∀ s, Van U V (x s) ((frames f).obj s).h

section
variable {X Y E F : DGCat.{0}} [Stable X] [Stable Y] [Stable F]

def Tied (a : Bow X.triCat) (b : Bow Y.triCat) (l : Enh X E) (r : Enh Y F)
    (j : Enh X Y) (w : Enh E F) :=
  Nonempty (j.h ⋙ r.h ≅ l.h ⋙ w.h) ∧
    Nonempty (Bridge (E := F.triCat) a b j.h r.h)

end

variable [MoritaLaw] [Price.InitialAPI]
    {U V E F : Venue L} {G : Graph} {g : G.Rep U.C.Obj} {m : Move (Vtx n) G V.C}
    {α : Nick K U.C U.C} {β : Nick K V.C V.C}
    {l : Enh U.C E.C} {r : Enh V.C F.C}
    {h : Footage (Vtx n) E.C F.C} {x : Vtx n → ι → ℝ} {H : ι → ℝ}
    {k : K} {j : ℕ} {w : ℝ}

theorem tie
    (v : Equipped V) (z : Equipped F) (wet : L.Pos H)
    (ok : Fitter U g) (c : (scope U H).Cast g)
    (t : ∀ s i, (scope V H).Tiny ((m.act s).obj i))
    (dl : Truck U E l.h) (dr : Truck V F r.h)
    (p : Drive (ascend U H) j (castBow (α.cash k)) w)
    (q : Drive (ascend V H) j (castBow (β.cash k)) w)
    (y : Fleet E F x h)
    (b : Bid g m (frames h) l r α β) :
    ∃ f, Fleet U V x f ∧
      ∀ R, Tied (castBow (α.cash k)) (castBow (β.cash k)) l r (f.ob R) (h.ob R) := by
  obtain ⟨f,gf,u,i⟩ := b.accept t (dr.shows wet) c (v.ready wet)
    (fun s X => Van U V (x s) X.h) (fun s N e => by
      have a : Van U F (x s) (((frames h).obj s).comp l).h := by
        rw [DGCat.Obj.comp_h]
        exact (y s).via dl
      obtain ⟨X,mx,j⟩ := ok v z a dr N (by rw [DGCat.Obj.comp_h]; exact e)
      exact ⟨X,mx,mx.mild v wet,j⟩)
  refine ⟨f,gf,fun R => (i k).some.weigh (S := scope E H) (T := scope F H) c
    ?_ u (fun s => (y s).mild z wet) R⟩
  exact ⟨(dl.shows wet).mild,(dr.shows wet).mild,p.src,p.tgt,q.src,q.tgt,z.ready wet⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

/-- Van convoy deferred from a pan. -/
structure ReelTour {n : ℕ} {a : d.feasible p} {b : d.feasible q}
    (u : d.viewPan p q n)
    (x : Vtx n → d.F → ℝ)
    (h : Footage (Vtx n) (d.face p a).C (d.face q b).C) : Prop where
  fleet : Fleet (d.face p a) (d.face q b) x h
  relay : Nonempty (span u (frames h))

/-- All the licence data for one call of the lamp criterion. -/
structure Festival (d : Day S x) (p q : Pass x) (K : Type) where
  twin : d.Twin p q
  a : d.feasible p
  b : d.feasible q
  L : d.C p ⟶ (d.face p a).C
  R : d.C q ⟶ (d.face q b).C
  arena : Arena S d.M
  booth : Duo (d.active q) d.y arena
  stock : Bourse (d.active q) d.y d.heart K
  k : K
  h : ℚ
  j : Window h
  c : ℚ
  pos : 0 < c
  sat : d.satellite.yaw = 0
  g : ℕ
  w : ℝ
  l : d.arrow p K
  r : d.arrow q K
  lhs : Invoice (rebase p stock) c j l L
  rhs : Invoice stock c j r R
  left : d.ignition p k g w l
  right : d.ignition q k g w r
  bank : d.Banked q booth stock h j c
  s : d.Q.desk.Script
  e : d.Q.E
  bond : Bond booth stock h j d.satellite.width k e
  spark : Spark d.Q d.H s e

namespace Festival

variable (t : d.Festival p q K)

abbrev α := castBow (t.l.cash t.k)
abbrev β := castBow (t.r.cash t.k)

def goal := d.detects p t.k t.g t.w t.l t.s

variable {n : ℕ} {w : Col → ℚ} {m : d.Q.Yaw} (v : d.Vessel p q n w m)
    {k : Spar (d.ed q)} {e : ℚ} {p₀ : 0 ≤ e}
    {u : d.viewPan p q n}
    {y : Vtx n → d.F → ℝ}
    {h : Footage (Vtx n) (d.face p t.a).C (d.face q t.b).C}

private theorem tiny (ds : d.Slim q) (s i) :
    (scope (d.site q) d.hd).Tiny ((v.move.act s).obj i) :=
  ds (v.ride s i)

variable [Shuttle.TicketLaw] [CastLaw] [RoofLaw] [CoinLaw] [MintLaw] [Teller.DepositLaw]

private theorem bid (pr : v.Screen k u p₀) (l : k.fee e = m) (tour : ReelTour u y h) :
    Nonempty (Bid (d.stock p) v.move (frames h) t.L.rep t.R.rep t.l t.r) := by
  obtain ⟨_,acc,good⟩ := t.bank
  exact v.bid t.lhs t.rhs acc (fun y X h => (good y X h).1) pr tour.relay.some l

set_option backward.isDefEq.lazyProjDelta false in
theorem deal [DayLaw] [SealLaw] [Teller.AngleLaw] [BookLaw] [Price.InitialAPI] (cs : d.Slim p) (ds : d.Slim q)
    (pr : v.Screen k u p₀) (l : k.fee e = m) (tour : ReelTour u y h) :
    ∃ f, Fleet (d.site p) (d.site q) y f ∧
      ∀ z, Tied t.α t.β t.L.rep t.R.rep (f.ob z) (h.ob z) := by
  obtain ⟨bid⟩ := bid t v pr l tour
  have c := t.twin.lhs
  have z := t.twin.rhs
  exact tie z.site (z.face t.b) c.hd c.fitter (c.cast cs)
    (tiny v ds)
    (ticket_truck t.lhs.ticket) (ticket_truck t.rhs.ticket) t.left t.right tour.fleet bid

end Festival
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

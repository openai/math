module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Beam
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.ScoreBase

/-! # Year office and bulletin -/

@[expose] public section

noncomputable section

/-! ## Year release -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane
open PIT Supply Wall Rees Kiosk Cleaver Cache Emission

variable {K : Ac.{0}} [Tensor K] {ι : Type} {s : Theme ι}
variable {yrs : Years K s} {U : UFrame ι} {m : s.Records}
variable {r : Roster} {S : Wall.Shape r}
variable {x y : Pod S (yrs.machine m)}
variable [Serre.Available.{0}]

variable {h : Perch yrs U x.F y.F m} {M : Type}

/-- Year credentials (definitions only). A perk of putting the pods
first: faces agree literally. -/
structure Office (x y : Pod S (yrs.machine m)) (h : Perch yrs U x.F y.F m) (M : Type) where
  ag : Aglet ι
  H : Heart
  b : Bourse x y H M
  A : Mint H
  d : ℕ
  q : Award x y
  C : ℚ
  sat : ℚ
  fx : x.test.Feasible A.metal.C
  fy : y.test.Feasible A.metal.C
  θx : h.X ⟶ (q.left.face A.metal fx).C
  θy : h.Y ⟶ (q.right.face A.metal fy).C

namespace Office

variable (o : Office x y h M)

abbrev w := h.kiosk o.ag

abbrev station : Station o.w o.A o.b :=
  ⟨h.billX.studio, h.billY.studio,
    o.d, h.j, o.q, o.C, o.sat, o.fx, o.fy, o.θx, o.θy⟩

abbrev call := o.station.call

variable {dx : x.F → ℕ} {dy : y.F → ℕ}

variable [GeneralizedBooleanAlgebra M] [RoofLaw]

/-- Raw data requested of a cleaving oracle, at this aperture.
`rangeY` is where the Y packet is being requested. -/
structure Wire
    (t : Trolley h M) (u a : ℚ) (rangeY : ℚ → Prop)
    (px : Glass x h.billX.studio dx) (py : Glass y h.billY.studio dy) where
  pair : Twins o.w o.A o.b (o.call.cost u) a px.deck py.deck
  beam : o.station.Beam px py pair
  glyph : Call.Glyph pair px.bare.arm (DMap.mk t.hull.S.tgt)
  hot (z) : rangeY z → t.HotY (bar py z)
  static (z) : rangeY z → pair.TGamma o.call.showx.rep (mark py z)
    ((t.hull.T (bar py z)).post o.θx.rep)

variable {o}
  {t : Trolley h M} {u a : ℚ} {rangeY : ℚ → Prop}
  {px : Glass x h.billX.studio dx} {py : Glass y h.billY.studio dy}

theorem Wire.safe [StoveLaw] (w : o.Wire t u a rangeY px py)
    (l : o.station.Lit) :
    t.Safe :=
  ⟨_, point_upper l.left.heading I, _, point_upper l.right.heading I,
    w.beam.smokes l w.glyph⟩

theorem Wire.crew (w : o.Wire t u a rangeY px py)
    (l : o.station.Lit) (r : t.Realizes t.rack) :
    Station.Crew (P := o.station) t.rack px py w.pair := by
  have eq : DMap.mk o.station.j ≫ DMap.mk t.rack.S.tgt = DMap.mk t.hull.S.tgt :=
    DMap.mk_eq.mpr ⟨Row.tgtIso r.S.some⟩
  refine ⟨w.beam, ?_, fun i => (r.boundedS
    (point_upper l.left.heading I) (point_upper l.right.heading I)
    (h.tX.gen.obj i)).2⟩
  exact (congrArg (Call.Glyph w.pair px.bare.arm) eq).mpr w.glyph

theorem Wire.meter (w : o.Wire t u a rangeY px py)
    (l : o.station.Lit) (r : t.Realizes t.rack)
    {z} (hz : rangeY z) :
    o.call.RecordsX a z (t.rack.T (bar py z)).tgt.ob ∧
    o.call.Receipt (o.call.cost u) a (py.paid.f.obj (mark py z)) (t.rack.T (bar py z)) :=
  w.beam.invoice l (r.T _ (w.hot z hz)) (w.static z hz)
    (r.boundedT (point_upper l.left.heading I) (point_upper l.left.heading I)
      _ (w.hot z hz)).2

end Office
/-! ## Newsletter interface -/

open Probe ArithmeticGeometry.Langlands.Slot

namespace Office

variable (o : Office x y h M)

/-- Amount in user orientation. -/
def rate (a : ℚ) := (o.call.amount a)⁻¹

abbrev engine := gear o.d o.q.K

abbrev X := o.station.X
abbrev Y := o.station.Y

variable [GeneralizedBooleanAlgebra M]

/-- A slot is a matching of bare and paid Y rays at position z.
Slots are specified by callers.
`label` coordinates on markers are over possibly different types;
we don't need any equation between these coordinates. -/
abbrev Slots {F : Face} (y : Pod S (yrs.machine m)) (h : Perch yrs U F y.F m) :=
  ℚ → h.tY.Packet → y.edict.Packet → Prop

/-- Bulletin after clearance at this aperture. Reports safety; readers still need
booking and receipts to get an extension.
Given an actual extended `t` as well, readers get quantitative estimates.
X/Y are labels of target dials (so Y is S, X is T).
The answers throughout all apertures at this office use the **same**
`o.call.score v`.
Flight for *any* bare pair of tuners checked with a drum.
The bill receipt for matched Y slots does not include
identification of office pointers with tickets (an extra requirement).
-/
structure Bulletin (t : Trolley h M) (cost a : ℚ)
    (slots : Slots y h) : Prop where
  pos : 0 < a
  warm : o.call.Warm
  safe : t.Safe
  valid {z i j} : slots z i j → Overt y h.billY.studio i z ∧ t.HotY i
  X (r : t.Realizes t.rack) {z i j} : slots z i j →
    o.call.RecordsX a z (t.rack.T i).tgt.ob ∧ o.call.Receipt cost a j (t.rack.T i)
  Y (r : t.Realizes t.rack) {z i} : Overt x h.billX.studio i z →
    o.call.RecordsY a z (t.rack.SAt i).tgt.ob
  fly [RoofLaw] [PricingAPI] (r : t.Realizes t.rack)
    {D : DGCat.{0}} [Stable D] {p : Drum D}
    {tx : Tuner o.X h.tX D} {ty : Tuner o.Y h.tY D} {d : ℕ}
    (left : Due x.H tx.σ) (right : Due y.H ty.σ)
    (ready : (o.station.kite t.rack p tx ty).Ready d) :
    (o.station.kite t.rack p tx ty).Flies d o.engine (-o.sat) a (o.rate a)

variable {o} {t : Trolley h M} {c a : ℚ} {slots : Slots y h}

theorem Bulletin.rate_pos (b : o.Bulletin t c a slots) : 0 < o.rate a :=
  inv_pos.mpr (b.warm.toClear.pos b.pos)

theorem Bulletin.clutches [Price.Brody] (b : o.Bulletin t c a slots)
    (r : t.Realizes t.rack) {z i j} (in_slot : slots z i j) :
    o.engine.Clutches o.X o.X (t.rack.T i).tgt.ob a
      ((z : ℝ) - (-o.sat : ℚ)) (o.rate a) :=
  (Call.Record.hint (b.X r in_slot).1).clutches b.warm.toClear b.pos

variable [RoofLaw] [StoveLaw] [CanvasLaw] [FundingAPI] [KiteAPI] [Price.Brody]

theorem Wire.bulletin {dx dy}
    {px : Glass x h.billX.studio dx} {py : Glass y h.billY.studio dy}
    {u : ℚ} {rangeY : ℚ → Prop}
    (w : o.Wire t u a rangeY px py)
    (l : o.station.Lit)
    (in_slot : ∀ z i j, slots z i j →
      rangeY z ∧ i = bar py z ∧ j = py.paid.f.obj (mark py z)) :
    o.Bulletin t (o.call.cost u) a slots where
  pos := w.beam.pos
  warm := l.toWarm
  safe := w.safe l
  valid s := by
    obtain ⟨g, rfl, _⟩ := in_slot _ _ _ s
    exact ⟨overt w.beam.gy _, w.hot _ g⟩
  X r _ _ _ s := by
    obtain ⟨g, rfl, rfl⟩ := in_slot _ _ _ s
    exact w.meter l r g
  Y r _ _ hi := (w.crew l r).output l hi
  fly := by
    intro _ _ r D _ p tx ty d
    exact (w.crew l r).fly l

end Office
/-! ## Office panels: λ adapter -/

namespace Office
variable (o : Office x y h M)

abbrev feeX : h.X.Obj → ℂ := fun u => o.call.billx (o.θx.obj u)
abbrev feeY : h.Y.Obj → ℂ := fun u => o.call.billy (o.θy.obj u)

/-- Bivariate panels (aperture, total static displacement). -/
abbrev panel (i : Peak.Side) (v : h.X.Obj) : Bivar :=
  (o.call.score v).panel i

variable {o}

theorem degree (w : o.call.Warm) (i) (v) :
    (o.panel i v).totalDegree ≤ o.q.K.D := by
  cases i
  · exact (w.ok v).deg_X
  · exact (w.ok v).deg_Y

theorem balance (w : o.call.Warm) (nn : 0 ≤ o.q.η) (v) :
    ‖ev (o.panel .X v) 0 0 - ev (o.panel .Y v) 0 0‖ ≤
      o.q.η * (o.X.price I).mass v :=
  balance_zero nn w.key (w.ok v) w.spin (fares_coe _ _)

variable [GeneralizedBooleanAlgebra M]
variable {t : Trolley h M} {c a : ℚ} {slots : Slots y h}


theorem Bulletin.panelX (b : o.Bulletin t c a slots)
    (r : t.Realizes t.rack) {z i j} (in_slot : slots z i j) (v) :
    o.rate a • o.feeX ((t.rack.T i).tgt.ob v) =
      ev (o.panel .X v) a ((z : ℂ) + o.sat) := by
  have p := ((b.X r in_slot).1 v).panel
  unfold Call.turn at p
  push_cast at p
  exact p

theorem Bulletin.panelY (b : o.Bulletin t c a slots)
    (r : t.Realizes t.rack) {z i} (hi : Overt x h.billX.studio i z) (v) :
    o.rate a • o.feeY ((t.rack.SAt i).tgt.ob v) =
      ev (o.panel .Y v) a ((z : ℂ) + o.sat) := by
  have p := (b.Y r hi v).panel
  unfold Call.turn at p
  push_cast at p
  exact p

end Office
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

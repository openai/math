module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare.Core

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.ActorsPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Navigation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Receipt

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Cap actors: meetings once underway

Heading, placement, clearance:

* at cap encounters, the records in `Visit.record`;
* yearly wardrobe and duets;
* strong clearance even for very close consecutive pitches,
  by separation at a meeting;
* gap from scanners.

Finally getting underway and assembling the criteria from
`Gallery`, `Navigation` and the year allowances.
Cf. ADS dann and rgeo (caps).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KSolve

section
open scoped KSize
open Ultra ZoomCalc DSL Geod
open scoped Matrix

variable [Zoom]

open Heng ZoomCalc.Cart Stave Silo

/-- Attire pricing from an angular gap to the peg-zero meridian. -/
theorem attire_of_peg [GenericTheory]
    {σ : ℝ} {s ε : K} {x u : K4} {g : Mat4 K}
    (f : Heng.Frame s x g) (r : Heng.Ray g u)
    (e : 0 < ε) (low : Low (σ/100) ε)
    (speed : 10*ε ≤ |u 0| ∧ |u 0| ≤ ε⁻¹) (axial : ε ≤ |peg x g u|) :
    Attire σ g x (g *ᵥ u) := by
  have ratio := Set.mem_Icc.mp (f.energy_ratio r)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact low.of_abs_le (by ksolve [ratio, speed, e])
  · rw [neg_div]
    exact low.inv.of_abs_le (by ksolve [ratio, speed, e])
  · apply price_size.mp
    apply (show Price 0 (1000:K) from Price.ofNat 1000).of_abs_le
    unfold D.Geo.Pair.normed
    rw [size_smul]
    have t : size (g *ᵥ u) ≤ 100 * |u 0| := by ksize [f.speed r.null, f.norm]
    have lb : |u 0|/4 ≤ |(g *ᵥ u) 0| := by ksolve [ratio, speed, e]
    rw [abs_inv, ← div_eq_inv_mul, abs_div, abs_of_nonneg (size_nonneg _), abs_abs,
      div_le_iff₀ (show 0 < |(g *ᵥ u) 0| by ksolve [lb, speed, e])]
    change _ ≤ |(1000:K)| * _
    ksolve [t, lb]
  · rw [show D.Geo.Pair.normed (g *ᵥ u) ⬝ᵥ AxK.axis x = peg x g u from ?_]
    exact low.of_abs_le (le_trans (abs_of_pos e).le axial)
    simp [D.Geo.Pair.normed, AxK.axis, vec4, peg, dotProduct, Fin.sum_univ_succ]
    ring
  · rw [quadForm, D.Geo.Pair.normed, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr f.det_ne),
      Matrix.one_mulVec, smul_dotProduct, dotProduct_smul, dotProduct_comm,
      ← Geod.bil, r.null, smul_zero, smul_zero]
    exact .zero

variable [Request] [Design] [Forecast] [Block]

open scoped Short

omit [Forecast] in
theorem Ride.Safe.threshold
    [GenericTheory] [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]
    {p : Park} {i} {r : Ride p i} {w} (h : r.Safe w)
    (k : p.Coastline) {a} (ha : p.Box a) :
    |r.f.train.heading a 0| ∈ Set.Icc (p.ε 605) (p.ε 605)⁻¹ ∧
    |3 * p.b.red * r.ratio a| ∈ Set.Icc (p.ε 606) (p.ε 604) := by
  rw [Set.mem_Icc, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · kv p [h.speed ha]
  · ks p [h.ratio_bounds ha, Set.mem_Icc.mp k.red]

section
variable [AlmanacTables] [Desk] [Calendar] [Aperture] [Vista] [Bell]

def gap (b : Brochure) := b.slip.dial.Δ ^ 2

/-- Adding bearings and the gap scale to a year. -/
structure Jubilee (p : Ground) (j : ℤ) (b : Brochure) (w : ℝ) : Prop
    extends Gala p j b w, p.Bearings b where
  delta : 0 < b.slip.dial.Δ ∧ b.slip.dial.Δ ≤ p.park.ε 650
  gap_price {t k} : Fees t j b.slip w k 3 → Low (t.charge/10^51) (gap b)
  diameter : b.slip.dial.Hdiam ≤ p.park.ε 630

/-- A year versus next. -/
structure Advance (p : Ground) (y z : Brochure) : Prop extends p.Passage y z where
  drops : z.slip.dial.Δ ≤ y.slip.dial.Δ / 2

section
variable [PiecerAll]

structure Visit (p : Ground) (j : ℤ) (w : ℝ) (a : Take) : Prop
    extends Appears p j w a, Jubilee p j a.b w

variable [Show] [Cast] [Fit]
variable [GenericTheory] [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

namespace Visit
variable {p : Ground} {j : ℤ} {w : ℝ} {a : Take}

/-- Measurements at an encountered point. -/
structure Record (p : Ground) (a : Take) (v : K) (e : Bool) (c : Coord K) (x : K4) : Prop where
  open_set : (lead p a e).Open c
  point : p.park.m.point ((lead p a e).site v c) = x
  frame : Heng.Frame p.hall.s x (a.b.nom v x)
  ray : Heng.Ray (a.b.nom v x) ((a.half e v).guide.heading c)
  speed : |(a.half e v).guide.heading c 0| ∈ Set.Icc (p.park.ε 605) (p.park.ε 605)⁻¹
  axial : let u := (a.half e v).guide.heading c
          |peg x (a.b.nom v x) u| ∈ Set.Icc (p.park.ε 606) (p.park.ε 604)
  yaw : peg x (a.b.nom v x) ((a.half e v).guide.heading c) =
    3 * p.park.b.red * ((lead p a e).ride v).ratio c
  location : p.Location x
  places : a.Places x

theorem record (h : Visit p j w a) {v e c x}
    (ha : (a.half e v).Visible c ∨ (a.half e v).Shows c)
    (win : (a.half e v).win.pos c = x) : Record p a v e c x := by
  rw [h.half] at ha win
  let d := lead p a e
  have f : d.Plays (fare w) := h.plays_lead e
  have k : (d.piece v).Hit c :=
    ha.elim f.visible (fun z => z.elim (fun l => f.light l.ne') (fun l => (lt_irrefl (0:K) l).elim))
  have o := f.hit k
  have point : p.park.m.point (d.site v c) = x := (f.point o v).trans win
  have z : (p.ride a.b d.i v).f.Z c = x := (d.pos o v).symm.trans win
  have ray := h.ray d.i v o.box
  dsimp only at ray
  rw [z] at ray
  rcases ray with ⟨ff, rr, yaw, -⟩
  have loc : p.Location x := by rw [← point]; exact h.location (h.site d.i d.k v o.box)
  refine ⟨o, point, ff, by rw [h.half]; exact rr, ?_, ?_, by rw [h.half]; exact yaw, loc, ?_⟩
  · rw [h.half]
    exact ((f.safe v).threshold f.coast o.box).1
  · rw [h.half]
    change |peg _ _ ((p.ride a.b d.i v).f.train.heading c)| ∈ Set.Icc _ _
    rw [yaw]
    exact ((f.safe v).threshold f.coast o.box).2
  · have depth := k.ratio
    change 0.37 < p.hall.level ((d.half v).win.pos c) / d.board.tide at depth
    rw [win, lt_div_iff₀ f.tide] at depth
    have tide : a.b.slip.dial.Hdiam ≤ d.board.tide := by
      change _ ≤ (p.annual a.b).u.tide a.crop
      cases a.crop <;> first | exact h.diameter | exact le_rfl
    constructor
    · rw [h.role, h.hall]; exact loc.radius.2
    · rw [h.hall]; ksolve [depth, f.tide]
    · rw [h.hall]; ksolve [loc.off]
    · rw [h.hall]
      intro _
      exact ⟨by ksolve [depth, f.tide, tide], loc.chart⟩

variable (h : Visit p j w a)
include h

variable [ElemTheory] [LensTheory]

omit [IntegrationTheory] [D.Geo.MeridianTheory] in
theorem head {v e c x} (r : Record p a v e c x) :
    (a.half e v).shot.head 0 c = (a.half e v).guide.heading c := by
  rw [h.half]
  exact (h.plays_lead e).head r.open_set v

theorem roleAt {t} (f : Fees t j a.b.slip w a.crop 3) :
    a.RoleAt t where
  surveyed := h.surveyed
  places e v _ hc := (h.record (.inl (.inl ⟨_, bright_pos hc⟩)) rfl).places
  clad _ v e _ _ := by
    refine ⟨fun hc => ?_, ?_⟩
    · have m := h.record (.inr (.inl (bright_pos hc))) rfl
      rw [h.head m]
      refine attire_of_peg m.frame m.ray (p.park.pos 606) ?_ ?_ m.axial.1
      · have l : Low (t.η/100/4) p.park.L := (h.ready_lead f e).lowL
        have z : Low (t.η/100) (p.park.L ^ 4) := by zprice [l]
        exact z.of_abs_le (by ks p.park [])
      · ks p.park [Set.mem_Icc.mp m.speed]
    · rw [h.half]
      exact fun m => (lt_irrefl (0:K) (bright_pos m)).elim
  splendid := by rw [h.role]; intro; contradiction

end Visit

end

/-! ## Encounters -/

theorem Jubilee.at_box {p : Ground} {j b w} (h : Jubilee p j b w) (i v) :
    (p.ride b i v).Safe (fare w) :=
  (h.plays i .full).safe v

variable [GenericTheory] [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

theorem Jubilee.separation {p : Ground} {i j y z w t}
    (h : Jubilee p i y w) (k : Jubilee p j z t) (m : Advance p y z)
    {u : Seat} {a b v r} (ha : p.park.Box a) (hb : p.park.Box b)
    (meet : (p.ride y u v).f.pos a = (p.ride z u v).f.pos b + Pi.single 1 r)
    (deck : p.park.Deck r) :
    gap y / 2 ≤ |(p.ride y u v).ratio a - (p.ride z u v).ratio b| := by
  let L := p.ride y u v
  let R := p.ride z u v
  have hy := h.at_box u v
  have hz := k.at_box u v
  have shift : gap y * 0.75 ≤ |L.t - R.t| := by
    change _ ≤ |y.slip.dial.Δ ^ 2 - z.slip.dial.Δ ^ 2|
    unfold gap
    ksolve [m.drops, h.delta.1, k.delta.1]
  have n : L.Meeting R (Pi.single 1 r) (2*|L.t-R.t|) a b := by
    refine ⟨⟨⟨by simp, by simp, rfl, hy.setup.diff hz.setup, ?_⟩,
      hy.toSails, hz.toSails⟩, ha, hb, meet⟩
    intro x hx
    unfold L
    rw [h.deck_jet u v hx deck]
    exact (m.jet u v hx).mono (by
      have u' : y.slip.dial.Δ ^ 5 ≤ gap y :=
        pow_le_pow_of_le_one h.delta.1.le (by ks p.park [h.delta]) (by decide)
      ksolve [u', shift])
  exact le_trans (by ksolve [shift]) (n.separation (by ksolve []))

theorem Jubilee.yaw {p : Ground} {i j y z w t}
    (h : Jubilee p i y w) (k : Jubilee p j z t)
    {u u' : Seat} (m : u = u' → Advance p y z)
    (gate : u.gate = u'.gate) (south : u.south = u'.south)
    {a b v r} (ha : p.park.Box a) (hb : p.park.Box b)
    (meet : (p.ride y u v).f.pos a = (p.ride z u' v).f.pos b + Pi.single 1 r)
    (deck : p.park.Deck r) :
    gap y / 2 ≤ |(p.ride y u v).ratio a - (p.ride z u' v).ratio b| := by
  by_cases band : u.band = u'.band
  · have e : u = u' := Seat.ext gate south band
    subst u'
    exact h.separation k (m rfl) ha hb meet deck
  · have q : 0.5 ≤ |(u.band.bar : K) - u'.band.bar| := by
      revert band
      cases u.band <;> cases u'.band <;> norm_num [Band.bar]
    unfold gap
    ks p.park [q, h.delta, (h.at_box u v).yaw ha, (k.at_box u' v).yaw hb]

variable [PiecerAll] [Show] [Cast] [Fit]

namespace Visit

/-- Same-day encounter or going on to tomorrow. -/
def Peer (p : Ground) (a b : Take) : Prop :=
  (a.cell ≠ b.cell ∧ a.b = b.b) ∨ Advance p a.b b.b

variable {p : Ground} {i j : ℤ} {w t : ℝ} {a b : Take}
variable (h : Visit p i w a) (k : Visit p j t b) (m : Peer p a b)
include h k m

theorem apart {v e f c d x}
    (r : Record p a v e c x) (s : Record p b v f d x) :
    Heng.Apart x (a.b.nom v x) (b.b.nom v x)
      ((a.half e v).guide.heading c) ((b.half f v).guide.heading d) (gap a.b) := by
  refine ⟨?_, ?_, ?_, .inr ?_⟩
  · unfold gap
    ksolve [h.delta.1]
  · unfold gap
    ks p.park [h.delta]
  · rcases m with m|m
    · rw [m.2, sub_self, size_zero]
      ksolve []
    · apply (m.nom v x).trans
      have z : a.b.slip.dial.Δ ^ 5 = a.b.slip.dial.Δ * gap a.b ^ 2 := by unfold gap; ring
      rw [z]
      exact mul_le_mul_of_nonneg_right (by ks p.park [h.delta]) (sq_nonneg _)
  · have coast : p.park.Coastline := (h.plays_lead e).coast
    obtain ⟨g, t, z, dck, meet⟩ := coast.only
      (h.site _ _ _ r.open_set.box) (k.site _ _ _ s.open_set.box)
      (r.point.trans s.point.symm)
    rw [r.yaw, s.yaw, ← mul_sub, abs_mul]
    have sw (eq : label a e = label b f) : Advance p a.b b.b :=
      m.resolve_left (fun n => n.1 (by rw [h.cell e, k.cell f, eq]))
    apply le_trans (show gap a.b ≤ 2 * (gap a.b / 2) by ksolve [])
    apply mul_le_mul
    · ksolve [Set.mem_Icc.mp coast.red]
    · exact h.toJubilee.yaw k.toJubilee sw g t r.open_set.box s.open_set.box meet dck
    · unfold gap; ksolve []
    · exact abs_nonneg _

variable [ElemTheory] [LensTheory]

theorem strong {u} (price : Fees u i a.b.slip w a.crop 3) (e f v) :
    Spark.Strong ((a.costume u).h + (b.costume u).h) a.short
      (a.half e v) (b.half f v) where
  ring {c d} l r meet := by
    have p := h.record (.inr (.inl (bright_pos l))) rfl
    have q := k.record (.inr (.inl (bright_pos r))) meet.symm
    have z := ((h.apart k m p q).ring p.frame q.frame p.ray q.ray).low (h.gap_price price)
    have metric : (a.half e v).shot.g = a.b.nom v := by rw [h.half]; rfl
    rw [Lens.Shot.ring, metric]
    simp only [Lens.Shot.dir, Lens.Shot.time, h.head p, k.head q]
    rw [two_mul] at z
    exact z
  chime := by
    rw [h.half]
    exact fun l => (lt_irrefl (0:K) (bright_pos l)).elim

theorem duet {u} (price : Fees u i a.b.slip w a.crop 3) (f) : a.Duet b u f .clear where
  pledge := {
    strong _ e := h.strong k m price e f
    weak := by intro; contradiction
    tiled := by intro; contradiction
    roll := by intro; contradiction
    rolled := by intro; contradiction
    holds := by intro; contradiction
  }
  concord := by intro; contradiction
  sparkles := by rw [h.role]; intro; contradiction

end Visit
end

/-! ## Festival input and criteria it pays -/

variable [AlmanacTables] [Desk] [Calendar] [Aperture] [Vista] [Bell] [Rider]

structure Festival : Prop where
  jubilee {p : Ground} {j b w} : p.OK → Event p.toProvince j b w → Jubilee p j b w
  advance {p : Ground} {g} : p.OK → Ensemble.OK g p.toProvince → g.pair →
    Advance p g.y.b g.z.b

variable [PiecerAll]

namespace Festival
variable (h : Festival)
include h

theorem visit {p : Ground} {j w} {a : Take} (hp : p.OK)
    (r : a.role = .rim) (m : a.plays) (e : Event p.toProvince j a.b w) :
    Visit p j w a :=
  let z := h.jubilee hp e
  { z with role := r, acts := m }

theorem paid {p : Ground} {s} {a : Take} {t} (hp : p.OK) (hs : Stagebill.OK s p.toProvince)
    (r : a.role = .rim) (m : a.Pays s t) :
    Visit p s.i s.w a ∧ Fees t s.i a.b.slip s.w a.crop 3 := by
  have f := m.fees
  rw [r] at f
  exact ⟨h.visit hp r m.plays (by rw [m.eq]; exact hs), f⟩

variable [Show] [Cast] [Fit]
variable [GenericTheory] [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

theorem ray {p : Province} (hp : p.OK) {a : Take} (r : a.role = .rim) (m : a.Valid p)
    (v e c) (ha : (a.half e v).Visible c ∨ (a.half e v).Shows c) :
    let x := (a.half e v).win.pos c
    let u := (a.half e v).guide.heading c
    let g := a.b.nom v x
    Heng.Frame a.b.hall.s x g ∧ Heng.Ray g u ∧
      |u 0| ∈ Set.Icc (a.b.hall.d ^ s 605) (a.b.hall.d ^ s 605)⁻¹ ∧
      |Heng.peg x g u| ∈ Set.Icc (a.b.hall.d ^ s 606) (a.b.hall.d ^ s 604) := by
  obtain ⟨l, _, _, u⟩ := m
  have z := h.visit (p := ground hp) hp r l u
  have t := z.record ha rfl
  rw [z.hall]
  exact ⟨t.frame, t.ray, t.speed, t.axial⟩

variable [ElemTheory] [LensTheory]

theorem years : Role.rim.Years :=
  fun _ _ hp hs _ _ r m =>
    let ⟨l, f⟩ := h.paid (p := ground hp) hp hs r m.pays
    l.roleAt f

theorem duets : Role.rim.Duets := by
  intro p g hp hg d a d' b _ v r s _ _ f
  refine ⟨.clear, ?_⟩
  intro _ m n
  obtain ⟨u, y⟩ := h.paid (p := ground hp) hp (hg.day d) r m
  obtain ⟨w, -⟩ := h.paid (p := ground hp) hp (hg.day d') s n
  refine u.duet w ?_ y f
  rcases v with ⟨rfl, clt, -⟩ | ⟨pair, rfl, rfl, -⟩
  · exact .inl ⟨clt.ne', m.eq.trans n.eq.symm⟩
  · right
    rw [m.eq, n.eq]
    exact h.advance hp hg pair

theorem score [ShootAPI] [MatchAPI] : Role.rim.Score :=
  score_of_gala (fun hp hs => (h.jubilee hp hs).toGala)

end Festival

end

/-! ## Towards high optics -/

section
open Geod DSL ZoomCalc Heng
variable [Zoom] [GenericTheory]

/-- On the cone, scanner inclination is bounded away from
zero; hence so is the peg of the scanner direction. -/
theorem scan_lower {a : Hall K} {x : K4} {g : Mat4 K}
    (f : Heng.Frame a.s x g) (rx : 0.004 ≤ a.R x)
    {ξ : KV 3} (unit : ξ ⬝ᵥ ξ = 1) (cone : a.signal x ξ ≤ 0.0001) :
    0.003 ≤ |scanPeg x g ξ| := by
  have inc : 0.003 ≤ |Hall.inclination x ξ| := by
    simp only [Hall.signal] at cone
    ksolve [cone, rx]
  have le : 1 ≤ Hall.radius x := by
    change 1 ≤ AxK.srad x
    ksolve [f.band]
  have one : Hall.length ξ = 1 := by
    unfold Hall.length
    rw [unit]
    exact K.sqrt_one
  rw [Hall.inclination, one, mul_one, abs_div, abs_neg] at inc
  have root := Set.mem_Icc.mp (f.scan_info unit).root
  change _ ≤ |Hall.pPhi x ξ / -OpticK.root g ξ|
  rw [abs_div, abs_neg]
  apply inc.trans
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by ksolve [root]) (by ksolve [root, le])

open scoped Short
open Silo
variable [Request] [Design] [Forecast] [Block]
variable [AlmanacTables] [Desk] [Calendar] [Aperture] [Vista] [Bell] [Rider]
variable [PiecerAll] [Show] [Cast] [Fit]
variable [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

theorem Visit.hard {p : Ground} {a : Take} {w} (h : Visit p 0 w a) (ok : p.OK)
    {v e c x} (l : 0 < (a.half e v).light c) (xc : (a.half e v).win.pos c = x)
    {ξ : KV 3} (unit : ξ ⬝ᵥ ξ = 1)
    (cone : a.b.hall.Cone (a.b.hall.coneWidth a.b.slip.X 0.03) x ξ) :
    let q := scan (a.b.nom v x) ξ
    100 * (a.band v x)^2 * (q ⬝ᵥ q) ≤ (q ⬝ᵥ (a.half e v).guide.heading c)^2 := by
  have r := h.record (.inr (.inl l)) xc
  have m := ok.conditions.margin Calendar.today
  have fee : High 0 (1 / (Calendar.slip 0).X) := by zprice [m.X_exact, m.x_pos]
  have i : 1 / (Calendar.slip 0).X ≤ 1 / 10^6 := by
    have u := fee.abs_lt (b := 1/10^6) (by zprice [])
    ksolve [u]
  rw [h.hall, h.edition.slip] at cone
  have s : p.hall.signal x ξ ≤ 0.0001 := cone.2.trans (by
    unfold Hall.coneWidth Hall.aperture
    ksolve [i, m.eta_tiny])
  have high := scan_lower r.frame r.location.radius.1 unit s
  have g : ScanGap (a.b.nom v x) ((a.half e v).guide.heading c) ξ 0.001 :=
    r.frame.scan_gap unit r.ray (by ksolve []) (by ksolve [])
      (by ks p.park [high, r.axial.2])
  rw [h.band]
  dsimp only
  ks p.park [g.hard, r.speed.1, (r.frame.scan_info unit).bound]

theorem Visit.lit {p : Ground} {a : Take} {w} (h : Visit p 0 w a) (ok : p.OK) :
    Flare.Litmus a 0 where
  hard l _ unit _ cone _ := h.hard ok l rfl unit cone
  tile l := by rw [h.half] at l; exact (lt_irrefl (0:K) l).elim
  duo ne l l' eq := (ne (h.only l l' eq)).elim
  time l := by
    rw [h.band]
    exact le_trans (by ks p.park []) (h.record (.inr (.inl l)) rfl).speed.1

end

/-! ## Getting underway -/

section
open Geod DSL ZoomCalc Silo Rotate
open scoped Short
variable [Request] [Design] [Forecast] [Block]
variable [TransferTheory] [FilterTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
variable [D.Geo.MeridianTheory] [ElemTheory] [Hammock.Theory]
variable [Geod.Theory]

section
variable [Zoom] [Desk] [Calendar]

namespace Festival

variable {p : Ground} {b : Brochure} {w : ℝ} (h : p.Live b w)
include h

theorem plays (i k) : (p.player b i k).Plays (fare w) := by
  have pastel (v) : (p.piece b i k v).Pastel :=
    ⟨⟨rfl, p.park.L_pos⟩, by rw [h.height]; ksolve [h.targets.height i], h.Δ.1⟩
  exact {
    safe := h.safe i
    coast := h.coast
    tide := h.tide_pos k
    small := h.tide_le k
    pastel := pastel
    joint := h.joint i
    lifts := h.models
    copy := h.copy i k
    mesh := h.leaflet.knob_pos ..
    link := Player.link h.stone h.year h.leaflet h.dial.Δ h.charts₀ (h.fine _)
    tau_pos := h.tau_pos _
    cover {v a} f :=
      have M : |p.park.M₀ a| < 1.1 := (pastel v).depth f.toLower
      have t : |p.park.σ a| < 3 := f.time
      (h.safe i v).cover (b.slip.leaflet.tau i.cell) h.coast (by ksolve [M]) (by ksolve [t])
    unique v _ := (h.safe i v).unique_tag h.coast
    growth v {_} f := (h.safe i v).growth h.coast f (h.tau_small _) }

theorem shift (i k) {m e D v r}
    (nom : NomMatch m Set.univ (b.nom v) (b.nom r))
    (zero : D 2 = 0)
    (chart : ∀ x, p.park.Sea x →
      p.park.m.chart e (x + pack D 0) = m.pos (p.park.m.chart i.south x)) :
    (p.player b i k).Shift e (fare w) m D v r where
  left := plays h i k
  right := plays h {i with south := e} k
  nom := nom
  zero := zero
  chart := chart _
  launch := h.coast.launch_shift (i := i) (m := ⟨m.m, m.a⟩) zero
    (fun x t => chart x (t.trans (by ks p.park [])))
    (r := p.ride b i v) (r' := p.ride b _ r) rfl

theorem returns (i k) : (p.player b i k).Returns := by
  apply Player.returns_of_shifts (r := fare w)
  intro v c d hc hd eq
  obtain ⟨z, dz, e⟩ := (h.safe i v).duplicate_pad h.coast hc.pad hd.pad
    (τ := b.slip.leaflet.tau i.cell) eq
  refine ⟨Pi.single 1 z, by cases c; simp [e], Player.period_of_turns ?_ ?_ (by simp),
    shift h i k (fun {_} _ => by simp) (by simp) ?_⟩
  · simp
  · rw [Pi.single_eq_same]; exact dz
  · intro x hx
    rw [show pack (Pi.single 1 z) 0 = Pi.single 1 z from
      funext fun j => by fin_cases j <;> simp [pack, Fin.snoc, Pi.single_apply, Fin.ext_iff]]
    rw [Iso.pos_ident]
    exact h.coast.shift _ hx dz

theorem rev (i k) {v r}
    (nom : NomMatch .rev Set.univ (b.nom v) (b.nom r)) :
    (p.player b i k).Shift (!i.south) (fare w) .rev 0 v r := by
  refine shift h i k nom rfl (fun x _ => ?_)
  rw [show pack (0 : Launch K) 0 = 0 from
    funext fun j => by fin_cases j <;> rfl, add_zero, Iso.pos_rev]
  unfold Stone.chart
  funext j
  cases i.south <;> fin_cases j <;> simp [AxK.rev, vec4, turn]

theorem spin (i k t z) (n : p.Bearings b) {v r}
    (nom : NomMatch (.az t z) Set.univ (b.nom v) (b.nom r)) :
    ∃ D, (p.player b i k).Shift i.south (fare w) (.az t z) D v r ∧
      (looped t z → (p.player b i k).Period D) := by
  let D : Launch K := fun j => p.park.slideBy i.south t z j.castSucc
  refine ⟨D, shift h i k nom rfl (fun x hx => ?_), fun q => Player.period_of_turns ?_ ?_ rfl⟩
  · rw [show pack D 0 = p.park.slideBy i.south t z from funext fun j => by fin_cases j <;> rfl]
    rw [n.slide _ _ _ (hx.trans (by ks p.park [])), Iso.pos_az]
    funext j; fin_cases j <;> rfl
  · change IntK (p.park.b.red * (p.park.b.pocketUnit / (2*K.pi)) *
      (Wing.sign i.south * t / (p.park.b.pocketUnit * p.park.b.red)))
    have unit := h.coast.unit_pos
    have red : 0 < p.park.b.red := zero_lt_one.trans_le h.coast.red.1
    cases i.south
    · convert q.1 using 1
      simp only [Wing.sign]; field_simp
    · convert q.1.neg using 1
      simp only [Wing.sign]; field_simp
  · simp [D, Park.longitude, Park.slideBy, q.2]

/-- Paying the player's bill. -/
theorem funded (i k t) (m : Ground.Credit b w k t) (cap : Capital b.slip) :
    (p.player b i k).Ready (fare w) t := by
  let g := (p.player b i k).gear t
  have pay : toll b w k ≤ bid g := by
    change _ ≤ t.charge / _
    price [m.toll, h.fare_nonneg, h.fare_le k]
  have fee : 0 ≤ t.fee := by price [m.fee_eq, m.η, Calendar.dw_nonneg]
  have cheap : wear ≤ t.η/100 := by unfold wear; price [m.η, Calendar.dw_nonneg]
  have L : Low (t.η/100/4) p.park.L := (h.stamp 610).low.mono (by price [m.η, Calendar.dw_nonneg])
  let c := h.paint i k
  exact {
    toPlays := plays h i k
    tau := (h.tau_stamp _).exactPrice
    port := rfl
    offset := fee
    plain := rfl
    ratio_eq := rfl
    spacing := h.leaflet.knob ..
    stitch := show 0 ≤ b.slip.year.pen i.cell 45000 by
      price [cap.stitch i.cell, h.pitch i.cell, h.charge_pos]
    cost := fee
    low := L.mono (show _ ≤ t.η by price [m.η, Calendar.dw_nonneg])
    pays := (h.fare_le k).trans pay
    colors := ⟨c.gap.mono pay, c.tide.mono pay, c.nonneg.trans pay, fun x hx => (c.level x hx).mono pay⟩
    band := (h.stamp 630).low.mono (by
      change wear ≤ t.charge / _
      price [wear_nonneg, wear_le h.nonneg, h.fare_le k, m.toll])
    lowL := L
    rate v {a} ha _ hu :=
      ((h.ready i).rate (h.stable i) (x := (v, a)) ha hu).mono (by price [cheap]) }

end Festival

end

variable [Aperture] [Vista] [Bell] [Rider]
variable [Environment] [Cash] [Navigation]

theorem festival [AlmanacTables] [Zoom] [Desk] [Calendar] : Festival where
  jubilee {p j b w} hp e := by
    have h := Ground.live hp e
    have n := Navigation.bearings hp e
    exact {
      toEvent := e
      flood := h.reads_flood
      plays := Festival.plays h
      site i _ v := (h.safe i v).near
      returns := Festival.returns h
      spin i k t z := Festival.spin h i k t z n
      rev := Festival.rev h
      ready i {_ _} f := Festival.funded h i _ _ (Ground.credit hp e f)
        (Cash.audit (s := ⟨j, b, w⟩) hp e).capital
      toBearings := n
      delta := h.Δ
      diameter := h.Hdiam.2.trans (by ks p.park [])
      gap_price {t k} f := by
        have m := (Ground.credit hp e f).toll
        unfold toll at m
        unfold gap
        zprice [(Ground.Lives.gap_stamp b).low, m, h.fare_nonneg, h.gap_pos, h.surf_nonneg k] }
  advance {p g} hp e y := by
    obtain ⟨u, v, c⟩ := e.pair y
    refine ⟨Navigation.passage hp (w := g.y.w) (u := g.z.w)
      (by rw [← u]; exact e.y) (by rw [← v]; exact e.z) c, ?_⟩
    have hy := Ground.lives hp e.y
    have lo := Ground.Lives.gap_stamp g.y.b
    have hi := Ground.Lives.gap_stamp g.z.b
    have w : Low g.y.b.slip.dialPrices.Δ (g.y.b.slip.dial.Δ / 2) := by zprice [lo.low]
    have d := (hi.price.high (by price [(Cash.move hp e y).Δ, hy.gap_pos])).abs_lt w
    ksolve [d, lo.pos]

theorem makeReceipt [PiecerAll] [Show] [Cast] [Fit] [LensTheory] : Receipt where
  score := festival.score
  years := by intro _ _ _ _; exact festival.years
  duets := by intro _ _ _ _; exact festival.duets
  ray hp := festival.ray hp

theorem makeRimArc [PiecerAll] [Show] [Cast] [Fit] : Flare.RimArc where
  ok := by
    intro _ _ _ _ p hp s hs i a r m b _
    have e : Event (ground hp).toProvince 0 a.b s.w := by rw [b, ← i]; exact hs
    exact (festival.visit hp r m e).lit hp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Rim.makeRimArc
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Rim.makeReceipt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

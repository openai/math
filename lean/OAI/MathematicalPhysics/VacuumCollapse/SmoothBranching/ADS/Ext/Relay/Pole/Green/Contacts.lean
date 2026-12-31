module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Green.Ink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Route
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHinge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetKnife

/-!
# Reading the polar sleeve

Put the formulas on the cap. Here we record decoding estimates
in the form we want, and pay the basic criteria (`Wallet.Well`).

# Acquisition: polar contacts

Our valuation can be tested wherever it scans at an anchor.
We are then on an arm, and we can describe valuation even
through the allowed variations by one depth.
Even earlier (without querying the wall moat) we can issue
a clearance central to the slab.

Here we also assign our walks, and check the valuation
variation at anchors on our own walks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Green

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.Brace

section
open Ultra ZoomCalc Stage Silo
open Room (Pin)
open Zinc (ep p gamma)
open scoped ZoomCalc.Fast

open ZoomCalc.Cart (size)
open AxK (srad shiftT)
open Room.Zones (ray)

variable [Zoom] [Grain]

/-- Scaled cap coordinates of a physical point. -/
def lens (h : Hall K) (b : Bool) : V4 K → V4 K :=
  (cape h b).cap gloss

/-- Our decoding region. -/
structure View (h : Hall K) (b : Bool) (x : V4 K) : Prop where
  span : |X h x| ≤ 0.91
  cone : sine x ≤ 0.69
  axis : 0 ≤ axial b x

/-- For interactions with Wall. -/
structure Port (h : Hall K) (b : Bool) (x : V4 K) : Prop
    extends View h b x where
  quay : lens h b x ∈ quay

/-- Slightly inside the port. -/
structure Pool (h : Hall K) (b : Bool) (x : V4 K) : Prop where
  span : |X h x| ≤ 0.66
  cone : sine x ≤ 0.67
  axis : 0 ≤ axial b x

theorem Pool.view {h b x} (hx : Pool h b x) : View h b x :=
  ⟨hx.span.trans (by brace), hx.cone.trans (by brace), hx.axis⟩

theorem View.span_one {h b x} (hx : View h b x) : |X h x| ≤ 1 :=
  hx.span.trans (by brace)

variable [Request] [Design] [Forecast] [Block] [Yard]

section

def ink (h : Hall K) (b : Bool) (k : Kit K) (x : V4 K) : Ink K :=
  ⟨stamp h b x, k.loc x 1, k.normal x⟩

variable (y : Brochure) (b : Bool)

/-- Decoded label and longitudinal coordinate. -/
def lab (x : Pin) : V4 K := (kit y b x.1).loc x.2

/-- In particular the slab label. -/
def z (x : Pin) : K := lab y b x 1

/-- From a normalized coordinate to a physical point. -/
def pos (v : K) (c : V4 K) : V4 K :=
  (kit y b v).jump c

def look (x : Pin) : Ink K := ink y.hall b (kit y b x.1) x.2

/-- Assigned sleeve. -/
def copy (v : K) : Sleeve K := paint (rate y) fun x => look y b (v,x)

/-- Its valuation. -/
def val (w : Bool) (x : Pin) : K := (rate y).val w (look y b x)

/-- Depth for replying to queries (not tapered). -/
def armD (i : Bool) (x : Pin) : K := (rate y).depth i (z y b x)

end

/-- Token for the cap. -/
def coin (b : Bool) : Zinc.Token := ⟨.pole,slot b⟩

def capOf (n : ℕ) : Bool := decide (n = 1)
def slots : Finset ℕ := {0, 1}

variable [PiecerAll]

/-- The sleeve indexing and assignment. -/
structure Layout : Prop where
  slots_eq : (Piecer.piece .pole).slots = slots
  colors : (Piecer.piece .pole).colors = {color}
  addresses : (Piecer.piece .pole).slot = fun _ => slot

/-- One-year receipt for doing acquisition tests on the pole layer.
The decoding estimates here are in physical coordinates on the cap;
we use through a fixed slab, both for decoding and for interactions
with Wall. Also identifying the issued sleeves. -/
structure Book (y : Brochure) (dw : ℝ) : Prop extends Weight y dw, Layout where
  board (b) : ∃ β w, OnBoard y b β w

  -- Cap coordinates
  first {b x} : View y.hall b x → lens y.hall b x 1 = X y.hall x
  cone {b x} : View y.hall b x → |a (lens y.hall b x) - sine x| ≤ 1e-6
  cart {b x} : View y.hall b x → (cape y.hall b).cart gloss (lens y.hall b x) = x
  from_quay (b) {q} : q ∈ quay →
    let x := (cape y.hall b).cart gloss q
    View y.hall b x ∧ lens y.hall b x = q

  -- Decoding
  loc {b} (x : Pin) : View y.hall b x.2 → pos y b x.1 (lab y b x) = x.2
  inside {b} (x : Pin) : View y.hall b x.2 → lab y b x ∈ berth
  slab {b} (x : Pin) : View y.hall b x.2 → |z y b x - X y.hall x.2| ≤ 1e-6
  reach {b} (x : Pin) : View y.hall b x.2 → |Kit.reach (lab y b x) - sine x.2 ^ 2| ≤ 1e-6
  jump (b v) {c} : |c 1| ≤ 0.6 → Kit.reach c ≤ 0.675^2 →
    View y.hall b (pos y b v c) ∧ lab y b (v,pos y b v c) = c
  jump_lifts (b v) : LiftsOn (pos y b v) berth
  jump_hol (b v) {c} : c ∈ berth → HolAt (pos y b v) c

  -- At launch on a chord
  start (b v l) : l ∈ field →
    pos y b v (withLast l 0) = (cape y.hall b).cart gloss (foot gloss l)

  -- Variation of slab label
  lab_hol {b} (x : Pin) : View y.hall b x.2 → HolAt (lab y b) x
  lifts (b) : LiftsOn (z y b) {x | View y.hall b x.2}
  high {b x x' t} : View y.hall b x.2 → View y.hall b x'.2 →
    0 ≤ t → HighCap y.hall t x x' → High t (z y b x - z y b x')
  sec {b x x'} (v) : View y.hall b x → View y.hall b x' →
    let d := lens y.hall b x - lens y.hall b x'
    |z y b (v,x) - z y b (v,x') - d 1| ≤ 0.001 * size d
  dif {b} (x : Pin) : View y.hall b x.2 → ∀ τ,
    let j := difZ (lens y.hall b) x.2 τ
    |difZ (z y b) x (0,τ) - j 1| ≤ 0.001 * size j
  probe {b} (x : Pin) : View y.hall b x.2 →
    y.hall.s * ep * difZ (z y b) x (0,ray x.2) ∈ Set.Icc 0.99 1.01
  normal {b} (x : Pin) : View y.hall b x.2 →
    size ((look y b x).n - ray x.2) ≤ p

  -- Sleeve
  echo (b x) {v w t} : inTime (y.nom v) (y.nom w) t →
    Same (look y b (w,shiftT t x)) (look y b (v,x))
  packet (b) : Packet (look y b)
  silk (b) : Wallet.silk .pole y (slot b) = copy y b
  linked (b) {v} {l : Hy (Ledger ℝ)} : (y.ledger v).Link l →
    (copy y b v).Link ((Piecer.piece .pole).sleeveRaw y.print l (slot b))

/-- With epoch change control. -/
structure Report (m : Coupon) : Prop where
  stack : Stack m
  day (d) : Book (m.day d) m.dw
  change {b} (x : Pin) : View m.y.hall b x.2 → High m.y.slip.fee.pole (z m.z b x - z m.y b x)

/-! ## Addresses -/

section
omit [Zoom] [Grain] [Block] [Yard]

omit [Request] [Design] [Forecast] [PiecerAll] in
@[simp] theorem cap_slot (b) : capOf (slot b) = b := by cases b <;> rfl

namespace Layout
variable (g : Layout)
include g

theorem slot_exists {n} (hn : n ∈ (Piecer.piece .pole).slots) : ∃ b, n = slot b := by
  rw [g.slots_eq] at hn
  simp only [slots, Finset.mem_insert, Finset.mem_singleton] at hn
  exact hn.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

theorem token (c b) : Zinc.token .pole c b = coin b := by
  rw [Zinc.token, g.addresses]
  rfl

theorem valid (b) : (coin b).Valid := by
  change slot b ∈ (Piecer.piece .pole).slots
  rw [g.slots_eq]
  cases b <;> decide

theorem coin_exists {T : Zinc.Token} (hr : T.role = .pole) (h : T.Valid) :
    ∃ b, T = coin b := by
  cases T with
  | mk r i =>
    change r = _ at hr
    subst r
    obtain ⟨b,rfl⟩ := g.slot_exists h
    exact ⟨b,rfl⟩

end Layout
end

namespace Report
variable {m : Coupon} (g : Report m)
include g

theorem first : Book m.y m.dw := g.day false
theorem last : Book m.z m.dw := g.day true

theorem hall (d) : (m.day d).hall = m.y.hall := g.stack.hall d

theorem sleeve (b d v) : Zinc.sleeve m (coin b) d v = copy (m.day d) b v :=
  congrFun ((g.day d).silk b) v

theorem value (b d w) : Zinc.value m (coin b) d w = val (m.day d) b w := by
  funext x
  rw [Zinc.value, g.sleeve]
  rfl

theorem view {b x} (hx : View m.y.hall b x) (d) : View (m.day d).hall b x :=
  (g.hall d).symm ▸ hx

theorem year {b} (x : Pin) (hx : View m.y.hall b x.2) (d) :
    High m.y.slip.fee.pole (z (m.day d) b x - z m.y b x) := by
  cases d
  · change High _ (z m.y b x - _)
    rw [sub_self]
    exact .zero
  · exact g.change x hx

theorem quiet {b} (x : Pin) (hx : View m.y.hall b x.2) (d) :
    (rate m.y).quiet (z (m.day d) b x) (z m.y b x) :=
  g.first.quiet (g.year x hx d)

end Report

/-! ## Inside the frame -/

variable {y : Brochure} {dw : ℝ}
variable {b i w : Bool} {x : Pin}

section
omit [Request] [Design] [Forecast] [Block] [Yard] [PiecerAll]
variable {h : Hall K} {x x' : V4 K}

theorem view_of (t : (stamp h b x).local) : View h b x :=
  ⟨t.X.trans (by brace), t.u.trans (by brace), (by brace : (0 : K) ≤ 2.07).trans t.axis⟩

theorem view_soft (t : (stamp h b x).local) (g : Soft h x x') : View h b x' := by
  have a : |X h x| ≤ 0.69 := t.X
  have c : sine x ≤ 0.55 := t.u
  have d : 2.07 ≤ axial b x := t.axis
  refine ⟨?_, ?_, ?_⟩
  · brace [a,g.X]
  · brace [c,g.sine]
  · brace [d,g.axis b]

end

section

omit [PiecerAll] in
theorem val_mem (y : Brochure) (b w x) : val y b w x ∈ Set.Icc (-70) 30 :=
  Rate.val_mem ..

omit [PiecerAll] in
theorem lit (h : -70 < val y b w x) : (stamp y.hall b x.2).local :=
  Rate.frame h

omit [PiecerAll] in
theorem core (hx : (stamp y.hall b x.2).clear) (w) :
    val y b w x = (rate y).score w (z y b x) :=
  Rate.core _ _ hx

namespace Book
variable (g : Book y dw)
include g

theorem thin : Thin y.hall := g.small.thin

theorem floor {x} (hx : View y.hall b x) : 2 ≤ srad x :=
  g.thin.floor hx.span_one

theorem port {x} (hx : Pool y.hall b x) : Port y.hall b x := by
  refine ⟨hx.view, ?_, ?_⟩
  · rw [g.first hx.view]
    brace [hx.span]
  · brace [hx.cone, g.cone hx.view]

theorem arm_slab (x : Pin) (hx : View y.hall b x.2) (i) :
    |aim i (z y b x) - aim i (X y.hall x.2)| ≤ 1e-6 := by
  rw [aim_dist]
  exact g.slab x hx

theorem inside_val (h : -70 < val y b w x) : |z y b x| ≤ 0.500001 :=
  g.bounds.inside h

theorem has_val (h : -70 < val y b w x) :
    Pool y.hall b x.2 ∧ |X y.hall x.2| ≤ 0.501 := by
  have t := lit h
  have a : |X y.hall x.2| ≤ 0.501 := by brace [g.inside_val h, g.slab x (view_of t)]
  exact ⟨⟨a.trans (by brace), t.u.trans (by brace), (view_of t).axis⟩, a⟩

variable [AxK.Theory]

theorem axis {x} (hx : View y.hall b x) : 2.97 ≤ axial b x :=
  g.thin.axis hx.span_one (by brace [hx.cone]) hx.axis

theorem clear {x} (hx : View y.hall b x) (hx' : |X y.hall x| ≤ 0.65)
    (hu : sine x ≤ 0.51) : (stamp y.hall b x).clear :=
  Signet.clear_of hx' hu ((by brace : (2.2 : K) ≤ 2.97).trans (g.axis hx))

/-- Comfortably inside on both arms. -/
theorem rich (w) (x : Pin) (ha : 0 ≤ axial b x.2)
    (hx : |X y.hall x.2| ≤ 0.49) (hu : sine x.2 ≤ 0.51) :
    30 ≤ val y b w x := by
  have v : View y.hall b x.2 := ⟨hx.trans (by brace), hu.trans (by brace), ha⟩
  have s := g.clear v (hx.trans (by brace)) hu
  exact g.bounds.rich w s (show |z y b x| ≤ 0.499 by brace [hx, g.slab x v])

variable [GenericTheory]

open Filter in
theorem soft (x : Pin) : ∀ᶠ x' : Pin in nhdsZ x, Soft y.hall x'.2 x.2 := by
  filter_upwards [eventually_high_nhdsZ (wage y)] with x' hx'
  exact ((g.high_pole hx'.price).mono g.tailored.pole_pos.le).soft

end Book
end

/-! ## Working in labels -/

omit [Request] [Design] [Forecast] [Block] [Yard] [PiecerAll] in
theorem cape_h (h : Hall K) (b) : (cape h b).h = ep := by
  unfold Zinc.ep Grain.ep
  rw [map_mul]
  rfl

section
omit [Request] [Design] [Forecast] [Block] [Grain] [Yard] [PiecerAll]

variable {c : V4 K} {A : K}

theorem reach_two (t : Kit.reach c ≤ A^2) (h : 0 ≤ A) : |c 2| ≤ A :=
  (sq_le_sq₀ (abs_nonneg _) h).mp (by
    rw [sq_abs]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans t)

theorem reach_three (t : Kit.reach c ≤ A^2) (h : 0 ≤ A) : |c 3| ≤ A :=
  (sq_le_sq₀ (abs_nonneg _) h).mp (by
    rw [sq_abs]; exact (le_add_of_nonneg_left (sq_nonneg _)).trans t)

theorem in_berth (h : |c 1| ≤ 0.9) (t : Kit.reach c ≤ 1^2) :
    c ∈ berth :=
  ⟨h.trans (by brace), (reach_two t zero_le_one).trans (by brace),
    (reach_three t zero_le_one).trans (by brace)⟩

end

section
omit [Yard] [PiecerAll]

/-- Both depths, in multiples of the corresponding retreats. -/
def deep (y : Brochure) (n z : K) : Prop :=
  ∀ i, n * (rate y).E i ≤ (rate y).depth i z

/-- Through the chords of interest. -/
structure Band (y : Brochure) (n : K) (c : V4 K) : Prop where
  deep : deep y n (c 1)
  two : |c 2| ≤ 0.422
  reach : Kit.reach c ≤ 0.665^2

theorem band_along {n} {l : DSL.Launch K} {s : K} :
    Band y n (withLast l s) ↔
      deep y n (l 1) ∧ |l 2| ≤ 0.422 ∧ (l 2)^2 + s^2 ≤ 0.665^2 :=
  ⟨fun h => ⟨h.deep,h.two,h.reach⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem Band.shorter {n} {l : DSL.Launch K} {s t : K}
    (h : Band y n (withLast l s)) (e : |t| ≤ |s|) : Band y n (withLast l t) := by
  obtain ⟨a,b,c⟩ := band_along.mp h
  exact band_along.mpr ⟨a, b, (add_le_add le_rfl (sq_le_sq.mpr e)).trans c⟩

theorem Band.three {n c} (h : Band y n c) : |c 3| ≤ 0.665 :=
  reach_three h.reach (by brace)

end

namespace Book
variable (g : Book y dw)
include g

theorem bay (b v) : (kit y b v).fan.bay = cape y.hall b := by
  obtain ⟨_,_,h⟩ := g.board b
  exact (h.pack v).bay

theorem date (b v) : (kit y b v).year = y.slip.toAlmanac := by
  obtain ⟨_,_,h⟩ := g.board b
  exact (h.pack v).year

theorem shape (b v) : PulseShape (kit y b v).pulse := by
  obtain ⟨_,_,h⟩ := g.board b
  exact (h.pack v).shape

theorem positive (b) : (cape y.hall b).Positive := by
  obtain ⟨_,_,h⟩ := g.board b
  rw [← g.bay b 0]
  exact (h.pack 0).temper.toPositive

theorem coord (b v) :
    (kit y b v).coord = (cape y.hall b).param gloss := by
  funext c; rw [Kit.coord, g.bay]

theorem fan_Z (b v c) :
    lens y.hall b (pos y b v c) = (kit y b v).fan.Z c := by
  rw [lens, ← g.bay b v]
  rfl

variable {n : K} {c : V4 K}

theorem deep_iff (b v) : (kit y b v).deep n c ↔ deep y n (c 1) := by
  rw [Kit.deep, g.date, g.bay, cape_h, ← sub_neg_eq_add]
  constructor
  · rintro ⟨a,b⟩ (_|_)
    · exact b
    · exact a
  · intro t; exact ⟨t true,t false⟩

theorem less_deep {z n' : K} (h : deep y n z) (hn : n' ≤ n) : deep y n' z :=
  fun i => (mul_le_mul_of_nonneg_right hn (g.bounds.pos i).le).trans (h i)

theorem less {n' : K} (h : Band y n c) (hn : n' ≤ n) : Band y n' c :=
  ⟨g.less_deep h.deep hn, h.two, h.reach⟩

theorem deep_abs {z : K} (h : deep y n z) (hn : 0 ≤ n) : |z| ≤ 0.5 := by
  have a (i) := g.less_deep h hn i
  simp only [g.bounds.depth_le_iff, zero_mul, zero_div, sub_zero] at a
  exact abs_le.mpr ⟨neg_le.mp (a false), a true⟩

theorem one (h : Band y n c) (hn : 0 ≤ n) : |c 1| ≤ 0.5 :=
  g.deep_abs h.deep hn

theorem berth (h : Band y n c) (hn : 0 ≤ n) : c ∈ berth :=
  in_berth ((g.one h hn).trans (by brace)) (h.reach.trans (by brace))

theorem pop (b v) (h : Band y n c) (hn : 0 ≤ n) :
    Pool y.hall b (pos y b v c) ∧ |X y.hall (pos y b v c)| ≤ 0.501 ∧
      lab y b (v,pos y b v c) = c := by
  have z1 := g.one h hn
  obtain ⟨a,k⟩ := g.jump b v (z1.trans (by brace)) (h.reach.trans (by brace))
  have w := g.slab (v,pos y b v c) a
  rw [z, k] at w
  have r := g.reach (v,pos y b v c) a
  rw [k] at r
  have u : |X y.hall (pos y b v c)| ≤ 0.501 := by brace [w,z1]
  exact ⟨⟨u.trans (by brace), by brace [r,h.reach], a.axis⟩, u, k⟩

theorem deep_of {t} (h : t ≤ val y b false x) (ht : -70 < t) :
    deep y (t+50) (z y b x) :=
  fun i => g.bounds.depth_of (h.trans (min_le_right ..)) ht i

theorem value_of {t} (hx : (stamp y.hall b x.2).clear)
    (h : deep y n (z y b x)) (ht : t ≤ 30) (hn : t+50 ≤ n) :
    t ≤ val y b false x := by
  rw [core hx]
  exact g.bounds.from_deep ht (g.less_deep h hn)

end Book

/-! ## Basic criteria -/

section
omit [Grain] [Yard] [PiecerAll]

omit [Request] [Design] [Forecast] [Block] in
theorem blur_shut {a c : K} (h : Blur a c) : Blur (Wallet.shut a) (Wallet.shut c) :=
  (h.min_left _).max_left _

omit [Request] [Design] [Forecast] [Block] in
theorem shift (t) (x : V4 K) :
    x + ![t,0,0,0] = shiftT t x :=
  ext4 rfl (add_zero _) (add_zero _) (add_zero _)

omit [Block] in
theorem in_time {v v' t} (h : Wallet.Tick y v v' t) :
    inTime (y.nom v) (y.nom v') t :=
  fun x _ => by rw [shift,h.nom]

theorem jacket_price {x'} (h : Wallet.jacket y .pole x x') : Price (wage y) (x'-x) := by
  rcases h with h | ⟨a,d,_⟩
  · exact h.mono (by unfold wage; eprice [y.slip.pos])
  · exact price_prod_iff.mpr
      ⟨by change Price _ (x'.1-x.1); rw [a,sub_self]; exact .zero, d⟩

end

namespace Book
variable (g : Book y dw)
include g

theorem val_lifts (b w) : Lifts (val y b w) :=
  (g.packet b).val g.bounds w

theorem val_echo (b w) {v v' t} (h : inTime (y.nom v) (y.nom v') t) (x) :
    val y b w (v',shiftT t x) = val y b w (v,x) :=
  (g.echo b x h).val _ _

theorem absent (b w) (x : Pin) (h : y.hall.R x.2 ≤ 0.112) :
    val y b w x ≤ -11 := by
  by_contra! k
  have hx := g.has_val ((by brace : (-70 : K) < -11).trans k)
  exact not_le.mpr (by brace [R_mem hx.1.view.span_one]) h

theorem visible (b P) : Wallet.Visible y (fun v => (copy y b v).panel P) where
  eye _ _ := Signet.eye_mem _ _
  retreat _ _ := g.bounds.pos P.top
  lifts_eye := (g.packet b).eye P
  lifts_depth := (g.packet b).D _ _
  lifts_retreat := LiftsOn.const ((rate y).E P.top)
  lifts_normal := (g.packet b).normal
  echo_eye h x := congrArg (Signet.eye · P) (g.echo b x (in_time h)).stamp
  echo_depth h x := (g.echo b x (in_time h)).D _ _
  echo_retreat _ _ := rfl
  echo_normal h x := (g.echo b x (in_time h)).normal

variable [AxK.Theory] [GenericTheory]

/-- Full valuation variation. -/
theorem val_movement (b w) {x x'} (p : HighCap y.hall y.slip.fee.pole x x') :
    Blur (val y b w x) (val y b w x') := by
  have t := g.tailored.pole_pos.le
  have f (a : View y.hall b x.2) (c : View y.hall b x'.2) :=
    Rate.quiet.val (k := look y b x) (l := look y b x')
      (g.quiet (g.high a c t p)) ((p.mono t).haze b) w
  have e := (p.mono t).soft
  rcases (val_mem y b w x).1.eq_or_lt with h | h
  · rcases (val_mem y b w x').1.eq_or_lt with h' | h'
    · rw [← h, ← h']; exact .refl _
    exact f (view_soft (lit h') e.symm) (view_of (lit h'))
  exact f (view_of (lit h)) (view_soft (lit h) e)

theorem well {i} (h : i ∈ (Piecer.piece .pole).slots) :
    Wallet.Well .pole y i := by
  obtain ⟨b,rfl⟩ := g.slot_exists h
  constructor <;> rw [g.silk b]
  · exact g.visible b
  · exact g.val_lifts b
  · exact fun k => (g.linked b k).panel
  · exact fun k => (g.linked b k).val
  · exact fun hn => absurd hn (by decide)
  · exact fun _ v x => g.absent b false (v,x)
  · exact fun e w x => g.val_echo b w (in_time e) x
  · exact fun e => absurd rfl e
  · exact fun e => absurd rfl e
  · exact fun e w => blur_shut (g.val_movement b w (g.high_pole (jacket_price e)))

end Book

/-! ## Slopes -/

section
omit [Grain] [Request] [Design] [Forecast] [Block] [Yard] [PiecerAll]

theorem aim_sub (i) (u v : K) : aim i (u-v) = aim i u - aim i v := by
  cases i
  · exact neg_sub' ..
  · rfl

theorem aim_mul (i) (u v : K) : aim i (u*v) = u * aim i v := by
  cases i
  · exact (mul_neg ..).symm
  · rfl

theorem aim_sq (i) (u : K) : aim i (aim i u) = u := by
  cases i
  · exact neg_neg _
  · rfl

/-- When the second component dominates. -/
theorem steep_bound (i) {u : K} {j : V4 K} (hj : steep j)
    (h : |u - j 1| ≤ 0.001 * size j) (h0 : 0 ≤ aim i (j 1)) :
    0.99 * aim i (j 1) ≤ aim i u := by
  rw [← aim_dist i u (j 1)] at h
  rw [steep, ← aim_abs i, abs_of_nonneg h0] at hj
  linarith only [(abs_le.mp h).1,hj,h0]

end

/-- Depth derivative. -/
def arrow (y : Brochure) (b i : Bool) (x : Pin) (τ : V4 K) : K :=
  - (ep * aim i (difZ (z y b) x (0,τ)))

omit [Grain] [Block] [PiecerAll] in
theorem locator_dif [ArcTheory] (h : HolAt (lab y b) x) (τ : V4 K) :
    difZ (z y b) x (0,τ) = difZ ((kit y b x.1).loc) x.2 τ 1 := by
  let a : Tip x.2 τ _ _ := ((Tip.const x.1).pair (Tip.id x.2 τ)).through h
  have t : difZ ((kit y b x.1).loc) x.2 τ = difZ (lab y b) x (0,τ) := a.val
  rw [t]; exact ((Tip.ofHol h (0,τ)).atIdx 1).val

namespace Book
variable (g : Book y dw)
include g

theorem hol (x : Pin) (hx : View y.hall b x.2) : HolAt (z y b) x :=
  (g.lab_hol x hx).apply 1

theorem lift_armD (b i) : LiftsOn (armD y b i) {x | View y.hall b x.2} := by
  cases i
  · exact LiftsOn.mul (.const ep) (.sub (.const 0.5) (g.lifts b).neg)
  · exact LiftsOn.mul (.const ep) (.sub (.const 0.5) (g.lifts b))

theorem high_armD {x' t} (hx : View y.hall b x.2) (hx' : View y.hall b x'.2) (ht : 0 ≤ t)
    (p : HighCap y.hall t x x') (i) :
    High t (armD y b i x - armD y b i x') := by
  unfold armD Rate.depth
  rw [← mul_sub, sub_sub_sub_cancel_left, ← aim_sub]
  have u := (g.high hx hx' ht p).sub_symm
  have v : High t (aim i (z y b x' - z y b x)) := by cases i; exact u.neg; exact u
  exact zero_add t ▸ ep_exact.price.mul_high v

theorem slope {x x'} (hx : View y.hall b x) (hx' : View y.hall b x')
    (hj : steep (lens y.hall b x' - lens y.hall b x))
    (h : aim i (X y.hall x) ≤ aim i (X y.hall x')) (v) :
    0.99 * (aim i (X y.hall x') - aim i (X y.hall x)) ≤
      aim i (z y b (v,x')) - aim i (z y b (v,x)) := by
  have t : aim i (X y.hall x') - aim i (X y.hall x) =
      aim i ((lens y.hall b x' - lens y.hall b x) 1) := by
    rw [Pi.sub_apply, aim_sub, g.first hx, g.first hx']
  rw [t, ← aim_sub]
  exact steep_bound i hj (g.sec v hx' hx) (t ▸ sub_nonneg.mpr h)

theorem outward {x x'} (hx : View y.hall b x) (hx' : View y.hall b x')
    (hj : steep (lens y.hall b x' - lens y.hall b x))
    (h : aim i (X y.hall x) ≤ aim i (X y.hall x'))
    (h0 : -0.4 ≤ aim i (X y.hall x)) (hc : (stamp y.hall b x).clear)
    (w v) :
    val y b w (v,x') ≤ val y b w (v,x) := by
  have hz : -0.49 ≤ aim i (z y b (v,x)) := by brace [g.arm_slab (v,x) hx i, h0]
  exact g.bounds.outward w hc hz (sub_nonneg.mp <|
    (mul_nonneg (by brace) (sub_nonneg.mpr h)).trans (g.slope hx hx' hj h v))

omit g [Grain] [Request] [Design] [Forecast] [Block] [Yard] [PiecerAll] in
private theorem low99 : Low 0 (0.99 : K) := by
  have e : K.real 0.99 = 0.99 := (Reads.real _).uniq (read_sci ..)
  rw [← e]
  exact (ExactPrice.real (by norm_num)).low

/-- On an inward direction a derivative has the strict sign.
Even a quantitative lower bound if paying a lower bound
on the second component after normalization. -/
theorem arrow_in (x : Pin) (hx : View y.hall b x.2) (i τ)
    {j} (hj : difZ (lens y.hall b) x.2 τ = j)
    (hs : steep j) (h : aim i (j 1) < 0) :
    0 < arrow y b i x τ ∧ (Low 0 (j 1) → Low 0 (arrow y b i x τ)) := by
  have e := g.dif x hx τ
  rw [hj] at e
  have a : 0 < aim (!i) (j 1) := by rw [aim_not]; exact neg_pos.mpr h
  have t := mul_le_mul_of_nonneg_left (steep_bound (!i) hs e a.le) ep_pos.le
  rw [aim_not _ (difZ ..), mul_neg] at t
  have p := mul_pos ep_pos (mul_pos (by brace : (0 : K) < 0.99) a)
  refine ⟨p.trans_le t, fun low => ?_⟩
  have l : Low 0 (aim (!i) (j 1)) := low.of_abs_le (aim_abs ..).symm.le
  have l' := ep_exact.low.mul (low99.mul l)
  rw [zero_add, zero_add] at l'
  exact l'.of_abs_le (by rw [abs_of_pos p]; exact t.trans (le_abs_self _))

variable [ArcTheory]

theorem arm_tip (x : Pin) (hx : View y.hall b x.2) (i τ) :
    Tip x (0,τ) (armD y b i) (arrow y b i x τ) := by
  have h : Tip x (0,τ) (fun x => aim i (z y b x))
      (aim i (difZ (z y b) x (0,τ))) := by
    have t := Tip.ofHol (g.hol x hx) (0,τ)
    cases i
    · exact t.neg
    · exact t
  exact (((Tip.const 0.5).sub h).constMul ep).set (by rw [zero_sub, mul_neg]; rfl)

/-- Sign and size on radial velocities. -/
theorem radial (x : Pin) (hx : View y.hall b x.2) (i) :
    aim i (arrow y b i x (y.hall.s • ray x.2)) < 0 ∧
      Low 0 (arrow y b i x (y.hall.s • ray x.2)) := by
  let a := arrow y b i x (y.hall.s • ray x.2)
  have e : aim i a = -(y.hall.s * ep * difZ (z y b) x (0,ray x.2)) := by
    have k : ((0,y.hall.s • ray x.2) : Pin) = y.hall.s • (0,ray x.2) :=
      Prod.ext (smul_zero ..).symm rfl
    unfold a
    rw [arrow, k, (g.hol x hx).difZ_dir_smul,
      smul_eq_mul, ← neg_mul, aim_mul, aim_sq, neg_mul, mul_left_comm ep, mul_assoc]
  have h : aim i a ≤ -0.99 :=
    e.trans_le (neg_le_neg (g.probe x hx).1)
  refine ⟨h.trans_lt (by brace), low99.of_abs_le ?_⟩
  change _ ≤ |a|
  brace [h,aim_abs i a]

theorem arrow_slice (x : Pin) (hx : View y.hall b x.2) (i τ) :
    difZ (fun u => armD y b i (x.1,u)) x.2 τ = arrow y b i x τ :=
  (((Tip.const x.1).pair (Tip.id x.2 τ)).thenTip (g.arm_tip x hx i τ)).val

theorem n_ratio (x : Pin) (hx : View y.hall b x.2) (i j) :
    (look y b x).n j =
      arrow y b i x (Pi.single j 1) / arrow y b i x (ray x.2) := by
  rw [arrow, arrow, neg_div_neg_eq, mul_div_mul_left _ _ ep_pos.ne',
      locator_dif (g.lab_hol x hx), locator_dif (g.lab_hol x hx)]
  cases i
  · exact (neg_div_neg_eq ..).symm
  · rfl

end Book
end

/-! ## Acquisition: polar contacts -/

section
open Ultra ZoomCalc Stage Silo
open Room (Pin)
open Zinc (ep p gamma)
open scoped ZoomCalc.Fast

open Zinc
open DSL (Launch)
open Room.Zones (ray)

variable [Request] [Design] [Forecast] [Block] [Grain] [Yard]

section
variable [Zoom]

/-! ## The test strategy -/

/-- Walk along the ruling, using the kit of year `y`. -/
structure Tour (y : Brochure) (b : Bool) (w : Walk) (l : Launch K) (r : K → K) : Prop where
  lifts : LiftsOn w.run w.span
  hol {t} : t ∈ w.span → HolAt w.run t
  path {t} : t ∈ w.span → pos y b w.v (withLast l (r t)) = w.run t
  band {t} : t ∈ w.span → Band y 30 (withLast l (r t))
  higher {t} : w.swing → t ∈ w.span → Band y 42 (withLast l (r t))
  direction {s t} : s ∈ w.span → t ∈ w.span → s ≤ t →
    heads (kit y b w.v) l (r s) (r t)

/-- Pole flag, from coordinates in the band. -/
def flying (y : Brochure) (b : Bool) (x : Pin) : Prop :=
  ∃ c, Band y 42 c ∧ pos y b x.1 c = x.2

/-- Picking an arm. -/
def arm (h : Hall K) (x : V4 K) : Bool := (stamp h false x).arm

/-- Reply as a function of arm. -/
def answer (m : Coupon) (b i : Bool) : Reply where
  D d := armD (m.day d) b i
  E d _ := (rate (m.day d)).E i
  test := Set.univ
  tag := some (tag i)

def strategy (m : Coupon) (b : Bool) : Plan where
  solid q := 19 ≤ val (m.day q.base) b q.wide q.x
  flag d := flying (m.day d) b
  reply q := answer m b (arm m.y.hall q.x.2)
  onFoot w := ∃ l r, Tour (m.day w.day) b w l r

end

@[instance_reducible]
def course : PoleIron where
  plan m n := strategy m (capOf n)

section
variable [Iron]

/-- Pole strategy receipt. -/
class Turned : Prop where
  get [Zoom] (m b) : Iron.get m (coin b) = strategy m b

section
attribute [local instance] course

theorem turned [RimIron] [FlyIron] [ArcIron] [BridgeIron] [MateIron] [WallIron]
    [IronCast] : Turned where
  get m b := (IronCast.pole m (slot b)).trans (congrArg (strategy m) (cap_slot b))

end

variable [Turned] [Zoom]

theorem response (m b q) :
    reply m (coin b) q = answer m b (arm m.y.hall q.x.2) := by
  rw [reply, Turned.get]
  rfl

theorem flag_iff {m b d x} :
    (Iron.get m (coin b)).flag d x ↔ flying (m.day d) b x := by rw [Turned.get]; rfl

theorem solid_iff {m b q} :
    (Iron.get m (coin b)).solid q ↔ 19 ≤ val (m.day q.base) b q.wide q.x := by
  rw [Turned.get]; rfl

theorem foot_iff {m b w} :
    (Iron.get m (coin b)).onFoot w ↔ ∃ l r, Tour (m.day w.day) b w l r := by
  rw [Turned.get]; rfl

end

variable [Zoom]

/-! ## Arm locus -/

section
omit [Request] [Design] [Forecast] [Block] [Yard]

/-- On an arm; enough room in the frame to use an arm formula. -/
structure Booth (h : Hall K) (b i : Bool) (x : V4 K) : Prop where
  along : aim i (X h x) ∈ Set.Icc 0.48 0.53
  cone : sine x ≤ 0.28
  axis : 2.2 ≤ axial b x

/-- Pinching the arm (at a query). -/
structure Pinch (h : Hall K) (b : Bool) (x : V4 K) : Prop where
  span : |X h x| ∈ Set.Icc 0.49 0.521
  cone : sine x ≤ 0.271
  axis : 2.97 ≤ axial b x

theorem aim_arm (h : Hall K) (x) : aim (arm h x) (X h x) = |X h x| :=
  Signet.aim_arm _

variable {h : Hall K} {b i : Bool} {x : V4 K}

namespace Booth
variable (t : Booth h b i x)
include t

theorem span : |X h x| ≤ 0.53 := by brace [aim_abs i (X h x), t.along]

theorem pool : Pool h b x :=
  ⟨t.span.trans (by brace), t.cone.trans (by brace), by brace [t.axis]⟩

theorem view : View h b x := t.pool.view

theorem clear : (stamp h b x).clear :=
  Signet.clear_of (t.span.trans (by brace)) (t.cone.trans (by brace)) t.axis

theorem arm_eq : arm h x = i :=
  Signet.arm_eq (show 0 < aim i (X h x) by brace [t.along])

end Booth

theorem soft_id (h : Hall K) (x) : Soft h x x where
  X := by rw [sub_self]; brace
  sine := by rw [sub_self]; brace
  axis _ := by rw [sub_self]; brace

namespace Pinch
variable (t : Pinch h b x)
include t

theorem moved {y z} (a : Soft h y x) (d : Soft h z y) :
    Booth h b (arm h x) z where
  along := by
    have f : |aim (arm h x) (X h z) - aim (arm h x) (X h x)| ≤ 2e-6 := by
      rw [aim_dist]
      exact (abs_sub_le ..).trans ((add_le_add d.X a.X).trans (by brace))
    rw [aim_arm] at f
    brace [f,t.span]
  cone := by brace [a.sine,d.sine,t.cone]
  axis := by brace [a.axis b,d.axis b,t.axis]

theorem move {y} (a : Soft h y x) : Booth h b (arm h x) y :=
  t.moved a (soft_id ..)

theorem booth : Booth h b (arm h x) x := t.move (soft_id ..)
theorem view : View h b x := t.booth.view

end Pinch

end

variable [PiecerAll]
variable {y : Brochure} {dw : ℝ}
variable {b i d : Bool} {m : Coupon} {x : Pin} {q : Query}

section

/-- From any indication that the sleeve is visible. -/
structure Glance (h : Hall K) (b : Bool) (x : V4 K) : Prop where
  span : |X h x| ≤ 0.52
  cone : sine x ≤ 0.666
  axis : 2 ≤ axial b x

omit [Request] [Design] [Forecast] [Block] [Yard] [PiecerAll] in
theorem Glance.pool {h x} (t : Glance h b x) : Pool h b x :=
  ⟨t.span.trans (by brace), t.cone.trans (by brace), by brace [t.axis]⟩

namespace Book
variable (g : Book y dw)
include g

variable {n : K}

theorem band {c} (x : Pin) (hc : Band y n c)
    (e : pos y b x.1 c = x.2) (hn : 0 ≤ n) :
    Pool y.hall b x.2 ∧ |X y.hall x.2| ≤ 0.501 ∧ lab y b x = c := by
  obtain ⟨v,x⟩ := x
  change pos y b v c = x at e
  subst x
  exact g.pop b v hc hn

theorem flag (h : flying y b x) (i) :
    42 * (rate y).E i ≤ armD y b i x := by
  obtain ⟨c,h,e⟩ := h
  rw [armD, z, (g.band x h e (by brace)).2.2]
  exact h.deep i

theorem glance_val {w} (h : -70 < val y b w x) : Glance y.hall b x.2 :=
  ⟨(g.has_val h).2.trans (by brace), (lit h).u.trans (by brace),
    (by brace : (2 : K) ≤ 2.07).trans (lit h).axis⟩

variable [AxK.Theory]

theorem glance_band {c} (x : Pin) (hc : Band y n c)
    (e : pos y b x.1 c = x.2) (hn : 0 ≤ n) :
    Glance y.hall b x.2 := by
  obtain ⟨p,t,h⟩ := g.band x hc e hn
  have r := g.reach x p.view
  rw [h] at r
  exact ⟨t.trans (by brace), by brace [r,hc.reach], by brace [g.axis p.view]⟩

theorem glance_flying (h : flying y b x) : Glance y.hall b x.2 := by
  obtain ⟨c,h,e⟩ := h
  exact g.glance_band x h e (by brace)

end Book

omit [Request] [Design] [Forecast] [Block] [Yard] [PiecerAll] in
theorem glance_eye {h x P} (he : 0 < (stamp h b x).eye P) : Glance h b x := by
  obtain ⟨_,a,u,k⟩ := Signet.eye_pos he
  change aim _ (X h x) ∈ _ at k
  exact ⟨by brace [k,aim_abs P.top (X h x)], u.trans (by brace),
    (by brace : (2 : K) ≤ 2.07).trans a.axis⟩

end

variable [Peaks]

theorem Book.crown [AxK.Theory] (g : Book y dw) {x} (hx : Booth y.hall b i x) :
    crown y.hall x ↔ i := by
  rw [Zinc.crown, cut_flat (g.floor hx.view) (hx.cone.trans (by brace)), R_eq]
  cases i
  · refine iff_of_false (not_le.mpr ?_) (by decide)
    have a : X y.hall x ≤ -0.48 := le_neg.mp hx.along.1
    have t := mul_le_mul_of_nonneg_left a ep_pos.le
    have r : gamma y.hall ≤ ep / 10^8 := g.bounds.small
    linarith only [ep_pos,t,r]
  refine iff_of_true ?_ rfl
  have a : 0.48 ≤ X y.hall x := hx.along.1
  have t := mul_le_mul_of_nonneg_left a ep_pos.le
  have r : 0 < gamma y.hall := g.bounds.gamma
  linarith only [ep_pos,t,r]

/-! ## Contacts away from the slab middle -/

variable [Iron] [Turned]

omit [Yard] [Turned] in
theorem nine (u : Due m q (coin b)) : q.rank = 9 :=
  le_antisymm u.anchor.rank.2 u.rank

omit [Yard] [Turned] in
theorem no_corner (u : Due m q (coin b)) : ¬ corner q := fun h =>
  absurd ((nine u).symm.trans h.1) (by decide)

namespace Report
variable [AxK.Theory] (g : Report m)
include g

theorem exclude (a : Anchor m q) (hq : q.rank = 9) (hb : 0 ≤ axial b q.x.2)
    (hu : sine q.x.2 ≤ 0.51) :
    0.49 ≤ |X m.y.hall q.x.2| := by
  by_contra! hx
  apply a.void (g.first.valid b) (by rw [hq]; exact le_rfl)
  rw [solid_iff]
  refine (by brace : (19 : K) ≤ 30).trans ?_
  apply (g.day _).rich _ _ hb _ hu
  rw [g.hall]; exact hx.le

/-- Central escrow *without* having to ask for any wall reply. -/
theorem escrow (a : Anchor m q) (hq : q.rank = 9)
    (hu : Zinc.u q.x.2 ≤ 0.30)
    (h : |m.y.hall.R q.x.2 - 0.116| ≤ 0.47 * ep) : False := by
  obtain ⟨b,hb⟩ := axial_exists q.x.2
  have hx : |X m.y.hall q.x.2| ≤ 0.47 := by
    rw [X, abs_div, abs_of_pos ep_pos, div_le_iff₀ ep_pos]; exact h
  rw [← sine_eq (g.first.thin.floor (hx.trans (by brace)))] at hu
  exact absurd (g.exclude a hq hb (hu.trans (by brace))) (not_le.mpr (by brace [hx]))

theorem glance (u : Due m q (coin b)) :
    ∃ x ∈ nudge m.y.hall q, Glance m.y.hall b x.2 := by
  obtain ⟨x,hx,d,a⟩ := u.scan
  refine ⟨x,hx,?_⟩
  rw [← g.hall d]
  rcases a with ⟨w,_,h⟩ | ⟨_,P,h⟩ | h
  · rw [g.value] at h
    exact (g.day d).glance_val ((by brace : (-70:K) < -69).trans_le h)
  · rw [g.sleeve] at h
    exact glance_eye (P := P) ((by brace : (0:K) < 0.3).trans_le h)
  · exact (g.day d).glance_flying (flag_iff.mp h)

end Report

abbrev Moats [Intake] (m : Coupon) : Prop := ∀ b, Pole.Moat m b

namespace Report
variable [Intake] (g : Report m) (k : Moats m)
include g k

omit [Turned] in
theorem anchor (a : Anchor m q) (hq : 8 ≤ q.rank)
    (hp : Port m.y.hall b q.x.2) : Pole.a (lens m.y.hall b q.x.2) ≤ 0.27 :=
  (k b).anchor a hq hp.quay (g.first.cart hp.toView).symm

omit [Turned] in
theorem inner (a : Anchor m q) (hq : 8 ≤ q.rank)
    (hp : Pool m.y.hall b q.x.2) : sine q.x.2 ≤ 0.271 := by
  brace [g.anchor k a hq (g.first.port hp), g.first.cone hp.view]

variable [AxK.Theory]

theorem pinch_of (a : Anchor m q) (hq : q.rank = 9)
    (hp : Pool m.y.hall b q.x.2) (h : |X m.y.hall q.x.2| ≤ 0.521) :
    Pinch m.y.hall b q.x.2 :=
  have hu := g.inner k a (by rw [hq]; decide) hp
  ⟨⟨g.exclude a hq hp.axis (hu.trans (by brace)), h⟩, hu, g.first.axis hp.view⟩

/-- Visibility + not being safely buried gives our precise
arm location. -/
theorem pinch [GenericTheory] (u : Due m q (coin b)) :
    Pinch m.y.hall b q.x.2 := by
  obtain ⟨x,hx,t⟩ := g.glance u
  have f := g.first.small.draft.soft hx
  have h : |X m.y.hall q.x.2| ≤ 0.521 := by brace [f.X,t.span]
  exact g.pinch_of k u.anchor (nine u)
    ⟨h.trans (by brace), by brace [f.sine,t.cone], by brace [f.axis b,t.axis]⟩ h

end Report

/-! ## Arm formulas -/

section
omit [Peaks] [Iron] [Turned]

namespace Book
variable (g : Book y dw)
include g

theorem along (x : Pin) (hx : Booth y.hall b i x.2) :
    aim i (z y b x) ∈ Set.Icc 0.47 0.54 := by
  brace [hx.along, g.arm_slab x hx.view i]

theorem value_arm (w) (x : Pin) (hx : Booth y.hall b i x.2) :
    val y b w x = clip (armD y b i x / (rate y).wage w i - 50) := by
  rw [core hx.clear]
  exact g.bounds.score_arm w (by brace [g.along x hx])

end Book

namespace Report
variable (g : Report m)
include g

theorem cost (b i d w x) :
    (answer m b i).cost m.y.hall d w x = (rate (m.day d)).wage w i := by
  cases w <;> cases i
  · rfl
  · rfl
  · rfl
  · exact (g.stack.gamma_eq d).symm

theorem booth {x} (t : Booth m.y.hall b i x) (d) :
    Booth (m.day d).hall b i x :=
  (g.hall d).symm ▸ t

theorem drift (x : Pin) (hx : View m.y.hall b x.2) (i) :
    High 0 ((armD m.z b i x - armD m.y b i x) / (rate m.y).E i) :=
  (g.quiet x hx true).drift false i

theorem slope [ArcTheory] (x : Pin) (hx : View m.y.hall b x.2) (i d α τ) :
    (answer m b i).slope d α x τ = arrow (m.day d) b i x τ :=
  (((g.day d).arm_tip x (g.view hx d) i τ).subConst (α * (rate (m.day d)).E i)).val

variable [AxK.Theory] [GenericTheory]

theorem nudge_booth (t : Pinch m.y.hall b q.x.2) (hx : x ∈ nudge m.y.hall q) :
    Booth m.y.hall b (arm m.y.hall q.x.2) x.2 :=
  t.move (g.first.small.draft.soft hx)

end Report
end

section
omit [Iron] [Turned]
namespace Report
variable [AxK.Theory] [GenericTheory] (g : Report m)
include g

theorem current [ArcTheory] (t : Pinch m.y.hall b q.x.2) :
    Current m (coin b) q (answer m b (arm m.y.hall q.x.2)) := by
  let i := arm m.y.hall q.x.2
  have f (d) {x} (hx : x ∈ nudge m.y.hall q) := g.view (g.nudge_booth t hx).view d
  exact {
    pos := fun d {_} _ => (g.day d).bounds.pos _
    value := by
      intro d w x _ hx
      filter_upwards [g.first.soft x] with x' a
      rw [g.value, g.cost]
      have e := t.moved (g.first.small.draft.soft hx) a
      exact (g.day d).value_arm w x' (g.booth e d)
    depth_lift := fun d => ((g.day d).lift_armD b i).mono (fun _ hx => f d hx)
    retreat_lift := fun _ => LiftsOn.const _
    depth := fun d {x} hx => ((g.day d).arm_tip x (f d hx) i 0).hol
    retreat := fun _ {_} _ => HolAt.const _
    shrink := fun {_} hp _ => g.stack.shrink hp i
    drift := fun {x} _ hx => g.drift x (f false hx) i
    solo := fun hp =>
      ⟨congrArg (armD · b i) (g.stack.solo hp),
        funext fun _ => congrArg (fun y => (rate y).E i) (g.stack.solo hp)⟩ }

end Report

end

section
omit [Iron] [Turned]
variable [AxK.Theory]

namespace Report
variable (g : Report m)
include g

theorem top (t : Booth m.y.hall b i q.x.2) (hq : q.rank = 9) :
    Top m.y.hall q ↔ i := by
  rw [Zinc.Top, g.first.crown t, and_iff_right hq]

theorem high [ArcTheory] (t : Booth m.y.hall b i q.x.2) (hq : q.rank = 9) :
    CurrentHigh m.y.hall (coin b) q (answer m b i) := by
  have u := (g.top t hq).mp
  have l (h : ¬ Top m.y.hall q) : i = false :=
    Bool.not_eq_true _ |>.mp ((g.top t hq).not.mp h)
  have v (d) := g.view t.view d
  constructor
  · intro h; rw [u h]; exact ⟨rfl,rfl⟩
  · exact fun _ => .inr rfl
  · intro h; rw [l h]; rfl
  · intro d _ _; rw [← g.stack.gamma_eq d]; exact (g.day d).bounds.low i
  · intro d _ h _
    rw [u h, g.slope _ t.view, ← g.hall d]
    exact (g.day d).radial q.x (v d) true
  · intro d _ _ h _ _
    rw [l h, g.slope _ t.view, ← g.hall d]
    have a := (g.day d).radial q.x (v d) false
    exact ⟨neg_neg_iff_pos.mp a.1, a.2⟩
  · intro _
    rw [← sine_eq (g.first.floor t.view)]
    exact t.cone.trans (by brace)

end Report
end

/-! ## Own walks -/

namespace Report
variable {w : Walk} {l : Launch K} {r : K → K} {t : K}
variable (g : Report m)
include g

omit [Peaks] [Iron] [Turned] in
theorem tour (T : Tour (m.day w.day) b w l r) (ht : t ∈ w.span) :
    Pool m.y.hall b (w.run t) ∧ |X m.y.hall (w.run t)| ≤ 0.501 ∧
      z (m.day w.day) b (w.trace t) = l 1 := by
  obtain ⟨p,a,k⟩ := (g.day w.day).band (w.trace t) (T.band ht) (T.path ht) (by brace)
  rw [g.hall] at p a
  exact ⟨p, a, congrFun k 1⟩

omit [Peaks] in
theorem step_pool (S : Step m (coin b) w) (ht : t ∈ w.span) :
    Pool m.y.hall b (w.run t) :=
  let ⟨_,_,T⟩ := foot_iff.mp S.onFoot
  (g.tour T ht).1

variable [AxK.Theory] [Intake] (k : Moats m)
include k

omit [Turned] in
theorem walk_score (T : Tour (m.day w.day) b w l r) (h : On m (coin b) w q t) :
    -20 ≤ Zinc.value m (coin b) w.day false q.x ∧
      Blur (Zinc.value m (coin b) false false q.x) ((rate m.y).score false (l 1)) := by
  obtain ⟨p,a,z1⟩ := g.tour T h.time
  have u : sine (w.run t) ≤ 0.271 := by
    change sine (w.trace t).2 ≤ _
    rw [← h.pos]
    exact g.inner k h.anchor ((show (8:ℤ) ≤ 9 by decide).trans h.rank) (by rw [h.pos]; exact p)
  have f : (stamp m.y.hall b (w.trace t).2).clear :=
    g.first.clear p.view (a.trans (by brace)) (u.trans (by brace))
  constructor
  · have d : deep (m.day w.day) 30 (z (m.day w.day) b (w.trace t)) := by
      rw [z1]; exact (T.band h.time).deep
    rw [g.value,h.pos]
    exact (g.day _).value_of (by rw [g.hall]; exact f) d (by brace) (by brace)
  · rw [g.value,h.pos, ← z1]
    change Blur (val m.y _ _ _) _
    rw [core f]
    exact ((g.quiet (w.trace t) p.view w.day).score false).symm

theorem walks (S : Step m (coin b) w) : Walks m (coin b) w := by
  obtain ⟨l,r,t⟩ := foot_iff.mp S.onFoot
  exact {
    regular := t.lifts
    hol := t.hol
    flag := fun hs ht => flag_iff.mpr ⟨_, t.higher hs ht, t.path ht⟩
    scan := fun {q _} h =>
      ⟨q.x,.inl rfl,w.day,.inl
        ⟨false,(fun e => by cases e),(by brace : (-69:K) ≤ -20).trans (g.walk_score k t h).1⟩⟩
    tangent := fun _ => ⟨1,one_pos,fun _ => rfl,by rw [response]; trivial⟩
    wafer := ⟨_,fun _ _ h => (g.walk_score k t h).2⟩ }

theorem earns [GenericTheory] [ArcTheory] (b) : Earns m (coin b) where
  value_lifts d w := by rw [g.value]; exact (g.day d).val_lifts b w
  value_mem d w x := by rw [g.value]; exact val_mem ..
  solid _ _ v := by rw [g.value]; exact solid_iff.mp v
  current u := by rw [response]; exact g.current (g.pinch k u)
  corner u t := (no_corner u t).elim
  high u _ := by rw [response]; exact g.high (g.pinch k u).booth (nine u)
  flag {q d y} _ _ f := by
    rw [response]
    exact (g.day d).flag (flag_iff.mp f) _
  walk w := g.walks k w

end Report

/-! ## Solid regions and guards -/

namespace Report
variable [AxK.Theory] (g : Report m)
include g

omit [Peaks] in
theorem settled (d w x) (h : -60 ≤ Zinc.value m (coin b) d w x ∨
    (Iron.get m (coin b)).flag d x) :
    Glance m.y.hall b x.2 := by
  rw [← g.hall d]
  rcases h with t|t
  · rw [g.value] at t
    exact (g.day d).glance_val ((by brace : (-70:K) < -60).trans_le t)
  · exact (g.day d).glance_flying (flag_iff.mp t)

theorem located (b) : Located m (coin b) := by
  intro d w x h
  have a := (g.settled d w x h).pool.view.span_one
  exact ⟨by brace [R_mem a], by brace [(g.first.small.open_zone a).2],
    fun f => (f rfl).elim, fun _ => by brace [R_mem a]⟩

omit [Iron] [Turned] in
theorem onRoof [Peaks.OK] (x : Pin) (hx : owner m.y.hall x.2 = .pole)
    (r : roof m.y.hall x.2) : OnRoof m x := by
  unfold owner at hx
  split at hx
  case isFalse => split at hx <;> cases hx
  rename_i h
  have u := h.1
  have s : |X m.y.hall x.2| ≤ 0.49 := by
    have t : 2 * p^30 ≤ 0.1 * ep := by brace [ep_band] p_seed
    have f : 0.116 - 0.32 * ep ≤ cut x.2 := Wallet.cut_ge _
    rw [X, abs_div, abs_of_pos ep_pos, div_le_iff₀ ep_pos, abs_le]
    constructor <;> linarith only [ep_pos,t,f,h.2,r.1]
  have a : sine x.2 ≤ 0.51 := by
    rw [sine_eq (g.first.thin.floor (s.trans (by brace)))]
    brace [u]
  obtain ⟨b,hb⟩ := axial_exists x.2
  intro d w
  refine ⟨coin b, g.first.valid b, ?_, fun e => (not_le.mpr u e).elim⟩
  rw [g.value]
  exact (by brace : (19:K) ≤ 30).trans
    ((g.day d).rich w x hb (by rw [g.hall]; exact s) a)

end Report

/-! ## Interaction

Away from the wall we just use separation. At the wall:

* For wall walks, the incoming test from the wall moat gives
  a strict angle when entering the pole layer.
* For pole walks, no such strict test when entering the wall layer.
  We use the wall-erosion criterion on the pole pencil.
-/

open Room.Zones (capped)

structure Exchange (m : Coupon) : Prop where
  due {b : Bool} {q : Query} {Y : Token} : View m.y.hall b q.x.2 → Due m q Y →
    Y.role = .pole ∨ Y.role = .wall
  score {b : Bool} (x : Pin) {Y : Token} :
    View m.y.hall b x.2 → Y.Valid → -12 ≤ value m Y false false x →
      Y.role = .pole ∨ Y.role = .wall

variable [Intake]

namespace Report
variable (g : Report m) (k : Moats m)
include g k

/-! Wall-score reading, at a Pin. -/

omit [Turned] in
theorem buried (x : Pin) (hp : Port m.y.hall b x.2)
    (hu : 0.27 ≤ a (lens m.y.hall b x.2)) (d w) :
    ∃ Y : Token, Y.role = .wall ∧ Y.Valid ∧ 19 ≤ Zinc.value m Y d w x := by
  have t := (k b).buried hp.quay hu d w x.1
  rwa [pierPos,g.first.cart hp.toView] at t

omit [Turned] in
theorem best (x : Pin) (hp : Port m.y.hall b x.2)
    (hu : a (lens m.y.hall b x.2) ∈ Set.Icc 0.2 0.31) :
    IsGreatest ((fun Y => Zinc.value m Y false false x) ''
      {Y | Y.role = .wall ∧ Y.Valid}) (wallScore m.y x.1 b (lens m.y.hall b x.2)) := by
  have t := (k b).score hp.quay hu x.1
  rwa [pierPos,g.first.cart hp.toView] at t

variable {Y : Token}

/-! Erosion and the grazing pair -/

omit [Turned] in
theorem wall_due (hp : Port m.y.hall b q.x.2) (u : Due m q Y) (r : Y.role = .wall) :
    0.2 ≤ a (lens m.y.hall b q.x.2) :=
  (k b).due u r hp.quay (g.first.cart hp.toView).symm

theorem concession (safe : Erodes m) (b Y) : Concession m (coin b) Y := by
  intro _ r w S j _ t ht u c t' hst trail
  obtain ⟨l,f,T⟩ := foot_iff.mp S.onFoot
  let x s := lens m.y.hall b (w.run s)
  have port {s} (hs : s ∈ w.span) := g.first.port (g.tour T hs).1
  have pos {s} (hs : s ∈ w.span) :
      (kit (m.day w.day) b w.v).fan.Z (withLast l (f s)) = x s := by
    rw [← (g.day w.day).fan_Z, T.path hs, g.hall]
  have rank_wall (Y : Token) (r : Y.role = .wall) : Y.rank = 8 := by rw [Token.rank,r]; rfl
  have rank : 8 ≤ j := (rank_wall Y r) ▸ (show Y.rank ≤ j from u.rank)
  have ht' : t' ∈ w.span := ⟨ht.1.trans hst.1,hst.2⟩
  have a : Pole.a (x t) ∈ Set.Icc 0.2 0.27 :=
    ⟨g.wall_due k (q := qlow j (w.trace t)) (port ht) u r,
      g.anchor k (q := qlow j (w.trace t)) u.anchor rank (port ht)⟩
  have a' : Pole.a (x t') ≤ 0.27 :=
    g.anchor k (q := qlow j (w.trace t')) (trail t' ⟨hst.1,le_rfl⟩).1 rank (port ht')

  have eq : wallScore m.y w.v b (x t) = Zinc.along m w t Y := by
    have best := g.best k (w.trace t) (port ht) ⟨a.1,a.2.trans (by brace)⟩
    refine le_antisymm ?_ (best.2 ⟨Y,⟨r,u.valid⟩,rfl⟩)
    obtain ⟨Z,⟨r',v⟩,e⟩ := best.1
    exact e.ge.trans
      (trail t ⟨le_rfl,hst.1⟩ |>.2 Z v ((rank_wall Z r').le.trans rank)).1

  have z : |l 1| ≤ 0.53 := ((g.day w.day).one (T.band ht) (by brace)).trans (by brace)
  have u := (safe w.day b w.v).trip z
    ((T.band ht).reach.trans (by brace)) ((T.band ht').reach.trans (by brace))
    (T.direction ht ht' hst.1)
  dsimp only at u
  rw [pos ht, pos ht', eq] at u
  obtain ⟨lo,h⟩ := u a a' c
  obtain ⟨Z,⟨r',v⟩,e⟩ := (g.best k (w.trace t') (port ht') ⟨lo,a'.trans (by brace)⟩).1
  change Zinc.along m w t' Z = wallScore m.y w.v b (x t') at e
  exact ⟨Z,v,(rank_wall Z r').le.trans rank,by rw [e]; exact h⟩

/-! No other pole and no distant slot -/

variable [AxK.Theory]

/- At a View point we can't see any other pole token. -/

omit k [Peaks] [Iron] [Turned] [Intake] in
theorem score_only (x : Pin) (hx : View m.y.hall b x.2) (r : Y.role = .pole)
    (v : Y.Valid) {d w} (h : -70 < Zinc.value m Y d w x) :
    coin b = Y := by
  obtain ⟨c,rfl⟩ := g.first.coin_exists r v
  rw [g.value] at h
  have t := (g.day d).glance_val h
  have p : 0 < axial b x.2 := by brace [g.first.axis hx]
  exact congrArg coin (axial_uni p t.pool.axis)

omit k [Turned] [Intake] in
theorem score_exchange (e : Exchange m) (x : Pin) (hx : View m.y.hall b x.2)
    (v : Y.Valid) (h : -12 ≤ Zinc.value m Y false false x) :
    coin b = Y ∨ Y.role = .wall :=
  (e.score x hx v h).imp_left fun r =>
    g.score_only x hx r v ((by brace : (-70:K) < -12).trans_le h)

variable [GenericTheory]

theorem due_exchange (e : Exchange m) (hx : View m.y.hall b q.x.2)
    (u : Due m q Y) (hne : coin b ≠ Y) : Y.role = .wall := by
  apply (e.due hx u).resolve_left
  intro r
  obtain ⟨c,rfl⟩ := g.first.coin_exists r u.valid
  have p : 0 < axial b q.x.2 := by brace [g.first.axis hx]
  exact hne (congrArg coin (axial_uni p (g.pinch k u).view.axis))

theorem ahead (e : Exchange m) (hne : coin b ≠ Y) : Ahead m (coin b) Y := by
  intro h w S _ j _ t ht u _
  have a : View m.y.hall b (qlow j (w.trace t)).x.2 := (g.step_pool S ht).view
  exact (h rfl (g.due_exchange k e (q := qlow j (w.trace t)) a u hne)).elim

/-! Wall movements against Pole -/

variable [ArcTheory]

theorem entering (u : Due m q (coin b)) (v : Due m q Y) (r : Y.role = .wall)
    {τ} (ht : τ ∈ (reply m Y q).test) (d α) :
    0 < (reply m (coin b) q).slope d α q.x τ ∧
      (q.high → Low 0 ((reply m (coin b) q).slope d α q.x τ)) := by
  have t := g.pinch k u
  have a := g.first.port t.booth.pool
  have h : |lens m.y.hall b q.x.2 1| ∈ Set.Icc 0.47 0.53 := by
    rw [g.first.first t.view]
    brace [t.span]
  have n := (k b).test v r a.quay (g.first.cart t.view).symm (nine u) h _ ht
  let j := difZ (lens m.y.hall b) q.x.2 τ
  let i := arm m.y.hall q.x.2
  have x : j 1 * X m.y.hall q.x.2 < 0 := by
    rw [← g.first.first t.view]; exact n.2.1
  have w : aim i (j 1) < 0 := by
    have f : 0 < aim i (X m.y.hall q.x.2) := by brace [t.booth.along]
    by_contra! g
    have e : aim i (j 1) * aim i (X m.y.hall q.x.2) = j 1 * X m.y.hall q.x.2 := by
      cases i
      · exact neg_mul_neg ..
      · rfl
    exact not_le.mpr x ((mul_nonneg g f.le).trans e.le)
  rw [response,g.slope _ t.view]
  have z : difZ (lens (m.day d).hall b) q.x.2 τ = j := by rw [g.hall]
  obtain ⟨p,L⟩ := (g.day d).arrow_in q.x (g.view t.view d) i τ z n.1 w
  exact ⟨p, fun h => L (n.2.2 h)⟩

omit g k [Intake] [AxK.Theory] [GenericTheory] [ArcTheory] in
theorem distinct (w : Funded m .wall) (b) (v : Due m q Y) (r : Y.role = .wall)
    (h : q.high) : (reply m (coin b) q).tag ≠ (reply m Y q).tag := by
  have t := (w.slot r v.valid).high v h
  rw [response]
  change some (tag _) ≠ _
  by_cases hx : Zinc.Top m.y.hall q
  · rw [(t.top hx).2,r]
    cases arm m.y.hall q.x.2 <;> decide
  · rw [t.lower hx,r]; exact Option.some_ne_none _

theorem cross (e : Exchange m) (w : Funded m .wall)
    (hne : coin b ≠ Y) (u : Due m q (coin b)) (v : Due m q Y) :
    Cross m.y.hall q (coin b) Y (reply m (coin b) q) (reply m Y q) ∧
    Cross m.y.hall q Y (coin b) (reply m Y q) (reply m (coin b) q) := by
  have r := g.due_exchange k e (g.pinch k u).view v hne
  constructor
  · constructor
    · intro _ _ _ h; exact (h rfl r).elim
    · intro _ _ _ _ h; exact (h rfl r).elim
    · intro _ _ _ _ h; exact (no_corner u h).elim
    · intro _ h a c
      exact distinct w b v r h (a.trans c.symm)
  · constructor
    · intro d α τ _ ht _; exact (g.entering k u v r ht d α).1
    · intro d α τ h _ ht _; exact (g.entering k u v r ht d α).2 h
    · intro _ _ _ _ h; exact (no_corner u h).elim
    · intro _ h a c
      exact distinct w b v r h (c.trans a.symm)

theorem pair (e : Exchange m) (safe : Erodes m) (w : Funded m .wall)
    (hne : coin b ≠ Y) :
    PairTest m (coin b) Y ∧ PairTest m Y (coin b) := by
  constructor
  · exact ⟨fun u v => (g.cross k e w hne u v).1,
      g.ahead k e hne, g.concession k safe b Y⟩
  · refine ⟨fun v u => (g.cross k e w hne u v).2, ?_, ?_⟩
    · intro _ _ _ _ _ h _ _ u; exact (not_le.mpr (h.trans_le Y.rank_mem.2) u.rank).elim
    · intro _ r; cases r

theorem fund [Peaks.OK] (e : Exchange m) (safe : Erodes m) (w : Funded m .wall)
    (h : Hops m .pole) : Funded m .pole where
  slot r v := by obtain ⟨b,rfl⟩ := g.first.coin_exists r v; exact g.earns k b
  located r v := by obtain ⟨b,rfl⟩ := g.first.coin_exists r v; exact g.located b
  pair r _ v _ hne := by
    obtain ⟨b,rfl⟩ := g.first.coin_exists r v
    exact g.pair k e safe w hne
  roof := g.onRoof _
  hops := h

end Report
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Pole.Green.course
  SmoothBranching.ADS.Ext.Relay.Pole.Green.turned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Green

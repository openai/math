module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet.ClipChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.RescueBroker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Stamping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.VintageInvitation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.FoyerFacing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Paying for moves on short chords

On adjoining the shallow sector in a private sleeve, we have short
chords to pay for (ADS `tprivate`, `dann`). Movements have to preserve
the sharp probes. The relevant radial width varies with the depth.
We combine the general ping estimates with the changing prices:

* If a child at nonzero weight is close enough to depth zero, depth
  **increases** by exactly the indicated order. The child stays in the
  shore band, with depth price bounded both by the parent price and
  via the integration gap.
* At fixed gap, these two bounds suffice to pass both the angular
  and radial tests. The second bound matters: fine angular probes
  can feed radial changes.
* Pose criteria for the short chords are paid already by these same
  widths, for all non-generic probes actually meeting a bright pad.

Here, short chords do not include lip-length chords.

Thus a tender store at private birth is duty-qualified for the
cabinets. We obtain their opening and rescue credentials. With
the placements and camera data available, this gives `Fill.Open`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

section
namespace Disk.Silver
open ZoomCalc Silo.Tabs D.Geo D.Geo.Echo

variable [Request] [Design] [Forecast] [Block] [Zoom]

structure Fare (b : Silver) (c : Skein) (w : KV 3 → Wing K) : Prop extends Weight b where
  spun : c.Spun
  holds (i) : c.Holds (w i)
  ann : c.b = b.ann
  yaw : 20 * c.ζ ≤ c.fee
  long : b.fee ≤ 2 * c.fee
  short : 2 * c.fee < 10 * b.y.x
  touch {i x} : 0 < (w i).chart.pad x → b.ann.level x ≤ 2 * c.diam

variable {b : Silver} {P : Weather (Fin 3)}

/-! ## Isolating actual encounters -/

omit [Forecast] in
private lemma le_Z {x : K} (hx : High zVal x) {r : ℝ} (hr : 0 < r) : x < K.real r * Z := by
  simpa only [map_zero, zero_mul, sub_zero] using realMul_gap hr Z_pos Z_exact.low hx

omit [Forecast] in
lemma no_deep {x y : K} (hx : High zVal x) (hy : y ≤ x) : ¬deep y := by
  rintro ⟨r, hr, g⟩
  exact (le_Z hx ((by karith : (0 : ℝ) < 0.3).trans hr)).not_ge (g.trans hy)

lemma encounter {q} (hq : q ∈ b.PF P \ iso (1000 * b.width)) {x : K} (hx : High zVal x)
    {i} (hi : i ∈ q.scale.dom) (h : b.ann.level (q.visit i).2 ≤ x) :
    ∃ u a, b.Shape u ∧ q = b.cyl u a := by
  rcases hq with ⟨hq, g⟩
  rcases hq with y | ⟨_, d⟩ | c
  · exact (g y).elim
  · exact (no_deep hx h (d i hi)).elim
  · exact c

/-- Widths always in terms of price at the root. -/
abbrev stool (b : Silver) (u : K → KV 4) : Stool :=
  ⟨u 0 2, u 0 3, 0, b.xWidth (u 0 2), b.yWidth (u 0 2)⟩

variable {u : K → KV 4}

lemma Shape.rows (hu : b.Shape u) : Set.MapsTo u delta (b.stool u).rows :=
  fun _ ht => ⟨hu.rx ht, hu.ry ht⟩

lemma Weight.band (H : Weight b) (hu : b.Shape u) : (b.stool u).rows ⊆ b.ann.pocketBand :=
  fun _ hx => H.pocketBand (H.shore_same hu.shore
    ((mem_disc.mp hx.1).mono (H.price_xWidth hu.shore).le))

namespace Fare

variable {c : Skein} {w : KV 3 → Wing K} (F : Fare b c w)
include F

private lemma length_pos : 0 < c.fee := F.spun.pattern.fee_pos
private lemma exact_diam : ExactPrice (2 * c.fee) c.diam := F.spun.pattern.diam
private lemma ζ_pos : 0 < c.ζ := by karith [F.spun.pattern.buffer_pos, F.spun.ζ_lo]
private lemma z_lt : zVal < 2 * c.fee := by
  karith [F.long, F.brass_fee, brass_pos, zVal_brass]
private lemma tiny : High zVal (2 * c.diam) := by zprice [F.z_lt, F.exact_diam]

lemma depth (hu : b.Shape u) {i t} (ht : t ∈ delta) (h : 0 < (w i).chart.pad (b.ann.pocketChart (u t))) :
    2 * c.fee ≤ price (u 0 2) := by
  have g := F.touch h
  rw [F.level_at hu ht] at g
  rw [← F.price_at hu ht]
  have d := F.shore_at hu ht
  have p : Price (2 * c.fee) (2 * c.diam) := by zprice [F.exact_diam]
  exact (p.of_le (F.pos d).le g).le (F.exact d).low

private lemma widths {x} (h : 2 * c.fee ≤ price x) :
    b.xWidth x = 1.04 * price x ∧ b.yWidth x = 0.55 * price x := by
  rw [xWidth, yWidth, d, max_eq_right (F.long.trans h)]
  exact ⟨max_eq_left (by karith [F.long, h, F.length_pos]), rfl⟩

lemma plausible (hu : b.Shape u) (h : 2 * c.fee ≤ price (u 0 2)) :
    c.Plausible (b.stool u) := by
  obtain ⟨xr, yr⟩ := F.widths h
  unfold stool
  rw [xr, yr]
  have dx : price (u 0 2) + c.ζ ≤ 1.04 * price (u 0 2) := by karith [F.length_pos, F.yaw, h]
  have dy : c.fee + c.ζ ≤ 0.55 * price (u 0 2) := by karith [F.length_pos, F.yaw, h]
  exact ⟨(add_le_add_left h _).trans dx, dy, Or.inr ((F.exact hu.shore).low.mono (le_sub_iff_add_le.mpr dx))⟩

lemma sees (hu : b.Shape u) (h : 2 * c.fee ≤ price (u 0 2)) :
    c.Sees 0 (fun t => b.ann.pocketChart (u t)) := by
  unfold Skein.Sees
  rw [F.ann]
  refine Pose.sees ⟨hu.arc, fun _ ht => F.band_at hu ht, ⟨_, F.plausible hu h, hu.rows⟩, ?_⟩
  intro t ht
  rw [az, az, ← sub_div, ← sub_mul, mul_comm (_ - _)]
  zprice [hu.z ht]

lemma fair : c.Fair w (b.PF P) 0 b.width := by
  rintro q hq ⟨i, hi, h⟩
  have p := Silo.Passport.bright_pos h
  obtain ⟨u, a, hu, rfl⟩ := encounter hq F.tiny hi (F.touch p)
  exact ⟨_, rfl, F.sees hu (F.depth hu hi p)⟩

/-! ## At a weighted hop

The root is priced at least as deep as chord diameter. Transfer this
and also pay via gap cost. A child almost on the emitting edge is
the delicate case; the directional gap criterion does the work.
-/

variable {G : ℝ}

private lemma hop {x y : K} (hx : b.shore x) (dx : 2 * c.fee ≤ price x)
    (ge : c.fee ≤ G) (drift : Price (G + c.fee) (y - x))
    (gap : y ≤ 1e-8 * c.diam → x < y ∧ ExactPrice (G + c.fee) (y - x)) :
    b.shore y ∧ 2 * c.fee ≤ price y ∧ price y ≤ price x ∧ price y ≤ G + c.fee := by
  have dge : 2 * c.fee ≤ G + c.fee := by karith [ge]
  have dy : Price (2 * c.fee) y := by
    simpa only [add_sub_cancel] using ((F.exact hx).price.mono dx).add (drift.mono dge)
  have yu (r) (hr : 3 < r) : y ≤ K.real r * Z :=
    (le_Z (dy.high F.z_lt) (by karith [hr])).le
  rcases le_total y (1e-8 * c.diam) with hy | hy
  · obtain ⟨xy, p⟩ := gap hy
    have h : b.shore y := ⟨fun r hr => (hx.1 r hr).trans xy.le, yu⟩
    have hl := F.exact h
    refine ⟨h, dy.le hl.low, hl.price.le ((F.exact hx).low.of_abs_le ?_), hl.price.le (p.low.of_abs_le ?_)⟩
    · rw [abs_of_pos (F.pos hx)]
      exact xy.le.trans (le_abs_self _)
    · rw [abs_of_pos (sub_pos.mpr xy)]
      exact (sub_le_self _ (F.pos hx).le).trans (le_abs_self _)
  · have pos : 0 < 1e-8 * c.diam := mul_pos (by norm_num) F.spun.pattern.diam_pos
    have low : Low (2 * c.fee) (1e-8 * c.diam) := by zprice [F.exact_diam]
    have h : ExactPrice (2 * c.fee) y :=
      ⟨dy, low.of_abs_le (by rw [abs_of_pos pos]; exact hy.trans (le_abs_self _))⟩
    rw [price_eq h]
    refine ⟨⟨?_, yu⟩, le_rfl, dx, dge⟩
    intro r _
    have q : High (2 * c.fee) (K.real r * b.dial.a) := by zprice [F.a_exact, F.short]
    exact ((le_abs_self _).trans (q.abs_lt h.low).le).trans_eq (abs_of_pos (pos.trans_le hy))

/-- Width arithmetic: pay child x-width through a y-variation
even when the gap permit alone is tight. -/
private lemma paid {x y : K} (dx : 2 * c.fee ≤ price x) (dy : 2 * c.fee ≤ price y)
    (hx : price y ≤ price x) (hg : price y ≤ G + c.fee) :
    b.xWidth y ≤ min (b.xWidth x) (b.yWidth x + G) ∧ b.yWidth y ≤ b.yWidth x := by
  obtain ⟨rx, sx⟩ := F.widths dx
  obtain ⟨ry, sy⟩ := F.widths dy
  rw [rx, sx, ry, sy]
  exact ⟨le_min (by karith [hx]) (by karith [dx, hx, hg, F.length_pos]), by karith [hx]⟩

/-- Longitude error paid just by unsophisticated drift. -/
private lemma yaw_move {x y x' y' : K}
    (h : High 0 (b.ann.pocketUnit * (x' - x)))
    (hx : Price c.fee (y - x)) (hx' : Price c.fee (y' - x')) :
    High 0 (b.ann.pocketUnit * (y' - y)) := by
  have pr : Price (-pewter) b.ann.pocketUnit := by
    rw [Glide.Spine.pocketUnit, F.ann_a, div_one]
    exact F.regular.len.val
  have g : pewter < c.fee := by karith [pewter_zVal, F.z_lt, F.length_pos]
  have e : y' - y = x' - x + ((y' - x') - (y - x)) := by karith
  rw [e, mul_add]
  exact h.add (by zprice [hx, hx', pr, g])

/-! ## Movement -/

variable {E : Move (KV 3)} {leg check : KV 4 → KV 4 → Prop}

lemma carries [FlowTheory] (hu : b.Shape u) (du : 2 * c.fee ≤ price (u 0 2)) {m : Ping}
    (p : m.Short b.ann.pocketChart (b.stool u) c.ζ G c.fee c.diam leg check E)
    {h i} (hi : i ∈ delta) (hw : m.weight (u i) h ≠ 0) :
    b.Shape (fun t => m.child (u t) h) := by
  have hm := hu.rows hi
  have pg := (p.exact_price hm hw).price
  have aw := Ping.awake hm hw
  have r := (F.plausible hu du).rates F.ζ_pos.le (by karith [F.yaw, F.ζ_pos])
  have e := p.ride aw
  have dx : 2 * c.fee ≤ price (u i 2) := (F.price_at hu hi).symm ▸ du
  obtain ⟨s, dy, yx, yg⟩ := F.hop (F.shore_at hu hi) dx p.le_gap
    (e.x (r.chord hm) p.le_gap pg)
    (fun t => p.gap hm hw (Or.inr t))
  obtain ⟨rx, ry⟩ := F.paid dx dy yx yg
  refine F.shape (v := m.child (u i) h) s ?_ ?_ ?_ ?_
  · exact p.child_hol (Ping.near hm hw) (show Arc (fun t => (u t, h)) from ⟨hu.arc, .const _⟩)
      (fun _ ht => ⟨hu.rows ht, mem_disc_self⟩)
  · intro t ht
    obtain ⟨x, y, _⟩ := F.shape_at hu ht hi
    exact ((FlowTheory.rides p r aw).variation hm (hu.rows ht) x y p.le_gap pg).2.mono rx
  · intro t ht
    rw [e.y hm (pg.mono p.le_gap), e.y (hu.rows ht) (pg.mono p.le_gap), add_sub_add_right_eq_sub]
    exact (F.shape_at hu ht hi).2.1.mono ry
  · intro t ht
    have d (j) (hj : j ∈ delta) := ((e.drift (r.wide (hu.rows hj)) p.le_gap pg).mono p.le_gap).apply 1
    exact F.yaw_move (F.shape_at hu ht hi).2.2 (d i hi) (d t ht)

variable [Echo] [SlideTheory] [FlowTheory]

abbrev pluck (w : KV 3 → Wing K) (m : DSL.Move) (f : State (Fin 3) → KC) (x : State (Fin 3)) :=
  m.op (ruling (w x.1)) (fun y => f (x.1, y)) x.2

lemma hear {m : DSL.Move} (hm : m.Legal 0) (g : ∀ i, Made (ruling (w i)))
    {f} (hf : b.Hear f) (lf : Lifts f) : b.Hear (pluck w m f) := by
  intro u hu a
  by_cases d : 2 * c.fee ≤ price (u 0 2)
  · obtain ⟨m', p⟩ := Echo.short F.spun F.holds g (F.plausible hu d) (by rw [F.ann]; exact F.band hu)
      hm le_rfl (by karith [F.ζ_pos])
    rw [F.ann] at p
    refine (FlowTheory.mobile p.toSpec).arc (f := fun t y => f (a t, y)) a hu.arc hu.rows ?_ ?_
    · exact fun _ _ => ((LiftsOn.const _).pair LiftsOn.id).post lf
    · rintro _ ⟨i, hi, hw⟩
      exact hf (F.carries hu d p hi hw) a
  · exact (Arc.const 0).congr (fun _ ht => Eq.symm
      (SlideTheory.dark _ m (not_lt.mp (fun t => d (F.depth hu ht t))) _))

/-- Preservation through D-sector moves. The cabinet supplies the
lifts (with setting) irrespective of weather. -/
lemma move {m : DSL.Move} (hm : m.Legal 0) (g : ∀ i, Made (ruling (w i)))
    (hv : Weather.Valid P)
    {f} (hf : Cue (b.PShore P) f) (l : Lifts (pluck w m f)) :
    Cue (b.PShore P) (pluck w m f) := by
  refine cue_PShore.mpr ⟨⟨l, ?_⟩, F.hear hm g (cue_PShore.mp hf).2 hf.1⟩
  rintro p ⟨hp, d⟩
  have v := hv p hp
  have e (i) (hi : i ∈ p.scale.dom) : pluck w m f (p.visit i) = 0 :=
    SlideTheory.dark _ _ (not_lt.mp (fun t => no_deep F.tiny (F.touch t) (d i hi))) _
  exact ⟨v.congr (v.const (0 : KC).re) (fun i hi => congrArg _ (e i hi).symm),
    v.congr (v.const (0 : KC).im) (fun i hi => congrArg _ (e i hi).symm)⟩

end Fare

/-! ## Pocket refinement and perturbation -/

variable (H : Weight b)
include H

lemma Weight.sweep {u} (hu : b.Shape u) : Sweep b.ann pewter 0 u where
  regular := H.regular
  wage := le_rfl
  arc := hu.arc
  band := fun _ ht => H.band_at hu ht
  depth _ ht := (hu.rx ht).mono ((le_trans (by price []) (H.brass_le _)).trans (H.yWidth_le hu.shore))
  angle _ ht := (hu.ry ht).mono (le_trans (by price []) (H.brass_le _))
  longitude t ht := by
    rw [← sub_div, ← sub_mul, mul_comm]
    zprice [hu.z ht]

lemma Weight.fluid [ArcTheory] [ElemTheory] : b.Fluid where
  arc _ hu := (H.sweep hu).chart_arc
  adjust {u} hu g hg d := by
    have w := H.sweep hu
    have z := H.priceZ hu.shore
    have r : 6 * pewter ≤ b.width := le_trans (by price []) H.brass_width
    obtain ⟨v, hv, _, e, t⟩ := w.perturb (z.high (by price [])) r (w.chart_arc.add hg)
      (fun s hs => by dsimp; rw [add_sub_cancel_left]; exact d s hs)
    have j := (H.xWidth_le hu.shore).trans (show _ ≤ b.width - 3 * pewter by karith [r, b.x_width, b.y.pos])
    refine ⟨v, H.shape hu.shore hv ?_ ?_ ?_, fun i hi => e hi⟩
    · exact fun s hs => (((t s hs).mono j).apply 2).sub_trans (hu.rx hs)
    · exact fun s hs => (((t s hs).mono ((H.yWidth_le hu.shore).trans j)).apply 3).sub_trans (hu.ry hs)
    · intro s hs
      rw [← sub_add_sub_cancel _ (u s 1), mul_add]
      refine High.add ?_ (hu.z hs)
      have pr : Price (-pewter) b.ann.pocketUnit := by
        rw [Glide.Spine.pocketUnit, H.ann_a, div_one]; exact H.regular.len.val
      have ti : High _ (v s 1 - u s 1) := (t s hs).apply 1
      zprice [ti, pr, r, pewter_pos]

end Disk.Silver
end

/-! ## Installing short chords at birth

Assume the year's wiring, along with placement and camera
credentials (tender). We want the short-sector criteria of
`Store.Duty`.
-/

section
namespace Fill.Birth
open ZoomCalc Silo Disk D.Geo
open Disk.Silver Silo.Tabs

/-! ### Loyalty: the untiled short-chord glass -/

section
open Rotate Pen
variable [Zoom]

private lemma loyal_glass [Glass.Theory]
    {τ : K} {g : KV 3 → KV 4 → KMat 4 4} {s : KV 3 → Stave K} {b : KV 3 → KV 4 → K}
    (h : ∀ a t z, BandMatch (.az t z) Set.univ τ false (g a) (g a) (s a) (s a) (b a) (b a)) (i) :
    Loyal (fun a z => (Glass.make τ (g a) (s a) (b a)).χ i z) ∧
    Loyal (fun a z => (Glass.make τ (g a) (s a) (b a)).I i z) := by
  have k (a t z x p) :=
    Glass.Theory.rotate ((h a t z).compat (Set.mem_univ x) p) i
  have n : i.map (wingPerm false) = i := by cases i with | none => rfl | some x => cases x <;> rfl
  have m : indexSign false i = 1 := by cases i <;> rfl
  simp only [n, m, one_mul, Iso.m_az] at k
  exact ⟨fun a t z x p => congrArg _ (k a t z x p).1, fun a t z x p => congrArg _ (k a t z x p).2⟩

end

/-! ### Cost of a row

We exclude lip lengths. Indeed there's no lip pen here.
-/

open Stage Stage.Scenario

variable [Request] [Design] [Forecast]
section
variable [Zoom]

private lemma yaw_cost {s : Slip} (h : s.Sequence) (r : Row) : 20 * s.yaw ≤ r.fee s := by
  have q : 2 * s.yaw ≤ s.dialPrices.pi := by
    refine LE.le.trans ?_ h.room_pitch.le
    rw [s.prices_room]
    eprice [s.pos]
  karith [q, h.pitch_fee r]

private lemma cost_lt {s : Slip} (h : s.Sequence) {r : Row} (hr : r ≠ .lip) : 2 * r.fee s < 10 * s.x := by
  have k : r.fee s ≤ s.dialPrices.δ := by
    cases r
    · exact (hr rfl).elim
    · exact le_rfl
    · exact le_rfl
    · exact (half_le_self h.W_pos.le).trans h.W_lt_delta.le
  karith [k, h.delta_lt_x, s.pos]

end

variable [Block] [Bell] [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]
variable [Relay.Press] [Engine]

namespace Store
variable [Aperture] [Vista] [Glide.Early]

abbrev harvest := nowTicket.vintage

lemma short_harvest : short ⊆ harvest.cells :=
  fun _ ha => ((mem_cells_inner
    (sector_inner.mpr (Passport.mem_inner.mp ha).2)).mp (Passport.mem_inner.mp ha).1).1

lemma no_lip {j} (h : Home j) {a} (ha : a ∈ short) : row a ≠ .lip := by
  intro e
  have k : isLip a := by
    unfold row at e
    split_ifs at e with u v
    · exact isLip_iff.mpr ⟨Fin.ext u, v⟩
  have q : lane = .main := lip_main (short_harvest ha) k
  rw [h.lane] at q; cases q

namespace Tender
variable [Ridge] [Glide.Loop] [Widget] {r : Store} (H : r.Tender)
include H

lemma short_eq {a} (ha : a ∈ short) : r.camera a = Camera.short a :=
  H.deck.inner (Passport.mem_inner.mp ha).2

variable [Warrant] (w : Wiring harvest)
include w

lemma lattice {a} (ha : a ∈ short) : r.faces .cb a := by
  rintro _ i ⟨t, z, rfl, u, v⟩
  unfold Camera.stave Camera.band
  rw [H.short_eq ha]
  exact (w.stamp false (short_harvest ha)).az one_ne_zero (by simp) 0 0 0 t z
    ⟨by rwa [one_mul], by simp⟩ v

lemma loyalty [Pen.Glass.Theory] {a} (ha : a ∈ short) i :
    Loyal (fun v z => ((r.camera a).glass .cb r.key a v).χ i z) ∧
    Loyal (fun v z => ((r.camera a).glass .cb r.key a v).I i z) := by
  rw [H.short_eq ha]
  refine loyal_glass ?_ i
  intro v t z
  have d := w.stamp false (short_harvest ha)
  have e : (harvest.stave false a).sail.flag = 0 := congrArg _ ((d.dry (Fin 3)).sail v)
  exact d.glass d.holds d.holds e e t z _ _ _ _

variable [Glide.Cap] [Glide.Echo] [Forecast.Ready]

lemma fare {a} (ha : a ∈ short) (e) :
    Fare silver (w.skein false a e) (fun v => (r.camera a).wing .cb v e) := by
  rw [H.short_eq ha]
  have d := w.stamp false (short_harvest ha)
  have s : today.Sequence := w.fresh.seq
  exact {
    toWeight := H.toHome.weight
    spun := d.spun e
    holds _ := d.holds e
    ann := rfl
    yaw := yaw_cost s _
    long := by
      change today.dialPrices.W ≤ 2 * (row a).fee today
      karith [(s.fee_bounds (row a)).1]
    short := cost_lt s (no_lip H.toHome ha)
    touch hx := by
      have q : 1.2 * (row a).diam today.dial ≤ 2 * (row a).diam today.dial := by karith [today.diam_pos (row a)]
      change _ ≤ 2 * (today.pattern ann (row a)).diam
      rw [today.pattern_diam]
      exact (d.bound (d.holds e) hx).1.2.trans q }

lemma fair {a} (ha : a ∈ short) (e) :
    (w.skein false a e).Fair (fun v => ((r.pose .cb).stave a v).wing e)
    (r.wx .cb) (toll.wide + 2 * 0) toll.charge := by
  rw [toll_wide, mul_zero, zero_add]
  exact (H.fare w ha e).fair

variable [Pen.Glass.Theory] [Echo] [Echo.SlideTheory] [Echo.FlowTheory]
  [ArcTheory] [IntegrationTheory] [FourierTheory]

/-- Thus the duty criterion reduces to obtaining the inner
passport at the year's rates. Indeed we can pay for movement
using that passport already (we do not even need to see that
the full cabinet can be opened). -/
theorem of_inner {c}
    (d : Passport.Inner (r.wx .cb) toll (r.pose .cb) full ann occ 0 c) : r.Duty where
  toTender := H
  inner := ⟨_, d⟩
  fast ha := {
    facing := H.lattice w ha
    loyalχ i := (H.loyalty w ha i).1
    loyalI i := (H.loyalty w ha i).2
    move e m _ hm _ hf lf := by
      rw [toll_wide] at hm
      exact (H.fare w ha e).move hm
        (Echo.SlideTheory.palette (d.valid.admitted ha e).quality ())
        (Pass.valid .ca _ _) hf lf }

variable [Entry] [Warden.RepairTheory] [Warden.LowTheory]
variable [Glide.Loop.Layout] [AxK.Theory] [Pair]

theorem duty : r.Duty := by
  apply H.of_inner w (c := w.skein false)
  have name : Passport.Nameplate harvest (r.pose .cb) full :=
    ⟨rfl, rfl, short_harvest,
     fun a ha => congrArg (fun d => d.band .cb) (H.short_eq ha),
     fun a ha => funext fun _ => congrArg (fun d => d.mast .cb) (H.short_eq ha)⟩
  refine Passport.inner_dry name
    (fun a ha => congrArg (fun d => d.stave .cb) (H.short_eq ha)) ?_ ?_
    ⟨Pass.valid _ _ _, fun _ hp => H.chalice.solid H.toHome hp.1, fun _ ha => H.fair w ha⟩
  · refine ⟨H.toHome.nom_healthy _, ((H.chalice.nominate H.toHome).mono ?_).wide, ?_⟩
    · exact stout_width.trans H.toHome.weight.brass_width
    · intro v x hx
      apply H.toHome.nom_quiet
      rw [← one_mul ann.quiet, ← H.toHome.ann_a]
      exact Passport.zone_central w.fresh hx
  · refine Passport.MarginD.self w.fresh.seq toll_valid ?_ ⟨le_rfl, toll_valid.fee_max⟩ _
    show today.year.x * c 69 ≤ today.year.x * c 70
    eprice [today.year.pos]

end Tender
end Store
end Fill.Birth
end

/-! ## Operations for duty-qualified stores -/

section
namespace Fill.Birth.Store
open ZoomCalc Ultra Stage Stage.Scenario
open Silo D D.Studio Disk Silo.Tabs

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]
variable [Relay.Press] [Engine] [Glide.Early] [Ridge] [Glide.Loop] [Geo.Widget]
variable {r : Store}
namespace Duty
variable [Geo.Pair] [Entry] [Warden.RepairTheory]
variable (H : r.Duty)
include H

lemma facing [Rotate.GlassTheory] (p v i) (hi : Ward.Lattice hall.mz i) :
    (r.cab p).Facing v v i := by
  have m : Rotate.NomMatch i Set.univ (nom r.key v) (nom r.key v) :=
    fun _ _ => H.toHome.nom_period r.key v i hi _
  exact ⟨m, fun l hl => (H.valid p).cell (H.valid p) hl hl rfl m (H.faces hl v i hi) (fun _ _ => trivial)⟩

variable [Glide.Cap] [Glide.Echo] [Glide.Loop.Layout] [Forecast.Ready]
variable [AxK.Theory] [ArcTheory] [IntegrationTheory] [FourierTheory] [Warden.LowTheory]

lemma checked (p : Pass) : (r.cab p).Checked (r.pose p) (r.wx p) where
  year := rfl
  scene := rfl
  cue := rfl
  layers := layers p
  price := price_ofK_iff.mpr (H.toHome.hall_lam.mono (by eprice []))
  real := by simp
  valid := by
    change toll.Valid _ (0 * _)
    rw [zero_mul]; exact toll_valid
  charge := rfl
  weather := p.valid _ _
  broad := p.iso_wx _ _ H.toHome
  good := H.valid p
  healthy := H.toHome.nom_healthy _
  width := by
    have k : stout ≤ 1000 * silver.width := le_trans stout_width (le_trans H.toHome.weight.brass_width
      (by karith [silver.width_pos]))
    exact ((H.chalice.nominate H.toHome).mono k).wide
  solid hp := H.chalice.solid H.toHome hp.1

variable [Pen.Press] [Pen.Chief] [CrewTheory] [ElemTheory] [HullTheory]
variable [Rotate.GlassTheory] [Tabs.Theory] [Pen.Glass.Theory]

theorem toSeason : r.Season :=
  H.season (fun p => (H.checked p).openned) H.facing

end Duty

/-! ## Rescue and admission -/

namespace Season
variable [Pen.Press] [Pen.Chief] (H : r.Season)

omit [Glide.Early] [Geo.Widget] in
lemma booth (i : ↥C) :
    r.cabin.booth i = r.bright.booth r.bright.Facing i false zeroBatch true := by
  unfold Cabinet.booth
  simp only [true_and]
  rfl

include H

lemma card [RescueTheory] (i : ↥C) :
    Rescue.Card r.cabin.drive r.cabin.year 3 (r.cabin.booth i) := by
  have g := H.shot i.prop
  have en (x) : r.bright.enabled i (x, zeroBatch) := (enabled_iff ..).mpr ⟨i.prop, rfl⟩
  rw [booth, ← g.rank]
  exact RescueTheory.card (H.ready .ca) _ _ _ _ (fun _ _ _ => id)
    (en false) (g.tiled .ca 0) (en true) not_muted (by rw [g.rank]; decide)

variable [RawTheory] [CrewTheory] [ArcTheory] [HaloTheory]
variable [Entry] [Warden.RepairTheory] [AxK.Theory] [Forecast.Ready] [RescueTheory]

theorem admission (g : r.globe.Ready) : r.Admit := by
  have wide {U} (u : Patch.Wide U) : Avg.Wide (today.x * c 75) U :=
    fun _ hx => (disc_anti (by rw [H.toHome.x]; eprice [])).trans (u _ hx)
  have q : 70 * today.year.p 3 ≤ 0.99 * today.year.cap := by eprice [today.year.pos, (3 : Year.Rank).isLt]
  exact ⟨H, H.fit g H.card
    (fun a u => (H.ready .ca).silent.pearly_window (wide u) q (Cabinet.pearly_zero _ _)
      (fun _ hl => .inl (H.pearl_ca Set.Subset.rfl a hl)))
    (fun {a} _ _ s u c => (H.ready .ca).pearly_window (wide u) q c.pale
      (fun _ hl => .inl (H.pearl_ca s a hl)))⟩

end Season
end Fill.Birth.Store
end

/-! ## Availability -/

section
namespace Fill
open Birth
open ZoomCalc Stage Silo D Disk
open ZoomCalc.GenericAPI

variable [Request] [Design] [Forecast] [Block]
variable [Radii.Spec] [Ridge] [RawFamily] [Ell.KRespond] [Glide.Loop] [Glide.Fleet]
variable [Aperture] [Vista] [Table] [Bridge.Gear]
variable [Bell] [AlmanacTables] [Script] [Relay.Press] [Engine] [Glide.Early]
variable [Geo.Widget] [Pen.Press] [Pen.Chief]

variable [SizeTheory] [AxK.Theory] [Glide.Belt.Geometry] [Atlas.Geometry]
variable [Forecast.Ready] [Glide.Loop.Layout] [Glide.Cap] [Glide.Echo] [Glide.Inner]
variable [ArcTheory] [IntegrationTheory] [ElemTheory] [FourierTheory] [Entry]
variable [Disk.Studio] [Warden.LowTheory] [Warden.RepairTheory] [Glide.Safe] [FrontTheory]
variable [Geo.Ward] [Geo.Warrant] [Geo.Pair] [Geo.Echo] [Geo.Echo.SlideTheory] [Geo.Echo.FlowTheory]
variable [HullTheory] [Pen.Glass.Theory] [Rotate.GlassTheory] [Tabs.Theory]
variable [RawTheory] [D.Studio.CrewTheory] [D.Studio.HaloTheory] [D.Studio.RescueTheory]

theorem opens : Open where
  available j h := by
    obtain ⟨d, k⟩ := Disk.Studio.camera_deck j h h.chalice
    obtain ⟨w⟩ := Passport.fresh_now.wiring
    have t : (shop j d.load).Tender :=
      ⟨h, h.chalice, h.weight.fluid, k.load⟩
    exact ⟨d.load, (t.duty w).toSeason.admission (h.globe _)⟩

end Fill
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Fill.opens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

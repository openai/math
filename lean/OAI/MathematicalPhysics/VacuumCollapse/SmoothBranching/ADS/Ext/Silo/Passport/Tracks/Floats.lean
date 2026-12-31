module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Tracks.Footprints
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportRegistry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsBank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Pier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeSwoop
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloBinderWalls
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove

/-!
# The footprint checks

The activation has two years in play. Through a rank in the
current year we reach a footprint which we need to preserve as we
continue the activation. This involves motion operations by the
*next* year's pens, not just the current ones. We also use the next
reach scores as early as now, in particular tracking the quality of
the next pens in certain regions, with the current year's arenas of
accuracy.

Here are the static checks, in particular the stability (in that
second-year use there is a subtlety at very shallow depths).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Tracks

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section

open Ultra ZoomCalc D.Geo T.Glide Set Relay

variable [Request] [Design] [Forecast] [Zoom] [Widget]

/-- Single-year entrance conditions for spatial testing. -/
structure Staged (b : Brochure) : Prop where
  margin : b.hall.Margin b.slip.X b.slip.x
  clock : b.slip.X = mon (-b.slip.x)
  fresh : b.vintage.Fresh
  swash : b.vintage.Swash

namespace Staged
variable {b : Brochure} (h : Staged b)
include h

theorem foam : FoamFor b := h.swash.foam

/-- A sighting occurs in the chart tube, whose spatial radius is
bounded. In particular, chord flags don't reach far out. -/
theorem located {x u} (hs : Sight b.hall.ann x u) : Hall.radius x ≤ 4 := by
  have hx : x ∈ b.hall.ann.tube := by
    obtain ⟨q,hq,rfl,-⟩ := hs
    exact h.fresh.regular.toCharted.into hq
  obtain ⟨hr,hz⟩ := h.fresh.regular.locus hx
  have r : AxK.cylrad x ≤ 3.1 := by karith [(le_abs_self _).trans_lt hr]
  have p := pow_le_pow_left₀ (show 0 ≤ AxK.cylrad x from K.sqrt_nonneg _) r 2
  rw [AxK.cylrad,K.sq_sqrt _] at p
  · have z := pow_le_pow_left₀ (abs_nonneg _) hz.le 2
    rw [sq_abs] at z
    apply le_of_sq_le_sq _ (by norm_num)
    rw [radius_sq]
    karith [p,z]
  positivity

theorem radius_admit {x t} (ha : b.slip.dial.Admit b.hall.ann t x) :
    Hall.radius x ≤ 4 :=
  let ⟨_,hs,_⟩ := Sight.exists_of_admit ha
  h.located hs

theorem absorbs : Absorbs b := by
  intro _ shell j r x hr ha
  obtain ⟨_,k⟩ := h.foam.split hr ha
  rw [disk_deep (h.radius_admit k.admit)]
  refine AtLeast.of_le ((K.real_strictMono.monotone hr.2).trans ?_)
  rw [map_ofNat]
  norm_num

theorem orient (hl : b.hall.lane = .main) : b.hall.ann.orient = -1 :=
  h.fresh.orient.trans (ite_eq_left hl)

theorem seq : b.slip.Sequence := h.fresh.seq

end Staged

omit [Widget] in
theorem relax {s : Slip} {a : Ann K} {x u v}
    (h : s.dial.Admit a u x) (e : v ≤ u) : s.dial.Admit a v x :=
  h.mono s.dial_Δ_pos.le e

omit [Request] [Design] [Forecast] [Widget] [Zoom] in
theorem top_level : (10 : ℝ) ∈ levels := ⟨by norm_num,le_rfl⟩

omit [Request] [Design] [Forecast] [Widget] in
theorem arrived {x} (h : AtLeast x 10) : 1 ≤ x := by
  simpa only [map_one] using h 1 (by norm_num)

/-! ## Payoff with the static checks -/

section Early
variable [Loom] {b : Brochure} (h : Staged b)
include h

theorem Staged.pay (hl : b.hall.lane = .main) (k : Row) {x}
    (hx : 0 ≤ b.hall.level x) (hu : b.hall.level x ≤ 0.99 * k.diam b.slip.dial)
    (ha : b.slip.dial.Admit b.hall.ann (k.rung + 12) x)
    {j} (hj : k.tier ≤ j) (v) :
    1 ≤ b.through j v x :=
  arrived (show Across b false j 10 v x from chord_in h.absorbs top_level
    (h.foam.acquire (fun _ => h.orient hl) hj top_level
      ((mul_nonpos_of_nonpos_of_nonneg (by norm_num) b.slip.L_pos.le).trans hx)
      hu ha false))

theorem Staged.waive (hl : b.hall.lane = .main) {x}
    (hx : 0 ≤ b.hall.level x) (hu : b.hall.level x ≤ 0.39 * b.slip.dial.Hdiam)
    (ha : b.slip.dial.Admit b.hall.ann 390 x) (v) : 1 ≤ b.through 2 v x :=
  h.pay hl .high hx (hu.trans (mul_le_mul_of_nonneg_right (by norm_num) b.slip.H_pos.le))
    (relax ha (by norm_num [Row.rung])) le_rfl v

/-- Combined footprints for the main lane. -/
theorem Staged.afloat (hl : b.hall.lane = .main) {r} (hr : r ∈ levels)
    {shell j v x} :
    Across b shell j r v x ↔ Gulf.Afloat b (chord b) shell j r v x := by
  have e : shingle b j v x = Gulf.score b j v x := ite_eq_left hl
  refine ⟨fun k => (fork k).imp_right ?_, ?_⟩
  · exact fun k => ⟨k.1,e ▸ k.2⟩
  · exact fun k => k.elim (chord_in h.absorbs hr) fun a => brink_in ⟨a.1,e.symm ▸ a.2⟩

/-- The reach fell short: identify where we can be. -/
theorem Staged.adit [Block] (plan : b.hall.lane = .main → Gulf.Plan b) {x v}
    (hx : b.hall.Scan b.slip.X 0.02 x) (ha : b.through 31 v x ≤ 0.97) :
    b.hall.lane = .main ∧ (x ∈ gap b ∨ 2 * Gulf.collar b ≤ b.hall.level x) := by
  have hn : ¬ 1 ≤ b.through 31 v x := not_le.mpr (ha.trans_lt (by norm_num))
  have hp := (h.margin.front_pos (θ := 0.02) (by norm_num)).trans_le hx.1
  by_cases hl : b.hall.lane = .main
  · refine ⟨hl, ?_⟩
    rcases le_total (2 * Gulf.collar b) (b.hall.level x) with h₁|h₁
    · exact .inr h₁
    rcases le_total (2.1 * b.slip.dial.a) (b.hall.level x) with h₂|h₂
    · exact (hn (arrived ((h.afloat hl top_level).mpr
        (((plan hl).land h.foam).fill (by decide) ⟨h₂,h₁⟩)))).elim
    have a := b.slip.dial_a_pos
    refine .inl ⟨hp,by karith [a,h₂], fun hr => hn (h.pay hl .lip hp.le ?_
      (relax hr (by norm_num [Row.rung])) (by decide) v)⟩
    change _ ≤ 0.99 * (20 * b.slip.dial.a)
    karith [a,h₂]
  · apply False.elim
    apply hn
    change 1 ≤ score b false _ _ _
    rw [score,mergeScore,ite_eq_right (by decide),ite_eq_right hl,
      disk_deep (h.margin.disk hl x hp).2.le]
    norm_num

end Early

/-! ## Useful scale bounds -/

omit [Widget] in
abbrev fee (b : Brochure) := b.slip.year.B0

omit [Request] [Design] [Forecast] [Widget] in
theorem tiny {p q : ℝ} {x y : K}
    (hx : Price p x) (hy : Low q y) (hp : 0 < y) (h : q < p) : x < y :=
  (le_abs_self _).trans_lt (((hx.high h).abs_lt hy).trans_eq (abs_of_pos hp))

namespace Staged
variable {b : Brochure} (h : Staged b)
include h

/-- Perturbations at this scale are cheap even compared to
the front. -/
theorem level_disc {x y : K4} (hd : y ∈ disc (fee b) x) :
    Price (fee b - b.slip.x) (b.hall.level y - b.hall.level x) :=
  h.margin.level_lip (by unfold fee Year.B0; change _ < b.slip.x * c 100; eprice [b.slip.pos])
    (mem_disc.mp hd).price

theorem level_gap {x y : K4} (hd : y ∈ disc (fee b) x) :
    |b.hall.level y - b.hall.level x| ≤ 0.01 * b.slip.dial.a := by
  have p := (Price.ofNat 100).mul (h.level_disc hd).abs
  have a := tiny p b.slip.dial_a.low b.slip.dial_a_pos
    (show b.slip.x * 10 < 0 + (b.slip.x * c 100 - b.slip.x) by eprice [b.slip.pos])
  change 100 * _ < _ at a
  karith [a]

theorem lip_le : 20 * b.slip.dial.a ≤ b.slip.dial.Hdiam :=
  (h.seq.diam_bounds .high).1

/-- At this depth and floor we are certainly in the scanner.
The lip itself is thick compared to the inner test front. -/
theorem scans {x} (hd : 0.8 * b.slip.dial.a ≤ b.hall.level x)
    (hf : b.hall.floor x ≤ 0) :
    b.hall.Scan b.slip.X 0.03 x := by
  have hm := h.margin
  have a : 2 * Hall.front b.slip.X 0.03 < b.slip.dial.a := by
    refine tiny ((Price.ofNat 2).mul (hm.front_exact ⟨by norm_num,by norm_num⟩).price)
      b.slip.dial_a.low b.slip.dial_a_pos ?_
    rw [Slip.prices_a, Hall.Margin.cost]
    eprice [b.slip.pos]
  exact ⟨by karith [a,hd,b.slip.dial_a_pos], fun _ => hf.trans
    (add_nonneg (by norm_num) (hm.extra_pos (by norm_num)).le)⟩

theorem scan_near {x y} (h₁ : b.hall.Scan b.slip.X 0.03 x)
    (hd : y ∈ disc (fee b) x) : b.hall.Scan b.slip.X 0.006 y := by
  refine h.margin.scan_move (by norm_num) ?_ h₁ ((mem_disc.mp hd).mono ?_)
  · rw [← Act.map_ofScientific,← Act.map_ofScientific 6,← map_sub]
    exact (ExactPrice.real (by norm_num)).low
  · change Hall.Margin.cost _ + _ ≤ b.slip.x * c 100
    unfold Hall.Margin.cost
    eprice [b.slip.pos]

end Staged

/-! ## Comparing seasons -/

structure Passage (y z : Brochure) : Prop where
  now : Staged y
  next : Staged z
  hall : z.hall = y.hall
  step : y.slip.SendsTo z.slip

omit [Request] [Design] [Forecast] [Widget] in
private theorem power (x : ℝ) (n : ℕ) : mon x ^ n = mon (x * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih, ← mon_add,Nat.cast_succ,mul_add,mul_one]

namespace Passage

variable {y z : Brochure} (h : Passage y z)
include h

theorem price : z.slip.dialPrices.W = 2 * (y.slip.x * c 63) := by
  rw [Slip.dialPrices, show (z.slip.age == 0) = false by simpa using h.step.age_ne_zero, h.step.old]
  rfl

theorem collar : Hall.collar y.slip.X = z.slip.dial.W := by
  rw [Hall.collar,h.now.clock,power, ← mon_neg,neg_mul,neg_neg,power]
  change _ = mon z.slip.dialPrices.W
  rw [h.price,Nat.cast_ofNat,mul_comm _ (2:ℝ)]

theorem short : y.slip.dialPrices.a < z.slip.dialPrices.W := by
  rw [Slip.prices_a,h.price]
  eprice [y.slip.pos]

theorem shrinks : 1000 * z.slip.dial.Hdiam < y.slip.dial.a :=
  tiny ((Price.ofNat 1000).mul z.slip.H_price.price) y.slip.dial_a.low y.slip.dial_a_pos
    (by rw [zero_add]; exact h.short)

theorem aperture : 1000 * z.slip.dial.Δ < y.slip.dial.Δ := by
  refine tiny ((Price.ofNat 1000).mul z.slip.dial_Δ.price)
    y.slip.dial_Δ.low y.slip.dial_Δ_pos ?_
  rw [zero_add,Slip.prices_room,Slip.prices_room,h.step.page,h.step.x]
  have e : (y.slip.page.v 244.8 : ℝ) ≤ y.slip.oldPage.v 244.8 + 1 := by
    exact_mod_cast h.now.seq.page.small 244.8
  eprice [y.slip.pos,e]

theorem expand {x} (hx : y.slip.dial.Admit y.hall.ann 100 x) :
    z.slip.dial.Admit y.hall.ann 980 x := by
  obtain ⟨q,hq,hx,g⟩ := hx
  refine ⟨q,hq,hx,g.imp_right ?_⟩
  rintro ⟨i,v,hv,k⟩
  refine ⟨i,v,hv,fun r hr => le_trans (k 1 one_pos) ?_⟩
  rw [map_one]
  unfold D.Dial.edge
  have p : 0 ≤ K.real r := (map_zero K.real).symm.trans_le (K.real_strictMono.monotone hr.le)
  karith [h.aperture,z.slip.dial_Δ_pos,mul_nonneg p z.slip.dial_Δ_pos.le]

/-- A narrower scan region than needed for testing the second year. -/
theorem shoal {x} (hs : y.hall.Scan y.slip.X 0.006 x) :
    0.1e-6 * z.slip.dial.W ≤ z.hall.level x := by
  rw [h.hall]
  refine le_trans ?_ hs.1
  rw [Hall.front,h.collar]
  karith [z.slip.dial_W_pos]

end Passage

/-! ## Minor movements

A sighting and small depth and angular motion suffice, e.g., for
the movement in the second-year pockets. -/

omit [Request] [Design] [Forecast] [Widget] in
private theorem tiny_of {p q : ℝ} {x y : K} (hx : |x| ≤ y) (hy : Price p y) (he : q < p) :
    High q x :=
  (hy.of_abs_le (hx.trans (le_abs_self y))).high he

omit [Widget] in
/-- Criterion for insignificance even at the lip scale. -/
theorem insignificant {s : Slip} {a : Ann K} {x x' Y Y'}
    (b : Sight a x Y) (c : Sight a x' Y')
    (l : High s.dialPrices.a (a.level x))
    (l' : High s.dialPrices.a (a.level x'))
    (d : High (s.dialPrices.a / 2) (Y' - Y)) :
    Wisp a s.dial x x' :=
  ⟨.of_high (by rwa [sub_zero]) s.lip_price.low,
   .of_high (by rwa [sub_zero]) s.lip_price.low,
   Y,Y',b,c,.of_high d.sub_symm (s.ℓ_price .lip).low⟩

section
variable {y z : Brochure} (h : Passage y z)
include h

/-- Small motion relative to the first year. -/
theorem Passage.short_path {x x'} (m : Surf z.hall.ann z.slip.dial (chord z) x x') :
    Wisp y.hall.ann y.slip.dial x x' := by
  have little {w} (hw : z.hall.ann.level w ∈
      Icc (-0.3 * z.slip.dial.Ldiam) (1.01 * z.slip.dial.Hdiam)) :
      High y.slip.dialPrices.a (z.hall.ann.level w) := by
    refine tiny_of (y := 2 * z.slip.dial.Hdiam) ?_
      ((Price.ofNat 2).mul z.slip.H_price.price) (by rw [zero_add]; exact h.short)
    have hd : z.slip.dial.Ldiam ≤ _ := (h.next.seq.diam_bounds .low).2
    rw [abs_le]
    constructor <;> karith [hw.1,hw.2,z.slip.H_pos,hd]
  rw [← h.hall]
  obtain ⟨_,_,s,t,d⟩ := m.angle
  refine insignificant s t (little m.start) (little m.stop)
    (tiny_of d ((Price.ofNat 10).mul (z.slip.ℓ_price .high).price) ?_)
  rw [zero_add]
  exact div_lt_div_of_pos_right h.short (by norm_num)

end

/-! ## Footprint stability -/

variable [Loom] [Block]

structure MapFor (y b : Brochure) (U : Set K4) : Prop where
  plan : Gulf.Plan b
  reg (j) : j ∈ steps → 3 ≤ j →
    azPeriod y.slip.time b.hall.mz (relay b j) ∧ Lifts (Function.uncurry (relay b j))
  blur : Gulf.Blur b (fee y) U

section
variable {y b : Brochure} {U : Set K4}

private theorem Staged.land (h : Staged b) (e : b.hall = y.hall)
    (m : b.hall.lane = .main → MapFor y b U)
    (ch : ∀ ⦃x x'⦄, x ∈ U → x' ∈ disc (fee y) x →
      ∀ ⦃s j r⦄, r ∈ levels → chordTest b s j r x → chordTest b s j r x') :
    Land y b (fee y) U where
  foam := h.foam
  absorbs := h.absorbs
  width := y.slip.year.B0_pos.le
  chordStable hx _ hd _ _ _ _ hr := ch hx hd (marks_sub hr)
  mz := congrArg Hall.mz e
  regular hl := (m hl).reg
  rise hl _ _ _ _ _ hi hij _ _ k := k.mono ((m hl).plan.mono hi hij ..)
  relayStable hl _ _ _ _ hx hx' hd _ _ hj _ hr k :=
    (h.afloat hl (marks_sub hr)).mpr (.inr ⟨hj,(m hl).blur hd hx hx' (marks_sub hr) k⟩)

end

theorem Staged.land_now {y : Brochure} (h : Staged y)
    (m : y.hall.lane = .main → MapFor y y univ) : Land y y (fee y) univ :=
  h.land rfl m (by
    intro x x' _ hd s j r hr
    exact (h.swash.blur.now hr hd).mp)

abbrev shoals (z : Brochure) := {x | Gulf.Shoal z x}

theorem Passage.land_next {y z : Brochure} (h : Passage y z)
    (m : z.hall.lane = .main → MapFor y z (shoals z)) :
    Land y z (fee y) (shoals z) :=
  h.next.land h.hall m (by
    intro x x' hx hd s j r hr
    have d : x' ∈ disc (z.slip.old * c 100) x := by rw [h.step.old]; exact hd
    exact (h.next.swash.blur.incoming h.step.age_ne_zero hr d
      ((mul_le_mul_of_nonneg_right (by norm_num : (1e-10:K) ≤ 0.1e-6) z.slip.dial_W_pos.le).trans hx)).mp)

end

/-!
# Maintaining reach

The solver has a directed reading relation, induced by transport.
In activation we use the positions of the through pens both to reach
new points and to keep what we've reached, in particular with
movement also by the transition packet and the year ahead. We check
the stability of reach and of its slight enlargement for those
motions (core and envelope).

Cf. the propagation rules of ADS dann and rgeo and their use for
leakage in breact.
-/

open Ultra ZoomCalc D.Geo T.Glide Set Relay DSL

/-! ## Single actor, well-equipped -/

section

variable [Zoom]

/-- Facts about a pen for activation, at given width which it beats. -/
structure CastAt (a : Act.Actor) (g : K → Cloth K) (w : ℝ) : Prop where
  rich (v) : Stave.Rich a.gear (g v) (a.stave v)
  mast (v) : Mast.Legal a.gear (a.stave v) (a.mast v)
  margin : w < a.gear.pitch - 2 * a.gear.b
  ride {v x y} : a.roll v x y → ∃ e r s,
    Swoop (a.wing v e) s r ∧ x ∈ disc w r ∧ y ∈ disc w s

variable {a : Act.Actor} {g : K → Cloth K} {w : ℝ}

namespace CastAt
variable (h : CastAt a g w)
include h

/-- Any lit pose is within width of the central point.
Like `Rotate.Flash.lamp` but lower canvas threshold here. -/
theorem center {v e z p} (k : a.Lit v e z p) :
    0 < (a.wing v e).chart.light p ∧
    (a.wing v e).hit z p ∈ disc w ((a.wing v e).chart.pos p) := by
  let b := a.gear
  let f := a.wing v e
  have rich : f.Rich b (g v) := (h.rich v).pen e
  have hl : f.chart.light p = 1 := rich.aperture.light (lt_of_lt_of_le (by norm_num) k.canvas)
  refine ⟨zero_lt_one.trans_le hl.ge,mem_disc.mpr (Price.high ?_ h.margin)⟩
  have skew : Price (b.pitch - b.b) (f.enter z p - p) := by
    rw [Wing.enter, add_sub_cancel_left]
    exact rich.diagram.skew _ _
  have slack : b.b < b.pitch - b.b := by
    linarith only [rich.valid.η_nonneg,rich.valid.η_le,rich.valid.lt_pitch]
  rw [two_mul, ← sub_sub]
  exact (rich.motion ⟨1,one_pos,(map_one _).trans_le hl.ge⟩ (skew.high slack) skew).pos

/-- Undetection suffices even for pad and mast tests. -/
theorem rested {v x}
    (k : ¬ ∃ e, Lamp (a.wing v e) x)
    (s : a.mast v ≠ blank → ¬ 0 < (a.stave v).sail.flag x) :
    (∀ e, a.pad v e x < 0.2) ∧ (a.mast v).mark x < 0.2 := by
  constructor
  · intro e
    by_contra! hb
    have hl := ((h.rich v).pen e).chart
    have hx := lt_of_lt_of_le (by norm_num : (0:K)<0.2) hb
    have : ∃ j, 0 < (a.wing v e).chart.share j x := by
      by_contra! h
      exact not_le.mpr (zero_lt_one.trans_le (hl.sum_share hx).ge)
        (Finset.sum_nonpos fun j _ => h j)
    obtain ⟨_,hj⟩ := this
    exact k ⟨e,_,hx.trans_le (hl.light_back hx hj).ge,hl.pos_back hx hj⟩
  · by_contra! hb
    have hn : a.mast v ≠ blank := fun ha =>
      (by norm_num : ¬ (0.2:K) ≤ 0) (show 0.2 ≤ blank.mark x from ha ▸ hb)
    exact s hn (zero_lt_one.trans_le
      ((h.mast v).flag ⟨0.2,by norm_num,by rwa [Act.map_ofScientific]⟩).ge)

end CastAt
end

variable [Request] [Design] [Forecast] [Zoom] [Widget]
variable [Block] [Press] [T.Disk.Engine] [Head] [Pen.Press]

/-- The budget supplied for activation. -/
abbrev toll (y : Brochure) := Toll.base y.slip.year

abbrev member (y b : Brochure) (q : Survey) := actor b q (toll y)

/-- Crew-monochromatic width, using the cheaper year. -/
abbrev EquippedAt (y b : Brochure) (q : Survey) :=
  ∀ ⦃a⦄, a ∈ all b q → CastAt (member y b q a) b.nom (fee y)

theorem equip [Stave.Theory] {y b : Brochure} {q} {P}
    (e : (folio b q).Valid P (toll y) (all b q))
    (hx : y.slip.x ≤ b.slip.x) : EquippedAt y b q := by
  intro a ha
  have h := e.each ha
  have r (v) : Stave.Rich (member y b q a).gear (b.nom v) (b.stave q a v) := by
    rw [← base_calm v b.nom,← stave_calm v (b.stave q a)]
    exact h.quality.rich (calm v)
  have f : fee y < (member y b q a).gear.pitch - 2 * (member y b q a).gear.b := by
    change y.slip.x * c 100 < b.slip.year.pen a 20000 - 2 * (y.slip.x * c 99)
    have h₁ : b.slip.x * c 100 ≤ b.slip.year.pen a 0 := (b.slip.year.width_bounds _ _).1
    have h₂ : b.slip.year.pen a 0 * c 110 ≤ b.slip.year.pen a 20000 :=
      b.slip.year.width_gap _ _ _
    eprice [hx,h₁,h₂,y.slip.pos]
  refine ⟨r, ?_,f,?_⟩
  · intro v
    change Mast.Legal _ (b.stave q a v) (masts b q false a v)
    rw [← stave_calm v (b.stave q a),← mast_calm v (masts b q false a)]
    exact h.mast.legal (calm v)
  · intro v x y' k
    change ((b.lobby q v).snap b.slip.leaflet b.slip.page a).Roll x y' at k
    obtain ⟨i,u,v,k,hx,hy⟩ := k.swoop (r v)
    exact ⟨i,u,v,k,mem_disc.mpr (hx.high f),mem_disc.mpr (hy.high f)⟩

/-! ## Sectors

We identify inner actors with ordinary short-chord pens and
relay actors with vessels, the rest (only in private arenas) being
disk actors.
-/

/-- Short-chord case. -/
structure Inlet (b : Brochure) (q : Survey) (a : Year.Cell) (w : Act.Actor) : Prop where
  tier : (row a).tier = a.rank.val
  high : q.mild → row a = .high
  tide (v e) : Tide b.hall.ann b.slip.dial (chord b) (row a) q.mild (w.wing v e)
  strong {v e x x'} : Swoop (w.wing v e) x x' → Price (2 * b.slip.dialPrices.Δ) (x' - x)

section
variable {b : Brochure} {q : Survey} {a : Year.Cell}

theorem Staged.inlet (h : Staged b) (ha : a ∈ all b q)
    (k : sector b.hall.lane a = .inner) (y) :
    Inlet b q a (member y b q a) := by
  have ⟨hi,g⟩ := (mem_cells_inner k).mp ha
  have elig (v e) : b.vintage.Eligible q.mild a e ((member y b q a).wing v e) := by
    change b.vintage.Eligible _ _ _ ((b.stave q a v).wing e)
    rw [Brochure.stave,Ticket.stave,k]
    exact b.vintage.eligible ..
  exact
  { tier := tier_row _ (by have := sector_inner.mp k; omega)
    high := fun hm => by simp [row,g hm]
    tide := fun v e => h.swash.tide hi (elig v e)
    strong := h.swash.strong hi (elig ..) }

theorem vessel (ha : a ∈ all b q) (k : sector b.hall.lane a = .relay) (y) :
    b.hall.lane = .main ∧ Gulf.Vessel q.crop a ∧
      (member y b q a).stave = Gulf.vessel b q.crop a := by
  have ⟨g,l⟩ := sector_relay.mp k
  refine ⟨l,⟨(mem_cells_relay k).mp ha,g⟩, ?_⟩
  funext v
  change b.stave q a v = _
  rw [Brochure.stave,Ticket.stave,k]

theorem nonblank (y v) (m : (member y b q a).mast v ≠ blank) :
    sector b.hall.lane a = .relay := by
  change masts .. ≠ _ at m
  cases h : sector b.hall.lane a <;> simp only [masts,mastOf,h] at m
  · exact (m rfl).elim
  · rfl
  · exact (m rfl).elim

end

variable [Loom]

abbrev beach (y : Brochure) := member y y .full
abbrev fleet (y z : Brochure) := member y z .lite

/-- Movement preserves reach, on a given shell at this rank.
The data moves from x to x'. -/
def Floats (y : Brochure) (shell : Bool) (j : Year.Rank) (v : K) (x x' : K4) : Prop :=
  ∀ r ∈ marks, Across y shell j.val r v x → Across y shell j.val r v x'

/-- Stable under disk-pen movement. -/
def Ferry (y b : Brochure) (q : Survey) : Prop :=
  ∀ a ∈ all b q, sector b.hall.lane a = .disk →
    ∀ ⦃v e x x'⦄, Swoop ((member y b q a).wing v e) x x' →
      ∀ shell j, Floats y shell j v x x'

/-- The episode's terrain, including motion criteria. We'll
reuse this for exhibit guarantees as well. -/
structure Waters (y z : Brochure) : Prop extends Passage y z where
  pay : EquippedAt y y .full
  pay' : EquippedAt y z .lite
  map : y.hall.lane = .main → MapFor y y univ
  map' : z.hall.lane = .main → MapFor y z (shoals z)
  layout : y.hall.lane = .main → Gulf.Layout y y.slip.dial
  pier : y.hall.lane = .main → Gulf.Pier y z
  ferry : Ferry y y .full
  ferry' : Ferry y z .lite

namespace Waters
variable {y z : Brochure} (p : Waters y z)
include p

theorem land : Land y y (fee y) univ := p.now.land_now p.map

theorem land' : Land y z (fee y) (shoals z) := p.land_next p.map'

theorem breakwater (hl : y.hall.lane = .main) : Gulf.Breakwater y z (chord y) :=
  (p.pier hl).breakwater p.now.foam

theorem near (s j v) {x x'} (d : x' ∈ disc (fee y) x) : Floats y s j v x x' := by
  intro r hr
  refine p.land.stable trivial trivial ?_ (rank_step j) hr
  rw [disc_prod]; exact ⟨mem_disc_self,d⟩

/-- Even a primitive short movement. -/
theorem skim {x x'} (k : Gulf.Skim y (chord y) x x') (s j v) : Floats y s j v x x' := by
  intro r hr ha
  have h := marks_sub hr
  by_cases hl : y.hall.lane = .main
  · exact (p.now.afloat hl h).mpr ((p.breakwater hl).surf h k ((p.now.afloat hl h).mp ha))
  rcases fork ha with t | ⟨hj,_⟩
  · exact chord_in p.now.absorbs h (k.carry h t)
  · refine brink_in ⟨hj, ?_⟩
    obtain ⟨_,_,-,t,-⟩ := k.angle
    rw [shingle, ite_eq_right hl,disk_deep (p.now.located t)]
    refine AtLeast.of_le ((K.real_strictMono.monotone h.2).trans ?_)
    rw [map_ofNat]; norm_num

theorem wisp {x x'} (k : Wisp y.hall.ann y.slip.dial x x') (s j v) : Floats y s j v x x' := by
  refine p.skim ⟨p.now.foam.wisp k,fun h => ?_⟩ s j v
  exfalso
  have t := k.start (1/2) (by norm_num)
  rw [map_div₀,map_one,map_ofNat,abs_of_pos y.slip.lip_pos,sub_zero] at t
  change 0.9 * _ ≤ y.hall.ann.level x at h
  have d : y.slip.dial.lipDiam ≤ y.slip.dial.Hdiam := p.now.lip_le
  karith [h,(le_abs_self _).trans t,d,y.slip.H_pos]

/-- On the central ruling of a current-year pen. -/
theorem center {a} (ha : a ∈ all y .full) {j} (hj : a.rank ≤ j)
    {v e x x'} (k : Swoop ((beach y a).wing v e) x x')
    (s) : Floats y s j v x x' := by
  cases h : sector y.hall.lane a with
  | inner =>
    have b := p.now.inlet ha h y
    exact p.skim ⟨((b.tide ..).swoop k).surf,fun _ => b.strong k⟩ s j v
  | disk => exact p.ferry a ha h k s j
  | relay =>
    have ⟨l,a,t⟩ := vessel ha h y
    rw [Act.Actor.wing,beach,t] at k
    intro r hr u
    have hr' := marks_sub hr
    exact (p.now.afloat l hr').mpr ((p.breakwater l).now a
      (Int.ofNat_le.mpr hj) hr' k ((p.now.afloat l hr').mp u))

/-- Movement in the next year is compatible with this year's reach,
when tested with its *rounder* footprints. -/
theorem incoming {a} (ha : a ∈ all z .lite)
    {v e x x'} (k : Swoop ((fleet y z a).wing v e) x x')
    (j) : Floats y true j v x x' := by
  cases h : sector z.hall.lane a with
  | inner =>
    have b := p.next.inlet ha h y
    exact p.wisp (p.short_path ((b.tide ..).swoop k).surf) true j v
  | disk => exact p.ferry' a ha h k true j
  | relay =>
    have ⟨l,a,t⟩ := vessel ha h y
    rw [Act.Actor.wing,fleet,t] at k
    rw [p.hall] at l
    intro r hr u
    have hr' := marks_sub hr
    exact (p.now.afloat l hr').mpr ((p.breakwater l).next a hr' k ((p.now.afloat l hr').mp u))

variable (plan : Year.Rank → Incidence.Plan)

theorem safe : Act.SafeGuest (troupe y z plan).toGeography (move y) := by
  intro j
  exact ⟨fun r hr _ _ _ k => p.wisp k false j _ r (station_mark hr),
    fun r hr _ _ _ k => p.wisp k true j _ r (station_mark hr)⟩

theorem roll {a} (ha : a ∈ all y .full) {j} (hj : a.rank ≤ j)
    {v x x'} (k : (beach y a).roll v x' x) (s) : Floats y s j v x x' := by
  obtain ⟨_,_,_,k,d',d⟩ := (p.pay ha).ride k
  exact fun r hr t => p.near _ _ _ d' _ hr
    (p.center ha hj k s r hr (p.near s j v (mem_disc.mpr (mem_disc.mp d).sub_symm) r hr t))

theorem stable {a} (ha : a ∈ all y .full) {j} (hj : a.rank ≤ j) :
    Act.StableCore (troupe y z plan).toGeography j (beach y a).roll ∧
      Act.StableRim (troupe y z plan).toGeography j (beach y a).roll :=
  ⟨fun r hr _ _ _ k => p.roll ha hj k false r (station_mark hr),
   fun r hr _ _ _ k => p.roll ha hj k true r (station_mark hr)⟩

theorem stable_next {a} (ha : a ∈ all z .lite) (j) :
    Act.StableRim (troupe y z plan).toGeography j (fleet y z a).roll := by
  intro r hr v x' x k t
  obtain ⟨_,_,_,k,d',d⟩ := (p.pay' ha).ride k
  have hm := station_mark hr
  exact p.near true j v d' r hm
    (p.incoming ha k j r hm (p.near true j v (mem_disc.mpr (mem_disc.mp d).sub_symm) r hm t))

end Waters

/-! ## Tapers

Two uses of the scan region: positive level (even ahead, the shoal
test); also at the relay layers we use the stronger scanner for
current lit points to ensure they are always on display.
-/

section Taper

omit [Request] [Design] [Forecast] [Zoom] [Widget] [Block] [Press] [T.Disk.Engine]
    [Head] [Pen.Press] [Loom] in
private theorem pred_steps (j : Year.Rank) : (j.val : ℤ) - 1 ∈ steps :=
  ⟨by omega,(sub_le_self _ (by decide)).trans (rank_step j).2⟩

/-- If the taper is high enough in the annulus, we have reached the
center from an earlier pen. -/
private theorem Staged.taper {b : Brochure} (h : Staged b)
    (y : Brochure) (q : Survey) (hq : q.mild → q.crop = .lite)
    (outer : b.hall.lane = .main → Gulf.Plan b ∧ Gulf.Clean b q.crop)
    {a} (ha : a ∈ all b q) (k : sector b.hall.lane a ≠ .disk) (v e u) :
    let w := (member y b q a).wing v e
    let x := w.chart.pos u
    0 < w.chart.light u → 0 < w.shine u.1 → 0 < w.canvas u → w.canvas u ≤ 0.94 →
      0 < b.hall.level x → (q.crop = .lite → Gulf.Shoal b x) →
        Across b false (a.rank.val - 1) 10 v x := by
  cases t : sector b.hall.lane a with
  | disk => exact (k t).elim
  | relay =>
    have ⟨l,m,r⟩ := vessel ha t y
    rw [Act.Actor.wing,r]
    intro _ _ f s c g _ sh
    exact (h.afloat l top_level).mpr (((outer l).1.land h.foam).salvage (by have := m.2; omega)
      top_level ((outer l).2 m v e u f s c g sh))
  | inner =>
    intro w x f s _ g l sh
    have i := h.inlet ha t y
    have d : Tide _ _ _ _ _ w := i.tide v e
    have ap : b.slip.dial.Admit b.hall.ann (row a).rung x :=
      (d.lamp ⟨u,f,rfl⟩).admit
    have r := d.taper f s (g.trans_lt (by norm_num)).ne
    have hl : 0 < (row a).tier := by
      apply lt_of_le_of_ne (Row.tier_range _).1
      intro nr
      have n : b.hall.level x ≤ -0.09 * (row a).diam b.slip.dial := r.1 nr.symm
      karith [n,l,b.slip.diam_pos (row a)]
    have small : b.hall.level x ≤ 0.99 * b.slip.dial.Ldiam := by
      have bnd : b.hall.level x ≤ _ := r.2 hl
      unfold shoal at bnd
      split at bnd
      next h =>
        have wide : 0.1e-6 * b.slip.dial.W ≤ b.hall.level x := sh (hq h.2)
        karith [bnd,wide,b.slip.dial_W_pos]
      next => karith [bnd,b.slip.L_pos]
    refine chord_in h.absorbs top_level (h.foam.acquire (k := .low) (by intro h; cases h)
      ?_ top_level (le_trans ?_ l.le) small (relax ap ?_) false)
    · change 0 ≤ _; have := i.tier; omega
    · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) b.slip.L_pos.le
    · revert hl
      cases row a <;> norm_num [Row.tier,Row.rung]

abbrev wideScan (y : Brochure) := {x | y.hall.Scan y.slip.X 0.006 x}

abbrev scanTest (y : Brochure) := {x | y.hall.Scan y.slip.X (K.real 0.03) x}

omit [Block] [Press] [T.Disk.Engine] [Head] [Pen.Press] [Loom] in
theorem Staged.near_scan {y : Brochure} (h : Staged y)
    {x x'} (hs : x ∈ scanTest y) (hd : x' ∈ disc (fee y) x) : x' ∈ wideScan y := by
  have t : _ := (show y.hall.Scan _ _ _ from hs)
  rw [Act.map_ofScientific] at t
  exact h.scan_near t hd

private theorem Staged.clean {y b : Brochure} (h : Staged b)
    (h₀ : Staged y) (hh : b.hall = y.hall)
    (q : Survey) (hq : q.mild → q.crop = .lite)
    (outer : b.hall.lane = .main → Gulf.Plan b ∧ Gulf.Clean b q.crop)
    (pay : EquippedAt y b q)
    {U} (land : Land y b (fee y) U)
    (reg : wideScan y ⊆ U)
    (sh : q.crop = .lite → U ⊆ shoals b)
    {a} (ha : a ∈ all b q) (k : sector b.hall.lane a ≠ .disk)
    {r} (hr : r ≤ 10) :
    (member y b q a).Clean
      (fun v => scanTest y \ {x | Across b false (a.rank.val - 1) r v x}) := by
  intro v e _ u l t
  obtain ⟨f,d⟩ := (pay ha).center l
  have src := h₀.near_scan t.1 (mem_disc.mpr (mem_disc.mp d).sub_symm)
  have pos := (h₀.margin.front_pos (θ := 0.006) (by norm_num)).trans_le src.1
  rw [← hh] at pos
  by_contra! low
  have thru := h.taper y q hq outer ha k v e u f (lt_of_lt_of_le (by norm_num) l.shine)
    (lt_of_lt_of_le (by norm_num) l.canvas) (low.le.trans (by norm_num)) pos
    (fun h => sh h (reg src))
  refine t.2 (AtLeast.weaken
    (land.stable (reg src) (reg (h₀.near_scan t.1 mem_disc_self)) ?_
      (pred_steps _) ⟨by norm_num,le_rfl⟩ thru) hr)
  rw [disc_prod]
  exact ⟨mem_disc_self,d⟩

end Taper

namespace Waters
variable {y z : Brochure} (p : Waters y z)
include p

theorem clean {a} (ha : a ∈ all y .full)
    (k : sector y.hall.lane a ≠ .disk) (plan) :
    (beach y a).Clean ((troupe y z plan).test a.rank) :=
  p.now.clean p.now rfl .full (fun h => by cases h)
    (fun l => ⟨(p.map l).plan,(p.pier l).clean⟩)
    p.pay p.land (subset_univ _) (by intro h; cases h) ha k
    (by norm_num : (0.96 : ℝ) ≤ 10)

theorem clean_next {a} (ha : a ∈ all z .lite)
    (k : sector z.hall.lane a ≠ .disk) (plan) :
    (fleet y z a).Clean ((troupe y z plan).testAhead a.rank) :=
  p.next.clean p.now p.hall .lite (fun _ => rfl)
    (fun l => ⟨(p.map' l).plan,(p.pier (p.hall ▸ l)).clean_next⟩)
    p.pay' p.land' (fun _ => p.shoal) (fun _ => Subset.rfl) ha k
    (by norm_num : (0.99 : ℝ) ≤ 10)

end Waters

/-! ## Where reach and lamps can occur -/

structure Sandy (y : Brochure) (x : K4) : Prop where
  level : |y.hall.level x| ≤ 2 * y.slip.dial.Hdiam
  admit : y.slip.dial.Admit y.hall.ann 100 x

omit [Widget] [Block] [Press] [T.Disk.Engine] [Head] [Pen.Press] [Loom] in
private theorem sandy {y : Brochure} (s : y.slip.Sequence) {x} (k l : Row)
    (lo : -l.diam y.slip.dial ≤ y.hall.level x)
    (hi : y.hall.level x ≤ 1.001 * k.diam y.slip.dial)
    (a : y.slip.dial.Admit y.hall.ann k.rung x) :
    Sandy y x :=
  ⟨abs_le.mpr ⟨by karith [lo,(s.diam_bounds l).2,y.slip.H_pos],
   by karith [hi,(s.diam_bounds k).2,y.slip.H_pos]⟩,
   relax a (by cases k <;> norm_num [Row.rung])⟩

omit [Block] [Press] [T.Disk.Engine] [Head] [Pen.Press] [Loom] in
theorem Staged.on_beach {y : Brochure} (h : Staged y)
    {r shell j x} (hr : r ∈ levels) (ha : chordTest y shell j r x) :
    Sandy y x := by
  obtain ⟨k,t⟩ := h.foam.split hr ha
  refine sandy h.seq k .low ?_ t.upper t.admit
  exact le_trans (show -y.slip.dial.Ldiam ≤ _ by karith [y.slip.L_pos]) t.lower

namespace Waters
variable {y z : Brochure} (p : Waters y z)
include p

theorem inner_sandy {a} (ha : a ∈ all y .full) (k : sector y.hall.lane a = .inner)
    {v e x} (t : Lamp ((beach y a).wing v e) x) :
    Sandy y x := by
  have l := ((p.now.inlet ha k y).tide v e).lamp t
  refine sandy p.now.seq _ (row a) ?_ l.upper l.admit
  refine le_trans ?_ l.lower
  karith [y.slip.diam_pos (row a)]

theorem site {a} (ha : a ∈ all y .full) (k : sector y.hall.lane a = .relay)
    {v x} (t : Gulf.Flare ((beach y a).stave v) x) :
    Gulf.Sites y a.rank.val x y.slip.dial := by
  obtain ⟨l,r,s⟩ := vessel ha k y
  rw [beach,s] at t
  exact p.layout l r t

/-- Lit poses (even with their offsets) stay in the display region. -/
theorem display {a} (ha : a ∈ all y .full) (k : sector y.hall.lane a ≠ .disk) :
    (beach y a).Display (fun _ => exhibit y) := by
  intro v e u b h
  obtain ⟨l,d⟩ := (p.pay ha).center h
  cases i : sector y.hall.lane a with
  | inner =>
    have s := p.inner_sandy ha i (v := v) (e := e) ⟨b,l,rfl⟩
    right
    apply abs_le.mpr
    constructor <;> karith [abs_le.mp s.level, abs_le.mp (p.now.level_gap d),
      p.now.lip_le, y.slip.H_pos]
  | relay =>
    have s := p.site ha i (v := v) (.inr ⟨e,b,l,rfl⟩)
    left
    exact p.now.scan_near (p.now.scans s.lower s.floor) d
  | disk => exact (k i).elim

end Waters

/-! ## Calm reservations

Use the negative levels of the footprint scores as well.
In particular this lets us ensure the transport-incidence plan
will not pass through our reservations, even thickened for the
movement tolerance.
-/

/-- The promised reserve. False reach, and even lamps out (with
a flag test for relay masts). -/
def refuge (y : Brochure) (v : K) : Set K4 :=
  { x | ¬ Across y false 31 (-7) v x ∧
    ∀ a ∈ all y .full,
      (¬ ∃ e, Lamp ((y.stave .full a v).wing e) x) ∧
      (sector y.hall.lane a = .relay → ¬ 0 < (y.stave .full a v).sail.flag x) }

namespace Waters
variable {y z : Brochure} (p : Waters y z)
include p

omit [Request] [Design] [Forecast] [Zoom] [Widget] [Block] [Press] [T.Disk.Engine]
    [Head] [Pen.Press] [Loom] p in
private theorem calmMark : (-7 : ℝ) ∈ marks :=
  ⟨by norm_num,by norm_num⟩

/-- Calm from outer-actor tests only when off the chords. -/
theorem refuge_of {v x} (hs : ¬ Sandy y x)
    (hn : ¬ AtLeast (shingle y 31 v x) (-7))
    (relay : ∀ a ∈ all y .full, sector y.hall.lane a = .relay →
      ¬ Gulf.Flare (y.stave .full a v) x)
    (disk : ∀ a ∈ all y .full, sector y.hall.lane a = .disk →
      ¬ ∃ e, Lamp ((y.stave .full a v).wing e) x) :
    x ∈ refuge y v := by
  constructor
  · intro h
    rcases fork h with a|a
    · exact hs (p.now.on_beach (marks_sub calmMark) a)
    exact hn a.2
  · intro a ha
    refine ⟨?_,fun k t => relay a ha k (.inl t)⟩
    rintro ⟨e,t⟩
    cases k : sector y.hall.lane a with
    | inner => exact hs (p.inner_sandy ha k (v := v) (e := e) t)
    | relay => exact relay a ha k (.inr ⟨e,t⟩)
    | disk => exact disk a ha k ⟨e,t⟩

private theorem idle (hl : y.hall.lane = .main) {v x} (hs : ¬ Sandy y x)
    (off : 0.8 * y.slip.dial.a ≤ y.hall.level x → ¬ y.hall.floor x ≤ 0) :
    x ∈ refuge y v := by
  refine p.refuge_of hs ?_ ?_ (fun _ _ k => ((sector_disk.mp k).2 hl).elim)
  · rw [shingle,ite_eq_left hl]
    intro t
    have ⟨m,f⟩ := (p.map hl).plan.site (AtLeast.weaken t (by norm_num))
    exact off m f
  · intro a ha k t
    have d := p.site ha k (v := v) t
    exact off d.lower d.floor

/-- Check the promised reservation zones. Only a loose position
test for disk lamps needed here. -/
theorem quietZones
    (disk : ∀ a ∈ all y .full, sector y.hall.lane a = .disk → ∀ {v e x},
      Lamp ((y.stave .full a v).wing e) x → 0 < y.hall.level x) :
    QuietZones y z (refuge y) where
  outer v x hx := by
    have far : ¬ Hall.radius x ≤ 4 := not_le.mpr (lt_of_lt_of_le (by norm_num) hx)
    have hs : ¬ Sandy y x := fun t => far (p.now.radius_admit t.admit)
    by_cases l : y.hall.lane = .main
    · refine p.idle l hs (fun h f => far ?_)
      exact (p.now.margin.scan_radius ⟨by norm_num,by norm_num⟩ (p.now.scans h f)).2.le
    · refine p.refuge_of hs ?_ (fun _ _ k => (l (sector_relay.mp k).2).elim) ?_
      · rw [shingle,ite_eq_right l,disk_far hx]
        exact neg_twenty (by norm_num)
      · rintro a ha k ⟨_,t⟩
        exact far (p.now.margin.disk l _ (disk a ha k t)).2.le
  renewal l v x hx :=
    p.idle l (fun t => hx.2.2 (p.expand t.admit))
      (fun h => by exfalso; karith [hx.2.1,p.shrinks,h,z.slip.H_pos])
  no_relay l v x hx := by
    refine p.refuge_of (fun s => ?_) ?_
      (fun a ha k => hx.2.2 a ha (sector_relay.mp k).1)
      (fun _ _ k => ((sector_disk.mp k).2 l).elim)
    · karith [s.level,hx.1,y.slip.H_pos]
    · rw [shingle,ite_eq_left l]
      refine AtLeast.not_of_lt ?_ (show (-7.5 : ℝ) < -7 by norm_num)
      rw [map_neg,Act.map_ofScientific]
      exact hx.2.1

/-- Calm actually holds there if even the transport plan operates
within reach at the slack level. -/
theorem quiet {plan : Year.Rank → Incidence.Plan}
    (route : ∀ j v, ∀ a ∈ Plate.band, a ∈ (plan j).route v →
      Across y false 31 (-7) v a.1) {v x}
    (hx : x ∈ refuge y v) :
    (troupe y z plan).Quiet v x := by
  have low (a) (ha : a ∈ all y .full) :=
    (p.pay ha).rested (v := v) (hx.2 a ha).1 (fun t => (hx.2 a ha).2 (nonblank y v t))
  refine ⟨fun k => hx.1 (AtLeast.weaken k (show (-7 : ℝ) ≤ 0.05 by norm_num)),
    fun a ha => (low a ha).1,fun a ha => (low a ha).2, ?_⟩
  intro j a ha d k
  refine hx.1 (p.land.stable trivial trivial ?_
    ⟨by decide,le_rfl⟩ calmMark (route j v a ha k))
  rw [disc_prod]
  exact ⟨mem_disc_self,disc_anti
    (le_mul_of_one_le_left y.slip.year.B0_pos.le (by norm_num))
    (mem_disc.mpr (mem_disc.mp d).sub_symm)⟩

end Waters

/-! ## Giving the verdict -/

/-- Check-off list: angular/incidence plan, plus the specifically disk
uses for the clean and display checks. -/
structure Steering (y z : Brochure) (plan : Year.Rank → Incidence.Plan) : Prop where
  wind (j) : (troupe y z plan).Wind j
  focused : ∀ a ∈ all y .full, (beach y a).Focused y.nom
  clear : ∀ a ∈ all y .full, ∀ {v t},
    Act.Query (troupe y z plan).toGeography a.rank v t →
    (beach y a).ClearAt v (Plate.shell ((troupe y z plan).energy v) t)
  route : ∀ j v, ∀ a ∈ Plate.band, a ∈ (plan j).route v →
    Across y false 31 (-7) v a.1
  disk : ∀ a ∈ all y .full, sector y.hall.lane a = .disk →
    (beach y a).Clean ((troupe y z plan).test a.rank) ∧
      (beach y a).Display (fun _ => exhibit y)
  diskNext : ∀ a ∈ all z .lite, sector z.hall.lane a = .disk →
    (fleet y z a).Clean ((troupe y z plan).testAhead a.rank)

namespace Waters
variable {y z : Brochure} (p : Waters y z)
include p

theorem pledge {plan} (d : Steering y z plan)
    (cover : (troupe y z plan).Open) :
    Pledge y z plan where
  coverage := cover
  safe := p.safe plan
  display := by
    intro a ha
    by_cases k : sector y.hall.lane a = .disk
    · exact (d.disk a ha k).2
    · exact p.display ha k
  verdict := by
    have large : fee y ≤ 1000 * fee y :=
      le_mul_of_one_le_left y.slip.year.B0_pos.le (by norm_num)
    have levels : Icc (0.982 : ℝ) 0.99 ⊆ marks :=
      Icc_subset_Icc (by norm_num) (by norm_num)
    refine ⟨?_,?_,p.land.mantle large z plan,d.wind, ?_, ?_⟩
    · exact p.land.terrain (Icc_subset_Icc (by norm_num) (by norm_num)) large false
    · have reg : scanTest y ⊆ shoals z :=
        fun _ hx => p.shoal (p.now.near_scan hx mem_disc_self)
      have h := p.land'.terrain levels large false
      exact ⟨h.lifts,h.period,h.empty,h.mono,fun r l x t => h.stable r l (reg x) (reg t)⟩
    · intro a ha
      refine ⟨fun _ k => (p.stable plan ha k).1,
        fun _ k => (p.stable plan ha k).2,?_,d.focused a ha,d.clear a ha⟩
      by_cases k : sector y.hall.lane a = .disk
      · exact (d.disk a ha k).1
      · exact p.clean ha k plan
    · intro a ha
      refine ⟨p.stable_next plan ha, ?_⟩
      by_cases k : sector z.hall.lane a = .disk
      · exact d.diskNext a ha k
      · exact p.clean_next ha k plan

/-- The spatial and steering checks, coverage, and an oscillation
coordinate give the full activation geometry license. -/
theorem cape {plan} (d : Steering y z plan)
    (disk : ∀ a ∈ all y .full, sector y.hall.lane a = .disk → ∀ {v e x},
      Lamp ((y.stave .full a v).wing e) x → 0 < y.hall.level x)
    (cover : (troupe y z plan).Open)
    (group : (lattice y).Good (mapWidth y))
    (wrap : ∃ ψ, Wraps y ψ) :
    Cape y z (refuge y) where
  toQuietZones := p.quietZones disk
  group := group
  wrap := wrap
  plan := ⟨plan,p.pledge d cover,fun _ _ => p.quiet d.route⟩
  adit _ _ := p.now.adit fun l => (p.map l).plan
  waiver := by
    rw [← p.hall]
    exact fun l v _ hx hu ha => p.next.waive l hx hu ha v

end Waters

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Tracks

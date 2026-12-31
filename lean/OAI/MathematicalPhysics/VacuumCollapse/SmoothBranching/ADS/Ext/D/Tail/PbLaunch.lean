module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era.PbActive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PbEntry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud.PbGlide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud.PbMesh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportItinerary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The deep-extension ledger

Preserving special regularity on the way to an annual renewal. In
three parts:

* pocket envelope of this procedure;
* activation, including inheritance, for doing effective solves;
* probing wake geometry for this application, and the resulting
  criterion (`Surveyed`).
-/

/-!
# Pocket envelope of the deep extension

There is a family of courts of interest, with common widths. Their
boundaries follow depth, up to relative-infinitesimal changes. Key
ones are

* the solve zone `J`,
* the broad `court` (also used in the initialization year; here we can
  ask for widths throughout this court),
* `courtTail`, for a stronger fresh-term condition when we are reusing
  a ledger.

Here we validate the envelope over such courts. In particular the
annular regularity budget chosen by calibration works: we have room
even on the broad court, where depth prices can be particularly low.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Doors XPay

section
namespace Wax.Era

open ZoomCalc Silo Rotate

variable [Request] [Design] [Forecast] [Zoom] (e : Era)

/-- Full width court. -/
abbrev court := Scope.strip e.ann e.baseline (2.5 * e.DL)

/-- Tail completing J to the court. -/
abbrev courtTail := Scope.strip e.ann e.ledge (2.5 * e.DL)

/-- For the warm exit calculation; inside four times u. -/
abbrev loggia := Scope.strip e.ann e.baseline (3.5 * e.u)

/-- Court of trial width. -/
def trial := if e.pb then e.court else e.J

/-- Common width budget. -/
def cloud (Z : Set K4) : Cloud := ⟨e.ann, Z, e.tz, e.rx, e.ry, e.mv⟩

/-- Any width court. -/
structure Court (Z : Set K4) : Prop where
  ready : e.Calibrated
  sub : Z ⊆ e.court
  saturated {x y} : x ∈ Z → Fuzzy (e.level x) (e.level y) → Fuzzy (e.level y) (e.level x) → y ∈ Z

theorem tz_min (d) : 0.669 * d ≤ e.tz d := by
  unfold tz; split; exacts [le_max_left .., le_rfl]

theorem rx_min (d) : 1.08 * d ≤ e.rx d := by
  unfold rx; split; exacts [le_max_left .., le_rfl]

theorem ry_min (d) : 0.675 * d ≤ e.ry d := le_max_left ..

theorem pb_tz (k : e.pb = true) (d) : 0.52*d + 0.795*e.y.x ≤ e.tz d :=
  le_max_right _ _ |>.trans_eq (ite_eq_left k).symm

theorem pb_rx (k : e.pb = true) (d) : d + 0.795*e.y.x ≤ e.rx d :=
  le_max_right _ _ |>.trans_eq (ite_eq_left k).symm

theorem pb_ry (k : e.pb = true) (d) : 0.53*d + 0.795*e.y.x ≤ e.ry d := by
  rw [ry, ite_eq_left k]
  exact le_max_right ..

variable {e} {x p : K4} {d : ℝ} {Z : Set K4} {g : K → Cloth K}

theorem in_court : x ∈ e.court ↔
    Fuzzy (0.103e-6*e.W) (e.level x) ∧ Fuzzy (e.level x) (2.5 * e.DL) := Iff.rfl

theorem in_courtTail : x ∈ e.courtTail ↔
    Fuzzy (2.5*e.u) (e.level x) ∧ Fuzzy (e.level x) (2.5 * e.DL) := Iff.rfl

theorem in_loggia : x ∈ e.loggia ↔
    Fuzzy (0.103e-6*e.W) (e.level x) ∧ Fuzzy (e.level x) (3.5 * e.u) := Iff.rfl

theorem clad : (e.cloud Z).Clad g ↔ e.Warm Z g :=
  ⟨fun h => ⟨h.axial, h.wx⟩, fun h => ⟨h.axial, h.wx⟩⟩

namespace Calibrated

variable (h : e.Calibrated)

include h

private theorem courtroom {l r} (sub : Scope.strip e.ann l r ⊆ e.court) :
    e.Court (Scope.strip e.ann l r) :=
  ⟨h, sub, fun hx i j => ⟨hx.1.trans i, j.trans hx.2⟩⟩

theorem full_court : e.Court e.court := h.courtroom (.refl _)

theorem tail_court : e.Court e.courtTail :=
  h.courtroom (fun _ hx => in_court.mpr (by doors [h.lengths, in_courtTail.mp hx]))

theorem loggia_court : e.Court e.loggia :=
  h.courtroom (fun _ hx => in_court.mpr (by doors [h.lengths, in_loggia.mp hx]))

theorem J_loggia : e.J ⊆ e.loggia :=
  fun _ hx => in_loggia.mpr (by doors [h.lengths, in_J.mp hx])

theorem J_court : e.Court e.J :=
  h.courtroom (h.J_loggia.trans h.loggia_court.sub)

theorem trial_court : e.Court e.trial := by
  unfold trial; split
  exacts [h.full_court, h.J_court]

theorem J_trial : e.J ⊆ e.trial := by
  unfold trial; split
  exacts [h.J_court.sub, .refl _]

theorem court_cover : e.court = e.J ∪ e.courtTail := by
  refine Set.Subset.antisymm ?_ (Set.union_subset h.J_court.sub h.tail_court.sub)
  intro x hx
  rcases le_total (e.level x) e.ledge with l | r
  · exact .inl ⟨hx.1, Fuzzy.of_le l⟩
  · exact .inr ⟨Fuzzy.of_le r, hx.2⟩

theorem trial_win (hx : x ∈ e.trial) : x ∈ e.win (0.04e-6*e.W) e.ceiling := by
  unfold trial at hx
  unfold ceiling
  split at hx
  · rw [ite_eq_left ‹_›]
    doors [h.lengths, in_court.mp hx]
  · rw [ite_eq_right ‹_›]
    doors [h.lengths, in_J.mp hx]

theorem turn_level (a : Sky) (x) : e.level (a.turn.pos x) = e.level x := by
  have : a.turn.pos x = AxK.shiftT (a 0) (AxK.rot (a 1) x) := by
    rw [Sky.turn, Iso.pos_az]
    funext i; fin_cases i <;> rfl
  rw [this, h.time, h.rot]

theorem reserve : 1000000000 * e.basefee ≤ e.dL := by
  unfold dL basefee
  split <;> xpay e.y.pos [h.ycut.page]

end Calibrated

namespace Court

variable (h : e.Court Z)
include h

theorem view (hx : x ∈ Z) :
    Fuzzy (1.0e-9 * e.W) (e.level x) ∧ Fuzzy (e.level x) (5 * e.DL) ∧
    0 < e.level x ∧ e.level x ≤ 2.6 * e.DL := by
  doors [h.ready.lengths, in_court.mp (h.sub hx)]

theorem center (hp : (e.cloud Z).sees p d) : e.Center p d := by
  obtain ⟨lo,hi,_⟩ := h.view hp.2.1
  change Fuzzy _ (e.level (e.ann.pocketChart p)) at lo
  change Fuzzy (e.level (e.ann.pocketChart p)) _ at hi
  rw [h.ready.chart hp.1] at lo hi
  exact ⟨h.ready, lo, hi, hp.2.2⟩

-- The center lemmas only use the change in depth. Freeze the other
-- coordinates to apply them on the entire stool row family.

private theorem zone (hp : (e.cloud Z).sees p d)
    (q) (hq : High (e.rx d) (q 2 - p 2)) :
    e.ann.pocketChart q ∈ Z := by
  let r : K4 := ![p 0, p 1, q 2, p 3]
  have box : r ∈ box (e.widths d) p := by
    intro i
    fin_cases i
    exacts [mem_disc_self, mem_disc_self, hq, mem_disc_self]
  have band : q ∈ e.ann.pocketBand := ((h.center hp).move box).band
  apply h.saturated (x := e.ann.pocketChart p) hp.2.1
  all_goals rw [h.ready.chart hp.1, h.ready.chart band]
  exacts [((h.center hp).slide box).1, ((h.center hp).slide box).2]

theorem valid : (e.cloud Z).Valid e.basefee where
  reg := h.ready.regular
  depth x hx := by
    obtain ⟨_,_,lo,hi⟩ := h.view hx
    exact ⟨lo, hi.trans ((show 2.6 * e.DL ≤ 10 * e.DL by doors [e.DL_pos]).trans
      h.ready.ann_scale.2.1)⟩
  turned x hx a := h.saturated hx (by rw [h.ready.turn_level]; exact .refl _)
    (by rw [h.ready.turn_level]; exact .refl _)
  fee p d hp := by
    dsimp only [cloud]
    have c := h.center hp
    have P := c.depth_pos
    refine ⟨by linarith only [h.ready.reserve, e.base_pos, c.dL],
      by linarith only [h.ready.reserve, e.base_pos, c.dL, e.tz_min d],
      ?_, ?_, e.le_rx P.le, ?_⟩
    · rw [← le_sub_iff_add_le, tz]
      have l : 0.669 * d ≤ e.ry d - 0.004*d := by linarith only [P, e.ry_min d]
      split
      · exact max_le l (by linarith only [P, e.pb_ry ‹_› d])
      · exact l
    · rw [← le_sub_iff_add_le, tz]
      have l : 0.669 * d ≤ e.rx d - 0.004*d := by linarith only [P, e.rx_min d]
      split
      · exact max_le l (by linarith only [P, e.pb_rx ‹_› d])
      · exact l
    · have l : 1.08 * d ≤ e.ry d + 0.48*d := by linarith only [P, e.ry_min d]
      unfold rx
      split
      · exact max_le l (by linarith only [P, e.pb_ry ‹_› d])
      · exact l
  mono := ⟨e.tz_mono, e.rx_mono, e.ry_mono⟩
  cap := ⟨e.rx e.dW, fun _ _ hp => e.rx_mono (h.center hp).dW⟩
  rows _ _ hp q hq := h.zone hp q hq.1

end Court

end Wax.Era
end

/-!
## Coverage by the leave voucher

In the case of exiting a station we want to reuse calculations, even
after having to work with sharp width requirements throughout the
wake. Income widths from the junction are only required over a
**shorter** zone. On this overlap they have to pay for the court
envelope. Note we need boxes including the spectator coordinate.
-/

section
namespace Wax.Era

open ZoomCalc Silo T.Glide Geo

variable [Request] [Design] [Forecast] [Zoom]

/-- Junction parameters at exit. -/
abbrev juncture (e : Era) : J.Params := ⟨e.y.oldPage, e.y.x, e.y.pos⟩

/-- Pass on leaving the junction. -/
abbrev departed (e : Era) (k) := Pass.leave e.juncture k e.u

namespace Calibrated
open scoped RealArith

variable {e : Era} {d : ℝ} (h : e.Calibrated)

include h

theorem leave_stop (k) : e.y.year.depth ≤ (e.departed k).stop := by
  have : (e.y.year.depth : ℝ) ≤ e.y.oldPage.v 241.30 := by
    change (e.y.page.v 241.25 : ℝ) ≤ _
    xpay [h.ycut.page]
  exact_mod_cast this

theorem leave_angles (k) (exit : e.pb = false) :
    (e.departed k).turn ≤ e.mv ∧ (e.departed k).angle + 2*e.basefee ≤
      e.y.x * (e.β + 0.023*e.w) := by
  dsimp only [departed, Pass.leave, juncture, basefee]
  rw [mv, exit]; simp only [Bool.false_eq_true, ↓reduceIte]
  xpay e.y.pos [h.ycut.page]

theorem leave_bill (k X) (exit : e.pb = false) (hd : e.du ≤ d) (hx : X ≤ d) (i) :
    (e.departed k).width X i + 2 * e.basefee ≤ e.widths d i := by
  let p := e.departed k
  have ht : p.turn + 2 * e.basefee ≤ e.tz e.du ∧
      p.depth + 2 * e.basefee ≤ e.rx e.du ∧
      p.tilt + 2 * e.basefee ≤ 0.08 * e.du := by
    dsimp only [p, departed, Pass.leave, juncture, basefee]
    simp only [tz, rx, du, exit, Bool.false_eq_true, ↓reduceIte]
    xpay e.y.pos [h.ycut.page]
  have time := ht.1.trans (e.tz_mono hd)
  fin_cases i
  · exact time
  · exact time
  · change max p.depth (X+p.tilt) + _ ≤ e.rx d
    rw [← max_add_add_right]
    exact max_le (ht.2.1.trans (e.rx_mono hd)) (by linarith only [hx, hd, e.rx_min d, ht.2.2])
  · change p.angle + _ ≤ e.ry d
    rw [ry, exit, ite_eq_right (by decide)]
    exact (h.leave_angles k exit).2.trans (le_max_right ..)

omit h [Request] [Design] [Forecast] in
private theorem pocket_move {b : Ann K} {v} (reg : b.Regular v)
    {p q : K4} {r} {i} (hs : High (r + 2*v) (q i - p i)) :
    High r (b.pocket q i - b.pocket p i) := by
  have scale := hs.mul_price (Spring.unit reg).val
  have angle : High r ((q i - p i) / b.a) :=
    (hs.div (low reg.a)).mono (by rarith [reg.width])
  dsimp only [Ann.pocket, Ann.atDepth]
  fin_cases i <;> simp only [Fin.reduceFinMk, Matrix.cons_val]
  · rw [← sub_mul, ← sub_mul]
    exact (scale.mul_price (Spring.red reg).price).mono (by rarith)
  · rw [← sub_div, ← sub_mul]
    exact (scale.div Spring.three.low).mono (by rarith)
  · rw [add_sub_add_left_eq_sub, ← sub_div]
    exact angle
  · rw [← sub_div]
    exact angle

variable [ArcTheory]

theorem leave_line {k} (exit : e.pb = false) (hk : 0 ≤ k) {f}
    (l : (e.departed k).Line e.ann k f) :
    (e.cloud e.loggia).Cool f := by
  let c := e.cloud e.loggia
  have v := h.loggia_court.valid
  have depth (p : K4) : e.ann.x (e.ann.pocket p 2) = p 2 :=
    e.ann.x_atDepth h.regular.a.pos.ne' _
  have top {p d} (hp : c.sees p d) : Fuzzy (p 2) (3.5*e.u) := by
    rw [← h.chart hp.1]; exact hp.2.1.2
  have zone {p d} (hp : c.sees p d) :
      e.ann.x (e.ann.pocket p 2) ∈ (e.departed k).zone := by
    rw [depth]
    exact ⟨(mul_nonpos_of_nonpos_of_nonneg (by norm_num) hk).trans
      (h.loggia_court.center hp).pos.le, by doors [top hp, h.lengths]⟩
  constructor
  · intro x hx a b t s
    obtain ⟨p,d,hp,rfl⟩ := v.pose hx
    have ax := (l _ (zone hp)).1 b (a-b)
      ⟨sub_eq_zero.mpr t, sub_eq_zero.mpr s⟩
    rw [add_sub_cancel] at ax
    exact ax
  · intro p d hp t z y g hg mg
    have ctr := h.loggia_court.center hp
    obtain ⟨X, hx⟩ := exists_exact (ctr.pos.trans_le (le_max_left _ k)).ne'
    have le : X ≤ d := (hx.price.of_le ctr.pos.le (le_max_left ..)).le ctr.exact.low
    have ge := ctr.du (by doors [top hp, h.lengths])
    have sky : Arc (fun i => ![t,z,(g i).1]) := by
      intro j; fin_cases j; exacts [.const _, .const _, hg.1]
    have inside := v.local_box hp (r := 2*e.basefee) (by linarith only [e.base_pos])
    have arc := (Spring.pocket h.regular).hol p trivial hg.2
      (fun _ hi => inside (mg hi).2)
    apply (l _ (zone hp)).2 X (by rw [depth]; exact hx) ![t,z,y] (Arc.pair sky arc)
    intro i hi
    constructor
    · apply high_pi_iff.mpr
      intro j; fin_cases j
      exacts [mem_disc_self, mem_disc_self, disc_anti (h.leave_angles k exit).1 (mg hi).1]
    · intro j
      exact pocket_move h.regular (((mg hi).2 j).mono (h.leave_bill k X exit ge le j))

end Calibrated
end Wax.Era
end

/-!
## Core masks and guest coefficients

Paying with the **short** width condition, we can mark out a strip
keeping all new geometry (lips and guest) and vanishing in the tail.
So we're free to use this to inject ambient coefficients into the
ledger at no cost. We'll also verify the width claim for guest
coefficients.
-/

section
namespace Wax.Era

open ZoomCalc Silo

variable [Request] [Design] [Forecast] [Zoom]

/-- A mask retaining new geometry. -/
def shade (e : Era) (x) := 1 - e.ramp (100 * e.a) (1000 * e.a) x

abbrev youngIssue (e : Era) : G.Issue := ⟨e.y, e.hall, e.print.hall, e.print.year⟩

variable {e : Era} {Z : Set K4} {x : K4}

namespace Calibrated

variable (h : e.Calibrated)
include h

private theorem shade_run : e.Run (100 * e.a) (1000 * e.a) :=
  ⟨h, by doors [h.lengths], by doors [h.lengths], by doors [h.lengths]⟩

theorem shade_eq_one (hx : |e.level x| ≤ 100 * e.a) : e.shade x = 1 := by
  rw [shade, h.shade_run.zero ((le_abs_self _).trans hx), sub_zero]

theorem tail_high (hx : x ∈ e.courtTail) :
    1.9 * e.u ≤ e.level x ∧ 1000 * e.a ≤ e.level x := by
  doors [in_courtTail.mp hx, h.lengths]

theorem shade_eq_zero (hx : x ∈ e.courtTail) : e.shade x = 0 := by
  rw [shade, h.shade_run.one (h.tail_high hx).2, sub_self]

theorem shade_width [Silo.Warden.RepairTheory] :
    UniformZ e.rwth (fun z : Sky × K4 => (e.shade z.2 : KC)) :=
  ((UniformZ.const 1).sub' h.shade_run.width).ofK.pre_snd

theorem nearby (hx : x ∈ e.youngIssue.area) :
    |e.level x| ≤ 5 * e.W := by
  rw [h.W_next, show (5 : K) = 4 + K.real 1 by rw [map_one]; norm_num]
  exact hx.2 _ one_pos

theorem far (hx : x ∈ e.courtTail) : x ∉ e.youngIssue.area := by
  intro hy
  have l := (le_abs_self _).trans (h.nearby hy)
  exact not_lt_of_ge l (by doors [h.lengths, in_courtTail.mp hx])

end Calibrated

theorem Court.shade_cool [ArcTheory] [ElemTheory] (h : e.Court Z) :
    (e.cloud Z).Cool (fun z => (e.shade z.2 : KC)) where
  axial _ _ _ _ _ _ := rfl
  wx _ _ hp _ _ v _ hg mg :=
    ((Arc.const 1).sub (h.ready.shade_run.wx (h.center hp) v hg mg)).ofK

end Wax.Era
end

/-!
# Activation from sector tests

We synthesize all requirements for activating the packet calculation
from just sector tests — including geometry for moves about which a
ledger must be confident even if the *particular* call is very cheap.
In particular, this means providing for long calculations that can move
across boundaries of calculation regions.

* `Launch`: sector checks with no calculation history.
* `Transit`: what we need from the history, to inherit programs.
* As soon as we have both we can fund geometry and inputs on the
  active ledger (and if initializing, we get going with just Launch).

We first check poses of possible leading metrics.
-/

section
namespace Wax.Era

open ZoomCalc Silo T.Glide Rotate

variable [Zoom]

private theorem poses {g : K → Cloth K} (hg : Lifts (Function.uncurry g)) :
    Lifts (Function.uncurry (Passport.base g)) := by
  change Lifts (fun z : Sky × K4 => Passport.base g z.1 z.2)
  simp only [Passport.base, Breeze.base, Passport.wind, Iso.m_az]
  have hm : Lifts (fun z : Sky × K4 => Iso.azMat (z.1 1)) :=
    Iso.azMat_lifts (LiftsOn.id.fst.apply 1)
  refine LiftsOn.mul (LiftsOn.mul ?_ ?_) hm
  · exact LiftsOn.matrix fun _ _ => hm.entry _ _
  have hs : Lifts (fun z : Sky × K4 => (z.1 2, z.1.turn.pos z.2)) :=
    (LiftsOn.id.fst.apply 2).pair (Iso.pos_lifts
      (LiftsOn.id.fst.apply 0) (LiftsOn.id.fst.apply 1) LiftsOn.id.snd)
  exact hg.comp hs (fun _ _ => trivial)

private abbrev imageOf (g : K → Cloth K) (i j : Fin 4) : DSL.Ground Unit (Fin 3) :=
  fun _ z => Orbit.pose g z.1 z.2 i j

private theorem image_sub (g g' i j) :
    imageOf (g - g') i j = imageOf g i j - imageOf g' i j := by
  funext b z
  simp only [imageOf, Orbit.pose, Passport.base, Breeze.base, Pi.sub_apply, mul_sub, sub_mul,
    Matrix.map_apply, Matrix.sub_apply]
  exact KC.ofK_sub ..

variable [Request] [Design] [Forecast] {e : Era} {Z : Set K4}

theorem Court.calm (h : e.Court Z) {x} (hx : x ∈ Z) : |e.level x| ≤ 10 * e.DL := by
  obtain ⟨_,_,lo,hi⟩ := h.view hx
  rw [abs_of_pos lo]
  doors [hi,e.DL_pos]

theorem Court.nom_arc [ArcTheory] (h : e.Court Z) {p d} (hp : (e.cloud Z).sees p d)
    {u : K → K4} (hu : Arc u) (box : Set.MapsTo u delta ((e.cloud Z).booth p d)) :
    Arc (fun i => e.ann.gCart (e.ann.pocketChart (u i))) := by
  have tube := h.ready.tube (h.calm hp.2.1)
  refine h.ready.regular.cart_reg.hol _ tube (h.valid.shape.hol hp hu box) ?_
  intro i hi
  apply (Geo.Spring.chart h.ready.regular).mapsTo_disc hp.1 e.base_pos.le
  exact h.valid.local_box hp (by linarith only [e.base_pos]) (box hi)

theorem Anchor.nom_clad [ArcTheory] (h : e.Anchor) (c : e.Court Z) :
    (e.cloud Z).Clad e.nom where
  axial _ x hx z := by
    rw [h.quiet _ _ (by rw [h.rot]; exact c.calm hx), h.quiet _ _ (c.calm hx)]
    exact (h.regular.toric (h.tube (c.calm hx))).axial z
  wx _ p m z d hd u hu box := by
    have hp : (e.cloud Z).sees p d := ⟨m,z,hd⟩
    refine (c.nom_arc hp hu.2 (fun _ hi => (box hi).2)).congr fun i hi => ?_
    exact (h.quiet _ _ (c.calm (c.valid.row hp (Cloud.booth_row (box hi).2)).2.1)).symm

abbrev trialTape (e : Era) := (e.cloud e.trial).tape

variable [ArcTheory] [ElemTheory] [Press]

private theorem Anchor.nom_here (h : e.Anchor) :
    Orbit.Entry e.trialTape e.nom :=
  h.trial_court.valid.entry (h.nom_clad h.trial_court)
    (poses h.gross.width.lifts) h.healthy

private theorem Skin.here {g} (k : e.Skin g) (h : e.Calibrated) :
    Orbit.Entry e.trialTape g :=
  h.trial_court.valid.entry
    ⟨fun v x hx => k.warm.axial v x (h.trial_win hx),
     fun v p m z => k.warm.wx v p m (h.trial_win z)⟩
    (poses k.gross.width.lifts) k.healthy

end Wax.Era
end

/-! ## Sector and tape criterion -/

section
namespace Wax.Era

open ZoomCalc Silo Crown Counter Geo Geo.Echo

variable [Request] [Design] [Forecast] [Zoom] [Block] [Relay.Press] [T.Disk.Engine]
  [Geo.Widget] [Relay.Head] [E.Size] [G.Office] (e : Era)

/-- Oriented wing of a cell. -/
abbrev helm (a : Year.Cell) (j : Bool) : Sky → DSL.Ruling :=
  (e.orbit.file .now).ruling a j

/-- Sector checks. -/
structure Launch : Prop where
  firm : e.orbitFirm e.trialTape
  aura : e.orbit.terrain.Aura e.orbit.t
  earns : e.orbit.terrain.Deserves e.orbit.m e.orbit.t
  spike {f} : f ∈ e.orbit.terrain.offers → ∀ {z z'}, Orbit.Across z z' →
    ∀ x ∈ e.J, ∀ ξ, ExactPrice 0 ξ → f ((),z) (x,ξ) = f ((),z') (x,ξ)
  old {a} : a ∈ e.retained → ¬ isLip a → ∀ j (m : DSL.Move), m.Legal e.orbit.t.wide →
    (e.cloud e.court).Wish (rideOp (e.helm a j) m) ∧
    (e.cloud e.courtTail).Wish (rideOp (e.helm a j) m)
  lip {a} : a ∈ e.retained → isLip a → ∀ j (m : DSL.Move), m.Legal e.orbit.t.wide →
    (e.cloud e.trial).Wish (rideOp (e.helm a j) m)
  guest (j) (m : DSL.Move) : m.Legal e.orbit.t.wide →
    (e.cloud e.trial).Wish (rideOp (e.orbit.terrain.guest j ()) m)
  plain {a} : a ∈ e.retained → isLip a →
    ((e.orbit.file .now).stave a 0).tiled = false
  core {a} : a ∈ e.retained → isLip a →
    ∀ j z x, Stave.Bright ((e.helm a j z).chart.pad x) → x ∈ e.pocketCore
  small (j) : Migration.Small e.pocketCore (fun b v => (e.orbit.terrain.guest j b v).chart)
  wax {f} : G.Wax e.youngIssue f → e.trialTape 0 (fun _ z => f z.2)

variable {e}

omit [Geo.Widget] [Relay.Head] [E.Size] [G.Office] in
private theorem budget : 1 ≤ e.orbit.m.y.depth := by
  change 1 ≤ e.y.page.v 241.25
  exact e.y.page.pos (by decide +kernel)

-- Requirements on the actual ledger. It may already contain
-- program material; in that case we don't ask for full entry
-- from the trial tape, just for fresh terms. Trial-leading metrics
-- patch an existing entry by such terms.

private theorem Launch.activate [Press] [ArcTheory] [ElemTheory] [HullTheory]
    (h : e.Launch) (c : e.Calibrated)
    {P : Ledger}
    (bank : e.orbit.path.Bank Prod.snd e.orbit.m.y.depth P)
    (cool : ∀ {n : MI Unit} {f}, n.size ≤ e.orbit.m.y.depth → P n f →
      (e.cloud e.trial).Cool (f ()))
    (inject : ∀ {f}, e.trialTape 0 f →
      (e.pb = false → ∀ z x, x ∈ e.courtTail → f () (z,x) = 0) → P 0 f)
    (entry : Orbit.Entry P e.nom)
    (exit : e.pb = false → ∀ i j, P (tick 1) (imageOf e.g i j))
    (warmExit : e.pb = false → e.Warm (e.win e.u (3 * e.u)) e.g) :
    e.Active P := by
  have cj {n : MI Unit} {f} (hn : n.size ≤ e.orbit.m.y.depth) (hf : P n f) :
      (e.cloud e.J).Cool (f ()) :=
    (cool hn hf).sub c.J_trial
  refine ⟨⟨bank, h.aura, h.earns, ?_, h.spike, ?_⟩, entry, ?_, ?_, warmExit⟩
  · exact fun hn hf _ _ a x hx => (cj hn hf).axial x hx _ _ a.1 a.2
  · intro f wax
    exact inject (h.wax wax)
      (fun _ _ _ hx => not_ne_iff.mp fun ne => c.far hx (wax.support ne))
  · intro g k i j
    change P _ (imageOf _ i j)
    rw [image_sub]
    refine (bank.stable budget).sub ?_ (bank.raise (Nat.zero_le _) budget (entry.met i j))
    have new : e.trialTape 0 (imageOf g i j) := (k.here c).met i j
    by_cases eb : e.pb = false
    · have old := exit eb i j
      have old' : e.trialTape 0 (imageOf e.g i j) :=
        ⟨(bank.stable budget).good old, cool ((tick_size 1).trans_le budget) old⟩
      rw [← sub_add_cancel (imageOf g i j) (imageOf e.g i j)]
      refine (bank.stable budget).add (bank.raise (Nat.zero_le _) budget
        (inject ((Cloud.tape_stable c.trial_court.valid.shape _).sub new old') ?_)) old
      intro _ z x hx
      have peak : 1.9 * e.u ≤ e.level ((Passport.wind z).pos x) :=
        (c.tail_high (c.tail_court.valid.turned _ hx z)).1
      simp only [Pi.sub_apply, imageOf, Orbit.pose, Passport.base, Breeze.base]
      rw [k.thru _ _ peak, sub_self]
    · exact bank.raise (Nat.zero_le _) budget (inject new fun f => (eb f).elim)
  · intro E H calm
    exact clad.mp (Cloud.real_of_cool fun i j =>
      cj (tick_size _).le (calm.density i j))

omit [Geo.Widget] [Relay.Head] [E.Size] [G.Office] [Block] [Relay.Press] [T.Disk.Engine] in
private theorem tail_free (c : e.Calibrated) {x} (hx : x ∈ e.courtTail) :
    x ∉ e.pocketCore := by
  intro lo
  have : e.level x ≤ 60 * e.a := (le_abs_self _).trans lo
  linarith only [(c.tail_high hx).2, this, e.a_pos]

private theorem Launch.movements (h : e.Launch) (c : e.Calibrated) {E}
    (move : E ∈ e.orbit.path.move) :
    ((e.cloud e.court).Wish E ∧ (e.cloud e.courtTail).Wish E ∧
      ∃ a ∈ e.retained, ¬ isLip a ∧
        ∃ j, ∃ m : DSL.Move, m.Legal e.orbit.t.wide ∧ E = rideOp (e.helm a j) m) ∨
    ((e.cloud e.trial).Wish E ∧ (e.cloud e.courtTail).Wish E ∅) := by
  obtain ⟨color, m, leg, rfl⟩ := move
  cases color using e.orbit.plan.colorCases with
  | guest j =>
    rw [Terrain.palette_guest]
    exact .inr ⟨h.guest j m leg, c.tail_court.valid.wish_dark _
      (fun z _ hx br => tail_free c hx (h.small j () z _ br)) _⟩
  | pen i j =>
    rw [Terrain.palette_pen]
    have same : ((e.orbit.terrain.soil i).palette (i.band e.orbit.t) j).rule () =
        e.helm i.cell j := by
      change (e.orbit.file i.stand).ruling i.cell j = _
      rw [e.orbit_stand]
    rw [same]
    have hi := e.orbit_mem i
    by_cases lip : isLip i.cell
    · exact .inr ⟨h.lip hi lip j m leg, c.tail_court.valid.wish_dark _
        (fun z _ hx br => tail_free c hx (h.core hi lip j z _ br)) _⟩
    · obtain ⟨fst,snd⟩ := h.old hi lip j m leg
      exact .inl ⟨fst,snd,_,hi,lip,j,m,leg,rfl⟩

variable [ArcTheory] [ElemTheory] [Press] [DSL.ChartTheory] [HullTheory]

/-- At initialization we get activation straight from the sector tests. -/
theorem Launch.pb (h : e.Launch) (a : e.Anchor) (init : e.pb = true) :
    e.Active e.trialTape := by
  refine h.activate a.toCalibrated ?_ (fun _ hf => hf.2)
    (fun hf _ => hf) a.nom_here (by simp [init]) (by simp [init])
  refine a.trial_court.valid.bank (a.orbit_costs.clear h.aura) (fun _ he => he.elim) ?_ _
  intro E move
  rcases h.movements a.toCalibrated move with old|new
  · rw [trial, ite_eq_left init]; exact old.1
  · exact new.1

end Wax.Era
end

/-! ## Inheritance criterion -/

section
namespace Wax.Era

open ZoomCalc Silo Crown Counter Geo Geo.Echo

variable [Request] [Design] [Forecast] [Zoom] [Block] [Relay.Press] [T.Disk.Engine]
  [Geo.Widget] [Relay.Head]

/-- Interface with the preceding calculation, in the Exit setting. -/
structure Transit (e : Era) {s : Studio} (w : Wind s) (l : Ledger) : Prop where
  exit : e.pb = false
  venue_cue (i j) : (fun a x => s.venue a x i j) ∈ s.air.cue
  det_cue : (fun a x => (s.venue a x).det⁻¹) ∈ s.air.cue
  vol_cue : (fun a => Raw.vol (s.venue a)) ∈ s.air.cue
  voucher : ∃ k, 0 ≤ k ∧ (e.departed k).Voucher e.ann k still w l
  nom (z) : Orbit.pose e.nom z = s.venue (still z)
  met (z) : Orbit.pose e.g z = w.metric (still z)
  move {a} : a ∈ e.retained → ¬ isLip a → ∀ j (m : DSL.Move), m.Legal e.orbit.t.wide →
    ∃ E ∈ s.air.move, rideOp (e.helm a j) m = E ∘ still

/-- Attach fresh terms to the ledger. -/
abbrev extended (e : Era) := (e.cloud e.court).wake e.trial e.courtTail

variable {e : Era} (c : e.Calibrated)

omit [Geo.Widget] [Relay.Head] [Block] [Relay.Press] [T.Disk.Engine] in
private theorem inject_ext {l f} (h : e.trialTape 0 f)
    (dark : ∀ z x, x ∈ e.courtTail → f () (z,x) = 0) :
    e.extended l 0 f :=
  Cloud.Fresh.wake ⟨h.2,dark⟩ h.1

namespace Transit
variable {s : Studio} {w : Wind s} {l : Ledger}
variable (t : e.Transit w l)

include t c

theorem owns : l.Owns w still e.orbit.m.y.depth := by
  obtain ⟨_,_,v⟩ := t.voucher
  exact v.restrict (c.leave_stop _)

theorem save {d : MI Unit} {f} (hd : d.size ≤ e.orbit.m.y.depth) (hf : l d f) :
    e.extended l d f :=
  Hull.mem (.inl hf) (((t.owns c).sound.stable hd).good hf)

private theorem entry : Orbit.Entry (e.extended l) e.nom := by
  have hd : (0 : MI Unit).size ≤ e.orbit.m.y.depth := by simp
  have stock := (t.owns c).sound
  constructor
  · intro i j
    simp only [t.nom]
    exact t.save c hd (stock.signal (t.venue_cue ..))
  · simp only [t.nom]
    exact t.save c hd (stock.signal t.det_cue)
  · simp only [t.nom]
    exact t.save c hd (stock.signal t.vol_cue)

private theorem in_g (i j) : l (tick 1) (imageOf e.g i j) := by
  unfold imageOf
  simp only [tick_one, t.met]
  exact (t.owns c).met i j

variable [ArcTheory]

private theorem gallery {d : MI Unit} {f} (hd : d.size ≤ e.orbit.m.y.depth) (hf : l d f) :
    (e.cloud e.loggia).Cool (f ()) := by
  obtain ⟨k, hk, v⟩ := t.voucher
  exact c.leave_line t.exit hk (v.line (hd.trans (c.leave_stop k)) hf)

private theorem warm [Press] : e.Warm (e.win e.u (3 * e.u)) e.g := by
  have cool := fun i j => t.gallery c ((tick_size 1).trans_le budget) (t.in_g c i j)
  have k : (e.cloud e.loggia).Clad e.g :=
    c.loggia_court.valid.pose_iff.mpr cool
  have sub : e.win e.u (3 * e.u) ⊆ e.loggia :=
    fun _ hx => in_loggia.mpr (by doors [hx, c.lengths])
  exact ⟨fun v x hx => k.axial v x (sub hx), fun v p hp hx => k.wx v p hp (sub hx)⟩

variable [DSL.ChartTheory] [E.Size] [G.Office]

private theorem crossing (h : e.Launch) :
    (e.cloud e.court).Cross e.trial e.courtTail s.air still e.orbit.path e.orbit.m.y.depth l where
  broad := c.full_court.valid.complete
  left := c.trial_court.valid.complete
  right := c.tail_court.valid.complete
  cover := by rw [trial, ite_eq_right (by simp [t.exit])]; exact c.court_cover
  uses := (t.owns c).toBank
  width hd hf := (t.gallery c hd hf).sub (by
    rw [trial, ite_eq_right (by simp [t.exit])]; exact c.J_loggia)
  clear := c.orbit_costs.clear h.aura
  empty := rfl
  mix E he := by
    rcases h.movements c he with ⟨b,tail,a,ha,n,j,m,leg,rfl⟩|new
    · exact .inl ⟨b,tail,t.move ha n j m leg⟩
    · exact .inr new

theorem active [Press] [HullTheory] [ElemTheory] [FlowTheory] (h : e.Launch) :
    e.Active (e.extended l) :=
  have k := t.crossing c h
  h.activate c k.bank k.cool (fun hf dark => inject_ext hf (dark t.exit))
    (t.entry c) (fun _ i j => t.save c ((tick_size 1).trans_le budget) (t.in_g c i j))
    (fun _ => t.warm c)

end Transit

variable [E.Size] [G.Office]
variable [Warden.RepairTheory] [ArcTheory] [ElemTheory]

include c

/-- We can migrate the extra geometry on top of the history. -/
theorem Launch.carrier (h : e.Launch) (l) : e.Carrier (e.extended l) where
  fresh := by
    refine ⟨_, e.shade, h.firm, ?_, fun _ hx => c.shade_eq_one hx⟩
    intro f hf
    have wide := c.shade_width.mono' (show _ ≤ 1000*e.orbit.t.charge by
      rw [e.orbit_charge]; xpay e.y.pos [])
    have width := wide.mul' hf.2
    refine ⟨inject_ext ⟨fun _ => width.lifts, c.trial_court.shade_cool.mul hf.1.2⟩ ?_, width⟩
    intro _ _ hx
    rw [c.shade_eq_zero hx, KC.ofK_zero, zero_mul]
  small i lip := by
    unfold Crown.Terrain.soil
    rw [e.orbit_stand]
    exact ⟨h.plain (e.orbit_mem i) lip, fun j _ => h.core (e.orbit_mem i) lip j⟩
  guest := h.small

end Wax.Era
end

/-! ## Specializing a launch to a fixed spectator -/

section

open ZoomCalc Silo Crown Geo Geo.Echo

variable [Zoom]

private theorem Cloud.Wish.pre {c : Cloud} {E} (h : c.Wish E) (s : Sky → Sky) :
    c.Wish (E ∘ s) := by
  intro p d hp
  rcases h p d hp with ⟨_,_,z,_,l⟩|⟨_,_,_,_,z,g,j,k,_,q⟩
  · exact .inl ⟨_,_,z,_, {l with eq := fun b => l.eq (s b)}⟩
  · exact .inr ⟨_,_,_,_,z,g,j,k,_, {q with eq := fun b => q.eq (s b)}⟩

private theorem Cloud.Cool.clip {c : Cloud} {f} (h : c.Cool f) :
    c.Cool (fun z => f (still z.1,z.2)) where
  axial x hx _ _ a _ := h.axial x hx _ _ a rfl
  wx p d hp t z _ _ hu mu := by
    refine (h.wx p d hp t z 0 (Arc.pair (.const 0) hu.2)
      (fun _ hi => ⟨mem_disc_self, (mu hi).2⟩)).congr fun _ _ => ?_
    beta_reduce
    congr 2
    funext j; fin_cases j <;> rfl

private theorem mild_stay [ArcTheory] : Stave.Mild still := by
  refine .pi (fun i => ?_)
  unfold still; split
  · exact .const _
  · exact Stave.Mild.id.apply _

namespace Wax.Era

variable [Request] [Design] [Forecast] [Block] [Relay.Press] [T.Disk.Engine]
  [Geo.Widget] [Relay.Head] [E.Size] [G.Office]

abbrev pause (e : Era) := {e with ledger := fun _ => e.ledger 0}

variable {e : Era}

private theorem paused :
    e.pause.orbit.terrain = e.orbit.terrain.reindex (casePull id (fun _ => still)) := by
  rw [Terrain.reindex, Orbit.terrain, Passport.terrain]
  congr 1
  funext d
  cases d <;> rfl

theorem Launch.pause [ArcTheory] (h : e.Launch) : e.pause.Launch := by
  have p : 0 ≤ e.orbit.t.charge := e.orbitToll_valid.charge_pos.le
  constructor
  · rw [orbitFirm, paused]
    refine h.firm.pull id _ (fun _ => mild_stay) ?_
    intro f hf
    have w := mild_stay.prodLeft.pre (by positivity) hf.2
    exact ⟨⟨fun _ => w.lifts, hf.1.2.clip⟩, w⟩
  · rw [paused]
    exact h.aura.pull id _ (fun _ => mild_stay)
  · rw [paused]
    exact h.earns.pull id _ (fun _ => mild_stay) p
  · intro f hf z z' across
    rw [paused] at hf
    have a : Orbit.Across (still z) (still z') := ⟨across.1,rfl⟩
    rcases hf with ⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩
    · exact h.spike (e.orbit.terrain.offers_χ i j) a
    · exact h.spike (e.orbit.terrain.offers_recip i j) a
  · intro a ha nl j m leg
    obtain ⟨both,tail⟩ := h.old ha nl j m leg
    exact ⟨both.pre still, tail.pre still⟩
  · exact fun ha lip j m leg => (h.lip ha lip j m leg).pre still
  · exact h.guest
  · exact h.plain
  · exact fun ha lip j z => h.core ha lip j (still z)
  · exact h.small
  · exact h.wax

end Wax.Era
end

/-!
# Probing the wake geometry

We now apply the short-chord and glider tests of pocket envelopes to
the era. This includes

* buying the motion overhead (really tiny compared with even the
  smallest depth prices);
* showing the nominal metric of probes really stays solid,
  regardless of the changes in observer;
* a more expensive glider test for probing (as opposed to moving);
  we could even pay for the cap here;
* internal motion in the courts. Even though the zone of precision
  needed ultimately is shorter still (`J`, and inside this the
  critical renewal strip), in all cases we provide for some much
  larger flights.
-/

section
namespace Wax.Era

open ZoomCalc Silo Silo.Passport Geo Geo.Echo

variable [Request] [Design] [Forecast] [Zoom] (e : Era)

/-- Probes in addition to the default isotropic weather. -/
abbrev trials := (e.cloud e.trial).rays

/-- Test weather for this year's sector geometry. -/
abbrev tests := plus e.orbitToll e.trials

abbrev pose := Passport.base e.nom

/-- Overhead for short-chord tests. -/
abbrev innerFee := e.y.x / (e.y.oldPage.v 244.85 : ℝ)

/-- Rate for the glider ride. -/
abbrev mileFee := e.orbitToll.wide + 1000*e.y.dialPrices.Δ

/-- Allowance for glider probing. -/
abbrev probeFee := 10^8 * (e.orbitToll.cap + e.y.dialPrices.Δ)

/-- Nominal lining through the standard assay zone. -/
structure Lined : Prop extends e.Calibrated where
  healthy (z x) : Healthy (e.pose z x)
  quiet (z) {x} : |e.level x| ≤ 2 * e.y.dial.Hdiam → e.pose z x = e.ann.gCart x

theorem tests_valid : e.tests.Valid :=
  (Tabs.iso_valid _).union (Cloud.rays_valid _)

variable {e}

theorem test_extra {q} (hq : q ∈ e.tests \ broad e.orbitToll) : q ∈ e.trials :=
  Or.resolve_left hq.1 hq.2

namespace Calibrated

variable (h : e.Calibrated)
include h

theorem overhead :
    e.orbitToll.wide + 2*e.orbitToll.η ≤ e.innerFee / 10 ∧
    e.innerFee ≤ 0.001*e.dL ∧
    e.y.x / (e.y.page.v 244.85 : ℝ) ≤ 0.001*e.dL ∧
    e.mileFee ≤ 0.001*e.dL := by
  dsimp only [orbitToll, Toll.wide, Toll.base, mileFee, dL, Slip.dialPrices, Dial.fees]
  split <;> xpay e.y.pos [h.ycut.page]

theorem glide_rate :
    e.mileFee ≤ e.probeFee ∧
    e.probeFee ≤ e.y.x*0.5 ∧
    e.probeFee ≤ 0.05 * (2 * (e.y.x * db e.y.oldPage)) := by
  dsimp only [mileFee, probeFee, orbitToll, Toll.wide, Toll.base, Slip.dialPrices, Dial.fees]
  xpay e.y.pos [h.ycut.page]

theorem deep_quiet : 10 * e.DL ≤ 2 * e.y.dial.Hdiam := by
  have g := e.y.ladder (.inr h.ycut.rate)
  have m := tiny e.y.scale.Ldiam e.y.scale.Hdiam.low e.y.scale.Hdiam_pos
    (by linarith only [g.W_δ, g.W_pos])
  doors [m, e.DL_pos]

end Calibrated

variable {Z : Set K4}

theorem Court.margin (c : e.Court Z) (ℓ : ℝ) {ζ} (hz : ζ ≤ 0.001*e.dL) :
    (e.cloud Z).Margin e.basefee ℓ ζ := by
  intro p d hp _
  dsimp only [cloud]
  have m := (c.center hp).dL
  constructor
  · linarith only [hz, m, c.ready.reserve, e.dL_pos, e.tz_min d]
  constructor
  · linarith only [hz, m, e.dL_pos, e.rx_min d]
  · linarith only [hz, m, e.dL_pos, e.ry_min d]

namespace Lined

variable (h : e.Lined)
include h

theorem still (c : e.Court Z) :
    (e.cloud Z).Still e.basefee e.probeFee (10*e.DL) e.pose where
  valid := c.valid
  pos := by doors [e.DL_pos]
  zone x hx := by
    change 2 * e.level x ≤ _
    linarith only [(c.view hx).2.2.2, e.DL_pos]
  quiet z _ hx := h.quiet z (hx.trans h.deep_quiet)
  fee p d hp := by
    dsimp only [cloud]
    have pos := (c.center hp).depth_pos
    by_cases b : e.pb
    · constructor
      · linarith only [pos, h.glide_rate.2.1, e.y.pos, e.pb_tz b d]
      · linarith only [h.glide_rate.2.1, e.y.pos, e.pb_rx b d]
    · have m := (c.center hp).dL
      rw [dL, ite_eq_right b] at m
      constructor <;> linarith only [pos, m, h.glide_rate.2.2, e.tz_min d, e.rx_min d]

theorem glider [Block] (c : e.Court Z)
    {w} (echo : Relay.Fly.Echoes e.hall e.y e.pose w)
    (made : ∀ a, Made (Relay.Fly.rulingOf (w a)))
    {m : DSL.Move} (leg : m.Legal e.orbitToll.wide) :
    (e.cloud Z).Wish (rideOp (Relay.Fly.rulingOf ∘ w) m) := by
  refine (h.still c).wish rfl echo made e.orbitToll_valid.wide_nonneg le_rfl
    h.glide_rate.1 ?_ leg ?_
  · intro p d hp
    change e.mileFee ≤ _
    linarith only [h.overhead.2.2.2, (c.center hp).dL, e.dL_pos]
  · intro p q close band hz
    apply c.saturated hz
    all_goals
      dsimp only [cloud]
      rw [h.chart band, h.chart close.pocket, close.level]
      exact .refl _

variable [ArcTheory]

theorem solid {q} (hq : q ∈ e.trials) :
    Tabs.Solid q.scale (fun i => e.pose (q.visit i).1 (q.visit i).2) := by
  obtain ⟨a,u,d,arc,hp,box,rfl⟩ := hq
  let g (i) := e.pose (a i) (e.ann.pocketChart (u i))
  have k := h.trial_court
  have r : Arc g := by
    refine (k.nom_arc hp arc box).congr fun i hi => ?_
    exact (h.quiet _ ((k.calm (k.valid.row hp (Cloud.booth_row (box hi))).2.1).trans
      h.deep_quiet)).symm
  have p i : Price 0 (g i).det := by
    simpa only [mul_zero] using (h.healthy (a i) (e.ann.pocketChart (u i))).price.detZ
  refine ⟨r, Tabs.arc_firm.mpr ⟨0,⟨p 0,(h.healthy _ _).det_low⟩, fun i hi => ?_⟩⟩
  rw [add_zero]
  exact r.detZ.high_sub (fun i _ => p i) hi zero_mem_delta

theorem extra {q} (hq : q ∈ e.trials) :
    ∃ a, q = Tabs.ray a ∧ Arc (fun i => (a i).2) ∧
      Cloud.Paced e.hall e.y.dial e.probeFee
        (fun i => (a i).2) (fun i => e.pose (a i).1) := by
  obtain ⟨s,u,d,arc,hp,box,rfl⟩ := hq
  have c := h.trial_court
  exact ⟨_, rfl, c.valid.shape.hol hp arc box, (h.still c).paced rfl _ arc d hp box s⟩

end Lined

/-! ## Short-chord legs

We will pack L and Lip receipts into the same kit, here called
`Rod`. We rely on two-sided support bounds and the child bound
on a leg. This is enough for the short echo test and for probe
fairness. And the internal-motion proofs here need never go back
to the actual coil.
-/

omit [Request] [Design] [Forecast] in
/-- Leg's lower endpoint requirement, from the shallow push. -/
private theorem lower {x y r z : K}
    (hx : Fuzzy r x) (lo : r ≤ z)
    (push : y ≤ z → x ≤ y) : Fuzzy r y :=
  (le_total y z).elim
    (fun l => hx.trans (Fuzzy.of_le (push l)))
    (fun g => Fuzzy.of_le (lo.trans g))

namespace Calibrated

variable (h : e.Calibrated) {x y : K4}
include h

private theorem low_leg
    (hi : e.level y ≤ 1.2 * e.DL)
    (push : e.level y ≤ 2e-7 * e.DL → e.level x ≤ e.level y) :
    (x ∈ e.court → y ∈ e.court) ∧ (x ∈ e.courtTail → y ∈ e.courtTail) := by
  rw [in_court, in_court, in_courtTail, in_courtTail]
  have g : Fuzzy (e.level y) (2.5 * e.DL) := by doors [h.lengths, hi]
  exact ⟨fun hx => ⟨lower hx.1 (by doors [h.lengths]) push, g⟩,
    fun hx => ⟨lower hx.1 (by doors [h.lengths]) push, g⟩⟩

private theorem fresh_leg {s : K} (hx : x ∈ e.trial) (hi : e.level y ≤ e.u)
    (lo : 0.103e-6 * e.W ≤ s)
    (push : e.level y ≤ s → e.level x ≤ e.level y) :
    y ∈ e.trial :=
  h.J_trial <| in_J.mpr
    ⟨lower (in_court.mp (h.trial_court.sub hx)).1 lo push, by doors [hi,h.lengths]⟩

private theorem lip_leg (hx : x ∈ e.trial)
    (hi : e.level y ≤ 1.2 * (20 * e.a))
    (push : e.level y ≤ 2e-7 * (20 * e.a) → e.level x ≤ e.level y) :
    y ∈ e.trial :=
  h.fresh_leg hx (by linarith only [hi, e.a_pos, h.a_u])
    (by linarith only [e.a_pos, h.W_a]) push

theorem guest_leg (hx : x ∈ e.trial)
    (hi : e.level y ≤ 10 * e.y.nextDial.W)
    (push : e.level y ≤ 0.19e-6 * e.y.nextDial.W → e.level x ≤ e.level y) :
    y ∈ e.trial := by
  rw [← h.W_next] at hi push
  exact h.fresh_leg hx (by doors [hi,h.lengths]) (by doors [h.lengths]) push

end Calibrated

/-- L or lip receipts for annual ports. -/
structure Rod (e : Era) (s : Skein) (w : Sky → Wing K) : Prop where
  setup : e.Calibrated
  spun : s.Spun
  holds (a) : s.Holds (w a)
  ann : s.b = e.ann
  fee : s.ζ = e.innerFee
  bound (a x) : Stave.Bright ((w a).chart.pad x) → |e.level x| ≤ 1.2*s.diam
  child {p q} : s.Leg p q → q 2 ≤ 1.2*s.diam

namespace Rod

variable {s : Skein} {w : Sky → Wing K} (h : e.Rod s w)
include h

theorem cost (a x) (_ : x ∈ Z) (b : Stave.Bright ((w a).chart.pad x)) :
    Price (2*s.fee) (e.level x) :=
  (times h.spun.pattern.diam (decimal (by decide))).price.of_abs_le
    ((h.bound a x b).trans (le_abs_self _))

theorem core (diam : s.diam = 20*e.a)
    (a x) (b : Stave.Bright ((w a).chart.pad x)) :
    |e.level x| ≤ 60*e.a := by
  have g := h.bound a x b
  rw [diam] at g
  linarith only [g, e.a_pos]

private theorem rates :
    e.orbitToll.wide + 2*e.orbitToll.η ≤ s.ζ ∧
    e.orbitToll.wide ≤ s.ζ/10 := by
  have a := e.orbitToll_valid
  have b := h.setup.overhead.1
  rw [h.fee]
  constructor <;> linarith only [b, a.wide_nonneg, a.fee_nonneg.trans a.fee_max]

private theorem margin (c : e.Court Z) :
    (e.cloud Z).Margin e.basefee s.fee s.ζ :=
  c.margin _ (h.fee.trans_le h.setup.overhead.2.1)

theorem fair : s.Fair w e.tests (e.orbitToll.wide + 2*e.orbitToll.η) e.orbitToll.charge :=
  let c := h.setup.trial_court
  c.valid.fair h.ann (h.margin c) h.cost h.rates.1 _

variable [Echo] (made : ∀ a, Made (Tabs.ruling (w a)))
variable {m : DSL.Move} (leg : m.Legal e.orbitToll.wide)
include made leg

private theorem wish (c : e.Court Z)
    (cover : ∀ x y, e.level y ≤ 1.2*s.diam →
      (e.level y ≤ 2e-7*s.diam → e.level x ≤ e.level y) → x ∈ Z → y ∈ Z) :
    (e.cloud Z).Wish (rideOp (Tabs.ruling ∘ w) m) := by
  refine c.valid.wish_short h.spun h.ann h.holds made (h.margin c) h.cost
    e.orbitToll_valid.wide_nonneg h.rates.2 leg ?_
  dsimp only [cloud]
  intro p q k
  apply cover
  · rw [c.ready.chart (h.ann ▸ k.inner)]
    exact h.child k
  · rw [c.ready.chart (h.ann ▸ k.inner), c.ready.chart (h.ann ▸ k.outer)]
    exact fun l => (k.shallow ((min_le_right ..).trans l)).le

theorem lip (diam : s.diam = 20*e.a) :
    (e.cloud e.trial).Wish (rideOp (Tabs.ruling ∘ w) m) := by
  refine h.wish made leg h.setup.trial_court ?_
  rw [diam]
  exact fun _ _ i p hx => h.setup.lip_leg hx i p

theorem low (diam : s.diam = e.DL) :
    (e.cloud e.court).Wish (rideOp (Tabs.ruling ∘ w) m) ∧
    (e.cloud e.courtTail).Wish (rideOp (Tabs.ruling ∘ w) m) := by
  refine ⟨h.wish made leg h.setup.full_court ?_, h.wish made leg h.setup.tail_court ?_⟩
  · rw [diam]
    exact fun _ _ i p => (h.setup.low_leg i p).1
  · rw [diam]
    exact fun _ _ i p => (h.setup.low_leg i p).2

end Rod

end Wax.Era
end

/-!
## Launch from weather receipts

This last criterion uses the geometry receipts for a portfolio with
the extra probes. There are three kinds of geometry:

* The ordinary L and lip chords: each wing's geometry box comes with
  a rod.
* The A excursions: echo for each wing, and a lens check for exact
  symmetry.
* The guest packet (D₀): not governed by the same pen conditions;
  can come with rather direct checks on its domain of influence.

For all three, the criterion calls for application of the tests
above before the portfolio is known to pass the weather, except for
the move tests. Those will actually be applied once we're guaranteed
each wing etc. has the basic geometry of a legal ruling.
-/

namespace Wax.Era

open ZoomCalc Silo Silo.Passport Geo Geo.Echo Crown Pen

variable [Request] [Design] [Forecast] [Zoom] [Block] [Relay.Press] [T.Disk.Engine]
  [Geo.Widget] [Relay.Head] (e : Era)

/-- Portfolio used. -/
abbrev stack := file e.b .full (!e.pb)

/-- Wings. -/
abbrev blade (a : Year.Cell) (j) (z) := (e.stack.stave a z).wing j

/-- L and lip receipts. -/
structure Stringer (a : Year.Cell) : Prop where
  plain : (e.stack.stave a 0).tiled = false
  band (α β) : e.stack.band a α = e.stack.band a β
  rod (j) : ∃ s, e.Rod s (e.blade a j) ∧
    s.diam = if isLip a then 20*e.a else e.DL

/-- Sky spike check. -/
def Lens (a : Year.Cell) : Prop :=
  let l z := (e.stack.lobby z).glass a
  ∀ z z', Orbit.Across z z' → ∀ x ∈ e.J, ∀ ξ, ExactPrice 0 ξ → ∀ i,
    (l z).χ i (x,ξ) = (l z').χ i (x,ξ) ∧ (l z).I i (x,ξ) = (l z').I i (x,ξ)

/-- A receipts. -/
structure Glider (a : Year.Cell) : Prop where
  echo (j) : Relay.Fly.Echoes e.hall e.y e.pose (e.blade a j)
  lens : e.Lens a

variable [E.Size] [G.Office]

/-- Office's ruling. -/
abbrev visitor (j) (_ : Sky) := G.Office.geo e.youngIssue j

/-- Criterion. -/
structure Surveyed : Prop where
  lined : e.Lined
  valid : e.stack.Valid e.tests e.orbitToll e.retained
  welcome : Welcome e.tests e.orbitToll e.youngIssue e.stack e.retained
  inner {a} : a ∈ e.retained → a.rank = 0 → e.Stringer a
  outer {a} : a ∈ e.retained → a.rank = 4 → e.Glider a
  small (j) : Migration.Small e.pocketCore (fun _ : Unit => fun z => (e.visitor j z).chart)
  wax {f} : G.Wax e.youngIssue f → e.trialTape 0 (fun _ z => f z.2)
  wish (j) : Made (G.Office.geo e.youngIssue j) → ∀ m : DSL.Move, m.Legal e.orbitToll.wide →
    (e.cloud e.trial).Wish (rideOp (e.visitor j) m)

namespace Surveyed

variable {e} (h : e.Surveyed)
include h

private theorem diploma :
    Diploma e.orbit.plan e.orbit.m e.orbitToll e.tests e.orbit.file e.visitor where
  year _ hs := by rw [e.orbit_now hs]; rfl
  valid s := by
    cases s
    · exact Portfolio.valid_empty
    · exact h.valid
  after := Portfolio.after_empty
  guest := h.welcome.guest
  beats := h.welcome.beats

private theorem firm [Tabs.Theory] [Press] :
    e.orbitFirm e.trialTape := by
  apply (h.diploma.firm e.orbitToll_valid.balanced e.tests_valid).mono
  intro f cue
  obtain ⟨broad, ray⟩ := Tabs.cue_union.mp cue
  exact ⟨⟨fun _ => ray.lifts, h.lined.trial_court.valid.cool ray⟩, Tabs.cue_iso.mp broad⟩

private theorem sky [ArcTheory] [Glass.Theory] {a} (ha : a ∈ e.retained) : e.Lens a := by
  rcases (e.mem_retained.mp ha).2 with b|b
  · intro z z' _ x hx ξ _ i
    have k := h.inner ha b
    exact h.lined.trial_court.valid.unvarying h.valid ha k.plain k.band z z'
      (h.lined.J_trial hx) ξ i
  · exact (h.outer ha b).lens

variable [Echo] [SlideTheory] [ArcTheory] [Tabs.Theory] [Press] [Glass.Theory]

theorem launch : e.Launch := by
  have made {a} (ha : a ∈ e.retained) j : ∀ z, Made (Tabs.ruling (e.blade a j z)) :=
    SlideTheory.palette (h.valid.admitted ha j).quality ()
  refine ⟨h.firm, h.diploma.aura, h.diploma.deserves, ?_, ?_, ?_, ?_, ?_, ?_, h.small, @h.wax⟩
  · intro f hf z z' zz x hx ξ exact
    have k (i : e.orbit.plan.Leaf) (j) :
        e.orbit.terrain.χ i j ((),z) (x,ξ) = e.orbit.terrain.χ i j ((),z') (x,ξ) ∧
        e.orbit.terrain.recip i j ((),z) (x,ξ) = e.orbit.terrain.recip i j ((),z') (x,ξ) := by
      have g b : e.orbit.terrain.glass i ((),b) = (e.stack.lobby b).glass i.cell := by
        change ((e.orbit.file i.stand).lobby b).glass i.cell = _
        rw [e.orbit_stand]; rfl
      simp only [Terrain.χ, Terrain.recip, g]
      have p := h.sky (e.orbit_mem i) z z' zz x hx ξ exact j
      exact ⟨congrArg KC.ofK p.1, congrArg KC.ofK p.2⟩
    rcases hf with ⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩
    · exact (k i j).1
    · exact (k i j).2
  · intro a ha nl j m leg
    rcases (e.mem_retained.mp ha).2 with b|b
    · obtain ⟨s,r,d⟩ := (h.inner ha b).rod j
      rw [ite_eq_right nl] at d
      exact r.low (made ha j) leg d
    · have echo := (h.outer ha b).echo j
      exact ⟨h.lined.glider h.lined.full_court echo (made ha j) leg,
        h.lined.glider h.lined.tail_court echo (made ha j) leg⟩
  · intro a ha lip j m leg
    obtain ⟨s,r,d⟩ := (h.inner ha (lip_rank lip)).rod j
    rw [ite_eq_left lip] at d
    exact r.lip (made ha j) leg d
  · exact fun j => h.wish j (SlideTheory.palette (h.welcome.guest j).quality () 0)
  · exact fun ha lip => (h.inner ha (lip_rank lip)).plain
  · intro a ha lip j
    obtain ⟨s,r,d⟩ := (h.inner ha (lip_rank lip)).rod j
    rw [ite_eq_left lip] at d
    exact r.core d

end Surveyed
end Wax.Era

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

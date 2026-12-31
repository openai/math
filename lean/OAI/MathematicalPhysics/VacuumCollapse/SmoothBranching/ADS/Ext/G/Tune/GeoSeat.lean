module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune.Windows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Nest.GeoNestOK
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Carrying the pencils and completing the nest

AdS. Through the initial geometry of the launch (G-end).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

/-!
# Exact choice of clocks

At block scale it matters how the nominal clocks are realized: we
make this choice now for all later work, avoiding any later need for
an exact time stretch.
-/

section

open ZoomCalc AxK Wave Wave.Pr Screen Weave Launch
open Cal (Jac)
open scoped Matrix
open scoped FastAdd

open Ultra
variable [Request] [Design] [Block]

lemma reads_size : Reads size m := T.mon_reads E

namespace Raw

lemma tiny {x : K} {t : Hy ℝ} {p} (r : Reads x t) (l : Price p x)
    (h : 0 < x) (hp : 0 < p) : Ev (0 < t ∧ t ≤ 0.001) :=
  (r.ev_pos h).and ((r.ev_lt (Reads.real 0.001) (by kgrow [l, hp])).mono fun e => e.le)

lemma unit {x : K} {t : Hy ℝ} {p} (r : Reads x t)
    (l : Price p (x-1)) (hp : 0 < p) : Ev (t ∈ Set.Icc 0.999 1.001) := by
  have e : Ev (|t-1| < 0.001) :=
    (r.sub Reads.one).abs.ev_lt (Reads.real _) (by kgrow [l, hp])
  exact e.mono fun h => by
    rw [abs_lt] at h
    exact ⟨by karith [h.1], by karith [h.2]⟩

open Classical in
def grain (x : K) : Hy ℤ :=
  if h : IntK x then h.choose else 0

lemma reads_grain {x : K} (h : IntK x) : Reads x (↑(grain x)) := by
  have e := h.choose_spec
  simp only [grain, dite_eq_left h]
  exact e

variable [Aurora] [Voice] [Beacon] [Loom] [Dress]

def stretch [UIdx] := rep Voice.chart.lam
def count [UIdx] := (2:ℝ) * grain (Dress.D/2)
def period [UIdx] := stretch * (count * Real.pi)

def yawInt : Hy ℤ := grain ((clocks.yaw * clocks.period / clocks.lam)/(2*K.pi))
def spinInt : Hy ℤ := grain ((clocks.spin * clocks.period)/(2*K.pi))

def ticks [UIdx] : Ticks ℝ where
  m := m
  mass := Aurora.mass
  period := period
  gap := d ^ W
  rate := rep clocks.rate
  spin := spinInt * (2*Real.pi) / period
  halo := rep clocks.halo
  pitch := rep clocks.pitch
  beats := count
  yaw := yawInt * (2*Real.pi) * stretch / period
  lam := stretch
  scale := photonWidth
  start := rep clocks.start
  slack := rep clocks.slack

-- Shared context for clock properties.

set_option linter.unusedSectionVars false
variable [AxK.Theory] [Aurora.OK] [Seat] [Voice.OK] [DressBasic]

lemma lam : Reads clocks.lam stretch := .rep _

lemma beats : Reads clocks.beats count := by
  have d := (Reads.ofNat 2).mul (reads_grain clocks_good.beats_int)
  rw [mul_div_cancel₀ _ (by karith : (2:K) ≠ 0)] at d
  exact d

lemma per : Reads clocks.period period :=
  lam.mul (beats.mul Reads.pi_const)

lemma yaw : Reads clocks.yaw ticks.yaw := by
  have d := (((reads_grain yaw_int).mul ((Reads.ofNat 2).mul Reads.pi_const)).mul lam).div
    per period_ex.ne_zero
  have l : clocks.lam ≠ 0 := lam_pos.ne'
  rw [div_mul_cancel₀ _ (by karith [pi_l] : 2*K.pi ≠ 0), div_mul_cancel₀ _ l,
    mul_div_cancel_right₀ _ period_ex.ne_zero] at d
  exact d

lemma spin : Reads clocks.spin ticks.spin := by
  have d := ((reads_grain spin_int).mul ((Reads.ofNat 2).mul Reads.pi_const)).div per period_ex.ne_zero
  rw [div_mul_cancel₀ _ (by karith [pi_l] : 2*K.pi ≠ 0),
    mul_div_cancel_right₀ _ period_ex.ne_zero] at d
  exact d

lemma gap : Reads clocks.gap ticks.gap := T.mon_reads W
lemma rate : Reads clocks.rate ticks.rate := .rep _
lemma halo : Reads clocks.halo ticks.halo := .rep _
lemma read_pitch : Reads clocks.pitch ticks.pitch := .rep _
lemma start : Reads clocks.start ticks.start := .rep _
lemma slack : Reads clocks.slack ticks.slack := .rep _

theorem reads : Reads clocks.data ticks.data := by
  intro i
  fin_cases i
  · exact reads_size
  · exact Aurora.OK.mass
  · exact per
  · exact gap
  · exact rate
  · exact spin
  · exact halo
  · exact read_pitch
  · exact beats
  · exact yaw
  · exact lam
  · exact T.sZ_reads
  · exact start
  · exact slack

lemma two : Ev (2 ≤ count) :=
  ((Reads.ofNat 2).ev_lt beats (by
    change 2 < Dress.D
    kgrow [DressBasic.timing.pos, DressBasic.timing.price])).mono fun e => e.le

lemma yaw_real [UIdx] (p : period ≠ 0) (l : stretch ≠ 0) :
    IsIntegralR ((ticks.yaw * period / stretch)/(2*Real.pi)) := by
  refine ⟨yawInt, ?_⟩
  change (_ * _ * stretch / period) * period / stretch / _ = _
  rw [div_mul_cancel₀ _ p, mul_div_cancel_right₀ _ l,
    mul_div_cancel_right₀ _ (by karith [Real.pi_pos])]

lemma spin_real [UIdx] (p : period ≠ 0) :
    IsIntegralR ((ticks.spin * period)/(2*Real.pi)) := by
  refine ⟨spinInt, ?_⟩
  change (_ * _ / period) * period / _ = _
  rw [div_mul_cancel₀ _ p, mul_div_cancel_right₀ _ (by karith [Real.pi_pos])]

theorem good : Ev ticks.GoodR := by
  have a := (tiny reads_size size_ex.price size_pos E_pos).and
    (tiny gap gap_ex.price gap_pos W_pos)
  have b := (tiny read_pitch pitch_ex.price pitch_pos (by eprice [])).and
    (tiny halo (Price.mon hall) (mon_pos _) (by eprice []))
  have c := (tiny T.sZ_reads sZ_ex.price sZ_pos shell_pos).and
    (tiny slack (Price.mon 10) (mon_pos _) (by karith))
  have d := ((unit Aurora.OK.mass mass_price (by eprice [])).and
    (unit rate perf.rate pre_pos)).and (unit lam perf.lam pre_pos)
  refine ((((a.and b).and c).and d).and two).mono ?_
  rintro _ ⟨⟨⟨⟨⟨m, g⟩, p, h⟩, s, z⟩, ⟨⟨ma, r⟩, l⟩⟩, n⟩
  have f : 0 < stretch := by karith [l.1]
  have pos : 0 < period := mul_pos f (mul_pos (by karith [n]) Real.pi_pos)
  exact ⟨m.1, m.2, g.1, g.2, p.1, p.2, h.1, h.2, s.1, s.2, z.1, z.2, ma, r, l, n,
    ⟨_, mul_div_cancel_left₀ _ (by karith : (2:ℝ) ≠ 0)⟩, rfl,
    yaw_real pos.ne' f.ne', spin_real pos.ne'⟩

end Raw
end

open ZoomCalc AxK Wave Wave.Pr Screen Weave Launch
open Cal (Jac)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block]
variable {x y a v : KV 4}

-- Shared context for the construction.

set_option linter.unusedSectionVars false
variable [AxK.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory]
  [Aurora] [Beacon] [Voice] [Loom] [Dress] [Seat]
  [Tide.GaugeTheory] [Aurora.Sound] [Aurora.OK] [Voice.OK]
  [Lens] [DressBasic] [Wire] [WireCore]

section Pencil
local notation "V" => Voice.chart.pull
local notation "B" => Voice.chart.push
local notation "λ₀" => Voice.chart.lam
local notation "send" => Wire.pen.P
local notation "recv" => Wire.pen.Q

/-!
# The launch pencil: solving the radius constraint

AdS. To carry the core pencil through calibration we only have to
solve a scalar constraint restoring the radius label. We contract in
the radial parameter; the contraction will work across an interval
possibly *much* longer than the arc radius of the fields. The price
of a radial derivative in the core pencil is critical here.
-/

section Mor
/-! ## Passing through the core pencil -/

abbrev clearance : ℝ := s 870
lemma beam_pos : 0 ≤ beam := by eprice []
lemma clearance_ge : beam ≤ clearance := by eprice []
lemma radial_fee : E ≤ beam := by eprice []

lemma Bay.low (h : Bay y) : Low beam (srad y) := (core_low h.core).mono radial_fee

lemma Deck.low_beam (h : Deck x) : Low beam (srad x) := h.low.mono radial_fee

lemma Bay.shell (h : Bay y) : y ∈ Passage.shell :=
  shell_iff.mpr ⟨h.core.1, h.max_rad.trans (by
    have : mon (s 866) ≤ mon (s 865) := by kgrow []
    karith [this])⟩

lemma passage : Passage Wire.pen := WireCore.passage

/-- Clearance to pass through (either direction of) the pencil. -/
structure Passageway (f : KV 4 → KV 4) : Prop where
  rad : ∀ y, Bay y → srad (f y) = srad y
  size : ∀ y, Bay y → Price 0 (f y - y)
  reg : RegularZ beam f harbor

namespace Passageway
variable {f : KV 4 → KV 4}

lemma maps (p : Passageway f) (h : Bay y) : Bay (f y) :=
  (h.same_rad (p.rad _ h)).1

lemma hol (p : Passageway f) (h : Bay y) : Hol f (disc clearance y) :=
  (p.reg.hol _ h).mono (disc_anti clearance_ge)

lemma atZ (p : Passageway f) (h : Bay y) : HolAt f y :=
  (p.hol h).at_disc mem_disc_self

lemma pass (p : Passageway f) (h : Bay y) (d : x ∈ disc clearance y) :
    f x ∈ disc beam (f y) :=
  (((p.reg.hol _ h).priceLip_disc_sub (c := y) (fun _ e =>
    (p.size _ (h.near e)).sub_trans ((mem_disc.mp e).price.mono beam_pos))).high
      (disc_anti clearance_ge d) mem_disc_self (mem_disc.mp d)).mono (by eprice [])

end Passageway

variable (i : Bool)

lemma sending : Passageway (send i) where
  rad _ h := passage.p_rad i _ h.shell
  size _ h := passage.p_size i _ h.shell
  reg := ((passage.p_regular i).weaken (by eprice [])).mono (fun _ h => Bay.shell h)

lemma receiving : Passageway (recv i) where
  rad _ h := passage.q_rad i _ h.shell
  size _ h := passage.q_size i _ h.shell
  reg := ((passage.q_regular i).weaken (by eprice [])).mono (fun _ h => Bay.shell h)

/-! ## Pre-calibration radius label and the gauge nudge -/

def boardAt (a : KV 4) := back a (λ₀⁻¹ * a 0) (srad (V a))

def ferried (a : KV 4) := B (send i (boardAt a))

def nip (x : KV 4) := srad x - srad (unshift x)

def nudge (a : KV 4) := nip (ferried i a)

lemma along (u : K) (v : KV 3) : u • ktx 0 v = ktx 0 (u • v) := by
  rw [← ktx_smul, mul_zero]

lemma lift_back {A R : Type} [Reps A R] {f : A → KV 4} {t r : A → K} {U : Set A}
    (l : LiftsOn f U) (m : LiftsOn t U) (n : LiftsOn r U)
    (p : ∀ x ∈ U, 0 < srad (f x)) :
    LiftsOn (fun x => back (f x) (t x) (r x)) U := by
  have g := model_dr.lifts.comp l (fun x h => p x h)
  have d := n.smul g
  refine LiftsOn.pi (fun j => ?_)
  cases j using Fin.cases with
  | zero => exact m
  | succ j =>
    simp only [back, ktx_succ]
    have a := d.apply j.succ
    simp only [Pi.smul_apply, dr_pair, ktx_succ] at a ⊢
    exact a

lemma Gate.push_price {U W' : Set (KV 4)} {f : KV 4 → KV 4}
    (h : Gate f U W') (x' : x ∈ U) (v' : Price 0 v) : Price 0 (difZ f x v) :=
  price_dif (h.atZ x') (h.jac _ x') v'

lemma Gate.pass' {U W' : Set (KV 4)} {f : KV 4 → KV 4} {p : ℝ}
    (h : Gate f U W') (x' : x ∈ U) (hp : beam ≤ p) :
    Set.MapsTo f (disc p x) (disc p (f x)) :=
  carry ((h.hol x x').mono (disc_anti hp))
    (fun _ d => h.jac _ (h.thick _ x' (disc_anti hp d)))

namespace Deck

lemma board_rad (h : Deck a) : srad (boardAt a) = srad (V a) :=
  back_rad h.pos h.bay.round.pos

lemma board_dir (h : Deck a) : sdir (boardAt a) = sdir a :=
  back_dir h.pos h.bay.round.pos

lemma board (h : Deck a) : Bay (boardAt a) :=
  (h.bay.same_rad h.board_rad).1

lemma board_hol (h : Deck a) : Hol boardAt (disc beam a) := by
  have d := (hol_srad h.bay.low).comp h.hol (pull_gate.pass h)
  exact fun _ w m => ((Arc.const _).mul (w.apply 0)).ktx
    ((d w m).smul (hol_dir h.low_beam w m))

lemma board_diff (h : Deck a) (v) :
    difZ boardAt a v = ktx (λ₀⁻¹ * v 0) ((srad (V a) / srad a) • ksp v +
      (dr (V a) ⬝ᵥ difZ V a v - srad (V a) / srad a * (dr a ⬝ᵥ v)) • sdir a) := by
  have d := (HasDifZ.const λ₀⁻¹).mul (time_diff (x := a) (v := v))
  rw [zero_mul, zero_add] at d
  rw [← difZ_srad h.bay.round.pos]
  exact (back_diff h.pos d (((pull_gate.atZ h).hasDifZ v).comp (rad_at h.bay.round.pos))).difZ

lemma board_radial (h : Deck a) :
    ∃ c : K, Price 0 c ∧ difZ boardAt a (dr a) = c • dr (boardAt a) :=
  ⟨_, rad_dot_price (V a) (pull_gate.push_price h (price_dr a)), by
    rw [h.board_diff, dr_dot_self h.pos, ← sdir_eq, mul_one, ← add_smul,
      add_sub_cancel, dr_pair (boardAt a), h.board_dir, along,
      show dr a 0 = 0 from rfl, mul_zero]⟩

lemma board_jac (h : Deck a) : Price 0 (Jac boardAt a) := by
  obtain ⟨p, hp⟩ := exists_exact h.pos.ne'
  have q := (h.core_exact hp).div hp
  rw [sub_self] at q
  refine price_push_test fun v hv => ?_
  rw [jac_mulVec (h.board_hol.at_disc mem_disc_self), h.board_diff]
  have r := q.price.mul (rad_dot_price a hv)
  rw [zero_add] at r
  exact ((lam_ex.low.inv.mul (hv.apply _)).mono (by karith)).ktx
    (((q.price.smul hv.ksp).add
      (((rad_dot_price _ (pull_gate.push_price h hv)).sub r).smul (dir_price _))).mono
        (by karith))

end Deck

lemma board_gate : Gate boardAt fleet harbor :=
  ⟨fleet_thick, fun _ h => Deck.board h,
    lift_back .id (.mul (.const _) (LiftsOn.id.apply 0))
      (model_srad.lifts.comp pull_gate.lift (fun _ _ => trivial))
      (fun _ h => (show Deck _ from h).pos),
    fun _ h => Deck.board_hol h, fun _ h => Deck.board_jac h⟩

lemma scale_diff {f : KV 4 → KV 4} (h : HolAt f x) (s : K) (v) :
    difZ f x (s • v) = s • difZ f x v := by
  rw [← jac_mulVec h, Matrix.mulVec_smul, jac_mulVec h]

namespace Deck

lemma sent (h : Deck a) : Bay (send i (boardAt a)) := (sending i).maps h.board

lemma sent_pass (h : Deck a) :
    Set.MapsTo (fun a => send i (boardAt a)) (disc clearance a)
      (disc beam (send i (boardAt a))) :=
  fun _ d => (sending i).pass h.board (board_gate.pass' h clearance_ge d)

lemma sent_hol (h : Deck a) : Hol (fun a => send i (boardAt a)) (disc clearance a) :=
  ((sending i).hol h.board).comp (h.board_hol.mono (disc_anti clearance_ge))
    (board_gate.pass' h clearance_ge)

lemma rides (h : Deck a) : Deck (ferried i a) := (h.sent i).deck

lemma ride_rad (h : Deck a) : srad (ferried i a) = srad a :=
  ((h.bay.same_rad (((sending i).rad _ h.board).trans h.board_rad)).2).trans
    (congrArg srad h.undo)

lemma ride_hol (h : Deck a) : Hol (ferried i) (disc clearance a) :=
  (h.sent i).hol.comp (h.sent_hol i) (h.sent_pass i)

lemma ride_pass (h : Deck a) : Set.MapsTo (ferried i) (disc clearance a)
    (disc beam (ferried i a)) :=
  (push_gate.pass (h.sent i)).comp (h.sent_pass i)

lemma ride_radial (h : Deck a) : Price 0 (difZ (ferried i) a (dr a)) := by
  have f := ((board_gate.atZ h).hasDifZ (dr a)).comp ((sending i).atZ h.board)
  have g := (f.comp (push_gate.atZ (h.sent i))).difZ
  obtain ⟨c, l, e⟩ := h.board_radial
  rw [e, scale_diff ((sending i).atZ h.board)] at g
  change difZ (ferried i) _ _ = _ at g
  rw [g]
  exact push_gate.push_price (h.sent i)
    ((l.smul (passage.radial i _ h.board.shell)).mono (by karith))

end Deck

lemma ride_lift : LiftsOn (ferried i) fleet :=
  push_gate.lift.comp ((sending i).reg.liftsOn.comp board_gate.lift board_gate.maps)
    (fun _ h => Deck.sent i h)

lemma nip_lift : LiftsOn nip fleet :=
  (model_srad.lifts.mono (Set.subset_univ _)).sub
    (model_srad.lifts.comp unshift_gate.lift (fun _ _ => trivial))

lemma nudge_lift : LiftsOn (nudge i) fleet :=
  nip_lift.comp (ride_lift i) (fun _ h => Deck.rides i h)

lemma Brim.nip_price (h : Brim x) : Price quiet (nip x) :=
  Close.rad h.unshift_price.sub_symm.ksp

lemma Brim.nip_hol (h : Brim x) : Hol nip (disc fender x) := by
  have g := hol_srad (h.low.mono (by eprice [] : E ≤ fender))
  exact g.sub (g.comp h.unshifted_hol (fun _ d => disc_subset d (h.near d).unshift_near))

namespace Deck

lemma nudge_hol (h : Deck a) : Hol (nudge i) (disc clearance a) :=
  (h.rides i).nip_hol.comp (h.ride_hol i)
    (fun _ d => disc_anti fender_beam (h.ride_pass i d))

lemma nudge_price (h : Deck a) : Price quiet (nudge i a) :=
  (h.rides i).nip_price

lemma nudge_radial (h : Deck a) :
    Price E (difZ (nudge i) a (dr a)) := by
  have g := (h.rides i).nip_hol
  have j := (g.at_disc mem_disc_self).difZ_comp
    ((h.ride_hol i).at_disc mem_disc_self) (dr a)
  change difZ (nudge i) a _ = _ at j
  rw [j]
  exact (g.price_difZ_disc
    (fun _ d => ((h.rides i).toBrim.near d).nip_price)
    mem_disc_self (h.ride_radial i)).mono (by eprice [])

end Deck

/-! ## Range for the radial variable

Near the wall our through-wall control may run out after a very
short step, but the nudge is then identically zero.
-/

open Classical in
def stride (a : KV 4) : ℝ :=
  if High 0 (srad a) then fender else beam

def span (a : KV 4) := disc (stride a) (0 : K)

lemma stride_le (a : KV 4) : stride a ≤ beam := by
  rw [stride]
  split
  · exact fender_beam
  · exact le_rfl

lemma stride_ge (a : KV 4) : E ≤ stride a := by
  rw [stride]; split <;> eprice []

lemma stride_far (h : ¬High 0 (srad x)) : rc ≤ r x := by
  rw [r, le_div_iff₀ size_pos]
  by_contra! e
  exact h (by kgrow [srad_nonneg x, e, size_ex, rc_ex])

lemma stride_same (e : srad x = srad a) : stride x = stride a := by
  rw [stride, stride, e]

lemma Deck.by_stride (h : Deck a) (d : x ∈ disc (stride a) a) : Deck x := by
  rw [stride] at d
  split at d
  · rename_i g
    exact h.fender_move (by kgrow [g]) (high_srad_sub d)
  · exact h.near d

lemma Deck.nip_span (h : Deck a) : High (stride a) (nip a) := by
  rw [stride]
  split
  · exact h.nip_price.high fender_small
  · rename_i g
    rw [nip, h.unshift_off (stride_far g), sub_self]
    exact .zero

lemma Deck.shift_span (h : Deck x) : High (stride x) (srad (shift x) - srad x) := by
  rw [stride]
  split
  · exact high_srad_sub h.shift_near
  · rename_i g
    rw [shift_off (stride_far g), sub_self]
    exact .zero

lemma stride_near (d : x ∈ disc beam a) : stride x = stride a := by
  have e := (high_srad_sub d).mono beam_pos
  have b : High 0 (srad x) ↔ High 0 (srad a) := by
    constructor
    · intro h
      have := e.sub_symm.add h
      rwa [sub_add_cancel] at this
    · intro h
      have := e.add h
      rwa [sub_add_cancel] at this
  rw [stride, stride]
  by_cases g : High 0 (srad x)
  · rw [ite_eq_left g, ite_eq_left (b.mp g)]
  · rw [ite_eq_right g, ite_eq_right (b.not.mp g)]

/-! ## Correcting the radius -/

def row (a : KV 4) (t : K) := a + t • dr a

def paddle (a : KV 4) (t : K) := nudge i (row a t)

def reach (a : KV 4) := fixedZ (paddle i a) (span a)

def load (a : KV 4) := row a (reach i a)

variable {t u : K}

lemma span_high (ht : t ∈ span a) : High (stride a) t := by
  simpa only [span, mem_disc, sub_zero] using ht

namespace Deck

lemma row_ok (h : Deck a) (ht : t ∈ span a) : Deck (row a t) :=
  h.by_stride (by
    rw [mem_disc, row, add_sub_cancel_left]
    simpa only [add_zero] using (span_high ht).smul_price (price_dr a))

lemma row_eq (h : Deck a) (t : K) : row a t = back a (a 0) (srad a+t) := by
  rw [row, back, add_smul, spatial h.pos, dr_pair, along]
  simpa only [add_zero, ktx_ksp] using (ktx_add (a 0) 0 (ksp a) (t • sdir a)).symm

lemma advance (h : Deck a) (ht : t ∈ span a) : 0 < srad a+t := by
  kgrow [(span_high ht).mono (stride_ge a), h.low, h.pos]

lemma row_rad (h : Deck a) (ht : t ∈ span a) : srad (row a t) = srad a+t := by
  rw [h.row_eq, back_rad h.pos (h.advance ht)]

lemma row_dir (h : Deck a) (ht : t ∈ span a) : sdir (row a t) = sdir a := by
  rw [h.row_eq, back_dir h.pos (h.advance ht)]

lemma paddle_lift (h : Deck a) : LiftsOn (paddle i a) (span a) :=
  (nudge_lift i).comp (.add (.const _) (.smul .id (.const _))) (fun _ => h.row_ok)

lemma paddle_diff (h : Deck a) (ht : t ∈ span a) :
    HasDifZ (paddle i a) t 1 (difZ (nudge i) (row a t) (dr (row a t))) := by
  have e : HasDifZ (row a) t 1 (dr (row a t)) := by
    have d := (HasDifZ.const a).add ((HasDifZ.id (x := t) (v := 1)).smul (.const (dr a)))
    rw [one_smul, smul_zero, add_zero, zero_add] at d
    rw [dr_pair, h.row_dir ht]
    exact d
  exact e.comp (((h.row_ok ht).nudge_hol i).at_disc mem_disc_self)

lemma paddle_est {p} (h : Deck a) (ht : t ∈ span a) (hu : u ∈ span a)
    (e : u < t) (q : Price p (t-u)) :
    Price (p+E) (paddle i a t - paddle i a u) := by
  have m : Set.Icc u t ⊆ span a := by
    rintro z ⟨l, r⟩
    rw [span, mem_disc, sub_zero]
    kgrow [l, r, span_high ht, span_high hu]
  obtain ⟨z, z', d⟩ := mean_valueZ (f' := fun z => difZ (nudge i) (row a z) (dr (row a z))) e
    ((h.paddle_lift i).mono m)
    (fun _ hz => h.paddle_diff i (m (Set.Ioo_subset_Icc_self hz)))
  rw [d, add_comm]
  exact ((h.row_ok (m (Set.Ioo_subset_Icc_self z'))).nudge_radial i).mul q

lemma paddle_lip (h : Deck a) : PriceLip E (paddle i a) (span a) := by
  intro t ht u hu p q
  rcases lt_trichotomy u t with e|rfl|e
  · exact h.paddle_est i ht hu e q
  · rw [sub_self]; exact .zero
  · exact (h.paddle_est i hu ht e q.sub_symm).sub_symm

lemma pool (h : Deck a) : BasinZ (paddle i a) (span a) :=
  .of_disc (h.paddle_lip i) (by eprice []) (by
    rw [mem_disc, paddle, row, zero_smul, add_zero, sub_zero, nudge,
      ← stride_same (h.ride_rad i)]
    exact (h.rides i).nip_span)

lemma reaches (h : Deck a) : reach i a ∈ span a := (h.pool i).mem

lemma loaded (h : Deck a) : Deck (load i a) := h.row_ok (h.reaches i)

lemma reached (h : Deck a) : nudge i (load i a) = reach i a := (h.pool i).fixed

end Deck

lemma row_lift {g : KV 4 → K} (l : LiftsOn g fleet) :
    LiftsOn (fun a => row a (g a)) fleet :=
  .add .id (l.smul (model_dr.lifts.mono (fun _ h => (show Deck _ from h).pos)))

lemma load_lift : LiftsOn (load i) fleet := by
  refine row_lift (fixed_lift (g := fun _ => 0) (d := E) (p := quiet)
    (by eprice []) (fun _ h => Deck.pool i h) (fun _ h => Deck.paddle_lip i h)
    (fun _ _ => mem_disc_self) (fun a h => ?_) (.const _)
    (fun g l m => (nudge_lift i).comp (row_lift l)
      (fun _ h => Deck.row_ok h (m _ h))))
  rw [paddle, row, zero_smul, add_zero, sub_zero]
  exact Deck.nudge_price i h

/-! ## Narrow parameter variation -/

lemma quay_fee : clearance ≤ quay := by eprice []
lemma quay_beam : beam ≤ quay := clearance_ge.trans quay_fee

namespace Deck

lemma anchor (h : Deck a) (d : x ∈ disc quay a) :
    row x (reach i a) ∈ disc quay (load i a) := by
  have m := (hol_dr h.low).priceLip_disc (fun x _ => price_dr x)
  have g := (span_high (h.reaches i)).price.mono (stride_ge a)
  rw [load, row, row, mem_disc, add_sub_add_comm, ← smul_sub]
  exact (mem_disc.mp d).add
    ((g.smul_high (m.high (disc_anti (radial_fee.trans quay_beam) d)
      mem_disc_self (mem_disc.mp d))).mono (by karith))

lemma anchor_pass (h : Deck a) (d : x ∈ disc quay a) (dt : t ∈ disc clearance (reach i a)) :
    row x t ∈ disc clearance (load i a) :=
  disc_subset (disc_anti quay_fee (h.anchor i d)) (by
    rw [mem_disc, row, row, add_sub_add_left_eq_sub, ← sub_smul]
    simpa only [add_zero] using (mem_disc.mp dt).smul_price (price_dr x))

lemma subspan (h : Deck a) (d : x ∈ disc quay a) :
    disc clearance (reach i a) ⊆ span x := by
  rw [span, stride_near (disc_anti quay_beam d)]
  exact (disc_anti ((stride_le a).trans clearance_ge)).trans (disc_subset (h.reaches i))

lemma subpool (h : Deck a) (d : x ∈ disc quay a) :
    BasinZ (paddle i x) (disc clearance (reach i a)) := by
  refine .of_disc (((h.near (disc_anti quay_beam d)).paddle_lip i).mono
    (h.subspan i d)) (by eprice []) ?_
  have l := ((h.loaded i).nudge_hol i).priceLip_disc
    (fun _ e => ((h.loaded i).near (disc_anti clearance_ge e)).nudge_price i)
  have m := l.high (disc_anti quay_fee (h.anchor i d))
    mem_disc_self (mem_disc.mp (h.anchor i d))
  rw [h.reached] at m
  exact m.mono (by eprice [])

lemma subpool_eq (h : Deck a) (d : x ∈ disc quay a) :
    reach i x = fixedZ (paddle i x) (disc clearance (reach i a)) :=
  ((h.near (disc_anti quay_beam d)).pool i).eq_of_subset (h.subpool i d) (h.subspan i d)

lemma load_pass (h : Deck a) (d : x ∈ disc quay a) :
    load i x ∈ disc clearance (load i a) :=
  h.anchor_pass i d (by rw [h.subpool_eq i d]; exact (h.subpool i d).mem)

lemma load_hol (h : Deck a) : Hol (load i) (disc quay a) := by
  have r := hol_dr (h.low_beam.mono quay_beam)
  suffices f : Hol (reach i) (disc quay a) from .add .id (f.smul r)
  refine (hol_fixedZ_prod (fun _ d => h.subpool i d) ?_).congr
    (fun _ d => (h.subpool_eq i d).symm)
  intro z w m
  have e := w.fst.add (w.snd.smul (r w.fst (fun _ du => (m du).1)))
  have g : Arc (fun u => row (z u).1 (z u).2) := e
  exact (h.loaded i).nudge_hol i g (fun _ du => h.anchor_pass i (m du).1 (m du).2)

end Deck

end Mor

/-!
# Core pencil in body coordinates

The body pencil inherits direction labels; scales the time
labels by λ; and (as a final coordinate) simply uses body radius.
-/

section Ride

variable (i : Bool)

/-- Body label to core label. -/
def stub (a : KV 4) := boardAt (load i a)

def out (a : KV 4) := unshift (ferried i (load i a))

def tag (x : KV 4) := recv i (chart.pull x)

def ticketed (x : KV 4) :=
  back (tag i x) (λ₀ * tag i x 0) (srad x)

lemma stub_time (a) : stub i a 0 = λ₀⁻¹ * a 0 := by
  change λ₀⁻¹ * (a 0 + reach i a * 0) = _
  rw [mul_zero, add_zero]

lemma out_core (a) : out i a = chart.push (send i (stub i a)) := rfl

namespace Deck

lemma stubs (h : Deck a) : Bay (stub i a) := (h.loaded i).board

lemma stub_dir (h : Deck a) : sdir (stub i a) = sdir a :=
  (h.loaded i).board_dir.trans (h.row_dir (h.reaches i))

lemma holds (h : Deck a) : Bay (send i (stub i a)) := (sending i).maps (h.stubs i)

lemma enters (h : Deck a) : Deck (out i a) := chart_push.maps (h.holds i)

lemma enters_core (h : Deck a) : chart.pull (out i a) = send i (stub i a) := (h.holds i).inverse

lemma out_rad (h : Deck a) : srad (out i a) = srad a := by
  have g := h.reached i
  rw [nudge, nip, (h.loaded i).ride_rad i] at g
  change srad (row _ _) - srad (out i a) = _ at g
  rw [h.row_rad (h.reaches i)] at g
  karith [g]

lemma tags (h : Deck x) : Bay (tag i x) :=
  (receiving i).maps h.to_core

lemma ticket_rad (h : Deck x) : srad (ticketed i x) = srad x :=
  back_rad (h.tags i).round.pos h.pos

lemma ticket_dir (h : Deck x) : sdir (ticketed i x) = sdir (tag i x) :=
  back_dir (h.tags i).round.pos h.pos

lemma carries (h : Deck x) : Deck (ticketed i x) := h.same (h.ticket_rad i)

/-! ## Inversion -/

lemma on_return (h : Deck a) : ticketed i (out i a) = a := by
  rw [ticketed, tag, h.enters_core, passage.qp i _ (h.stubs i).shell,
    stub_time, mul_inv_cancel_left₀ lam_pos.ne', h.out_rad,
    back, h.stub_dir, ← back, back_same h.pos]

def pushOff (x : KV 4) := srad (shift x) - srad x

lemma span_push (h : Deck x) : pushOff x ∈ span (ticketed i x) := by
  rw [span, stride_same (h.ticket_rad i), mem_disc, sub_zero]
  exact h.shift_span

lemma from_ticket (h : Deck x) :
    boardAt (row (ticketed i x) (pushOff x)) = tag i x := by
  have a := h.carries i
  have t := h.span_push i
  have e : srad (V (row (ticketed i x) (pushOff x))) = srad (tag i x) := by
    rw [perf.radius_eq _ (a.row_ok t).body, a.row_rad t, h.ticket_rad,
      pushOff, add_sub_cancel, tag, (receiving i).rad _ h.to_core]
    exact (perf.radius_eq _ h.shifted.body).symm

  rw [boardAt, e, back, a.row_dir t, h.ticket_dir, a.row_eq]
  change ktx (λ₀⁻¹ * (λ₀ * tag i x 0)) _ = _
  rw [inv_mul_cancel_left₀ lam_pos.ne', ← back, back_same (h.tags i).round.pos]

lemma ride_back (h : Deck x) :
    ferried i (row (ticketed i x) (pushOff x)) = shift x := by
  rw [ferried, h.from_ticket, tag, passage.pq i _ h.to_core.shell]
  exact h.shifted.undo

lemma right_reach (h : Deck x) : reach i (ticketed i x) = pushOff x :=
  ((h.carries i).pool i).eq (h.span_push i) (by
    rw [paddle, nudge, h.ride_back, nip, h.unshift_shift]
    rfl)

lemma on_out (h : Deck x) : out i (ticketed i x) = x := by
  rw [out, load, h.right_reach, h.ride_back, h.unshift_shift]

/-! ## Regularity -/

lemma stub_hol (h : Deck a) : Hol (stub i) (disc quay a) :=
  (h.loaded i).board_hol.comp (h.load_hol i)
    (fun _ d => disc_anti clearance_ge (h.load_pass i d))

lemma out_hol (h : Deck a) : Hol (out i) (disc quay a) :=
  (unshift_gate.hol _ ((h.loaded i).rides i)).comp
    (((h.loaded i).ride_hol i).comp (h.load_hol i) (fun _ => h.load_pass i))
    (fun _ d => (h.loaded i).ride_pass i (h.load_pass i d))

lemma tag_hol (h : Deck x) : Hol (tag i) (disc quay x) :=
  ((receiving i).hol h.to_core).comp ((chart_pull.hol _ h).mono (disc_anti quay_beam))
    (fun _ d => disc_anti quay_fee (chart_pull.pass' h quay_beam d))

lemma tag_pass (h : Deck x) : Set.MapsTo (tag i) (disc quay x) (disc beam (tag i x)) :=
  fun _ d => (receiving i).pass h.to_core
    (disc_anti quay_fee (chart_pull.pass' h quay_beam d))

lemma ticket_hol (h : Deck x) : Hol (ticketed i) (disc quay x) := by
  have v := (hol_dir (h.tags i).low).comp (h.tag_hol i) (h.tag_pass i)
  intro z a m
  exact ((Arc.const _).mul ((h.tag_hol i a m).apply 0)).ktx
    ((hol_srad (h.low_beam.mono quay_beam) a m).smul (v a m))

lemma through_time (h : Deck x) : Price 0 (chart.pull x 0 - x 0/λ₀) := by
  have g := lam_ex.low.inv.mul h.time.sub_symm
  change Price _ (λ₀⁻¹ * (λ₀ * _ - _)) at g

  rw [mul_sub, inv_mul_cancel_left₀ lam_pos.ne'] at g
  rw [div_eq_mul_inv, mul_comm (x 0)]
  exact g.mono (by eprice [])

lemma space (h : Deck x) : Price 0 (ksp x) := by
  rw [← spatial h.pos]
  exact (h.price.smul (dir_price _)).mono (by karith)

lemma ticket_size (h : Deck x) : Price 0 (ticketed i x - x) := by
  have d := lam_ex.price.mul (((receiving i).size _ h.to_core).apply 0)
  rw [Pi.sub_apply, mul_sub, zero_add] at d
  have e : Price 0 ((ticketed i x - x) 0) :=
    d.sub_trans (h.time.sub_symm.mono signal_pos.le)
  have v : Price 0 (ksp (ticketed i x - x)) := (h.carries i).space.sub h.space
  have w := e.ktx v
  rwa [ktx_ksp] at w

lemma out_size (h : Deck a) : Price 0 (out i a - a) := by
  have d := ((h.enters i).ticket_size i).sub_symm
  rwa [h.on_return] at d

end Deck

lemma out_lift : LiftsOn (out i) fleet :=
  unshift_gate.lift.comp ((ride_lift i).comp (load_lift i) (fun _ h => Deck.loaded i h))
    (fun _ h => (Deck.loaded i h).rides i)

lemma ticket_lift : LiftsOn (ticketed i) fleet := by
  have l := (receiving i).reg.liftsOn.comp chart_pull.lift chart_pull.maps
  exact lift_back l (.mul (.const _) (l.apply 0))
    (model_srad.lifts.mono (Set.subset_univ _)) (fun _ h => (Deck.tags i h).round.pos)

/-! ## Time deck action -/

variable {j : K}

lemma repeats_shift {A : Type} {f : KV 4 → A} {U : Set (KV 4)}
    (r : RepeatsOn f U) (h : x ∈ U) (hj : IntK j) :
    f (shiftT (j*loop) x) = f x := by
  have g := r (x 0) (ksp x) (by rwa [ktx_ksp]) j hj
  rw [ktx_ksp, mul_comm] at g
  exact g

lemma receive_shift (h : Bay y) (hj : IntK j) :
    recv i (shiftT (j*loop) y) = shiftT (j*loop) (recv i y) := by
  have g := repeats_shift (passage.q_repeats i) h.shell hj
  rw [shiftT_eq_add_smul, shiftT_eq_add_smul]
  rw [shiftT_eq_add_smul] at g
  exact (sub_eq_iff_eq_add.mp g).trans (by rw [← add_assoc, sub_add_cancel])

lemma Deck.ticket_shift (h : Deck x) (hj : IntK j) :
    ticketed i (shiftT (j*clocks.period) x) =
      shiftT (j*clocks.period) (ticketed i x) := by
  have e : tag i (shiftT (j*clocks.period) x) = shiftT (j*loop) (tag i x) := by
    rw [tag, h.pull_period hj, receive_shift i h.to_core hj]; rfl
  have d (t : K) (y : KV 4) : sdir (shiftT t y) = sdir y := by
    rw [sdir, srad_shiftT, ksp_shiftT]; rfl
  rw [ticketed, e, srad_shiftT, back, d]
  conv => rhs; rw [ticketed, shiftT, back_space]
  change ktx (λ₀ * (_ + _)) _ = ktx (λ₀ * tag i x 0 + j*(λ₀*loop)) _
  rw [mul_add, mul_left_comm λ₀ j]

lemma Deck.out_shift (h : Deck a) (hj : IntK j) :
    out i (shiftT (j*clocks.period) a) =
      shiftT (j*clocks.period) (out i a) := by
  have g := (h.enters i).ticket_shift i hj
  rw [h.on_return] at g
  rw [← g]
  exact ((h.enters i).same (srad_shiftT _ _)).on_out i

/-! ## Wall labels and alignment of pulse windows -/

lemma Bay.cut (h : Bay y) (g : srad y = 1) :
    recv i y = back y (y 0 + (K.pi/2 - Lens.cut (pole y))) (srad y) := by
  have e := passage.wall i (y 0) (pole y)
  have m : ktx (y 0) (pole y).val = y := by
    have j := back_same h.round.pos
    rw [back, g, one_smul] at j
    rwa [pole_val h.round.pos]
  rw [m, pole_val h.round.pos] at e
  rwa [back, g, one_smul]

lemma Deck.cut_rad (h : Deck x) (g : srad x = K.pi/2) : srad (chart.pull x) = 1 := by
  have d : Voice.chart.wall (chart.pull x) = x := h.wall (by karith [g, pi_l])
  have e := wall_rad h.to_core.round.pos
  rw [d, g, coreChi] at e
  apply K.arctan_strictMono.injective
  rw [K.arctan_one]; karith [e]

lemma Deck.wall_label (h : Deck x) (g : srad x = K.pi/2) :
    ticketed i x = ktx (x 0 + label x) (srad x • clocks.yWall x) := by
  have d : 0.4 ≤ srad x := by karith [g, pi_l]
  have m : λ₀ * chart.pull x 0 = x 0 := congrFun (h.wall d) 0
  have p := h.to_core.round.pos
  rw [ticketed, tag, h.to_core.cut i (h.cut_rad g)]
  rw [back, back_dir p p, yWall_eq h d]
  change ktx (λ₀ * (chart.pull x 0 + _)) _ = _
  rw [mul_add, m]
  rfl

lemma window {t : K} (h : clocks.Close (-1) (λ₀*t)) : Window t := by
  obtain ⟨j, j', q⟩ := h
  refine ⟨j, j', (mul_le_mul_iff_right₀ lam_pos).mp ?_⟩
  rw [Ticks.center, step_eq] at q
  change |λ₀*t - (λ₀*(K.pi/2) + j*(λ₀*K.pi))| ≤ _ * (λ₀*mon pitch) at q
  rw [mul_left_comm j λ₀, ← mul_add, ← mul_sub, abs_mul, abs_of_pos lam_pos] at q
  exact q.trans (by karith [lam_pos * mon_pos pitch])

lemma stub_window (h : clocks.Close (-1) (a 0)) : Window (stub i a 0) :=
  window (by rwa [stub_time, mul_inv_cancel_left₀ lam_pos.ne'])

end Ride

/-!
# Through a pulse window

The Jacobian from the core acts on angular variations much like the
wall prescription. There is a subtlety: going into the core pencil
one has had to solve for a radius. We use the radial derivative of
the core pencil, together with the very accurate chart control, to see
that the radial correction to the variation contributes little.
-/

section Transverse

lemma signal_loud : 1000 ≤ signal := by eprice []

lemma loud_smaller : (100 : ℝ) < 1000 := by karith

lemma right_dot {p : ℝ} {n : ℕ} {x y : KV n} (h : Price p x) (k : Price 0 y) :
    Price p (x ⬝ᵥ y) := by rw [dotProduct_comm]; exact dot_price k h

lemma ex_stays {x y : K} (h : ExactPrice 0 y) (d : Price 1000 (x-y)) : ExactPrice 0 x := by
  simpa only [sub_sub_cancel] using h.sub (d.sub_symm.high (by karith))

/-! ## Frame estimates -/

structure Pair (x y : KV 4) : Prop where
  deck : Deck x
  pull : chart.pull x = y

lemma Deck.pair (h : Deck x) : Pair x (chart.pull x) := ⟨h, rfl⟩

def returned (y v : KV 4) := Jac chart.push y *ᵥ v

namespace Pair

lemma bay (h : Pair x y) : Bay y := h.pull ▸ h.deck.to_core

lemma push (h : Pair x y) : chart.push y = x := h.pull ▸ h.deck.inverse

variable {ρ : ℝ}

lemma radial_compare (h : Pair x y) (hx : ExactPrice ρ (srad x)) :
    ExactPrice ρ (srad y) ∧ Price (ρ+signal) (srad x - coreChi y) := by
  rw [← h.pull]
  have p := (h.deck.spot hx).le
  have d := price_srad_sub h.deck.shift_price.sub_symm
  have e := hx.sub (d.high (by eprice [p]))
  rw [sub_sub_cancel] at e
  exact ⟨h.deck.shifted.core_exact e,
    (d.mono (by eprice [p])).sub_trans (h.deck.shifted.chi_gap e.price)⟩

lemma ratio (h : Pair x y) : ExactPrice 0 (srad y/srad x) :=
  let ⟨_, hx⟩ := exists_exact h.deck.pos.ne'
  by simpa only [sub_self] using ((h.radial_compare hx).1.div hx)

lemma ratio_spread (h : Pair x y) : Price 1000 (srad y/srad x * spread y - 1) := by
  obtain ⟨_, hx⟩ := exists_exact h.deck.pos.ne'
  have g := hx.low.inv.mul (h.radial_compare hx).2.sub_symm
  rw [spread, div_eq_mul_inv, mul_comm (srad y), mul_assoc,
    mul_div_cancel₀ _ h.bay.round.pos.ne']
  rw [mul_sub, inv_mul_cancel₀ hx.ne_zero] at g
  exact g.mono (by eprice [])

lemma ray (h : Pair x y) : Price 1000 (dr x - dr (Voice.chart.wall y)) := by
  have c : Close (E+signal) x (shift x) := h.deck.shift_price.sub_symm.ksp.mono (by eprice [])
  rw [← h.pull]
  exact ((c.dr h.deck.low h.deck.shifted.pos).sub_trans h.deck.shifted.dr_close).mono signal_loud

lemma time_step (h : Pair x y) (hv : Price 0 v) :
    Price 1000 (returned y v 0 - v 0) :=
  ((h.bay.chief_gap' hv).mono signal_loud).apply 0

lemma radial_step (h : Pair x y) (hv : Price 0 v) :
    Price 1000 (dr x ⬝ᵥ returned y v - scale y * (dr y ⬝ᵥ v)) := by
  have d := rad_dot_price x ((h.bay.chief_gap' hv).mono signal_loud)
  have e := right_dot h.ray (h.bay.round.chief_price hv)
  rw [dotProduct_sub] at d
  rw [sub_dotProduct, chief_rad h.bay.round.pos] at e
  exact d.sub_trans e

end Pair

lemma Bay.returned {p : ℝ} (h : Bay y) (hv : Price p v) : Price p (returned y v) :=
  ((chart_push.jac _ h).mulVec hv).mono (by karith)

lemma Deck.eventually (h : Deck x) : ∀ᶠ y in nhdsZ x, Deck y :=
  (eventually_high_nhdsZ beam).mono fun _ d => h.near d

lemma Bay.eventually (h : Bay y) : ∀ᶠ x in nhdsZ y, Bay x :=
  (eventually_high_nhdsZ beam).mono fun _ d => h.near d

lemma radius_deriv {f : KV 4 → KV 4} (hx : 0 < srad x) (hf : HolAt f x)
    (r : ∀ᶠ y in nhdsZ x, srad (f y) = srad y) (v : KV 4) :
    dr (f x) ⬝ᵥ (Jac f x *ᵥ v) = dr x ⬝ᵥ v := by
  have p : 0 < srad (f x) := by rw [mem_of_mem_nhdsZ r]; exact hx
  rw [jac_mulVec hf, ← difZ_srad p, ← (rad_at p).difZ_comp hf, ← difZ_srad hx]
  exact difZ_congr r v

/-! ## Linear response along a ruling -/

variable {i : Bool}

/-- A body and a core label (a, b) and corresponding spacetime points
(x, y), in a pulse window. -/
structure Boarding (i : Bool) (a b x y : KV 4) : Prop where
  ticket : Deck a
  window : clocks.Close (-1) (a 0)
  core : b = stub i a
  corept : y = send i b
  bodypt : x = out i a

def flightJac (i : Bool) (b y : KV 4) := Jac chart.push y * Jac (send i) b

lemma flight_apply (b y v) :
    flightJac i b y *ᵥ v = returned y (Jac (send i) b *ᵥ v) :=
  (Matrix.mulVec_mulVec ..).symm

namespace Boarding

variable {b : KV 4}

lemma pair (h : Boarding i a b x y) : Pair x y := by
  rw [h.corept, h.core, h.bodypt]
  exact ⟨h.ticket.enters i, h.ticket.enters_core i⟩

lemma bay (h : Boarding i a b x y) : Bay b := by rw [h.core]; exact h.ticket.stubs i

lemma dir (h : Boarding i a b x y) : sdir b = sdir a := by rw [h.core, h.ticket.stub_dir]

lemma rad (h : Boarding i a b x y) : srad y = srad b := by
  rw [h.corept, (sending i).rad _ h.bay]

lemma active (h : Boarding i a b x y) : Window (b 0) := by
  rw [h.core]
  exact stub_window i h.window

lemma send_at (h : Boarding i a b x y) : HolAt (send i) b := (sending i).atZ h.bay

lemma flight_price (h : Boarding i a b x y) : Price 0 (Jac (send i) b *ᵥ dr b) := by
  rw [jac_mulVec h.send_at]
  exact passage.radial i _ h.bay.shell

lemma sends_dr (h : Boarding i a b x y) (v) :
    dr y ⬝ᵥ (Jac (send i) b *ᵥ v) = dr b ⬝ᵥ v := by
  rw [h.corept]
  exact radius_deriv h.bay.round.pos h.send_at
    (h.bay.eventually.mono fun _ d => (sending i).rad _ d) v

lemma radial (h : Boarding i a b x y) :
    ExactPrice 0 (dr x ⬝ᵥ (flightJac i b y *ᵥ dr b)) := by
  have d := h.pair.radial_step h.flight_price
  rw [h.sends_dr, dr_dot_self h.bay.round.pos, mul_one] at d
  rw [flight_apply]
  exact ex_stays h.pair.bay.round.scale_ex d

lemma heading (h : Boarding i a b x y) : Price 1000 (sdir y - sdir a) := by
  rw [h.corept, ← h.dir]
  exact passage.dir i _ h.bay.shell h.active

variable {u : KV 3}

lemma angle (h : Boarding i a b x y) (p : Price 0 u) :
    Price 1000 (rot (twist y) (ktx 0 u) - clocks.turn a u) := by
  have g : Price 0 (y 0-b 0) := by
    rw [h.corept]; exact ((sending i).size _ h.bay).apply 0
  have d := angle_move (by karith : (0:ℝ)<1000)
    ((twist_price g).mono (by eprice [])) (Price.zero.ktx p)
  have e : twist b = Voice.chart.yaw * a 0 / λ₀ := by
    rw [h.core, twist, stub_time, mul_comm λ₀⁻¹, ← mul_assoc, ← div_eq_mul_inv]
  rw [e] at d
  exact d

lemma sight (h : Boarding i a b x y) : Price 1000 (dr x - clocks.turn a (sdir a)) := by
  have d := h.pair.ray
  rw [wall_dr h.pair.bay.round.pos] at d
  refine d.sub_trans (Price.sub_trans ?_ (h.angle (dir_price _)))
  rw [← rot_sub, dr_pair, ← ktx_sub, sub_self]
  exact price_rot _ (Price.zero.ktx h.heading)

lemma orth (h : Boarding i a b x y) (o : sdir a ⬝ᵥ u = 0) :
    dr b ⬝ᵥ ktx 0 u = 0 := by rw [rad_dot, ksp_ktx, h.dir, o]

lemma transverse (h : Boarding i a b x y) (p : Price 0 u) (o : sdir a ⬝ᵥ u = 0) :
    Price 1000 (Jac (send i) b *ᵥ ktx 0 u - ktx 0 u) := by
  rw [jac_mulVec h.send_at]
  exact passage.transverse i _ h.bay.shell h.active _ p (by rwa [h.dir])

lemma chief_trans (h : Boarding i a b x y) (p : Price 0 u) (o : sdir a ⬝ᵥ u = 0) :
    Price 1000 (chief y (ktx 0 u) - spread y • rot (twist y) (ktx 0 u)) := by
  have d := right_dot h.heading p
  rw [sub_dotProduct, o, sub_zero, ← show dr y ⬝ᵥ ktx 0 u = sdir y ⬝ᵥ u by rw [rad_dot, ksp_ktx]] at d
  rw [chief, ← rot_smul, along, ← rot_sub, ← ktx_sub, fan, ksp_ktx, add_sub_cancel_left]
  exact price_rot _ ((by rw [show ktx 0 u 0 = 0 from rfl, sub_self]; exact .zero :
    Price 1000 (ktx 0 u 0 - 0)).ktx (h.pair.bay.round.coeff d))

lemma transverse_step (h : Boarding i a b x y) (p : Price 0 u) (o : sdir a ⬝ᵥ u = 0) :
    Price 1000 (flightJac i b y *ᵥ ktx 0 u - spread y • rot (twist y) (ktx 0 u)) := by
  rw [flight_apply]
  have d := h.pair.bay.returned (h.transverse p o)
  rw [returned, Matrix.mulVec_sub] at d
  exact (d.sub_trans ((h.pair.bay.chief_gap' (Price.zero.ktx p)).mono signal_loud)).sub_trans
    (h.chief_trans p o)

lemma dr_transverse (h : Boarding i a b x y) (p : Price 0 u) (o : sdir a ⬝ᵥ u = 0) :
    Price 1000 (dr x ⬝ᵥ (flightJac i b y *ᵥ ktx 0 u)) := by
  have d := h.pair.radial_step (from_sub ((h.transverse p o).mono (by karith)) (Price.zero.ktx p))
  rw [h.sends_dr, h.orth o, mul_zero, sub_zero] at d
  rw [flight_apply]
  exact d

lemma angular_flight (h : Boarding i a b x y) (p : Price 0 u) (o : sdir a ⬝ᵥ u = 0) :
    Price 1000 ((srad y/srad x) • (flightJac i b y *ᵥ ktx 0 u) - clocks.turn a u) := by
  have d := h.pair.ratio.price.smul (h.transverse_step p o)
  rw [smul_sub, ← mul_smul, zero_add] at d
  have g := h.pair.ratio_spread.smul (price_rot (twist y) (Price.zero.ktx p))
  rw [sub_smul, one_smul, add_zero] at g
  exact (d.sub_trans g).sub_trans (h.angle p)

/-! ## Incorporating the unknown radial correction -/

lemma at_stub (h : Boarding i a b x y) : HolAt (stub i) a :=
  (h.ticket.stub_hol i).at_disc mem_disc_self

lemma out_step (h : Boarding i a b x y) (v) :
    difZ (out i) a v = flightJac i b y *ᵥ difZ (stub i) a v := by
  have j := h.ticket.stubs i
  have n := (sending i).atZ j
  have m := chart_push.atZ (h.ticket.holds i)
  have d := (((h.at_stub.hasDifZ v).comp n).comp m).difZ
  rw [h.corept, h.core, flight_apply, returned, jac_mulVec n, jac_mulVec m]
  exact d

lemma stub_step (h : Boarding i a b x y) (u : KV 3) :
    ∃ c : K, difZ (stub i) a (ktx 0 u) = (srad y/srad x) • ktx 0 u + c • dr b := by
  have d := (HasDifZ.const λ₀⁻¹).mul (time_diff (x := a) (v := ktx 0 u))
  rw [zero_mul, zero_add, show ktx 0 u 0 = 0 from rfl, mul_zero] at d
  have g := back_diff h.ticket.pos d
    ((h.at_stub.hasDifZ _).comp (rad_at (h.ticket.stubs i).round.pos))
  have e : (fun z => back z (λ₀⁻¹ * z 0) (srad (stub i z))) =ᶠ[nhdsZ a] stub i :=
    h.ticket.eventually.mono fun z k => by
      dsimp only
      rw [back, ← k.stub_dir i, ← stub_time (i := i), ← back, back_same (k.stubs i).round.pos]
  rw [(g.congr e).difZ, ksp_ktx, h.rad, h.bodypt, h.ticket.out_rad, dr_pair b, h.dir, h.core]
  simp only [along, ← ktx_add, zero_add]
  exact ⟨_, rfl⟩

lemma out_orth (h : Boarding i a b x y) (o : sdir a ⬝ᵥ u = 0) :
    dr x ⬝ᵥ difZ (out i) a (ktx 0 u) = 0 := by
  have m := (h.ticket.out_hol i).at_disc mem_disc_self
  rw [h.bodypt, ← jac_mulVec m, radius_deriv h.ticket.pos m
    (h.ticket.eventually.mono fun _ d => d.out_rad i), rad_dot, ksp_ktx, o]

lemma angular (h : Boarding i a b x y) (p : Price 0 u) (o : sdir a ⬝ᵥ u = 0) :
    Price 1000 (difZ (out i) a (ktx 0 u) - clocks.turn a u) := by
  obtain ⟨c, cd⟩ := h.stub_step u
  have e := h.out_step (ktx 0 u)
  rw [cd, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at e
  have d := h.out_orth o
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at d
  have j := (h.pair.ratio.price.mul (h.dr_transverse p o)).neg
  rw [← (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans d)), zero_add] at j
  have q := j.mul h.radial.low.inv
  rw [mul_inv_cancel_right₀ h.radial.ne_zero, neg_zero, add_zero] at q
  rw [e, add_sub_right_comm]
  refine (h.angular_flight p o).add ?_
  rw [flight_apply]
  exact (q.smul (h.pair.bay.returned h.flight_price)).mono (by karith)

end Boarding

lemma Deck.boarding (h : Deck a) (g : clocks.Close (-1) (a 0)) (i) :
    Boarding i a (stub i a) (out i a) (send i (stub i a)) :=
  ⟨h, g, rfl, rfl, rfl⟩

end Transverse

/-!
# Score and gradient

The null generator transforms up to scale, so remains exactly radial
in ticket coordinates. Control of label gradient through a pulse uses
the chart differential estimates.
-/

local notation "J" => Jac chart.pull
local notation "H" => Jac chart.push
local notation "P" => Wire.pen
local notation "centralMetric" => Launch.central Dress.z₀

lemma ticket_time (i x) : ticketed i x 0 = λ₀ * Wire.pen.q i (chart.pull x) := rfl

/-! ## Exact transformation -/

lemma inv_weight (r : K) (h : r ≠ 0) (g : KMat 4 4) :
    (r • g)⁻¹ = r⁻¹ • g⁻¹ := by
  have e : ((r • (1 : KMat 4 4)))⁻¹ = r⁻¹ • (1 : KMat 4 4) :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_assoc, one_mul, inv_smul_smul₀ h])
  have d := Matrix.mul_inv_rev (r • (1 : KMat 4 4)) g
  rwa [e, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at d

namespace Deck

lemma jac_left (h : Deck x) : H (chart.pull x) * J x = 1 := by
  rw [← jac_comp (chart_pull.atZ h) (chart_push.atZ h.to_core),
    jac_congr (g := fun y => y) (h.eventually.mono fun _ d => d.inverse), jac_id]

lemma jac_right (h : Deck x) : J x * H (chart.pull x) = 1 :=
  mul_eq_one_comm.mpr h.jac_left

lemma suit_inv (h : Deck x) :
    (suit x)⁻¹ = (chart.factor x)⁻¹ •
      (H (chart.pull x) * (centralMetric (chart.pull x))⁻¹ * (H (chart.pull x))ᵀ) := by
  rw [suit, weft]

  rw [inv_weight (chart.factor x) (pow_ne_zero _ h.unit.ne_zero), Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    ← Matrix.transpose_nonsing_inv, Matrix.inv_eq_left_inv h.jac_left, mul_assoc]

end Deck

variable (i : Bool)

def grad (x : KV 4) : KV 4 := Jac (ticketed i) x 0

def line (x : KV 4) : KV 4 := (suit x)⁻¹ *ᵥ grad i x

lemma Deck.jac_tag (h : Deck x) : Jac (tag i) x = Jac (recv i) (chart.pull x) * J x :=
  jac_comp (chart_pull.atZ h) ((receiving i).atZ h.to_core)

lemma Deck.grad_time (h : Deck x) : grad i x = λ₀ • (Jac (tag i) x 0 : KV 4) := by
  funext j
  have d := (HasDifZ.const λ₀).mul
    ((((h.tag_hol i).at_disc mem_disc_self).hasDifZ (Pi.single j 1)).apply 0)
  rw [zero_mul, zero_add] at d
  -- replace vector derivative component
  have e := ((((h.tag_hol i).at_disc mem_disc_self).hasDifZ (Pi.single j 1)).apply 0).difZ
  rw [← e] at d
  exact d.difZ

lemma Deck.grad_core (h : Deck x) :
    grad i x = λ₀ • ((J x)ᵀ *ᵥ (P).dq i (chart.pull x)) := by
  rw [h.grad_time, h.jac_tag, Matrix.mulVec_transpose]
  rfl

lemma Deck.line_core (h : Deck x) :
    J x *ᵥ line i x =
      ((chart.factor x)⁻¹ * λ₀) • (P).ray centralMetric i (chart.pull x) := by
  rw [line, h.suit_inv, h.grad_core, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, ← mul_smul, Matrix.mulVec_mulVec _ (_ * _ * _) (J x)ᵀ,
    mul_assoc (_ * _) _ (J x)ᵀ, ← Matrix.transpose_mul, h.jac_right,
    Matrix.transpose_one, mul_one, Matrix.mulVec_mulVec, ← mul_assoc, h.jac_right, one_mul]
  rfl

lemma Deck.null_tag (h : Deck x) (g : clocks.Close (-1) (ticketed i x 0)) :
    ∃ c : K, difZ (tag i) x (line i x) = c • dr (tag i x) := by
  have d := passage.null i _ h.to_core.shell (window g)
  rw [Pencil.defect, sub_eq_zero, ← jac_mulVec ((receiving i).atZ h.to_core)] at d
  rw [← jac_mulVec ((h.tag_hol i).at_disc mem_disc_self), h.jac_tag,
    ← Matrix.mulVec_mulVec, h.line_core, Matrix.mulVec_smul, d, ← mul_smul]
  exact ⟨_, rfl⟩

lemma dir_radial (h : 0 < srad x) (c : K) : difZ sdir x (c • dr x) = 0 := by
  rw [(dir_diff h _).difZ, dotProduct_smul, dr_dot_self h, smul_eq_mul, mul_one,
    ksp_smul, ← sdir_eq, sub_self, smul_zero]

lemma Deck.null (h : Deck x) (g : clocks.Close (-1) (ticketed i x 0)) :
    difZ (ticketed i) x (line i x) =
      (dr x ⬝ᵥ line i x) • dr (ticketed i x) := by
  obtain ⟨c, d⟩ := h.null_tag i g
  have a := ((h.tag_hol i).at_disc mem_disc_self).hasDifZ (line i x)
  rw [d] at a
  have t := (HasDifZ.const λ₀).mul (a.apply 0)
  rw [Pi.smul_apply, show dr (tag i x) 0 = 0 from rfl, smul_zero, mul_zero, zero_mul, zero_add] at t
  have v := (rad_diff h.pos _).smul (a.comp ((hol_dir (h.tags i).low).at_disc mem_disc_self))
  rw [dir_radial (h.tags i).round.pos, smul_zero, add_zero] at v
  rw [dr_pair (ticketed i x), h.ticket_dir, along]
  exact (ktx_diff t v).difZ

/-! ## Comparison gradient -/

lemma sign_eq : KSph.sign i = legSign i := by cases i <;> rfl

lemma sign_price : Price 0 (legSign i) := by
  cases i
  · exact Price.one.neg
  · exact Price.one

def coreLapse (y : KV 4) := 1 - size/srad y

def mouth (x : KV 4) := dt - (legSign i / clocks.lapse x) • dr x

lemma Deck.lapse_ex (h : Deck x) : ExactPrice 0 (clocks.lapse x) := by
  have l := Ann.lapse_lower size_pos h.black_size
  have p : Price 0 (2*size/srad x) := by kgrow [size_ex, h.low]
  change ExactPrice 0 (1 - 2*size/srad x)
  change 0.3 ≤ 1-2*size/srad x at l
  kgrow [p, l]

lemma chi_rad_price {ρ} (p : 0 ≤ ρ) (r : Price ρ (srad y)) :
    Price (ρ+ρ) (coreChi y - 2*srad y) := by
  have a : Price ρ (K.arctan (srad y)) := by
    simpa only [K.arctan_zero, sub_zero] using (r.sub (Price.zero (p := ρ))).arctan_sub
  have b := a.sub_sin
  rw [K.sin_arctan'] at b
  have d := (a.sub (Price.zero (p := ρ))).cos_sub
  rw [K.cos_zero] at d
  have e := r.mul d
  rw [mul_sub, mul_one] at e
  rw [coreChi, ← mul_sub]
  exact (((show Price 0 (2:K) from by zprice []).mul
    ((b.mono (by karith [p] : ρ+ρ ≤ _)).sub_trans e)).mono (by karith))

namespace Pair

lemma lapse (h : Pair x y) : Price 1000 (coreLapse y - clocks.lapse x) := by
  obtain ⟨ρ, g⟩ := h.deck.frame
  obtain ⟨a, b⟩ := h.radial_compare g.exact
  have d := chi_rad_price g.nonneg a.price
  have m : Price (1000-E+ρ+ρ) (srad x-2*srad y) :=
    (b.mono (by eprice [g.upper])).sub_trans (d.mono (by eprice []))
  change Price _ (1 - size/srad y - (1-2*size/srad x))
  rw [sub_sub_sub_cancel_left,
    div_sub_div _ _ h.deck.pos.ne' h.bay.round.pos.ne',
    show 2*size*srad y - srad x*size = size*(2*srad y - srad x) by karith]
  exact ((size_ex.price.mul m.sub_symm).div (g.exact.low.mul a.low)).mono (by karith)

lemma lapse_ex (h : Pair x y) : ExactPrice 0 (coreLapse y) :=
  ex_stays h.deck.lapse_ex h.lapse

lemma lapse_coeff (h : Pair x y) :
    Price 1000 (legSign i / clocks.lapse x - legSign i / coreLapse y) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub,
    inv_sub_inv h.deck.lapse_ex.ne_zero h.lapse_ex.ne_zero]
  exact ((sign_price _).mul (h.lapse.div
    (h.deck.lapse_ex.low.mul h.lapse_ex.low))).mono (by karith)

lemma approx_eq (y) :
    Passage.approx i y = dt - (legSign i / coreLapse y * scale y) • dr y := by
  rw [Passage.approx, sign_eq, scale_KSph, mul_comm (_ / coreLapse y), ← mul_div_assoc,
    mul_comm (legSign i)]
  rfl

lemma approx_price (h : Pair x y) : Price 0 (Passage.approx i y) := by
  rw [approx_eq]
  exact price_dt.sub (((((sign_price i).div h.lapse_ex.low).mul h.bay.round.scale_ex.price).smul
    (price_dr _)).mono (by karith))

lemma mouth_rad (h : Pair x y) (hv : Price 0 v) :
    Price 1000 (legSign i / clocks.lapse x * (dr x ⬝ᵥ returned y v)
      - legSign i / coreLapse y * scale y * (dr y ⬝ᵥ v)) := by
  have a := (h.lapse_coeff i).mul (rad_dot_price x (h.bay.returned hv))
  rw [sub_mul, add_zero] at a
  have b := ((sign_price i).div h.lapse_ex.low).mul (h.radial_step hv)
  rw [mul_sub, ← mul_assoc _ (scale y)] at b
  exact a.sub_trans (b.mono (by karith))

lemma mouth_step (h : Pair x y) (hv : Price 0 v) :
    Price 1000 (mouth i x ⬝ᵥ returned y v - Passage.approx i y ⬝ᵥ v) := by
  rw [mouth, approx_eq, sub_dotProduct, sub_dotProduct,
    dt_dotProduct, dt_dotProduct, smul_dotProduct, smul_dotProduct, sub_sub_sub_comm]
  exact (h.time_step hv).sub (h.mouth_rad i hv)

end Pair

namespace Deck

lemma mouth_pull (h : Deck x) (hv : Price 0 v) :
    Price 1000 (mouth i x ⬝ᵥ v - Passage.approx i (chart.pull x) ⬝ᵥ (J x *ᵥ v)) := by
  have d := h.pair.mouth_step i
    (((chart_pull.jac _ h).mulVec hv).mono (by karith))
  rwa [returned, Matrix.mulVec_mulVec, h.jac_left, Matrix.one_mulVec] at d

lemma grad_close (h : Deck x) (g : clocks.Close (-1) (ticketed i x 0)) :
    Price 1000 (grad i x - mouth i x) := by
  have u := passage.gradient i _ h.to_core.shell (window g)
  have r := (perf.lam.smul (from_sub (u.mono (by karith)) (h.pair.approx_price i)))
  rw [sub_smul, one_smul] at r
  have c : Price 0 (J x)ᵀ := fun s t => chart_pull.jac _ h t s
  have q := c.mulVec ((r.mono (by eprice [])).sub_trans u)
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ← h.grad_core, zero_add] at q
  refine q.sub_trans (Price.sub_symm (fun j => ?_))
  have v : Price 0 (Pi.single j 1 : KV 4) := by
    intro k; rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  have d := h.mouth_pull i v
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_single, dotProduct_single, mul_one, mul_one] at d
  exact d

lemma time_close (h : Deck x) :
    Price 1000 (ticketed i x 0 - (x 0 - legSign i * (srad x - K.pi/2))) := by
  let y := chart.pull x
  have d := passage.rough i y h.to_core.shell
  rw [sign_eq] at d
  have d' : Price 1000 ((P).q i y - y 0 + legSign i * (coreChi y - K.pi/2)) := d
  have q : Price 0 ((P).q i y - y 0) := ((receiving i).size _ h.to_core).apply 0
  have a := perf.lam.mul q
  have b := (sign_price i).mul h.gap
  have c := h.time.sub_symm
  change Price _ (λ₀ * y 0 - x 0) at c
  change Price _ (legSign i * (srad x-coreChi y)) at b
  rw [ticket_time]
  convert ((d'.add (a.mono (by eprice []))).add (b.mono (by eprice []))).add
    (c.mono signal_loud) using 1
  dsimp only [y]
  karith

end Deck
end Pencil

/-!
# Through the wall

Continuing metric periods through the halo, and caching.
-/

variable [Shade] [Spoke] [GenericAPI.SizeTheory] [TransferTheory] [FilterTheory]
attribute [local instance] aria

section Coasting

lemma sure : Sure (central Dress.z₀) :=
  (Spoke.tablet DressBasic.vol).sure

lemma edge_small : edge 6 ≤ 0.1 := by
  rw [edge, Aurora.OK.gap]
  kgrow [size_ex]

/-- Radial arc back to the original shell. -/
lemma Bay.cross (h : Bay y) :
    ∃ x ∈ shell6, ∃ p : K → KV 4, Arc p ∧
      Set.MapsTo p delta (disc (s 840) x) ∧
      (∀ t ∈ delta, 0 < t → p t ∈ shell6) ∧ y ∈ p '' delta := by
  rcases le_or_gt (srad y) 1 with e|e
  · have d : y ∈ shell6 := shell_iff.mpr ⟨h.core.1, e⟩
    exact ⟨y, d, _, .const y, fun _ _ => mem_disc_self, fun _ _ _ => d, 0, zero_mem_delta, rfl⟩
  let b := mon (s 840)
  have bp : 0 < b := mon_pos _
  have be : ExactPrice (s 840) b := .mon _
  have d (t : K) (ht : t ∈ delta) : High (s 840) (b*t) :=
    (be.price.mul_high (mem_delta.mp ht)).mono (by karith)
  have v := h.round.pos
  refine ⟨back y (y 0) 1, shell_iff.mpr ?_, fun t => back y (y 0) (1-b*t),
    (.ktx (.const _) ((Arc.sub (.const _) (.mul (.const _) .id)).smul (.const _))),
    ?_, ?_, (1-srad y)/b, ?_, ?_⟩
  · rw [back_rad v zero_lt_one]
    exact ⟨edge_small.trans (by karith), le_rfl⟩

  · intro t ht
    dsimp only
    rw [mem_disc, back, back, ← ktx_sub, sub_self, ← sub_smul, sub_sub_cancel_left]
    exact High.zero.ktx (((d _ ht).neg.smul_price (dir_price y)).mono (by karith))
  · intro t ht p
    have g : b*t < 0.1 := by kgrow [d _ ht]
    apply shell_iff.mpr
    dsimp only
    rw [back_rad v (by karith [g] : 0 < 1-b*t)]
    exact ⟨by karith [g, edge_small], by karith [bp*p]⟩
  · have g : Price (s 866) (1-srad y) := by
      have : srad y-1 ≤ mon (s 866) := by karith [h.max_rad]
      have : Price (s 866) (srad y-1) := by kgrow [this, sub_pos.mpr e]
      exact this.sub_symm
    exact (g.div be.low).high (by eprice [])
  · dsimp only
    rw [mul_div_cancel₀ _ bp.ne', sub_sub_cancel, back_same v]

lemma core_lift : LiftsOn (central Dress.z₀) harbor :=
  sure.regular.lifts.mono (fun _ h => by
    obtain ⟨_, d, _, _, m, _, _, t, rfl⟩ := Bay.cross h
    exact ⟨_, d, m t⟩)

lemma Bay.symm (h : Bay y) : (central Dress.z₀ y).IsSymm := by
  obtain ⟨_, d, _, g, m, i, _, t, rfl⟩ := h.cross
  have r := sure.regular.hol _ d g m
  exact r.transposeZ.eq_of_pos r (fun _ a b => sure.symm _ (i _ a b)) t

lemma shell_shift (hy : y ∈ shell6) (t) : shiftT t y ∈ shell6 :=
  shell_iff.mpr (by rw [srad_shiftT]; exact shell_iff.mp hy)

variable {j : K}

lemma Bay.repeat_core (h : Bay y) (hj : IntK j) :
    central Dress.z₀ (shiftT (j*loop) y) = central Dress.z₀ y := by
  obtain ⟨x, d, p, g, m, i, _, t, rfl⟩ := h.cross
  have g' : Arc (fun t => shiftT (j*loop) (p t)) := by
    simp only [shiftT_eq_add_smul]
    exact g.add (.const _)
  have m' : Set.MapsTo (fun t => shiftT (j*loop) (p t)) delta
      (disc (s 840) (shiftT (j*loop) x)) := by
    intro t ht
    dsimp only
    rw [mem_disc, shiftT_eq_add_smul, shiftT_eq_add_smul, add_sub_add_right_eq_sub]
    exact m ht
  exact (sure.regular.hol _ (shell_shift d _) g' m').eq_of_pos
    (sure.regular.hol _ d g m)
    (fun _ a b => repeats_shift sure.repeats (i _ a b) hj) t

lemma suit_lift : LiftsOn suit fleet :=
  (ratio_lift.pow 2).smul
    (lift_frame (lift_jac chart_pull.lift chart_pull.thick chart_pull.hol)
      (core_lift.comp chart_pull.lift chart_pull.maps))

lemma Deck.suit_symm (h : Deck x) : (suit x).IsSymm :=
  (frame_symm (Jac chart.pull x) h.to_core.symm).smul _

lemma Deck.suit_shift (h : Deck x) (hj : IntK j) :
    suit (shiftT (j*clocks.period) x) = suit x := by
  have d := slide_jac (t := j*clocks.period) (chart_pull.atZ h)
    (chart_pull.atZ (h.same (srad_shiftT _ _)))
    (h.eventually.mono (fun _ k => k.pull_period hj))
  unfold suit weft factor Weave.ratio
  rw [d, h.pull_period hj, h.to_core.repeat_core hj, srad_shiftT,
    kZ_scale (shiftT _ _), kZ_scale (chart.pull x)]
  simp only [scale, srad_shiftT]

lemma coat_stored : Stored 0 quay clocks.spacePer (cache suit) :=
  store clocks (fun _ h => h.suit_price) suit_lift le_rfl
    (fun _ h => h.suit_hol.mono (disc_anti quay_beam)) (fun _ h _ => h.suit_shift)

lemma dock_symm (x) : (dock suit x).IsSymm := by
  rcases le_or_gt 0 (slack x) with h|h
  · exact (deck_slack h).suit_symm.smul _
  rw [dock_zero h]
  exact Matrix.isSymm_zero

lemma coat_even (x) : evenM (cache suit x) = cache suit x := by
  have s : (cache suit x)ᵀ = cache suit x := dock_symm _
  rw [evenM, s, ← two_smul K, inv_smul_smul₀ (by karith : (2:K) ≠ 0)]

lemma cache_germ {A : Type} [AddCommGroup A] [Module K A] (f : KV 4 → A)
    (hx : x ∈ Aria.realm) : cache f =ᶠ[nhdsZ x] f :=
  (eventually_high_nhdsZ quay).mono fun _ d => cache_thick _ (born hx) d

end Coasting

/-!
# Completion of the nominal nest

We gather in the nest:

* ticks, labeling, pencils for both ray families
* calibrated metric
* optical fields already normalized for this calibrated metric
-/

variable [Tor.Actual] [Orb.Chart] [Tor.Actual.OK]

abbrev rootRate : ℝ := s 895

lemma rate_pos : 0 ≤ rootRate := by eprice []

def emit (a : KV 4) (i : Bool) : KV 4 := out i a - a

def collect (x : KV 4) (i : Bool) : KV 4 := ticketed i x - x

def seed : Seed K where
  toBooth := { Aria.booth with freq := Tor.Actual.pact.freq }
  charge := 0
  ink := 0
  cloth := cache suit
  send := cache emit
  recv := cache collect
  pot := 0
  face := Tor.Actual.pact.face
  loft := Tor.Actual.pact.loft

@[instance_reducible]
def nest : Nest where
  model := ⟨seed, Raw.ticks⟩

namespace Nominal

lemma emit_stored : Stored 0 quay clocks.spacePer (cache emit) := by
  refine store (f := emit) clocks (fun _ h i => h.out_size i)
    (.pi (fun i => (out_lift i).sub .id)) le_rfl
    (fun _ h _ g m i => (h.out_hol i g m).sub g) ?_
  intro a h j hj
  funext i
  rw [emit, h.out_shift i hj]
  exact shift_simplify ..

lemma collect_stored : Stored 0 quay clocks.spacePer (cache collect) := by
  refine store (f := collect) clocks (fun _ h i => h.ticket_size i)
    (.pi (fun i => (ticket_lift i).sub .id)) le_rfl
    (fun _ h _ g m i => (h.ticket_hol i g m).sub g) ?_
  intro a h j hj
  funext i
  rw [collect, h.ticket_shift i hj]
  exact shift_simplify ..

lemma booth : Tor.Actual.pact.toBooth = seed.toBooth := Tor.Actual.OK.form.booth

lemma pact : seed.pact = Tor.Actual.pact := by rw [Seed.pact, ← booth]; rfl

section
variable {A R B S : Type} [Reps A R] [Reps B S] [G.Deck A] [Add A] [Sub A]
  [Prices A] [Prices B] [Arcs A] [Arcs B]

lemma keep {r} {d : A} {f : A → B} (h : Stored 0 r d f) (e : r ≤ rootRate) :
    Stored (-rootRate) rootRate d f :=
  ⟨fun x => (h.price x).mono (neg_nonpos.mpr rate_pos),
   fun x => (h.hol x).mono (disc_anti e), h.tile, h.lift⟩

lemma zero [AddCommGroup B] [Module K B] [Cart B] (d : A) :
    Stored (-rootRate) rootRate d (0 : A → B) :=
  ⟨fun _ => .zero, fun _ => .const 0, fun _ _ _ => rfl, .const _⟩

end

lemma ready : seed.Ready (-rootRate) rootRate := by
  have c := Tor.Actual.OK.form.cargo
  have t : Tor.Actual.pact.toTicks = seed.toTicks := congrArg Booth.toTicks booth
  have w := c.freq
  have f := c.face
  have l := c.loft
  rw [t] at w f l
  have e : Tor.faceRate ≤ rootRate := by rw [Tor.faceRate]; eprice []
  have q : quay ≤ rootRate := by eprice []
  exact {
    charge := Price.zero
    wall := keep label_store q
    T := keep timer_store q
    boost := keep booster_stored (by eprice [])
    freq := keep w e
    ink := zero _
    cloth := keep coat_stored q
    send := keep emit_stored q
    recv := keep collect_stored q
    pot := zero _
    face := keep f e
    loft := keep l e }

lemma cloth (x) : seed.g x = cache suit x := coat_even x

lemma metric (hx : x ∈ Aria.realm) : seed.g x = suit x :=
  (cloth x).trans (cache_eq _ (born hx))

lemma suit_germ (hx : x ∈ Aria.realm) : seed.g =ᶠ[nhdsZ x] suit :=
  (cache_germ suit hx).mono fun _ h => (cloth _).trans h

lemma poised : Poised seed.toBooth seed.g (-1) (seed.slack^10) where
  ann x h n hn v i j :=
    tiny_abs ((((platform h).versus seed.toTicks rfl).congr
      ((suit_germ h).symm.sub (Filter.EventuallyEq.refl ..))).jet n hn v i j) (by eprice [])
  T x h i := by
    change |(cache timer x - dt) i| ≤ _
    rw [cache_eq timer (born h)]
    exact tiny_abs (timer_price (platform h) i) (by eprice [])

/-! ## Pencils on the realm -/

variable (i : Bool)

lemma same (hx : x ∈ Aria.realm) (e : srad y = srad x) : y ∈ Aria.realm :=
  ⟨by rw [e]; exact hx.1, by rw [e]; exact hx.2⟩

lemma wall (e : srad x = K.pi/2) : x ∈ Aria.realm := by
  rw [realm]
  constructor
  · rw [e]
    rw [mark]
    kgrow [size_ex, exact_gap, pi_l]
  · rw [e]
    karith [mon_pos hall]

lemma out_germ (h : a ∈ Aria.realm) : seed.pen.P i =ᶠ[nhdsZ a] out i :=
  (cache_germ emit h).mono fun y g => by
    change y + cache emit y i = _
    rw [g, emit, add_sub_cancel]

lemma ticket_germ (h : x ∈ Aria.realm) : seed.pen.Q i =ᶠ[nhdsZ x] ticketed i :=
  (cache_germ collect h).mono fun y g => by
    change y + cache collect y i = _
    rw [g, collect, add_sub_cancel]

lemma now {A : Type} {f g : KV 4 → A} (e : f =ᶠ[nhdsZ x] g) : f x = g x :=
  mem_of_mem_nhdsZ (x := x) (S := {y | f y = g y}) e

lemma p (h : a ∈ Aria.realm) : seed.pen.P i a = out i a :=
  now (out_germ i h)

lemma q (h : x ∈ Aria.realm) : seed.pen.Q i x = ticketed i x :=
  now (ticket_germ i h)

lemma q_time (h : x ∈ Aria.realm) : seed.pen.q i x = ticketed i x 0 :=
  congrFun (q i h) _

lemma dq (h : x ∈ Aria.realm) : seed.pen.dq i x = grad i x :=
  congrFun (jac_congr (ticket_germ i h)) 0

lemma ray (h : x ∈ Aria.realm) : seed.pen.ray seed.g i x = line i x := by
  rw [Pencil.ray, metric h, dq i h]; rfl

lemma score : ScoreP seed.toBooth seed.g seed.pen (-1) (· = 0) (· = 0) where
  p_rad i x h := sub_eq_zero.mpr (by rw [p i h, (platform h).out_rad])
  q_rad i x h := sub_eq_zero.mpr (by rw [q i h, (platform h).ticket_rad])
  pq i x h := sub_eq_zero.mpr (by
    rw [q i h, p i (same h ((platform h).ticket_rad i)), (platform h).on_out])
  qp i x h := sub_eq_zero.mpr (by
    rw [p i h, q i (same h ((platform h).out_rad i)), (platform h).on_return])
  wall i x e := sub_eq_zero.mpr (by
    have h := wall e
    rw [q i h, (platform h).wall_label i e, ← cache_eq label (born h)]
    rfl)
  null i x h g := by
    rw [q_time i h] at g
    rw [Pencil.defect, Pencil.speed, ray i h, difZ_congr (ticket_germ i h), q i h,
      (platform h).null i g, sub_self]

lemma fair : Fair seed.toBooth seed.pen (-1) (seed.slack^10) where
  q i x h := by rw [q_time i h]; exact tiny_abs ((platform h).time_close i) loud_smaller
  dq i x h g j := by
    rw [q_time i h] at g
    rw [dq i h]
    exact tiny_abs ((platform h).grad_close i g j) loud_smaller
  radial i a h g j := by
    rw [p i h]
    exact tiny_abs (((platform h).boarding g i).sight j) loud_smaller
  angular i a h g v o m j := by
    rw [Pencil.angular, difZ_congr (out_germ i h)]
    have l : Price 0 v := fun t => by kgrow [m t]
    exact tiny_abs (((platform h).boarding g i).angular l ((dotProduct_comm ..).trans o) j)
      loud_smaller

/-! ## Optics -/

lemma prism : Prism seed.toBooth seed.a (-1) (seed.slack ^10) := by
  have p := Tor.Actual.OK.prism
  rw [← pact] at p
  exact p

variable {z : TS K}

lemma scale_pos : 0 < seed.scale := sZ_pos

lemma shore (h : z ∈ seed.Band (-1)) : z ∈ seed.Shore (-3) := by
  obtain ⟨⟨a, b⟩, c, d, e, f⟩ := h
  have p : 0 ≤ z.I := K.sqrt_nonneg _
  exact ⟨⟨by karith [a], by karith [b]⟩, by karith [c], by karith [d],
    e.trans (by karith [scale_pos]), f.trans (by karith [scale_pos*p])⟩

lemma cost (h : 0 < -z.2.2 0) (l : |z.2.1 2| ≤ 1.55) : z.c ≤ 1 := by
  have p : 3.11 < K.pi := by kgrow [Real.pi_gt_d2]
  have q := K.cos_pos_of_abs_lt_pi_div_two (lt_of_le_of_lt l (by karith [p]))
  have m := (abs_le.mp (K.abs_cos_le_one (z.2.1 2))).2
  have d : -z.2.2 0 ≤ -(z.2.2 0 / K.cos (z.2.1 2)) := by
    rw [← neg_div, le_div_iff₀ q]
    karith [m*h]

  have u : -z.2.2 0 ≤ z.I := d.trans (by
    refine le_of_sq_le_sq ?_ (K.sqrt_nonneg _)
    rw [neg_sq, TS.I, K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact le_add_of_nonneg_right (sq_nonneg _))
  rw [TS.c, div_le_iff₀ (lt_of_lt_of_le h u), one_mul]
  exact u

lemma zone (h : z ∈ seed.Band (-1)) : z.loc ∈ Aria.zone := by
  obtain ⟨⟨a, _⟩, b, c, d, _⟩ := h
  have l : |z.2.1 2| ≤ 1.55 := b.trans (by karith)
  have u := cost (lt_of_lt_of_le (by karith) a) l
  have v : seed.boost (z.2.1 2) = Aurora.boost (z.2.1 2) :=
    booster_eq (l.trans (by karith))
  rw [v, abs_le] at d
  apply yard_iff.mpr
  refine ⟨?_, abs_le.mp l⟩
  change z.2.1 1 + Aurora.boost (z.2.1 2) ∈ Set.Icc (3 + _*seed.scale) (3 + _*seed.scale)
  exact ⟨by karith [d.1, c*scale_pos, scale_pos],
    by karith [d.2, u*scale_pos, scale_pos]⟩

lemma opt (h : z ∈ seed.Band (-1)) (g : seed.seat z ∈ Aria.realm) :
    seed.opt z = 0 := by
  have e := Tor.Actual.OK.form.equation
  rw [← pact] at e
  have d := e z (shore h)
  have m : Aria.sky z.loc = seed.sky seed.g z.loc := by
    unfold Booth.sky
    unfold Ticks.seat at g
    rw [metric g]
    exact agrees z.loc (zone h) g
  rw [Booth.pkl, m] at d
  exact d

end Nominal

theorem nest_ok :
    letI := nest
    Nest.OK := by
  let := nest
  exact {
    good := ⟨clocks_good, Raw.reads, Raw.good, _, _, Nominal.ready⟩
    ready := Nominal.ready
    booth := rfl
    metric := fun _ => Nominal.metric
    cloth := funext (fun x => (Nominal.cloth x).symm)
    time_back := fun _ h => (platform h).through_time
    q := fun i _ h => Nominal.q_time i h
    y := fun i x h => by
      change sdir (seed.pen.Q i x) = _
      rw [Nominal.q i h, (platform h).ticket_dir]
      rfl
    poised := Nominal.poised
    fair := Nominal.fair
    score := Nominal.score
    pact := Nominal.pact
    opt := fun _ => Nominal.opt
    prism := Nominal.prism }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tune.nest SmoothBranching.ADS.Ext.G.Tune.nest_ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune

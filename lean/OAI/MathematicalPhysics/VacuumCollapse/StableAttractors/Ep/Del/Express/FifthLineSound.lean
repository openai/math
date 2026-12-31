module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Schedule
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.LiftNet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Post
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenReprise
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelAction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBroom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelClock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelModes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTravel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex

/-!
# Sending a packet template (PLine.3)

For any scheduled launch, sound the modes of a two-component
physical template, realize the synthetic branch datum, and provide
the long-wave continuation (postage) with outgoing-slice match.

Highlights:
* `Through` to `SliceOK`: using aiming symbols on launch slice.
* `sound_valid`, `play`: the song and its launch identity.
* `long`: prescribed continuation including Cauchy match.
* `plot`, `sync`: dependence on input.

Next: `Fifth.Line.Correction`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Express

set_option autoImplicit false

noncomputable section

open ER Fifth

open scoped Dominance EvRW Price VDom
open Packet Line
open scoped Matrix.Norms.Elementwise Accelerate FastAdditive FastComplex

variable [Epoch]

section
variable [Cur]

/-- Time of the outgoing slice. Index launches by birth (`i.1` early
epoch) and ply (`m`, early or one of the late corrections). -/
def launch (i : BID) (m : Ply) : ℝ := m.launch i.1

/-- Selected branch symbol in the slice coordinates of `cpOp` (not
centered, unlike the Aim API). -/
def branch (i : BID) (m : Ply) (v : Fifth.Low) (w : PS.Z3) :=
  (target i.2 m).branch v (m.emit i.1) (center w)

/-- Sound a physical packet template. One note per frequency,
restoring the propagation normalization while removing the
emission price. The phases are in print coordinates, centered
on the packet axis. -/
def sound (i : BID) (m : Ply) (y : CMsg) : Song :=
  let b := birth i
  b.parcel.band.val.map fun k =>
    (b.freq (launch i m) (Net.eta k),
     (b.d (launch i m) ^ index / fee m.tint) • b.parcel.hear y k)

/-- Full branch datum for the continuation (synthetic; seed includes gauge). -/
def seed (i : BID) (m : Ply) (y : CMsg) (v : Fifth.Low) : Script :=
  cpOp (birth i) (launch i m) (branch i m v) y

/-- Long wave. -/
def continueWave (i : BID) (m : Ply) (y : CMsg) (v : Fifth.Low) : TenF :=
  arrive i (swell i (launch i m) v.lf (seed i m y v))

/-- Mail profile. -/
def mail (i : BID) (m : Ply) (y : CMsg) (v : Fifth.Low) : CLight :=
  post i (launch i m) v.lf (seed i m y v)

end

/-- Standing assumptions for packet work through `Fifth.Line.Correction`
(including print and planner inputs for choosing templates there). -/
class Kit : Prop where
  print : PrintKit
  planner : SamplePlan
  source : Fact (Source.Good cfg rates)
  schedule : Schedule
  post : PostKit
  screen : ScreenKit
  reprise : RepriseKit
  film : FlightFilm
  axis : Photo

attribute [scoped instance] Kit.source Kit.schedule Kit.post
  Kit.print Kit.planner Kit.screen Kit.reprise Kit.film Kit.axis

/-- To give continuation bounds for stitching: the packet-profile to field
estimate, applied to posted waves. -/
class SwellBounds : Prop where
  light {i : ℋ BID} {t : ℋ ℝ} {l : ℋ LF} {f : ℋ Script}
    (hi : Born i) (h : Posted i t l f 3000) (d : View K (X 4)) :
    Light d.bare 1e5 (arrive i (swell i t l f))

/-! ### Launch timing -/

variable [Kit] {i : ℋ BID}

theorem shape (hi : Born i) : Shape (birth i).parcel := (Schedule.list.proper hi).shape

theorem length (hi : Born i) : Ev (100 < slotLag) :=
  (Schedule.list.timed hi).time.mono fun h => h.1

theorem early_eq (hi : Born i) :
    Ev (launch i .early = (birth i).early) := by
  evt [hi, Schedule.list.early] with hi he
  exact (he i hi).symm

variable [Ladder]

/-- Late after early, still well before slot. -/
theorem start (hi : Born i) (m : Ply) : Start i (launch i m) := by
  have h : Ev (lag m ∈ Set.Icc 0 (0.1 * slotLag)) := by
    cases m with
    | early =>
      evt [length hi] with h
      rw [lag, show Ply.launch .early 0 = earlyTime 0 from rfl, sub_self]
      price only [h]
    | late j =>
      have : Ev (lag (.late j) / Real.log K.val ∈ Set.Icc 0 (0.1 * DP)) :=
        (Schedule.lag_cv j).eventually (Icc_mem_nhds (by price only) (by price only))
      evt [this] with h
      rw [Set.mem_Icc, le_div_iff₀ (Real.log_pos K.one_lt), div_le_iff₀ (Real.log_pos K.one_lt),
        zero_mul, mul_assoc] at h
      exact h
  evt [hi, Schedule.list.early, h] with hi he hlag
  unfold times launch
  rw [launch_eq, he i hi]
  price only [hlag]

theorem port (hi : Born i) (m : Ply) : AtLaunch i (launch i m) :=
  (PostKit.each hi).launch (start hi m)

theorem air (hi : Born i) (m : Ply) : Air (birth i) (launch i m) := by
  apply (Schedule.list.timed hi).flight
  evt [start hi m] with h
  unfold Birth.flight
  unfold times at h
  price only [h]

omit [Ladder] in
theorem seg_flight (hi : Born i) : Ev (seg (birth i) ⊆ (birth i).flight) := by
  evt [length hi] with h
  unfold seg Birth.slot Birth.flight
  intro t ht; price only [h, ht]

/-! ### Frequencies

Scheduled pitch and actual launch frequency scale differ only by a
factor in a very small fixed band. All modes are within the wider
band and angularly near-straight.
-/

omit [Kit] in
theorem rates_p (m : Ply) :
    m.tint.r = p ∧ 0.99*p < m.tint.x ∧ m.tint.x ≤ p := by
  -- Don't generate equation lemmas for the privately imported sparse match in Tint.r.
  constructor
  · cases m <;> rfl
  · cases m <;> simp only [Ply.tint, Tint.x] <;> price only

omit [Kit] in
theorem rate_h (m : Ply) : m.tint.h = 0.001 * α * p := by
  rw [Tint.h, (rates_p m).1]

omit [Epoch] [Kit] [Ladder] in
theorem mag_of_ratio {x y : ℋ ℝ} {r a b : ℝ} (hy : K.Mag r y)
    (h : Ev (x / y ∈ Set.Icc a b)) (ha : 0 < a) : K.Mag r x := by
  have : K.Mag 0 (x / y) := by
    suffices ∀ z : ℋ ℝ, Ev (z ∈ Set.Icc a b) → K.Mag 0 z from this _ h
    intro z hz
    vdom [hz, ha]
  dominance only [this, hy]

omit [Ladder] in
theorem mag_L (hi : Born i) (m : Ply) :
    K.Mag m.tint.x ((birth i).L (launch i m)) := by
  exact mag_of_ratio (Schedule.target_valid i.2 m).mag (Schedule.freq hi m) one_pos

theorem band (m : Ply) (n : ℋ ℕ) {k : ℋ (X 3)}
    (hr : Ev (-k 0 / (target n m).L ∈ Set.Icc 0.79 1.21))
    (ht : K.Bd (0.84*p) (X.tail k)) :
    Aim.Band (target n m) m.tint k := by
  refine ⟨hr, ?_⟩
  simp only [Aim.dir, target_w]
  have hm := mag_of_ratio (Schedule.target_valid n m).mag hr (by norm_num)
  have h : K.Bd (-m.tint.h) ((-k 0)⁻¹ • X.tail k) := by
    rw [rate_h]
    dominance only [ht, hm, (rates_p m).2.1]
  have e : Ev ((-k 0)⁻¹ • k - X.cons (-1) 0 = X.cons 0 ((-k 0)⁻¹ • X.tail k)) := by
    evt [hm.2.ne_zero] with he
    apply X.ext_tail <;> simp [neg_ne_zero.mp he]
  evrw [e]
  exact .cons .zero h

theorem band_near (hi : Born i) (m : Ply) {k : ℋ (X 3)}
    (hk : NearFreq (birth i) (launch i m) k) :
    Aim.Band (target i.2 m) m.tint k := by
  refine band _ _ ?_ hk.2
  evt [hk.1, Schedule.freq hi m, (mag_L hi m).2.ne_zero] with h r e
  rw [← div_mul_div_cancel₀ e]
  suffices ∀ a b : ℝ, a ∈ Set.Icc 0.88 1.12 → b ∈ Set.Icc 1 1.01 →
      a*b ∈ Set.Icc 0.79 1.21 from this _ _ h r
  intro a b ha hb
  price only [ha, hb]

theorem band_radial (m : Ply) (n : ℋ ℕ) {w : ℋ (X 2)}
    (hw : K.Bd (-0.5*p) w) {t : ℋ ℝ} (ht : K.PlotDom .laur t) :
    Aim.Band (target n m) m.tint (t • (target n m).L • X.cons (-1) w) := by
  apply band
  · evt [show Ev (t ∈ Set.Icc 0.8 1.2) from ht, (Schedule.target_valid n m).pos] with h hp
    change -(t * ((target n m).L * -1)) / (target n m).L ∈ _
    rw [mul_neg_one, mul_neg, neg_neg, mul_div_cancel_right₀ _ hp.ne']
    price only [h]
  · change K.Bd _ (t • (target n m).L • w)
    dominance only [hw, ht.bd, (Schedule.target_valid n m).mag, (rates_p m).2.2]

omit [Kit] in
theorem margin {x : ℋ (X 3)} (hx : NearPos x) :
    K.Bd (-0.8*l) (x - Cyl.focus) := by
  unfold NearPos pslope at hx
  exact hx.mono (by price only)

/-- Aiming symbol, through the zone, regular and Laurent radially. -/
structure Through (i : ℋ BID) (m : Ply)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℋ (PS.Z3 → E)) (r : ℝ) : Prop where
  sym (w : ℋ PS.Z3) : Aim.Zone (target i.2 m) m.tint w →
    K.ASym m.tint.cap r g w
  radial (w : ℋ PS.Z3)
      (_ : ∀ t : ℋ ℝ, K.PlotDom .laur t → Aim.Zone (target i.2 m) m.tint (w.1, t • w.2)) :
    K.Plot .laur (fun t => g (w.1, t • w.2))

namespace Through
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : Ply} {g : ℋ (PS.Z3 → E)} {r : ℝ} {x : ℋ (X 3)}

omit [Epoch] [Kit] [Ladder] in
theorem center_eq (w : PS.Z3) : center w = w + (-Cyl.focus, 0) := by
  simp [center, Prod.ext_iff, sub_eq_add_neg]

theorem slice (hg : Through i m g r) (hi : Born i)
    (hx : K.Bd (-0.8*l) (x - Cyl.focus))
    (k : ℋ (X 3)) (hk : NearFreq (birth i) (launch i m) k) :
    K.g.Sym ⊤ (g ∘ center) (x, k) cpCaps (K.val ^ r) := by
  have h := hg.sym (center (x, k)) ⟨hx, band_near hi m hk⟩
  simp only [Function.comp_def, center_eq] at h ⊢
  apply h.translate.cost
  intro a
  cases a <;> simp only [Tint.cap, cpCaps, Sum.elim_inl, Sum.elim_inr, rate_h, pslope]
  · dominance only
  · dominance only [(rates_p m).2.1]

theorem ray (hg : Through i m g r) (hi : Born i)
    (hx : K.Bd (-0.8*l) (x - Cyl.focus)) :
    RayPoly (birth i) (launch i m) (g ∘ center) x := by
  intro w hw
  refine ⟨(target i.2 m).L / (birth i).L (launch i m), ?_, ?_⟩
  · evt [Schedule.freq hi m] with h
    rw [← inv_div]
    have : ∀ a : ℝ, a ∈ Set.Icc 1 1.01 → a⁻¹ ∈ Set.Icc 0.96 1.04 := by
      intro a ha; price only [ha]
    exact this _ h
  · apply (hg.radial (x - Cyl.focus, (target i.2 m).L • X.cons (-1) w)
      (fun _ ht => ⟨hx, band_radial m i.2 hw ht⟩)).congr
    intro u _
    evt [(mag_L hi m).2.ne_zero] with h
    simp [center, mul_assoc, h, smul_smul]

theorem ok (hg : Through i m g r) (hi : Born i) :
    SliceOK (birth i) (launch i m) (g ∘ center) r :=
  ⟨fun _ k hx => hg.slice hi (margin hx) k, fun _ hx => hg.ray hi (margin hx)⟩
end Through

/-- A phase-space point in absolute slice coordinates,
suitable for the launch calibration. -/
structure Mode (i : ℋ BID) (m : Ply) (w : ℋ PS.Z3) : Prop where
  pos : NearPos w.1
  freq : NearFreq (birth i) (launch i m) w.2

theorem mode (hi : Born i) (m : Ply) {x : ℋ (X 3)}
    (hx : Ev (x ∈ (birth i).parcel.box))
    {k : ℋ Net.Key} (hk : Ev (k ∈ (birth i).parcel.band)) :
    Mode i m ((birth i).pos (launch i m) x, (birth i).freq (launch i m) (Net.eta k)) :=
  ⟨(air hi m).near_pos (shape hi) hx, (air hi m).near_freq (shape hi) hk⟩

section
variable {m : Ply} {w : ℋ PS.Z3}

theorem Mode.zone (hw : Mode i m w) (hi : Born i) :
    Aim.Zone (target i.2 m) m.tint (center w) :=
  ⟨margin hw.pos, band_near hi m hw.freq⟩

theorem Mode.core (hw : Mode i m w) (hi : Born i) :
    Aim.Core (target i.2 m) m.tint (center w) := by
  refine ⟨?_, (hw.zone hi).2⟩
  change K.Bd _ (w.1 - Cyl.focus - 0)
  rw [rate_h]
  simp only [sub_zero]
  exact Scale.Bd.mono hw.pos (by unfold pslope; price only)
end

/-! ### The propagated launch -/

variable {v : ℋ Fifth.Low}

omit [Ladder] in
theorem report (i : ℋ BID) (m : Ply) :
    Aim.Report (target i.2 m) m.tint :=
  ScreenKit.report (Schedule.target_valid i.2 m)

omit [Ladder] in
theorem aim_branch (i : ℋ BID) (m : Ply) (hv : Low.Good v) (j : ℋ ℤ) :
    Through i m ((target i.2 m).branch v j) 2000 where
  sym w hw := by
    by_cases hm : m.tint = .act
    · exact ((report i m).branch hv j hw 1000 le_rfl (.inl ⟨hm, hv.drive⟩)).mono (by dominance only)
    · exact ((report i m).branch hv j hw 0 (by norm_num) (.inr ⟨hm, rfl⟩)).mono (by dominance only)
  radial := (report i m).radial hv j

theorem branch_ok (hi : Born i) (m : Ply) (hv : Low.Good v) :
    SliceOK (birth i) (launch i m) (branch i m v) 2000 :=
  (aim_branch i m hv _).ok hi

omit [Ladder] in
theorem disp_ok (i : ℋ BID) (m : Ply) (hv : Low.Good v) (j : ℋ ℤ) :
    Through i m ((target i.2 m).displacement m.tint v j) 2000 ∧
    Through i m ((target i.2 m).velocity m.tint v j) 2000 := by
  have ha := Schedule.target_valid i.2 m
  exact ⟨⟨fun _ h => (RepriseKit.sym ha hv j h).1, fun _ h => (RepriseKit.radial ha hv j _ h).1⟩,
    ⟨fun _ h => (RepriseKit.sym ha hv j h).2, fun _ h => (RepriseKit.radial ha hv j _ h).2⟩⟩

omit [Ladder] in
theorem axis_lf {t : ℋ ℝ} {x : ℋ (X 4)} (hx : AxisBox t x) :
    lfView.has (chart x) :=
  let sub : (workV 20).Sub (workV 55) :=
    View.of_sub (ev_mono_work (Ev.all (by norm_num)))
  (sub _ (FlightFilm.axis_work hx)).1

omit [Ladder] in
theorem range (i : ℋ BID) {r s : ℝ} {h : ℋ LF} (hf : lfView.Band 0 z r h)
    (hrs : r ≤ s) : RangeLF i s h :=
  fun _ _ _ hx => (hf.set_sym (Epoch.tiny_pos _).le _ (axis_lf hx)).kmono hrs

theorem quiet (i : ℋ BID) (hv : Low.Good v) : Quiet i v.lf :=
  range i hv.lf (by price only)

/-- Admissible two-component template for the physical block. -/
abbrev Message (i : ℋ BID) (y : ℋ CMsg) :=
  Packed (birth i).parcel y (K.val ^ (71 : ℝ))

variable {y : ℋ CMsg}

theorem seed_packed (hi : Born i) (m : Ply) (hy : Message i y)
    (hv : Low.Good v) :
    Packed (birth i).parcel (seed i m y v) (K.val ^ (3000:ℝ)) :=
  (hy.cp (shape hi) (air hi m) (branch_ok hi m hv)).mono (by dominance only)

theorem init (hi : Born i) (m : Ply) (hy : Message i y) (hv : Low.Good v) :
    Initial i (seed i m y v) :=
  (seed_packed hi m hy hv).mono (by dominance only)

theorem posted (hi : Born i) (m : Ply) (hy : Message i y) (hv : Low.Good v) :
    Posted i (launch i m) v.lf (seed i m y v) 3000 :=
  (port hi m).posted (quiet i hv) (by norm_num) (seed_packed hi m hy hv)

/-! ### Valid sound and its launch identity -/

omit [Ladder] in
theorem index_gap : index ∈ Set.Icc (s - 2) s := by
  have h := Kit.source.out.m_bounds
  rw [Cyl.Rates.s, Schedule.rate_eq, ← s] at h
  unfold index
  price only [h]

theorem compensation (hi : Born i) (m : Ply) :
    K.Bd 1 ((birth i).d (launch i m) ^ index / fee m.tint) := by
  have hd : K.Bd (2*a - m.tint.x) ((birth i).d (launch i m)) := by
    have hm := mag_L hi m
    unfold Birth.L at hm
    dominance only [hm, (shape hi).tone_hi]
  have hp : 0 ≤ index := by price only [index_gap]
  have h : index * (2*a - m.tint.x) + s*m.tint.x ≤ 1 := by
    rw [mul_sub, sub_add_eq_add_sub, add_sub_assoc, ← sub_mul]
    have u : index * (2*a) ≤ s * (2*a) :=
      mul_le_mul_of_nonneg_right index_gap.2 (by price only)
    have v : (s - index) * m.tint.x ≤ 2 * p :=
      mul_le_mul (by price only [index_gap]) (rates_p m).2.2
        (by price only [(rates_p m).2.1]) (by norm_num)
    exact (add_le_add u v).trans (by price only)
  have hd0 : Ev (0 ≤ (birth i).d (launch i m)) := Ev.all (Birth.d_pos ..).le
  unfold fee Tint.price
  dominance only [hd, hd0, hp, h]

theorem d_power (hi : Born i) (m : Ply) :
    K.Modt ((birth i).d (launch i m) ^ index) := by
  have h := compensation hi m
  unfold fee at h
  dominance only [h]

theorem band_size (hi : Born i) :
    K.Bd 1 ((birth i).parcel.band.card : ℋ ℝ) := by
  have h := (shape hi).band_size
  unfold Net.rad at h
  dominance only [h]

theorem hear (hi : Born i) (hy : Message i y) (k : ℋ Net.Key) :
    K.Bd 71 ((birth i).parcel.hear y k) := by
  have h := hy.hear_bound (shape hi) k
  unfold Net.rad at h
  dominance only [h]

theorem sound_valid (hi : Born i) (m : Ply) (hy : Message i y) :
    Song.Valid (sound i m y) (target i.2 m) m.tint := by
  have h (n : ℋ Note) (hn : Ev (n ∈ sound i m y)) :
      Aim.Band (target i.2 m) m.tint n.1 ∧ K.Bd 100 n.2 := by
    simp only [sound, Multiset.mem_map, Ev.exists_iff, Ev.and_iff] at hn
    obtain ⟨k, hk, e⟩ := hn
    evrw [← e]
    refine ⟨band_near hi m ((air hi m).near_freq (shape hi) hk), ?_⟩
    exact ((compensation hi m).smul (hear hi hy k)).mono (by norm_num)
  refine ⟨?_, fun n hn => (h n hn).1, fun n hn => (h n hn).2⟩
  simp only [sound, Multiset.card_map]
  exact (band_size hi).mono (by norm_num)

def pairMap : (IdS → ℂ) →L[ℝ] Ten ℝ :=
  (2:ℝ) • (ContinuousLinearMap.pi fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j))

omit [Epoch] [Kit] [Ladder] in
theorem pair_eq : realPair = ⇑pairMap := rfl

section
omit [Kit] [Ladder]
variable [Cur]

omit [Cur] in
theorem phase (b : Birth) (t : ℝ) (x η : X 3) :
    (b.pos t x - Cyl.focus) ⬝ᵥ b.freq t η = η ⬝ᵥ x := by
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.sub_apply, Birth.pos_apply, Birth.freq_apply, add_sub_cancel_left]
  have := b.scale_pos t j
  field_simp

theorem play (i : BID) (m : Ply) (y : CMsg) (g : PS.Z3 → Matrix IdS (Fin 2) ℂ)
    (x : X 3) :
    fee m.tint • Aim.re2 ((sound i m y).play g ((birth i).pos (launch i m) x - Cyl.focus))
      = (birth i).d (launch i m)^index •
        realPair (cpOp (birth i) (launch i m) (g ∘ center) y x) := by
  rw [show (Aim.re2 (ι := IdS)) = realPair from rfl, pair_eq]
  rw [← map_smul, ← map_smul]
  apply congrArg
  simp only [sound, Song.play, Multiset.map_map, Function.comp_def,
    phase, Matrix.mulVec_smul, cpOp]
  rw [← Finset.sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp : fee m.tint ≠ 0 := (Real.rpow_pos_of_pos K.pos _).ne'
  rw [smul_comm (Complex.exp _), smul_smul, mul_div_cancel₀ _ hp]
  rfl

theorem prod_center {A B C : Type} [PS.Join A B C] [AddCommMonoid C] [SMul ℂ C]
    (f : PS.Z3 → A) (g : PS.Z3 → B) :
    cpPlan.prod 1 f g ∘ center = cpPlan.prod 1 (f ∘ center) (g ∘ center) := by
  funext z
  simp only [Function.comp_def, PS.Plan.prod, center, add_sub_right_comm]

-- Symbol factors in absolute coordinates.

def D (i : BID) (m : Ply) (v : Fifth.Low) :=
  (target i.2 m).displacement m.tint v (m.emit i.1) ∘ center

def V (i : BID) (m : Ply) (v : Fifth.Low) :=
  (target i.2 m).velocity m.tint v (m.emit i.1) ∘ center

omit [Cur] in
theorem p_scope (m : Ply) : m.tint.scope = pScope := by cases m <;> rfl

theorem D_eq (i : BID) (m : Ply) (v : Fifth.Low) :
    D i m v = cpPlan.prod 1 (put (launch i m) v.lf) (branch i m v) := by
  rw [D, Aim.displacement, p_scope, show pScope.plan = cpPlan from rfl, prod_center]
  rfl

theorem V_eq (i : BID) (m : Ply) (v : Fifth.Low) :
    V i m v = cpPlan.prod 1 (fly (launch i m) v.lf) (D i m v) := by
  rw [V, Aim.velocity, p_scope, show pScope.plan = cpPlan from rfl, prod_center]
  rfl
end

/-!
### Cauchy match

First at box points: compose the lift and velocity symbols by
the stencil law for localized profiles. Then verify off the box.
-/

section
variable (hi : Born i) (m : Ply) (hy : Message i y) (hv : Low.Good v)
  {x : ℋ (X 3)}
include hi hy hv

theorem box_D (hx : Ev (x ∈ (birth i).parcel.box)) :
    Dust
      (cpOp (birth i) (launch i m) (put (launch i m) v.lf) (seed i m y v) x -
       cpOp (birth i) (launch i m) (D i m v) y x)
      (K.val ^ (71 : ℝ)) := by
  simp only [D_eq]
  exact hy.cp_assoc (shape hi) (air hi m) ((port hi m).put_sym (quiet i hv)).sym
    (branch_ok hi m hv) hx (fun u v w => (Matrix.mulVec_mulVec w u v).symm)

theorem box_V (hx : Ev (x ∈ (birth i).parcel.box)) :
    K.Negl
      (cpOp (birth i) (launch i m) (fly (launch i m) v.lf)
        (cpOp (birth i) (launch i m) (put (launch i m) v.lf) (seed i m y v)) x -
       cpOp (birth i) (launch i m) (V i m v) y x) := by
  have hf := (port hi m).fly_sym (quiet i hv)
  have hd : SliceOK (birth i) (launch i m) (D i m v) 2000 :=
    (disp_ok i m hv _).1.ok hi
  simp only [V_eq]
  refine Scale.Negl.trans ?_ ((hy.cp_assoc (shape hi) (air hi m) hf.sym hd hx
    (fun u v w => (Matrix.mulVec_mulVec w u v).symm)).negl (by dominance only))
  simp only [← cpOp_sub_right]
  refine (cp_right_dust (s := K.val ^ (71 : ℝ)) (shape hi) ?_ ?_).negl (by dominance only)
  · intro k hk
    have hw := mode hi m hx hk
    exact (Scale.Bd.of_dom (hf.sym _ _ hw.pos hw.freq).val).modt
  · intro _ hu
    exact box_D hi m hy hv hu
end

omit [Epoch] [Kit] [Ladder] in
theorem negligible_pair {u : ℋ (IdS → ℂ)} (hu : K.Negl u) :
    K.Negl (pairMap u) :=
  fun r => ((K.const_bd pairMap).clm_apply (hu r)).mono (by simp)

omit [Kit] [Ladder] in
theorem pos_uncom (b : Birth) (x : X 4) :
    b.pos (x 0) (X.tail (b.uncom x)) = X.tail x := by
  have h := b.com_cons (b.uncom x 0) (X.tail (b.uncom x))
  change b.pos (b.uncom x 0) _ = _
  simpa [Birth.com_uncom] using congrArg X.tail h.symm

open Filter Topology

omit [Kit] [Ladder] in
theorem of_arrive [Cur] {i : BID} {f : CLight} {x : X 4} (h : arrive i f x ≠ 0) :
    f ((birth i).uncom (chartInv x)) ≠ 0 :=
  fun e => h (by rw [arrive, e, pair_eq, map_zero])

theorem off_germ (hi : Born i) (m : Ply) (hy : Message i y) (hv : Low.Good v)
    {x : ℋ (X 3)} (hx : Ev (x ∉ (birth i).parcel.box)) :
    Ev (pullTen (fromPrint m.tint.sender (m.emit i.1)) (continueWave i m y v) =ᶠ[
      𝓝 (slicePt i (launch i m) x)] 0) := by
  evt [hx, (posted hi m hy hv).swell_supp, (shape hi).cage_box, Photo.data]
    with hx hs hc hp
  let a := vertexAt m.tint.sender (m.emit i.1)
  let pt := slicePt i (launch i m) x
  let f z := X.tail ((birth i).uncom (z + a))
  have ct : ContinuousAt f pt :=
    X.continuous_tail.continuousAt.comp
      ((Wedge.uncom_reg _ _ _ _).continuousAt.comp (continuousAt_id.add continuousAt_const))
  have e : f pt = x := by
    have : pt + a = (birth i).com (X.cons (launch i m) x) := by
      rw [Birth.com_cons]
      apply X.ext_tail <;>
        simp [pt, a, slicePt, launch, Ply.launch, atSlice, vertexAt]
    dsimp only [f]
    rw [this, Birth.uncom_com, X.tail_cons]
  have h : f pt ∈ (birth i).parcel.cageᶜ :=
    fun hh => hx (e ▸ interior_subset (hc hh))
  filter_upwards [ct.eventually ((birth i).parcel.closed_cage.isOpen_compl.eventually_mem h)]
    with z hz
  have hz' : continueWave i m y v (fromPrint m.tint.sender (m.emit i.1) z) = 0 := by
    by_contra hn
    have h := (hs _ (of_arrive hn)).1
    rw [sub_eq_iff_eq_add.mp (hp.to_from _ _ z)] at h
    exact hz h
  rw [pullTen_eq, hz', map_zero, Pi.zero_apply]

theorem tile (hi : Born i) (m : Ply) {x : ℋ (X 3)}
    (hx : K.Bd (-0.8*l) ((birth i).pos (launch i m) x - Cyl.focus)) :
    Ev (x ∈ Net.tile) := by
  have hm : K.Bd (2*p) x := by
    apply Scale.Bd.pi
    intro j
    have h := hx.coord j
    simp only [Pi.sub_apply, Birth.pos_apply, add_sub_cancel_left] at h
    dominance only [h, (air hi m).scale_low j, (air hi m).2]
  change Ev (‖x‖ ≤ Real.pi * K.val ^ (3*p))
  dominance only [hm, Real.pi_pos]

theorem tiny_depth (hi : Born i) (m : Ply) {x : ℋ (IdS → ℂ)} (hx : K.Negl x) :
    K.Negl ((birth i).d (launch i m)^index • pairMap x) := by
  dominance only [d_power hi m, negligible_pair hx]

/-- Slice match (for either Cauchy datum). Trace on the parcel box
via posting and symbol calculus; both sides zero in powers off it by
wave support and off-box estimate. -/
theorem match_sound (hi : Born i) (m : Ply) (hy : Message i y)
    {field : ℋ TenF} {g : ℋ (PS.Z3 → Matrix IdS (Fin 2) ℂ)}
    {r : ℝ} (hg : Through i m g r) (trace : ℋ (X 3 → IdS → ℂ))
    (match_box : ∀ x : ℋ (X 3), Ev (x ∈ (birth i).parcel.box) →
      K.Negl (field (slicePt i (launch i m) x) -
        (birth i).d (launch i m)^index • realPair (trace x)))
    (op_box : ∀ x : ℋ (X 3), Ev (x ∈ (birth i).parcel.box) →
      K.Negl (trace x - cpOp (birth i) (launch i m) (g ∘ center) y x))
    (off_box : ∀ x : ℋ (X 3), Ev (x ∉ (birth i).parcel.box) →
      Ev (field (slicePt i (launch i m) x) = 0))
    (u : ℋ (X 3)) (hu : K.Bd (-0.8*l) u) :
    K.Negl (field (X.cons 0 u) - fee m.tint • Aim.re2 ((sound i m y).play g u)) := by
  -- Pull comparison point back to comoving coordinates.
  obtain ⟨x, rfl⟩ : ∃ x : ℋ (X 3), @u = fun [Cur] => (birth i).pos (launch i m) x - Cyl.focus := by
    use X.tail ((birth i).uncom (X.cons (launch i m) (u + Cyl.focus)))
    funext c
    simpa using congrArg (· - Cyl.focus)
      (pos_uncom (birth i) (X.cons (launch i m) (u + Cyl.focus))).symm
  simp only [play]
  by_cases hx : Ev (x ∈ (birth i).parcel.box)
  · refine (match_box x hx).trans ?_
    rw [pair_eq]
    simp only [← smul_sub, ← map_sub]
    exact tiny_depth hi m (op_box x hx)
  · have ho := Ev.not_iff.mpr hx
    rw [pair_eq]
    refine .sub (.congr .zero ((off_box x ho).mono Eq.symm)) (tiny_depth hi m ?_)
    exact (hy.cp_off (shape hi) (air hi m) (hg.slice hi hu) (hg.ray hi hu)
      (tile hi m hu) ho).negl (by dominance only)

/-! ### The continuation -/

omit [Kit] [Ladder] in
theorem print_launch [Cur] (i : BID) (m : Ply) :
    launch i m = printTime m.tint.sender + mark (m.emit i.1) := rfl

theorem seg_width (hi : Born i) (m : Ply) {t : ℋ ℝ}
    (ht : Ev (t ∈ seg (birth i))) :
    ordinary.Dom (t - mark (m.emit i.1)) (Real.log K.val) := by
  have hf : Ev (t ∈ (birth i).flight) := by
    evt [ht, seg_flight hi] with ht h
    exact h ht
  have h : Ev (|t - mark (m.emit i.1)| ≤ Δ + 3 * slotLag) := by
    evt [hf, start hi m, Schedule.window] with hf hs hw
    unfold Birth.flight at hf
    unfold times at hs
    rw [print_launch] at hs
    price only [hf, hs, hw m.tint.sender]
  have hu : Ev (1 ≤ Real.log K.val) := K.log_tendsto.eventually (eventually_ge_atTop _)
  unfold slotLag at h
  dominance only [h, hu]

omit [Kit] [Ladder] in
theorem after_unit (c : Tint) (j : ℋ ℤ) {x : ℋ (X 4)} (hx : (after c j).has x) :
    Ev (atSlice c j - 1 ≤ x 0) := by
  evt [hx.2] with h
  exact (sub_le_sub_left (Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le (by norm_num)) _).trans h

section
variable (hi : Born i) (m : Ply) (hy : Message i y) (hv : Low.Good v)
include hi hy hv

theorem wave_location {x : ℋ (X 4)}
    (hx : ¬ K.Negl (continueWave i m y v x)) :
    Ev (x 0 ∈ seg (birth i)) ∧
    K.Bd (-0.8*l) (X.tail (toPrint m.tint.sender (m.emit i.1) x)) := by
  let a : ℋ (X 3) := X.tail ((birth i).uncom (chartInv x))
  have hn : Ev (continueWave i m y v x ≠ 0) := Ev.not_iff.mpr fun h =>
    hx (Scale.Negl.zero.congr (h.mono Eq.symm))
  have h : Ev (a ∈ (birth i).parcel.box ∧ x 0 ∈ seg (birth i)) := by
    evt [hn, (posted hi m hy hv).swell_supp, (shape hi).cage_box] with hn hs hc
    obtain ⟨hc', ht⟩ := hs _ (of_arrive hn)
    exact ⟨interior_subset (hc hc'), ht⟩
  refine ⟨(Ev.and_iff.mp h).2, ?_⟩
  have ha : Air (birth i) (x 0) := (Schedule.list.timed hi).flight (by
    evt [h, seg_flight hi] with h hf
    exact hf h.2)
  refine (margin (ha.near_pos (shape hi) (Ev.and_iff.mp h).1)).congr (Ev.all ?_)
  intro _
  change (birth i).pos (chartInv x 0) (X.tail ((birth i).uncom (chartInv x))) - _ = _
  rw [pos_uncom]
  rfl

theorem near_before {x : ℋ (X 4)}
    (hx : (after m.tint (m.emit i.1)).has x)
    (ht : Ev (x 0 ≤ atSlice m.tint (m.emit i.1)))
    (hn : ¬ K.Negl (continueWave i m y v x)) :
    K.Bd (-0.8*l) (toPrint m.tint.sender (m.emit i.1) x) := by
  have ht' : K.Bd (-0.8*l) (toPrint m.tint.sender (m.emit i.1) x 0) := by
    change K.Bd _ (x 0 - atSlice m.tint (m.emit i.1))
    have hh : Ev (|x 0 - atSlice m.tint (m.emit i.1)| ≤ K.val ^ (-0.9:ℝ)) := by
      evt [hx.2, ht] with h h'
      rw [abs_of_nonpos (sub_nonpos.mpr h'), neg_sub]
      exact sub_le_comm.mp h
    dominance only [hh]
  simpa using ht'.cons (wave_location hi m hy hv hn).2

end

omit [Ladder] in
theorem mail_supp : Ev (∀ i m y v x, mail i m y v x ≠ 0 → x 0 ∈ window (birth i)) :=
  PostKit.supp.mono fun h _ _ _ _ _ => h _ _ _ _ _

omit [Ladder] in
theorem arrive_mail_supp :
    Ev (∀ i m y v x, arrive i (mail i m y v) x ≠ 0 → x 0 ∈ window (birth i)) := by
  evt [mail_supp] with hs
  intro i m y v x hx
  exact hs i m y v ((birth i).uncom (chartInv x)) (of_arrive hx)

/-- Solution and mail from the launch satisfy the contract for stitching. -/
theorem long [SwellBounds] (hi : Born i) (m : Ply) (hy : Message i y) (hv : Low.Good v) :
    Long 1e5 (target i.2 m) m.tint (sound i m y) v (m.emit i.1)
      (continueWave i m y v) (arrive i (mail i m y v)) where
  light := SwellBounds.light hi (posted hi m hy hv) (after m.tint (m.emit i.1))
  by_epoch _ _ he := by_contra fun hn =>
    he (seg_width hi m (wave_location hi m hy hv hn).1)
  near _ := near_before hi m hy hv
  val :=
    match_sound hi m hy (disp_ok i m hv _).1 _ (posted hi m hy hv).docking.displacement
      (fun _ hb => (box_D hi m hy hv hb).negl (by dominance only))
      (fun _ h => (off_germ hi m hy hv h).mono fun e => e.self_of_nhds)
  vel :=
    match_sound hi m hy (disp_ok i m hv _).2 _ (posted hi m hy hv).docking.velocity
      (fun _ hb => box_V hi m hy hv hb)
      (fun _ h => (off_germ hi m hy hv h).mono fun e => (pd_congr 0 e).trans (pd_const 0 0))
  eqn x hx := (posted hi m hy hv).docking.wave x (after_unit _ _ hx)
  mail_past x _ ht := .congr .zero (by
    evt [ht, start hi m, arrive_mail_supp, length hi] with ht hs hp hl
    symm; by_contra hn
    have hh := hp _ _ _ _ _ hn
    change _ ≤ launch i m at ht
    unfold times at hs; unfold window Birth.slot at hh
    price only [hs, ht, hh, hl])

theorem plot (hi : Born i) (m : Ply) (hy : Message i y)
    {v : ℋ (ℝ → Fifth.Low)}
    (hv : ∀ s : ℋ ℝ, K.Bd 0 s → Low.Good (v s))
    (hp : Low.Plots .arc v) (x : ℋ (X 4)) :
    K.Plot .arc (fun s => continueWave i m y (v s) x) := by
  unfold continueWave arrive
  rw [pair_eq]
  refine Scale.Plot.clm ((port hi m).swell_plot
    (fun _ h => quiet i (hv _ h)) (fun _ h => init hi m hy (hv _ h))
    (fun _ _ _ hx => hp.lf _ (axis_lf hx)) ?_ _) (K.const_bd _).modt
  intro u hu
  unfold seed
  exact Flight.cp_plot (shape hi)
    (fun _ hk => (report i m).branch_plot hv hp _ ((mode hi m hu hk).zone hi))
    (fun _ hx => .const_bd (.of_dom (hy.val hx)))

/-! ### Echo

Shifting whole inputs entails powerwise agreement. With agreement
only up to a reference time, the wave still agrees through that time.
-/

section
omit [Kit] [Ladder]
variable [Cur]

theorem emit_add (m : Ply) (i j : ℤ) :
    m.emit (i + j) = m.emit i + j := by
  cases m <;> simp only [Ply.emit]
  abel

theorem launch_shift (i : BID) (m : Ply) (j : ℤ) :
    launch (i.shift j) m = launch i m + mark j := by
  simp [launch, BID.shift, Ply.launch, emit_add, atSlice, mark_add, add_assoc]

omit [Cur] in
theorem d_shift (b : Birth) (t s : ℝ) :
    (b.shift s).d (t + s) = b.d t := by
  simp [Birth.d, Birth.shift, Wedge.depth]

omit [Cur] in
theorem pos_shift (b : Birth) (t s : ℝ) :
    (b.shift s).pos (t + s) = b.pos t := by funext; simp [Birth.pos, d_shift]

omit [Cur] in
theorem freq_shift (b : Birth) (t s : ℝ) :
    (b.shift s).freq (t + s) = b.freq t := by funext; simp [Birth.freq, d_shift]

theorem cp_shift (b : Birth) (t s : ℝ) (g : PS.Z3 → Matrix BIndex (Fin 2) ℂ)
    (y : CMsg) :
    cpOp (b.shift s) (t + s) g y = cpOp b t g y := by
  funext x
  simp only [cpOp, pos_shift, freq_shift]
  rfl

omit [Cur] in
theorem born_shift (hi : Born i) (j : ℋ ℤ) : Born (i.shift j) := hi

end

omit [Ladder] in
theorem birth_shift (hi : Born i) (j : ℋ ℤ) :
    Ev (birth (i.shift j) = (birth i).shift (mark j)) := by
  evt [Schedule.list.echo, hi] with h hi
  exact h i hi j

omit [Ladder] in
theorem sound_shift (hi : Born i) (j : ℋ ℤ) (m : Ply) (y : ℋ CMsg) :
    Ev (sound (i.shift j) m y = sound i m y) := by
  evt [birth_shift hi j] with h
  simp only [sound, h, launch_shift, d_shift, freq_shift]
  rfl

omit [Ladder] in
theorem msg_shift (hi : Born i) (hy : Message i y) (j : ℋ ℤ) :
    Message (i.shift j) y := by
  unfold Message
  evrw [birth_shift hi j]
  exact hy

omit [Kit] in
theorem op_bd
    {A E F : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [PS.Join A E F] [PS.Join.OK A E F]
    {b : ℋ Birth} {t : ℋ ℝ} {g : ℋ (PS.Z3 → A)}
    {x : ℋ (X 3)} {y : ℋ (X 3 → E)} {r s : ℝ}
    (hy : Packed b.parcel y (K.val ^ s))
    (hp : Shape b.parcel)
    (hg : ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
      K.Bd r (g (b.pos t x, b.freq t (Net.eta k)))) :
    K.Bd (r + s + 18*a) (cpOp b t g y x) := by
  dominance only [hy.cp_bound hp (fun k hk => (hg k hk).dom)]

section
variable (hi : Born i) (m : Ply) (hy : Message i y)
  {v' : ℋ Fifth.Low} (hv : Low.Good v) (hv' : Low.Good v')
  {τ : RefTime} (hs : Low.Sync τ v v')
include hi hy hv hv' hs

theorem seed_echo (ht : τ.has (mark (m.emit i.1))) (x : ℋ (X 3))
    (hx : Ev (x ∈ (birth i).parcel.box)) :
    K.Negl (seed i m y v x - seed (i.shift τ.epochs) m y v' x) := by
  unfold seed
  evrw [birth_shift hi τ.epochs]
  simp only [launch_shift, cp_shift, ← cpOp_sub_left]
  intro r
  apply Scale.Bd.mono (op_bd (r := r-72) hy (shape hi) _) (by price only)
  intro k hk
  simp only [branch, BID.shift, emit_add]
  exact (report i m).branch_sync hv hv' hs.lf (fun _ => hs.drive) ht
    ((mode hi m hx hk).zone hi) _

theorem mail_echo (ht : τ.past = false) (x : ℋ (X 4)) :
    K.Negl (mail i m y v x -
      mail (i.shift τ.epochs) m y v' (x + τ.offset)) := by
  have all (s : ℋ ℝ) : τ.has s := fun h => by simp [ht] at h
  unfold mail
  simp only [launch_shift]
  exact ((port hi m).echo τ.epochs (quiet i hv) (quiet _ hv')
    (init hi m hy hv) (init (born_shift hi _) m (msg_shift hi hy _) hv')
    (fun _ _ _ hx => hs.lf _ (axis_lf hx) (all _))
    (seed_echo hi m hy hv hv' hs (all _))).post x

end

omit [Ladder] in
theorem lift_chart (hi : Born i) (j : ℋ ℤ) (x : ℋ (X 4)) :
    Ev ((birth (i.shift j)).uncom (chartInv (x + X.cons (mark j) 0)) =
        (birth i).uncom (chartInv x) + X.cons (mark j) 0) := by
  evt [birth_shift hi j, Photo.data] with h hp
  -- Extract shift for chartInv from centered-coordinate identity.
  have ea := X.cons_add (printTime false) (mark j) Cyl.focus 0
  rw [add_zero] at ea
  have e := hp.to_shift false 0 j x
  unfold toPrint vertexAt at e
  rw [zero_add, mark_zero, add_zero, ea, sub_eq_iff_eq_add, ← add_assoc,
    sub_add_cancel] at e
  rw [h, e]; exact Wedge.uncom_add ..

theorem sync (hi : Born i) (m : Ply) (hy : Message i y)
    {v' : ℋ Fifth.Low} (hv : Low.Good v) (hv' : Low.Good v')
    {τ : RefTime} (hs : Low.Sync τ v v') :
    τ.Agrees (after m.tint (m.emit i.1))
      (continueWave i m y v) (continueWave (i.shift τ.epochs) m y v') := by
  intro x hx ht
  have ha : Ev (launch i m - 1 ≤ x 0) := after_unit _ _ hx
  have hm : τ.has (mark (m.emit i.1)) := ht.of_le 1 (by
    evt [ha, Schedule.window] with ha hp
    rw [print_launch] at ha
    exact (le_add_of_nonneg_left (hp _).1.le).trans (sub_le_iff_le_add.mp ha))
  simp only [continueWave, arrive, RefTime.offset, RefTime.seconds]
  evrw [lift_chart hi τ.epochs x]
  rw [pair_eq]
  simp only [launch_shift, ← map_sub]
  refine negligible_pair ((port hi m).swell_echo τ.epochs (quiet i hv) (quiet _ hv')
    (init hi m hy hv) (init (born_shift hi _) m (msg_shift hi hy _) hv')
    (seed_echo hi m hy hv hv' hs hm) _ ha ?_)
  intro u _ hu x' hx'
  change Ev (u ≤ x 0 + 2) at hu
  have hd : K.Bd (-0.8*l) (x' 0 - u) := Scale.Bd.coord hx' 0
  have hb : Ev (x' 0 - u ≤ 1) := by dominance only [hd]
  exact hs.lf _ (axis_lf hx') ((ht.of_le 2 hu).of_le 1 (hb.mono fun h => sub_le_iff_le_add'.mp h))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Express

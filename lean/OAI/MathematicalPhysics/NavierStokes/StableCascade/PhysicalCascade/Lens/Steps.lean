module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens.Ephemeris
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens.LensRelay
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.Trill
import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-!
# Lens junction

* `renderStep`: single-slot displays for the GH comparison:
  site and nearest-neighbor charges, peak at the beacon.
* `forecastStep`: velocity weather including exterior matching.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PhysicalCascade.Lens

open Analysis.AsymptoticField Set Calendar
open scoped FastVector

/-! ## Site charges -/

section
open Metric
variable [Scale] [p : Params] [Calendar] [Cinema] [Almanac] [Separated p]
variable {i : ℕ} [Funded i] [Markers] [Snapshots i] [Stamped i]
variable [Valve i] [KernelTheory] [Purse i]

open PressureFeedback.Cage PressureFeedback.ChamberPackets

section
variable [Castle] [ReelClock] [Relief i]

omit [Stamped i] [Valve i] in
/-- Read a vorticity bound off the reference wind and the
velocity comparisons. Only a value bound is needed for
sharp first-jet prices. -/
theorem vorticity {a j s} (hs : Seen i a j s) (hj : Positive i j)
    {A} (hA : 0 ≤ A) (ref : JetBoundOn 2 1 1 (yRef i (time i a j)) univ A)
    (x) : ‖s.q x‖ ≤ 3 * ((big 297 i)⁻¹ + A) := by
  by_cases hx : x ∈ Function.support s.q
  · have k := Snapshots.store hs
    have jet := (Relief.body hs hj ((k.support hx).trans (by bank []))).add
      ((ref x trivial).order (by decide))
    simp only [Pi.sub_apply, sub_add_cancel] at jet
    have h := (jet.curl (k := 0) one_pos).norm_le
    norm_num at h
    rw [← (receipt k).curl]
    exact h
  · rw [Function.notMem_support.mp hx, norm_zero]; bank [hA]

omit [Stamped i] [Valve i] in
theorem start {s} (hs : Seen i 0 0 s) (x) : ‖s.q x‖ ≤ 0.001 := by
  have ref : JetBoundOn 2 1 1 (yRef i (time i 0 0)) univ 0 := by
    rw [time_origin, yRef, ite_eq_right (by norm_num)]
    exact fun _ _ => JetBoundAt.zero
  exact (vorticity hs (positive_zero i) le_rfl ref x).trans (by bank [])

end

variable {g : GeoBudget} (c : Cost i g)

include c

variable {a j : ℕ} {s : Spot}

theorem site [Castle] [ReelClock] [Relief i]
    (bill : Castle.Bill i) (hs : Seen i a j s) : (s.site i a j).OK g a := by
  have k := Snapshots.armed hs
  have b := receipt (Snapshots.store hs)
  have rad : 1 / g.B ≤ (big 286 i)⁻¹ := by rw [c.B]; bank []
  have price : big 261 i ≤ g.B := by rw [c.B]; bank []
  refine {
    knot := ?_
    higher := b.higher
    sol := congrFun b.sol
    vorticity := b.curl
    mesh := ?_
    body := ?_
    sharp := ?_
    shell_zone := shell_arena.trans arena_zone
    arena_zone := fun _ hx => (closedBall_subset_closedBall rad).trans (arena_buffer hx)
    inside_of_cabin := cabin_inside
    size := ?_
    aim_bound := ?_
    regular := ?_
    protect := fun _ hz => (closedBall_subset_closedBall rad).trans (protect hz)
    young_base := ?_
    young_shell := ?_
    young_sing := ?_
    far := ?_
  }
  · rw [c.n]
    exact ⟨k.prices.nonneg, k.prices.len, k.prices.center.trans price, k.prices.boost.trans price⟩
  · rw [c.Lmesh]
    exact (duration_cost k.duration_price (by bank [])).2.trans (by bank [delta_le i a j])
  · intro x
    refine ((b.weighted x).order (by decide)).weaken ?_
    rw [c.P, PhysicalRecovery.d]
    bank []
  · intro ht x
    have ref := yRef_jet (bill.jet_wind (time i a j))
    have sup y := vorticity hs (k.duration_pos.mp ht) (by bank []) ref y
    have stored := Snapshots.store hs
    have support := stored.support_ball.trans
      (closedBall_subset_closedBall (show acr 1067 i ≤ rc i by bank []))
    rw [c.Q]
    refine (small_bs_decay support ((stored.jet.order (by decide)).weaken (by bank []))
      (by bank []) sup).weaken ?_
    exact div_le_div_of_nonneg_right (by bank []) (sq_nonneg _)
  · intro x hx
    rw [c.B, PhysicalRecovery.d]
    bank [small hx]
  · intro x hx y h
    rw [c.h, c.B]
    exact aim.shell h hs.age (shell_bay hx)
  · intro ht x hx
    have e : Exposure i a j s := ⟨hs, k.duration_pos.mp ht⟩
    rw [c.P]
    exact (e.reg (room_rc hx) |>.norm_le).trans (by bank [])
  · rintro rfl
    show (0 : R3) ∈ base i 0 j
    simp [base]
  · rintro rfl
    exact fun _ hx => ⟨hx, by simp⟩
  · rintro rfl
    rfl
  · intro ha z hz x hx
    exact rad.trans ((show (big 286 i)⁻¹ ≤ radius i / 2 by bank []).trans
      (base_far (Nat.pos_of_ne_zero ha) hz hx))

omit [Valve i] in
theorem preload [Reserves i] (hs : Seen i a 0 s)
    (hd : JetBoundOn (m + 10) 1 1 s.q univ (high 948 i)) :
    (s.site i a 0).Preloaded g := by
  constructor
  · exact (Snapshots.armed hs).duration_pos.mpr (positive_zero i)
  · intro x
    have b := receipt (Snapshots.store hs)
    rw [c.k, c.P, PhysicalRecovery.d]
    exact ((b.preload hd x).order (by decide)).weaken (by bank [])
  · intro x y h
    refine aim.accepts fun hx => ?_
    rw [← c.slack]
    exact h (arena_zone (bay_arena hx))

variable [ReadPrices i] [HarmTheory] [HarmFrame] [HarmShift]

theorem adjacent {t} (hs : Seen i (a + 1) j s) (ht : Seen i a j t)
    (he : Joined i a j s t) :
    Site.Adjacent g (s.site i (a + 1) j) (t.site i a j) := by
  have k := Snapshots.armed hs
  have b := Nat.succ_pos a
  have hp := k.place (.inl b)
  refine ⟨he.sync, fun _ hx => cover hp hx, nest hp, inward_map hp, outward_map hp, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [GeoBudget.leak, c.slack, c.R, c.B]
    exact (Snapshots.tail hs b (le_trans (by norm_num) (through hp hx))).trans (by bank [])
  · intro x hx
    by_contra hz
    have hf := Eyelet.inverse_far hp (hx b)
    have h : ‖s.arm.symm.space x‖ ≤ acr 1067 i := (Snapshots.store ht).support hz
    bank [hf, h]
  all_goals
    intro hd
    have es : Exposure _ _ _ _ := ⟨hs, k.duration_pos.mp hd⟩
    have et : Exposure _ _ _ _ := ⟨ht, es.pos⟩
  · refine ⟨⟨_, hs, rfl⟩, fun x hx => ?_⟩
    rw [c.fine, c.B]
    exact (es.inbound he hx).trans (by bank [])
  · intro x hx
    rw [c.fine, c.B, PhysicalRecovery.d]
    exact (es.outbound et he hx).trans (by bank [])

end

/-! ## Receipts against the pose score -/

section
open FrameRegistration.Score

variable [Scale] [Params] [FrameRegistration.Score] [Calendar] [Cinema]

class Alikeness (i : ℕ) : Prop where
  regular {a j s} : Seen i a j s → Positive i j →
    ‖s.K - rawH i (time i a j)‖ ≤ (vpow 1 i)⁻¹
  port {a j s} : Seen i a j s → Positive i j → 0 < a →
    ‖s.J - rawJ i (Age.R.up i (time i a j))‖ ≤ (vpow 1 i)⁻¹

end

section
open Mesh

wvariable Programs PoseLine.Charged

theorem alike : Ev i, Alikeness i := by
  filter_upwards [PoseLine.Charged.good] with i h
  constructor
  · intro a j s hs hp
    obtain ⟨r, -, rfl⟩ := hs.play
    rw [PortObservation.snap_regular _ _ hp]
    exact (h.snug r).regular (time_life i a j)
  · intro a j s hs hp ha
    obtain ⟨r, -, rfl⟩ := hs.play
    rw [PortObservation.snap_portJ _ _ hp]
    exact (h.snug r).port ⟨one_le_time ha i j, time_lt_last i a j⟩

end

/-! ## Finding a spark

The beacon registers in the regular field at a positive sample,
and the body contribution there is small by exterior billing.
We do not need to mutate the sample time to match any particular
time in the model; we land inside the beacon window.
-/

section
open FrameRegistration.Score
open scoped FastCol

variable [Scale]

def pair : R3 := unitVec 0 + unitVec 1

variable [p : Params] [FrameRegistration.Score]

def light (i : ℕ) (t : ℝ) := regular i (rawH i t)

theorem pulse [HarmEvalTheory] [BeaconRegistration.Flare] {t : RepresentativeSequence ℝ}
    (ht : Ev i, t i ∈ Icc 0.112 0.113) :
    Ev i, scalePower (-3) i ≤ ‖light i (t i) pair - light i (t i) 0‖ := by
  obtain ⟨_, hz, hz'⟩ := Represents.capture_Icc
    (Represents.ofScientific ..) (Represents.ofScientific ..) ht
  have h := Hyper.projectsTo_mk.mpr hz'
  have c := BeaconRegistration.Flare.loud (Hyper.mk t) h.moderate (by rwa [h.col])
  have hr := Rep.atMk (represents_reprSeq H) t
  have rep {x : R3} {y : AsymptoticVector3} (hx : VRep (fun _ => x) y) :
      VRep (fun i => light i (t i) x) _ :=
    (regular_represents hr).repOn (mem_univ (CEu.ofVc y)) hx
  have unit (j : Fin 3) : VRep (fun _ => (unitVec j : R3))
    (asymptoticUnitVec j) := SMRepOn.represents_unitVec j
  have he := (rep ((unit 0).add (unit 1))).sub (rep VRep.zero)
  by_contra! h
  have g := he.norm_le_exp_iff.mpr
    (Growth.of_le_scalePower (a := -3) (h.mono fun _ h => h.le))
  exact not_le.mpr (Real.exp_lt_exp.mpr (by norm_num)) (c.trans g)

variable [Calendar] [Separated p]

theorem stages [HarmEvalTheory] [BeaconRegistration.Flare] :
    Ev i, ∃ j, Positive i j ∧ time i 0 j < 0.13 ∧
      scalePower (-3) i ≤ ‖light i (time i 0 j) pair - light i (time i 0 j) 0‖ := by
  have hx (i : ℕ) : ∃ j, 0.113 ∈ slice i 0 j := by
    apply exists_slice
    rw [Age.R.window, IV.Age.Clock.window_zero]
    norm_num
  choose j hj using hx
  have ht : Ev i, time i 0 (j i) ∈ Icc 0.112 0.113 := by
    filter_upwards [eventually_funded] with i hi
    have d : |0.113 - time i 0 (j i)| ≤ 0.001 := (slice_dist (hj i)).trans (by bank [])
    exact ⟨by linarith only [(abs_le.mp d).2], (hj i).1⟩
  filter_upwards [pulse ht] with i hi
  exact ⟨j i, slice_positive (hj i), (hj i).1.trans_lt (by norm_num), hi⟩

open Cage ChamberPackets
variable [Cinema] [Castle] [Almanac] [ReelClock]
variable {i : ℕ} [Alikeness i] [Relief i] [Funded i] [Valve i]

variable [Markers] [Stamped i]

theorem peak {j : ℕ} {s : Spot} (hs : Seen i 0 j s) (hj : Positive i j) (ht : time i 0 j < 0.13)
    (hd : scalePower (-3) i ≤ ‖light i (time i 0 j) pair - light i (time i 0 j) 0‖) :
    ∃ x ∈ zone i 0 j ∩ cabin i, ∃ y ∈ zone i 0 j ∩ cabin i,
      scalePower (-4) i ≤ ‖(s.site i 0 j).pred x - (s.site i 0 j).pred y‖ := by
  have scan (x : R3) (hx : ‖x‖ ≤ acr 1068 i) :
      ‖(s.site i 0 j).pred x - light i (time i 0 j) x‖ ≤ (big 296 i)⁻¹ := by
    change ‖(s.reg i + s.body) x + 0 - _‖ ≤ _
    rw [add_zero]
    have hb := Relief.body hs hj (hx.trans (by bank []))
    rw [yRef, ite_eq_right (fun h => ht.not_ge h.1), sub_zero] at hb
    rw [light, Pi.add_apply, add_sub_right_comm, Spot.reg, ← Pi.sub_apply, ← regular_sub]
    exact (norm_add_le _ _).trans ((add_le_add
      (Valve.tend _ (hx.trans (by bank []))).norm_le hb.norm_le).trans
        (by bank [Alikeness.regular hs hj]))
  have xp : ‖pair‖ ≤ acr 1068 i := by
    apply (norm_add_le _ _).trans
    rw [norm_unitVec, norm_unitVec]; bank []
  have xz : ‖(0 : R3)‖ ≤ acr 1068 i := by bank []
  have zone_of {x} (hx : x ∈ cabin i) : x ∈ zone i 0 j ∩ cabin i :=
    ⟨⟨cabin_inside hx, fun he => (Nat.lt_irrefl _ he).elim⟩, hx⟩
  refine ⟨pair, zone_of xp, 0, zone_of xz, ?_⟩
  by_contra! h
  refine hd.not_gt ((norm_sub_le_norm_sub_add_norm_sub _ ((s.site i 0 j).pred pair) _).trans_lt ?_)
  rw [norm_sub_rev]
  exact (add_le_add (scan pair xp)
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h.le (scan 0 xz)))).trans_lt
      (by bank [])

end

open PressureFeedback.Cage

public theorem renderStep [KernelTheory] [HarmTheory] [HarmFrame]
    [HarmShift] [HarmEvalTheory] :
    WStep (Classic Recorded Moored BeaconRegistration.Flare Programs Mesh.PoseLine.Charged Sighted
      Fortified)
      (: Rendered) := by
  filter_upwards [eventually_isSeparated]
  intros
  constructor
  filter_upwards [eventually_funded, Classic.good, Recorded.good, Moored.good,
    valves, purse, read_prices, alike, Sighted.good, Fortified.bill, stages]
    with i _ _ _ _ _ _ _ _ _ b h
  obtain ⟨j, hj, ht, hd⟩ := h
  exact
    { ok := fun c _ _ _ => site c b
      start := start
      preload := fun c _ _ => preload c
      adjacent := fun c _ _ _ _ => adjacent c
      peak := ⟨j, hj, fun hs => peak hs hj ht hd⟩ }

/-! ## Weather on the larger region

Velocity observations on the large weather region: as in
§GH.e1, "one can keep the parent's own field unexpanded"
for evaluation beyond the working ball.
-/

section
open Metric

variable [Scale] [p : Params] [Calendar] [Cinema] [Almanac] [Separated p]
variable {i : ℕ} [Funded i] [Markers] [Snapshots i] [Stamped i]
variable [Valve i] [KernelTheory] [Purse i]

/-- Single formula over the whole comparison zone. -/
def sky (i a : ℕ) (t s : Spot) : Flow :=
  t.forward i + s.body + s.sing i a

namespace Exposure

variable {a j : ℕ} {s : Spot} (hs : Exposure i a j s) {x : R3}

variable {t : Spot} (hp : Exposure i (a + 1) j t)
include hs hp

theorem sky_low (hx : x ∈ inside i a j) :
    JetBoundAt 1 1 1 (sky i a t s) x (vpow 0.00005 i) := by
  have b := Nat.succ_pos a
  have h1 := room_rc (inward_map (hp.place b) hx)
  have h2 := hs.body.cheap x trivial
  exact (((hp.forward b h1).add h2).add ((hs.sing x).order (by decide))).weaken (by bank [])

theorem sky_quad (hx : x ∈ inside i a j) :
    JetBoundAt 2 1 1 (sky i a t s) x (high 949 i) := by
  have b := Nat.succ_pos a
  have h1 := room_rc (inward_map (hp.place b) hx)
  have h2 := hs.body.jet x trivial
  refine ((((hp.forward_high b h1).add h2).add ((hs.sing x).order (by decide))).order
    (by decide)).weaken ?_
  bank []

variable {g : GeoBudget} {u : Flow}

theorem weather (hx : x ∈ bay i a j 0.04)
    (c : Cost i g)
    (ready : ∀ y ∈ zone i a j, ‖u y - sky i a t s y‖ ≤ g.fine)
    (drift : JetBoundOn g.k 1 1 u (arena i a j) g.reserve) :
    JetBoundAt 1 1 1 (u - sky i a t s) x (high 950.5 i)⁻¹ := by
  have buffer := bay_buffer hx
  have hd := ((drift.weaken c.payroll).order (show 2 ≤ g.k by rw [c.k]; decide)).subset buffer
  refine (gradient_receipt (by bank []) (by bank [])
    (hd.sub (fun _ hy => hs.sky_quad hp (arena_zone (buffer hy)).1))
    (ε := (high 950.9 i)⁻¹) ?_).weaken (by bank [])
  intro y hy
  have h := ready y (arena_zone (buffer hy))
  rw [c.fine] at h
  exact h.trans (by bank [])

end Exposure
end

/-! ## Exterior weather

Exterior price in observation coordinates, from the reference comparison.
Relative pose errors are small powers; for bodies it's important to
compare to the nominal sources at the *same point*, before charging
displacement. After the switch we work with the low second derivative
price of a reference rather than needing a commensurate raw price.
-/

section
open Metric Cage ChamberPackets

variable [Scale] [p : Params] [Separated p]
variable [Calendar] [Almanac] [Cinema] [FrameRegistration.Score] [ReelClock] [Castle]
variable {i : ℕ} [Stamped i] [Funded i] {a j : ℕ} {x : R3}

-- Keep uniform billing across coordinates.

omit [Cinema] [FrameRegistration.Score] [ReelClock] [Castle] in
private theorem around_ray (hx : x ∈ inside i a j) {f : Frame}
    (hp : Position i (parent i a j) f) :
    MapsTo f.space (closedBall x 1) (closedBall 0 (rc i)) := by
  intro z hz
  have h : ‖f.space x‖ ≤ acr 1068 i := inward_map hp hx
  apply (dist_triangle _ (f.space x) _).trans
  rw [Frame.dist_space, dist_zero_right]
  bank [f.pos, (Eyelet.length hp).2, mem_closedBall.mp hz, h]

variable [Markers] [Snapshots i] [Valve i] [KernelTheory] [Purse i]
variable [Relief i] [Alikeness i]

namespace Exposure

variable {s : Spot}

omit [KernelTheory] [Purse i] in
theorem ray (hs : Exposure i (a + 1) j s)
    (hx : x ∈ inside i a j) (b : Castle.Bill i) {k : Aperture}
    (hk : ‖FrameRegistration.Score.rawH i (parent i a j) - k‖ ≤ (big 298 i)⁻¹) :
    JetBoundAt 1 1 1 (s.forward i - ray i (parent i a j) k) x (big 294 i)⁻¹ := by
  let t := parent i a j
  let v := regular i k + yRef i t
  have e : ‖s.K - k‖ ≤ (big 297 i)⁻¹ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (FrameRegistration.Score.rawH i t) _).trans
      (by bank [Alikeness.regular hs.seen hs.pos, hk])
  have ksize : ‖k‖ ≤ vpow 0.00002 i :=
    (norm_le_norm_sub_add _ s.K).trans (by rw [norm_sub_rev]; bank [e, hs.k])
  have q : JetBoundOn 2 1 1 v (closedBall 0 (rc i)) (vpow 0.0001 i) :=
    fun y hy => (((Valve.tend k (mem_closedBall_zero_iff.mp hy)).order (by decide)).add
      (yRef_jet (b.jet_wind t) y trivial)).weaken (by bank [ksize])
  have ap := Nat.succ_pos a
  have hp := hs.place ap
  have mv : JetBoundAt 1 1 1 (s.arm.vel v - (nominal i t).vel v) x (big 295 i)⁻¹ := by
    have ha : (nominal i t).l ≤ big 286 i := by change (ratio i)⁻¹ ≤ _; bank []
    have hb : ‖(nominal i t).u‖ ≤ vpow 0.0001 i :=
      (Eyelet.nominal_u t).trans (by bank [])
    exact (displacement (hs.angle ap) (by bank [])
      ((hs.shrink ap).trans (by bank [])) ha hb ((small hx).trans (by bank []))
      q (convex_closedBall ..) (around_ray hx hp)
      (around_ray hx (Eyelet.nominal_position ..))).weaken (by bank [])
  have pull : JetBoundAt 1 1 1 (s.forward i - s.arm.vel v) x (big 295 i)⁻¹ := by
    rw [Spot.forward, Frame.vel_sub_vel]
    unfold v
    rw [add_sub_add_comm, Spot.reg, ← regular_sub]
    have hc := room_rc (inward_map hp hx)
    have d := ((Valve.tend (s.K - k) hc).order (by decide)).add
      (Relief.body hs.seen hs.pos (hc.trans (by bank [])))
    refine (s.arm.jet_pull (d.shrink ((mul_one _).le.trans (hs.shrink ap)))).weaken ?_
    bank [s.arm.pos, hs.shrink ap, e]
  rw [← sub_add_sub_cancel _ (s.arm.vel v)]
  exact (pull.add mv).weaken (by bank [])

omit [ReelClock] [Castle] [KernelTheory] [Purse i] [Relief i] in
theorem halo (hs : Exposure i a j s)
    (hx : x ∈ inside i a j) {w : Aperture}
    (hw : 0 < a → ‖FrameRegistration.Score.rawJ i (Age.R.up i (time i a j)) - w‖ ≤ (big 298 i)⁻¹) :
    JetBoundAt 1 1 1 (s.sing i a - arriving i a (nominal i (time i a j)) w) x (big 294 i)⁻¹ := by
  have e (ha : 0 < a) : ‖w - s.J‖ ≤ (big 297 i)⁻¹ := by
    rw [norm_sub_rev]
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (FrameRegistration.Score.rawJ i (Age.R.up i (time i a j))) _).trans
    bank [Alikeness.port hs.seen hs.pos ha, hw ha]
  rw [← neg_sub]
  exact ((hs.shift (by bank []) e (fun ha => (hs.place ha).symm) (by bank [])
    ((small hx).trans (by bank []))).weaken (by bank [])).neg

omit [KernelTheory] [Purse i] in
theorem align (hs : Exposure i a j s) {t : Spot} (ht : Exposure i (a + 1) j t) (hx : Vista i a j x)
    (b : Castle.Bill i) {k w : Aperture} (ref : Calibrated i a j k w) :
    JetBoundAt 1 1 1 (sky i a t s - chart i a j k w) x (big 293 i)⁻¹ := by
  have y := hx.zone.1
  have r := ht.ray y b ref.ray
  have d := Relief.body hs.seen hs.pos ((small y).trans (by bank []))
  have l := hs.halo y ref.pole
  rw [sky, chart, add_sub_add_comm, add_sub_add_comm]
  exact ((r.add d).add l).weaken (by bank [])

end Exposure

variable [Propellant] [Ephemeris]

theorem reflected (b : Castle.Bill i) : Weather i where
  reaches {g a j f u} ha c hf obs := by
    intro x hx
    have size : g.reserve ≤ high 951 i := c.payroll.trans (by bank [])
    have bound := obs.bound x (bay_arena hx)
    refine ⟨bound.norm_le.trans size, fun hp => ?_⟩
    have hs : Exposure i a j (f a j) := ⟨hf.seen hp.lt.le, hp⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, ready⟩ := (obs.ready (ha.trans c.D.ge) hs.duration).2
    have e : Exposure i (a + 1) j t := ⟨ht, hp⟩
    have h := hs.weather e hx c ready obs.bound
    constructor
    · have l := hs.sky_low e (arena_zone (bay_arena hx)).1
      rw [← sub_add_cancel u (sky i a t (f a j))]
      exact ((h.add l).fderiv_le zero_lt_one le_rfl).trans (by bank [])
    intro hd
    have p : Vista i a j x := ⟨arena_zone (bay_arena hx), fun ht =>
      (hd (((slice_after_land (slice_left hp)).mp ht).imp_left
        (fun h => h.ne'))).trans (by norm_num)⟩
    refine Ephemeris.sight ⟨p, ?_⟩
    intro k w r
    rw [← sub_add_sub_cancel _ (sky i a t (f a j))]
    exact (h.add (hs.align e p b r)).weaken (by bank [])

end

public theorem forecastStep [KernelTheory] [HarmTheory] [HarmFrame] :
    WStep (Classic Recorded Programs Mesh.PoseLine.Charged Sighted
      Ephemeris Fortified) (: Forecast) := by
  filter_upwards [eventually_isSeparated]
  intros
  constructor
  filter_upwards [eventually_funded, Classic.good, Recorded.good,
    valves, purse, alike,
    Sighted.good, Fortified.bill]
  intros
  exact reflected ‹_›

end StableCascade.PhysicalCascade.Lens

end

end OAI.MathematicalPhysics.NavierStokes

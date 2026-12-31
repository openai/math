module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.FullPin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Pins
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.PinLaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion.Anchor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Iteration
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsPinContact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Recording detuning in E

Yearly pitch and precision; reading the device on the tickets and on
the actual metric. Application to the pin detuning test for the
expansion gateway and to local gain estimates. Compare Ai2, Ao1,
also Il2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Recording

set_option autoImplicit false

noncomputable section
open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

section

open Filter Set Bichar Estimate Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Obs Merger SmoothBranching.Expansion Obs.Expansion Receiver Asymptotics
open Era (cal Y)
open EngineConfig (script)

lemma theta {f g : ℕ → ℝ} {i : Hy ℕ} (h : Near atTop i)
    (e : f =Θ[atTop] g) : f i ≐ g i :=
  ⟨.of_big (e.1.comp_tendsto h.tendsto), .of_big (e.2.comp_tendsto h.tendsto)⟩

variable [Era] [EngineConfig]

/-- Positive longitudinal state to leading order. -/
def pitch (i : ℕ) := 2 * √(cal.detune script i)

structure Tuned : Prop where
  year : YearBounds cal script

lemma tuned [BaseStation] [Era.Valid] [ConfigValid] [YearAPI] : Tuned :=
  ⟨YearAPI.bounds ConfigValid.valid
    ⟨Era.Valid.period, Era.Valid.b, Era.Valid.slip, Era.runs⟩ ConfigValid.allows⟩

omit [EngineConfig] in
lemma y_pos (i : ℕ) : 0 < Y i := by unfold Y; positivity

namespace Tuned

variable (h : Tuned)
include h

lemma pos (i : ℕ) : 0 < pitch i :=
  mul_pos two_pos (Real.sqrt_pos.mpr (h.year.detune_pos i))

lemma detune (i : ℕ) : pitch i ^ 2 / 4 = cal.detune script i := by
  rw [pitch, mul_pow, Real.sq_sqrt (h.year.detune_pos i).le]
  ring

lemma ev (i : Hy ℕ) : Ev (0 < pitch i) := .of_forall (h.pos _)

variable {i : Hy ℕ} (hi : Near atTop i)
include hi

lemma rate : pitch i ^ 2 ≐ rr i := by
  have e : pitch i ^ 2 / 4 ≐ rr i := by
    simp only [h.detune]
    exact theta hi h.year.detune
  ugrow [e]

lemma price : (Y i)⁻¹ ≐ pitch i ^ 2 :=
  (theta hi h.year.year_inv).trans (h.rate hi).symm

variable [YearAPI]

lemma small : pitch i ≺ 1 := by
  ugrow [near_zero_iff.mp (hi.map YearAPI.rr_tendsto), h.rate hi]

lemma step (k : ℕ) : pitch (i+k) - pitch i ≲ pitch i ^ 3 := by
  have w := Bound.of_big ((h.year.sqrt_detune_step k 2).comp_tendsto hi.tendsto).isBigO
  dsimp only [Function.comp_def] at w
  simp only [pitch, ← mul_sub]
  change _ ≲ pitch i ^ 3
  ugrow [w, h.rate hi, h.small hi]

lemma same (k : ℕ) : pitch (i+k) ≐ pitch i := by ugrow [h.step hi k, h.small hi]

end Tuned

/-! ## Recording on tickets -/

omit [Era] [EngineConfig] in
lemma tx_join (s t : ℝ) (x : V 3) : tx (s+t) x = tx s 0 + tx t x := by
  rw [← tx_add, zero_add]

omit [Era] [EngineConfig] in
lemma near_tx {s : Hy ℝ} {t : ℝ} {x : Hy (V 3)} {a : V 3}
    (hs : Near (𝓝 t) s) (hx : Near (𝓝 a) x) :
    Near (𝓝 (tx t a)) (tx s x) :=
  (hs.prodMk hx).map_nhds (txCLE 3).continuous.continuousAt

omit [Era] [EngineConfig] in
lemma discount_evaluate {p : Hy ℝ} {g g' : Hy Met} {x : Hy (V 4)} {a : V 4}
    (d : Discount p g g') (hp : Ev (0 < p)) (hx : Near (𝓝 a) x) :
    ‖g' x - g x‖ ≺ p := by
  have h := near_nhds_iff.mp ((d a).near hx)
  simp only [dist_zero_right, norm_smul, Real.norm_eq_abs] at h
  ugrow [h, hp]

def page (i : ℕ × ℤ) := pageIndex i.1 i.2

omit [Era] [EngineConfig] in
lemma late {i : Hy (ℕ × ℤ)} (hi : Near deep i) : Near atTop (page i) := by
  apply hi.map
  rw [deep_eq]
  exact tendsto_atTop_mono (fun _ => by dsimp only [page, pageIndex]; omega) tendsto_comap

def slack₀ (i : ℕ) := (Y i ^ 4)⁻¹
def pen (i : ℕ) := slack₀ i ^ 2

variable [Issue]

def ticket (i : ℕ × ℤ) := Issue.e (page i)
def noteVal (i : ℕ × ℤ) := pitch (page i)

structure Ticketed (c : Receiver) : Prop extends Tuned where
  calibrated : c.Calibrated
  symm (i : ℕ) (x : V 4) : (Issue.e i x).IsSymm
  period (i : ℕ) : Function.Periodic (Issue.e i) (tx c.P 0)
  tends (x : V 4) : TendsCAt 4 atTop Issue.e c.g x
  mark : ∀ᶠ i in atTop, c.scale (Issue.e i) = cal.detune script i
  ink (x : V 4) : TendsCAt 3 atTop (fun i y =>
    (pen i)⁻¹ • (Issue.e (i+1) y - Issue.e i y)) (fun _ => 0) x

/-- Ticket at the start `a` and end `b` of one period. -/
structure Coupled (c : Receiver) (a b : Hy ℕ) : Prop where
  same : pitch b ≐ pitch a
  step : pitch b - pitch a ≲ pitch a ^ 3
  quote : Quote c (pitch a ^ 3) (Issue.e a) (Issue.e b)
  slack : slack₀ b ≺ pitch a ^ 2
  tiny {x : Hy (V 4)} {y : V 4} : Near (𝓝 y) x →
    ‖Issue.e b x - Issue.e a x‖ ≺ pitch a ^ 2

namespace Ticketed

variable [YearAPI] {c : Receiver} (h : Ticketed c)
include h

lemma beat {i : Hy ℕ} (hi : Near atTop i) : c.Beat (Issue.e i) (pitch i) where
  toApproaches := ⟨h.calibrated, .of_forall (h.symm _),
    fun x => (h.tends x).reindex hi.tendsto⟩
  pos := h.toTuned.ev i
  small := h.toTuned.small hi
  price := Bound.zero.pinChange ((hi.tendsto.eventually h.mark).mono fun _ m =>
    by rw [m, h.toTuned.detune, sub_self])

lemma discount {a b : Hy ℕ} (hb : Near atTop b) (e : Ev (a = b ∨ a = b+1)) :
    Discount (pen b) (Issue.e b) (Issue.e a) ∧
    pitch a - pitch b ≲ pitch b ^ 3 := by
  rcases Ultrafilter.eventually_or.mp e with w | w
  · refine ⟨fun x => tendsCAt_fixed.congr ?_ (.refl ..),
      Bound.zero.pinChange (w.mono fun _ hi => by rw [hi, sub_self])⟩
    filter_upwards [tendsto_fst.eventually w] with z hz
    rw [hz, sub_self, smul_zero]
  · refine ⟨fun x => ((h.ink x).reindex hb.tendsto).congr ?_ (.refl ..),
      (h.toTuned.step hb 1).pinChange (w.mono fun _ hi => by rw [hi])⟩
    filter_upwards [tendsto_fst.eventually w] with z hz
    rw [hz]

variable [DeviceAPI]

lemma couple {a b : Hy ℕ} (ha : Near atTop a) (e : Ev (a = b ∨ a = b+1)) :
    Coupled c a b := by
  have hb : Near atTop b := tendsto_atTop.2 fun n => by
    filter_upwards [tendsto_atTop.1 ha.tendsto (n+1), e]
    omega
  obtain ⟨d, w⟩ := h.discount hb e
  have hp : Ev (0 < pen b) := .of_forall
    (pow_pos (inv_pos.mpr (pow_pos (y_pos _) _)) _)
  have sm := h.toTuned.small hb
  have eq : pitch b ≐ pitch a := by ugrow [sm,w]
  have y := h.toTuned.price hb
  obtain ⟨s,u,v⟩ : pen b ≺ 1 ∧ pen b ≲ pitch a ^ 3 ∧ slack₀ b ≺ pitch a ^ 2 := by
    unfold pen slack₀
    ugrow [eq,sm,y,h.toTuned.ev b]
  refine ⟨eq, (reverse w.vn_in).vn_out.trans (by ugrow [eq]), ?_, v, fun hx => ?_⟩
  · exact ((h.beat hb).toApproaches.quote (h.beat ha).toApproaches s
      (hp.mono fun i => i.ne') d).symm.raise u
  · apply Bound.trans_strict (Bound.of_ev_eq (.of_forall (norm_sub_rev ..)))
    exact (discount_evaluate d hp hx).trans_bound (by ugrow [u,eq,sm])

lemma pair {i : Hy (ℕ × ℤ)} (hi : Near deep i) :
    Coupled c (page i) (page (succ i)) :=
  h.couple (late hi) (.of_forall (by simp only [page, pageIndex, succ]; omega))

omit [YearAPI] [DeviceAPI] in
lemma turn (i : ℕ) (k : ℤ) (s : ℝ) (x : V 3) :
    Issue.e i (tx (k*c.P+s) x) = Issue.e i (tx s x) := by
  have e : (tx (k*c.P) 0 : V 4) = k • tx c.P 0 := by
    simpa [Int.cast_smul_eq_zsmul] using tx_smul c.P (0 : V 3) (k:ℝ)
  rw [tx_join, e, add_comm]
  exact (h.period i).zsmul k _

omit h [YearAPI] [Issue] [Era] [EngineConfig] [DeviceAPI] in
lemma border {P : ℝ} (hP : 0 < P) (n : ℕ) (k : ℤ) {s : ℝ} (hs : s ∈ Icc 0 P) :
    pageIndex n k = pageIndex n (cycle P (k*P+s)) ∨
    pageIndex n k = pageIndex n (cycle P (k*P+s)) + 1 := by
  rcases hs.2.lt_or_eq with lt | rfl
  · exact Or.inl (by rw [cycle_mul_add _ ⟨hs.1, lt⟩])
  · have w := cycle_mul_add (k+1) ⟨le_refl _,hP⟩
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, add_zero] at w
    rw [w]
    unfold pageIndex
    omega

theorem sequence (proto : ℕ → Met) (δ : ℕ → ℝ → ℝ)
    (hp : ∀ n x, proto n x = Issue.e (pageIndex n (cycle c.P (x 0))) x)
    (hd : ∀ n t, δ n t = slack₀ (pageIndex n (cycle c.P t))) :
    Sequence c ticket noteVal proto δ where
  calibrated := h.calibrated
  beat _ hi := h.beat (late hi)
  quote _ hi := (h.pair hi).quote
  agrees i hi s hs := by
    have e := h.couple (late hi)
      (hs.mono fun a => border h.calibrated.setup.pos _ _ a)
    simp only [hp, hd, tx_zero, h.turn]
    refine ⟨e.slack, fun x ⟨_,hx⟩ => ?_⟩
    obtain ⟨_,_,ht⟩ := isCompact_Icc.exists_near hs
    exact e.tiny (near_tx ht hx)

theorem detunes (proto : ℕ → Met) (δ : ℕ → ℝ → ℝ)
    (hp : ∀ n x, proto n x = Issue.e (pageIndex n (cycle c.P (x 0))) x)
    (hd : ∀ n t, δ n t = slack₀ (pageIndex n (cycle c.P t))) :
    Detunes c.P c.K c.g (c.curve c.g) proto δ :=
  ⟨_,_,_,(h.sequence proto δ hp hd).pinGap⟩

end Ticketed

section
open BaseStation (P)

variable [BaseStation] [PinChoice] [ECore]

def player (D : Device) : Receiver := ⟨BaseStation.e, P, PinChoice.K, D⟩

variable {z : Phase} {D : Device} (h : PinData z D)
include h

lemma player_center : (player D).model.center = z := h.centered.state_eq

lemma player_calibrated : (player D).Calibrated :=
  ⟨h.setup, by rw [player_center h]; exact h.centered,
    by rw [player_center h]; exact h.tangent⟩

lemma plays : ECore.src = (player D).curve (player D).g := by
  funext t
  rw [h.src, ← player_center h]
  rfl

variable [Target] [BiSeries] [BiGauge] [Interior.Scene] [OnSchedule]
    [Era.Valid] [ConfigValid] [YearAPI]

lemma ticketed : Ticketed (player D) where
  toTuned := tuned
  calibrated := player_calibrated h
  symm := OnSchedule.book.symm
  period := OnSchedule.book.time
  tends x := (OnSchedule.book.limit x).of_le (by
    exact_mod_cast (show 4 ≤ reserve Target.r by unfold reserve; omega))
  mark := h.mark
  ink x := by
    have p : cycle P 0 = 0 := by
      simpa using cycle_mul_add 0 ⟨le_refl _,h.setup.pos⟩
    have e (i) : pen i = slack i ^ 2 := by
      rw [slack, OnSchedule.slack, p]
      rfl
    simp only [e]
    exact (OnSchedule.book.step x).of_le (by
      exact_mod_cast (show 3 ≤ order2 by unfold order2 reserve; omega))

omit h in
public theorem pinDetunes [Pins] [DeviceAPI] : PinDetunes where
  detunes := by
    obtain ⟨_,_,d⟩ := Pins.data
    rw [plays d]
    exact (ticketed d).detunes _ _ OnSchedule.book.page OnSchedule.slack

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Pin.Recording.pinDetunes

end

/-! ## Recordings of the actual geometry -/

def recorded (c : Receiver) (g : ℕ → Met) (i : ℕ × ℤ) : Met :=
  shift (i.2 * c.P) (g i.1)

def precision (i : ℕ) := (Y i ^ 3)⁻¹

structure Accurate (c : Receiver) (g : ℕ → Met) : Prop extends Ticketed c where
  falls (x : V 4) : TendsCAt 4 deep (recorded c g) c.g x
  rate (x : V 4) : TendsCAt 3 deep (fun i y =>
    (precision (page i))⁻¹ • (recorded c g i y - ticket i y)) (fun _ => 0) x

open Graph.HJ (seam)

/-- The actual metric at one seam of the base period (not stride). -/
def play (c : Receiver) (g : Met) (j : ℕ) : Met :=
  shift (seam c.P j) g

def anchor (c : Receiver) (n j : ℕ) :=
  c.state (Issue.e (n+j))

def song (c : Receiver) (g : Met) (n j : ℕ) : Tone :=
  c.tone (play c g j) (pitch (n+j))

structure Meter (c : Receiver) (g : Met) (n : ℕ) : Prop extends Tuned where
  calibrated : c.Calibrated
  approaches (i : Hy ℕ) (hi : Near atTop i) : c.Approaches (play c g i)
  clock : Tone.Clock c.model (song c g n)
  anchored (i : Hy ℕ) (hi : Near atTop i) :
    ‖anchor c n i - (song c g n i).center‖ ≲ (song c g n i).t ^ 2

omit [Era] [Issue] [EngineConfig] in
lemma later (n : ℕ) {i : Hy ℕ} (hi : Near atTop i) : Near atTop (n+i) :=
  tendsto_atTop_mono (fun _ => Nat.le_add_left ..) hi.tendsto

omit [Era] [Issue] [EngineConfig] in
lemma deeper (n : ℕ) {i : Hy ℕ} (hi : Near atTop i) :
    Near deep (n,-(i:ℤ)) :=
  (hi.map (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).map
    (tendsto_deeper_mk n)

omit [Era] [Issue] [EngineConfig] in
lemma page_seam (n i : ℕ) : page (n,-(i:ℤ)) = n+i := by simp [page, pageIndex]

omit [Era] [Issue] [EngineConfig] in
lemma recorded_seam (c : Receiver) (g : ℕ → Met) (n i : ℕ) :
    recorded c g (n,-(i:ℤ)) = play c (g n) i := by
  simp [recorded, play, seam]

omit [Issue] [EngineConfig] in
lemma precision_pos (i : ℕ) : 0 < precision i :=
  inv_pos.mpr (pow_pos (y_pos _) _)

omit [Issue] in
lemma Tuned.precise [YearAPI] (h : Tuned) {i : Hy ℕ} (hi : Near atTop i) :
    precision i ≺ pitch i ^ 3 := by
  unfold precision
  ugrow [h.small hi, h.price hi, h.ev i]

namespace Accurate

variable {c : Receiver} {g : ℕ → Met} (h : Accurate c g)
include h

lemma tickets [YearAPI] [DeviceAPI] (n : ℕ) :
    EGain.HasTickets cal script c.P c.g c.model.center (g n) := by
  refine ⟨c.D, c.K, Issue.e, n, h.calibrated.setup, h.calibrated.tangent, h.calibrated.centered,
    h.period, h.symm, h.tends, fun x => ?_, tendsto_iff_near.mpr (fun i hi =>
      (h.toTicketed.beat hi).toApproaches.center),
    eventually_iff_near.mpr (fun i hi => ?_)⟩
  · have r : Tendsto (fun i : ℕ => (n, -(i:ℤ))) atTop deep :=
      tendsto_iff_near.mpr fun i hi => deeper n hi
    refine ((h.rate x).reindex r).congr ?_ (.refl ..)
    filter_upwards with j
    rw [precision, inv_inv, page_seam, recorded_seam, play, ticket, page_seam, shift,
      add_comm j.2]
    rfl
  · have b := (h.toTicketed.beat hi).toApproaches
    filter_upwards [b.armed, b.tune, b.hop.ev_contDiffAt b.center (by decide),
      hi.tendsto.eventually h.mark] with _ arm tune diff mark
    exact ⟨arm, mark, diff, tune.neg, (bell_height arm).trans (congrArg _ mark),
      tune.fixed, tune.left, tune.curvature⟩

lemma discount {i : Hy (ℕ × ℤ)} (hi : Near deep i) :
    Discount (precision (page i)) (ticket i) (recorded c g i) :=
  fun x => (h.rate x).reindex hi.tendsto

variable [YearAPI] [DeviceAPI]

lemma sequence : Sequence c ticket noteVal g (fun _ _ => 0) where
  calibrated := h.calibrated
  beat _ hi := h.toTicketed.beat (late hi)
  quote _ hi := (h.toTicketed.pair hi).quote
  agrees i hi s hs := by
    unfold noteVal
    have sm := h.toTuned.small (late hi)
    have d : precision (page i) ≺ pitch (page i) ^ 2 := by
      ugrow [h.toTuned.precise (late hi),sm]
    refine ⟨Bound.zero.trans_strict d, fun x ⟨_,hx⟩ => ?_⟩
    obtain ⟨_,_,ht⟩ := isCompact_Icc.exists_near hs
    have v := discount_evaluate (h.discount hi)
      (.of_forall (precision_pos _)) (near_tx ht hx)
    unfold recorded shift at v
    simp only [tx_join]
    simpa only [add_comm] using v.trans_bound d.bound

theorem arcs : ∃ q, ArcFamily c.P c.K (c.curve c.g) g q ∧
    ∀ᶠ n in atTop, ∀ j : ℕ, q (n,-(j:ℤ)) 0 = (anchor c n j).1 := by
  have w := h.sequence.pinGap
  obtain ⟨q,m,s⟩ := w.arcs g (fun _ _ => by
    refine ((h.falls _).of_le (by decide)).congr ?_ (.refl ..)
    filter_upwards with i
    rw [recorded, shift, tx_join, tx_sp, add_comm]) (.of_forall fun _ _ _ => by simp)
  refine ⟨q,m, (eventually_deeper.mp s).1.mono fun n hn j => ?_⟩
  rw [hn, curve_zero, ticket, page_seam]
  rfl

variable {n : ℕ} (hs : ∀ x, (g n x).IsSymm)
include hs

omit [YearAPI] [DeviceAPI] in
lemma approaches {i : Hy ℕ} (hi : Near atTop i) :
    c.Approaches (play c (g n) i) := by
  simp only [← recorded_seam]
  exact ⟨h.calibrated, .of_forall (fun _ => hs _),
    fun x => (h.falls x).reindex (deeper n hi).tendsto⟩

lemma quote {i : Hy ℕ} (hi : Near atTop i) :
    c.Quote (pitch (n+i) ^ 3) (Issue.e (n+i)) (play c (g n) i) := by
  have d := h.discount (deeper n hi)
  simp only [ticket, page_seam, recorded_seam] at d
  have w := h.toTuned.precise (later n hi)
  exact ((h.toTicketed.beat (later n hi)).toApproaches.quote (h.approaches hs hi)
    (by ugrow [w, h.toTuned.small (later n hi)])
    (.of_forall (precision_pos _).ne') d).raise w.bound

lemma resonant {i : Hy ℕ} (hi : Near atTop i) :
    Tone.Resonant c.model (song c (g n) n i) :=
  ((h.toTicketed.beat (later n hi)).forward (h.approaches hs hi)
    (h.quote hs hi)).resonant

lemma adjacent {i : Hy ℕ} (hi : Near atTop i) :
    Tone.Adjacent (song c (g n) n (i+1)) (song c (g n) n i) := by
  have hx : Near atTop (i+1) := tendsto_atTop_mono (fun _ => Nat.le_succ _) hi.tendsto
  have e := h.toTicketed.couple (later n hx) (b := n+i)
    (.of_forall (.inr (by omega)))
  exact ((h.quote hs hx).symm.trans (e.quote.trans
    ((h.quote hs hi).raise (by ugrow [e.same])))).adjacent e.step

theorem meter : Meter c (g n) n where
  toTuned := h.toTuned
  calibrated := h.calibrated
  approaches _ := h.approaches hs
  clock := ⟨by
    obtain ⟨_,hi⟩ : ∃ i : Hy ℕ, Near atTop i := exists_near _
    exact (h.approaches hs hi).hyper, fun _ => h.resonant hs, fun _ => h.adjacent hs⟩
  anchored i hi :=
    (h.quote hs hi).symm.center.trans
      (show _ ≲ pitch (n+i) ^ 2 from by ugrow [h.toTuned.small (later n hi)])

end Accurate

theorem accurate
    [BaseStation] [PinChoice] [ECore] [Target] [BiSeries] [BiGauge] [Interior.Scene]
    [OnSchedule] [Era.Valid] [ConfigValid] [YearAPI]
    [Run] [IField] [EField] [EAccuracy] [ETracks]
    {z : Phase} {D : Device} (h : PinData z D) :
    Accurate (player D) EField.e where
  toTicketed := ticketed h
  falls x := by
    have hk : 4 ≤ order Run.r := by unfold order; omega
    refine ((ETracks.tends x).of_le (by exact_mod_cast hk)).congr ?_ (.refl ..)
    filter_upwards with i
    rw [recorded, shift, add_comm]
    rfl
  rate x := by
    have hk : 3 ≤ order Run.r := by unfold order; omega
    refine ((EAccuracy.normalized x).of_le (by exact_mod_cast hk)).congr ?_ (.refl ..)
    filter_upwards with i
    rw [recorded, shift, add_comm, precision, inv_inv]
    rfl

end

/-!
# Hearing the pin song (Ao1)

Compare all passages with the source. We work at the base period
on actual normalized metric windows, but return an estimate at a
fixed stride; this allows the graph and gain arguments downstream
to choose the stride freely while the calibrated data still sees
the original period.

-/

section

open Filter Set Bichar Estimate Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Obs Obs.EGain Graph
open Graph.HJ (seam seam_succ seam_nonpos seam_antitone)
open Receiver

lemma later_of {i j : Hy ℕ} (hi : Near atTop i) (hj : Ev (i ≤ j)) :
    Near atTop j :=
  tendsto_atTop_mono' _ hj hi.tendsto

variable {P : ℝ} {k : ℕ}

lemma seam_mul (P : ℝ) (k i : ℕ) : seam P (i*k) = seam (k*P) i := by
  simp only [seam, Nat.cast_mul, mul_assoc]

lemma seam_scale (hk : 0 < k) {i : Hy ℕ} (hi : Near atTop i) :
    Near atTop (i*k) :=
  later_of hi (.of_forall (Nat.le_mul_of_pos_right _ hk))

lemma divide (hk : 0 < k) {i : Hy ℕ} (hi : Near atTop i) :
    Near atTop (i/k) :=
  near_atTop.mpr fun n => (near_atTop.mp hi (n*k)).mono
    (Nat.le_div_iff_mul_le hk).mpr

lemma offset (hk : 0 < k) (i : Hy ℕ) :
    ∃ r : ℕ, Ev (seam P i = seam P r + seam (k*P) (i/k)) := by
  obtain ⟨r, _, h⟩ := (finite_Iio k).isCompact.exists_near (x := i%k)
    (.of_forall (Nat.mod_lt _ hk))
  refine ⟨r, ?_⟩
  filter_upwards [h.ev (show ∀ᶠ x in 𝓝 r, x = r from by simp)] with _ hr
  have e : (i:ℝ) = r + (i/k : ℕ)*(k:ℝ) := by
    exact_mod_cast (by rw [←hr, Nat.mul_comm, Nat.mod_add_div] : i = r+i/k*k)
  rw [seam, seam, seam, e, add_mul, mul_assoc, neg_add]

lemma combine {a b : ℕ} (hab : a ≤ b) (k : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.Ico (i*k) ((i+1)*k), f j) =
      ∑ j ∈ Finset.Ico (a*k) (b*k), f j := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, ih]
    exact Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right _ hb)
      (Nat.mul_le_mul_right _ (Nat.le_succ _))

variable {g : Met} {Z Y : ℝ → Phase} {S R : Set (V 4)} {I J : Set ℝ}

lemma cost_add (h : Track g S Z I) {s t u : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hu : u ∈ I) :
    cost g s (Z s) u = cost g s (Z s) t + cost g t (Z t) u := by
  have e := (h.lives s hs t ht).mult_p_comp (h.lives s hs u hu)
  rw [h.follows s hs t ht] at e
  unfold cost
  rw [← e, Real.log_mul (h.lives s hs t ht).mult_pos.ne' (h.lives t ht u hu).mult_pos.ne',
    neg_add]

lemma fee_join (h : Track g S Z I)
    {a b : ℕ} (hab : a ≤ b) (hi : ∀ i ∈ Icc a b, seam P i ∈ I) :
    (∑ i ∈ Finset.Ico a b, fee g P Z i) =
      cost g (seam P b) (Z (seam P b)) (seam P a) := by
  induction b,hab using Nat.le_induction with
  | base =>
    have ha := hi a ⟨le_rfl, le_rfl⟩
    simp only [Finset.Ico_self, Finset.sum_empty]
    exact (left_eq_add.mp (cost_add h ha ha ha)).symm
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab,
      ih (fun i hm => hi i ⟨hm.1,hm.2.trans (Nat.le_succ _)⟩), add_comm]
    have he := hab.trans (Nat.le_succ _)
    exact (cost_add h (hi _ ⟨he, le_rfl⟩) (hi b ⟨hab, Nat.le_succ _⟩) (hi _ ⟨le_rfl, he⟩)).symm

lemma fee_stride (h : Track g S Z I)
    (i : ℕ) (hi : ∀ j ∈ Icc (i*k) ((i+1)*k), seam P j ∈ I) :
    fee g (k*P) Z i = ∑ j ∈ Finset.Ico (i*k) ((i+1)*k), fee g P Z j := by
  rw [fee_join h (Nat.mul_le_mul_right _ (Nat.le_succ _)) hi, seam_mul, seam_mul]
  rfl

def price (g : Met) (P : ℝ) (Z Y : ℝ → Phase) (a b : ℕ) :=
  ∑ i ∈ Finset.Ico a b, |fee g P Z i - fee g P Y i|

lemma price_nn (g : Met) (P : ℝ) (Z Y : ℝ → Phase) (a b : ℕ) :
    0 ≤ price g P Z Y a b := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma price_stride (h : Track g S Z I) (h' : Track g R Y J) {a b : ℕ} (hab : a ≤ b)
    (hi : ∀ j ∈ Icc (a*k) (b*k), seam P j ∈ I ∩ J) :
    price g (k*P) Z Y a b ≤ price g P Z Y (a*k) (b*k) := by
  unfold price
  rw [← combine hab k]
  refine Finset.sum_le_sum fun i w => ?_
  obtain ⟨l,r⟩ := Finset.mem_Ico.mp w
  have m := Icc_subset_Icc (Nat.mul_le_mul_right k l)
    (Nat.mul_le_mul_right k (show i+1 ≤ b from r))
  rw [fee_stride h i (fun _ v => (hi _ (m v)).1), fee_stride h' i (fun _ v => (hi _ (m v)).2),
    ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

variable {c : Receiver} {n : ℕ} [Era] [EngineConfig]

def listen (c : Receiver) (Z : ℝ → Phase) (i : ℕ) :=
  Z (seam c.P i)

lemma step (h : Track g S Z I) (n i : ℕ) (ha : seam c.P i ∈ I) (hb : seam c.P (i+1) ∈ I) :
    listen c Z i = (song c g n (i+1)).hop (listen c Z (i+1)) := by
  change _ = pRay (play c g _) 0 _ _
  rw [play, pRay_shift, zero_add, add_comm c.P, seam_succ]
  exact (h.follows _ hb _ ha).symm

lemma as_fee (n i : ℕ) :
    (song c g n (i+1)).cost (listen c Z (i+1)) = fee g c.P Z i := by
  change -Real.log (mult (play c g _) 0 _ _) = _
  rw [play, mult_shift, zero_add, add_comm c.P, seam_succ]
  rfl

variable [Issue]

lemma Meter.follow (h : Meter c g n) {i : Hy ℕ} (hi : Near atTop i) {x : Hy Phase}
    (hx : Near (𝓝 c.model.center) x) (r : ℕ) :
    Near (𝓝 c.model.center) (pRay (play c g i) 0 x (seam c.P r)) := by
  have w := h.calibrated
  have e := w.through (seam c.P r)
  have f := (((h.approaches _ hi).flow e).post (cd_normed e.lives.finish.2)).near
    ((Near.const _).prodMk (hx.prodMk (.const _)))
  have k := (w.periodic.nat_mul r).neg 0
  rw [zero_add, ray_self] at k
  change Near (𝓝 (normed (ray c.g 0 (c.state c.g) (-(r*c.P))))) _ at f
  rw [k, state, normed_eq w.armed.unit_state] at f
  exact f

lemma Meter.fill (h : Meter c g n) (hk : 0 < k)
    {i : Hy ℕ} (hi : Near atTop i) {I : Hy (Set ℝ)} {Z : Hy (ℝ → Phase)}
    (hz : Ev (Track g S Z I))
    (ha : Ev (seam (k*c.P) (i/k) ∈ I)) (hb : Ev (seam c.P i ∈ I))
    (hx : Near (𝓝 c.model.center) (Z (seam (k*c.P) (i/k)))) :
    Near (𝓝 c.model.center) (listen c Z i) := by
  obtain ⟨r,w⟩ := offset hk (P := c.P) i
  refine (h.follow (seam_scale hk (divide hk hi)) hx r).congr ?_
  filter_upwards [hz, ha, hb, w] with _ t a b e
  rw [play, pRay_shift, zero_add, seam_mul, ← e]
  exact t.follows _ a _ b

structure Auditor (c : Receiver) (g : Met) (n k : ℕ)
    (R S : Set (V 4)) (Y : ℝ → Phase) (u : ℝ) : Prop extends Meter c g n where
  hk : 0 < k
  track : Track g R Y (Iic u)
  limit : Tendsto (fun j => Y (seam (k*c.P) j)) atTop (𝓝 c.model.center)
  over (i : Hy ℕ) (hi : Near atTop i)
    (hx : Near (𝓝 c.model.center) (listen c Y i))
    (hy : Near (𝓝 c.model.center) (anchor c n i)) :
    Tone.Support (song c g n i) (listen c Y i) (anchor c n i)
  under (i : Hy ℕ) (hi : Near atTop i) (x : Hy Phase)
    (hx : Near (𝓝 c.model.center) x)
    (hy : Near (𝓝 c.model.center) (listen c Y i)) :
    Ev (tx (seam c.P i) x.1 ∈ S) → Tone.Support (song c g n i) x (listen c Y i)

namespace Auditor

variable {u : ℝ} (h : Auditor c g n k R S Y u)
include h

lemma pos : 0 < c.P := h.calibrated.setup.pos

lemma time {i : Hy ℕ} (hi : Near atTop i) :
    Ev (∀ j, i ≤ j → seam c.P j ∈ Iic u) :=
  (hi.tendsto.eventually ((Graph.HJ.seam_tendsto h.pos).eventually
    (eventually_le_atBot u))).mono fun _ hi _ le => (seam_antitone h.pos.le le).trans hi

lemma near {i : Hy ℕ} (hi : Near atTop i) :
    Near (𝓝 c.model.center) (anchor c n i) := by
  have w := h.clock.resonant _ hi
  exact w.center.pinShift ((h.anchored _ hi).trans_strict (by ugrow [w.t]))

lemma source {i : Hy ℕ} (hi : Near atTop i) :
    Near (𝓝 c.model.center) (listen c Y i) :=
  h.toMeter.fill h.hk hi (.of_forall h.track)
    ((h.time (seam_scale h.hk (divide h.hk hi))).mono fun ht => by
      rw [← seam_mul]; exact ht _ le_rfl)
    ((h.time hi).mono fun ht => ht _ le_rfl) ((divide h.hk hi).map h.limit)

lemma upper : Tone.Upper c.model (song c g n) (listen c Y) where
  clock := h.clock
  close _ := h.source
  step i hi := (h.time hi).mono fun ht => step h.track n i (ht _ le_rfl) (ht _ (Nat.le_succ _))
  sign _ hi :=
    ⟨_, h.anchored _ hi, h.over _ hi (h.source hi) (h.near hi)⟩

variable [YearAPI]

lemma slot {i : Hy ℕ} (hi : Near atTop i) (j : ℕ) :
    fee g c.P Y (i+j) - pitch i ≲ rr i := by
  have hx : Near atTop (i+j+1) := later_of hi (.of_forall (by intro; omega))
  have f := (h.upper).cost _ hx
  simp only [as_fee] at f
  change _ - pitch (n+(i+j+1)) ≲ pitch (n+(i+j+1)) ^ 2 at f
  have e (i : ℕ) : n+(i+j+1) = i+(n+j+1) := by omega
  simp only [e] at f
  have s := h.toTuned.same hi (n+j+1)
  have u := h.toTuned.rate hi
  have p := h.toTuned.step hi (n+j+1)
  refine ((f.trans (show _ ≲ rr i from by ugrow [s,u])).add
    (p.trans (by ugrow [u,h.toTuned.small hi]))).pinChange ?_
  exact .of_forall (sub_add_sub_cancel ..).symm

lemma gain : (fun i => fee g (k*c.P) Y i - k * pitch (i*k)) =O[atTop] rr := by
  refine isBigO_iff_bound.mpr fun i hi => ?_
  have s : (∑ j ∈ Finset.range k, (fee g c.P Y (i*k+j) - pitch (i*k))) ≲ rr (i*k) :=
    Bound.sum fun j _ => h.slot (seam_scale h.hk hi) j
  have a : rr (i*k) ≲ rr i :=
    .of_le (.of_forall (rr_pos _).le)
      (.of_forall (YearAPI.rr_antitone (Nat.le_mul_of_pos_right _ h.hk)))
  refine (s.trans a).pinChange ?_
  filter_upwards [h.time (seam_scale h.hk hi)] with _ ht
  rw [fee_stride h.track i (fun _ hj => ht _ hj.1),
    Finset.sum_Ico_eq_sum_range, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.add_mul i, one_mul, Nat.add_sub_cancel_left]

lemma floor {i b : Hy ℕ} (hi : Near atTop i) (hb : Near atTop b) (he : Ev (i ≤ b*k)) :
    Ev (rr b ≤ (song c g n i).t) := by
  have w : rr b ≲ rr (n+b*k) := (theta hb (YearAPI.rr_scale n k h.hk).isTheta).2
  have u : rr (n+b*k) ≲ rr (n+i) :=
    .of_le (.of_forall (rr_pos _).le)
      (he.mono fun x => YearAPI.rr_antitone (Nat.add_le_add_left x _))
  change Ev (rr b ≤ pitch (n+i))
  have sm := h.toTuned.small (later n hi)
  have r := h.toTuned.rate (later n hi)
  ugrow [sm,r,u,w,h.toTuned.ev (n+i)]

omit h [YearAPI] [Era] [EngineConfig] [Issue] in
lemma rr_bounds (i : ℕ) :
    rr i ∈ Ioc (0:ℝ) 1 ∧ Real.log (1+(rr i)⁻¹) ≤ sigNoise i := by
  refine ⟨⟨rr_pos _, ?_⟩, ?_⟩
  · exact one_div_le_one_div_of_le one_pos (le_max_right _ _)
      |>.trans (by rw [one_div, inv_one])
  · refine Real.log_le_log (add_pos one_pos (inv_pos.mpr (rr_pos _))) ?_
    rw [rr, one_div, inv_inv]
    exact add_le_add_left (by norm_num) _

def times (c : Receiver) (k a b : ℕ) :=
  Icc (seam (k*c.P) b) (seam (k*c.P) a)

omit [YearAPI] in
lemma mem {a b i : ℕ} (hi : i ∈ Icc (a*k) (b*k)) : seam c.P i ∈ times c k a b := by
  simp only [times, ← seam_mul]
  exact ⟨seam_antitone h.pos.le hi.2, seam_antitone h.pos.le hi.1⟩

lemma passage {a b : Hy ℕ} (ha : Near atTop a) (hab : Ev (a ≤ b))
    {Z : Hy (ℝ → Phase)} (hz : Ev (Track g S Z (times c k a b)))
    (close : ∀ j : Hy ℕ, Ev (j ∈ Icc a b) →
      Near (𝓝 c.model.center) (Z (seam (k*c.P) j))) :
    price g (k*c.P) Z Y a b ≲ sigNoise b := by
  have hp := seam_scale h.hk ha
  have hb := later_of ha hab
  have pq := hab.mono fun e => Nat.mul_le_mul_right k e
  have late {i : Hy ℕ} (hi : Ev (i ∈ Icc (a*k) (b*k))) := later_of hp (hi.mono And.left)

  have all (i : Hy ℕ) (hi : Ev (i ∈ Icc (a*k) (b*k))) :
      Near (𝓝 c.model.center) (listen c Z i) := by
    have d : Ev (i/k ∈ Icc a b) := hi.mono fun e =>
      ⟨(Nat.le_div_iff_mul_le h.hk).mpr e.1,
        (Nat.div_le_div_right e.2).trans (by rw [Nat.mul_div_cancel _ h.hk])⟩
    refine h.toMeter.fill h.hk (late hi) hz ?_ (hi.mono h.mem) (close _ d)
    exact d.mono fun e => by
      rw [← seam_mul]
      exact h.mem ⟨Nat.mul_le_mul_right _ e.1,Nat.mul_le_mul_right _ e.2⟩

  have sign (i : Hy ℕ) (hi : Ev (i ∈ Icc (a*k) (b*k))) :=
    h.under _ (late hi) _ (all i hi) (h.source (late hi))
      ((hz.and hi).mono fun e => e.1.mem _ (h.mem e.2))

  have m := (h.upper).sum hp pq (b := rr b)
    (.of_forall (rr_bounds _).1) (fun _ hi => h.floor (late hi) hb (hi.mono And.right))
    (listen c Z) all sign fun i hi =>
      (hz.and hi).mono fun ⟨t,l,r⟩ => step t _ _
        (h.mem ⟨l,r.le⟩) (h.mem ⟨l.trans (Nat.le_succ _),r⟩)
  simp only [as_fee] at m

  calc
    _ ≲ price g c.P Z Y (a*k) (b*k) :=
      .of_le (.of_forall (price_nn ..)) ((hz.and (hab.and (h.time hp))).mono fun e =>
        price_stride e.1 h.track e.2.1 fun _ hi => ⟨h.mem hi, e.2.2 _ hi.1⟩)
    _ ≲ Real.log (1+(rr b)⁻¹) := m
    _ ≲ sigNoise b :=
      .of_le (.of_forall (Real.log_nonneg (le_add_of_nonneg_right
        (inv_pos.mpr (rr_pos _)).le))) (.of_forall (rr_bounds _).2)

theorem sharp : Fares g (k*c.P) c.model.center (fun i => k * pitch (i*k)) S Y := by
  refine ⟨h.gain, ?_⟩
  unfold Match
  by_contra! bad
  obtain ⟨ε,hε⟩ := exists_near (𝓝[>] (0:ℝ))
  obtain ⟨N,hN⟩ := exists_near (atTop : Filter ℕ)
  obtain ⟨C,hC⟩ := exists_near (atTop : Filter ℝ)
  have ev := hε.mem_of_within.mono fun hp => bad ε hp N C

  obtain ⟨a,ha⟩ := ev_exists.mp ev
  obtain ⟨b,hb⟩ := ev_exists.mp ha
  obtain ⟨n_le, hab, hz⟩ := (ev_and.trans (and_congr_right' ev_and)).mp hb
  obtain ⟨Z, hw⟩ := ev_exists.mp hz
  obtain ⟨t, close, hi⟩ := (ev_and.trans (and_congr_right' ev_and)).mp hw

  have w := h.passage (later_of hN n_le) hab t
    (fun j hj => near_nhds_iff.mpr <| Bound.trans_strict
      (.of_le (.of_forall dist_nonneg)
        ((close.and hj).mono fun e => (e.1 j e.2).le))
      (near_zero_iff.mp hε.of_within))
  obtain ⟨D,hD,s⟩ := w
  refine ev_const.mp ?_
  filter_upwards [hi,s,near_atTop.mp hC D] with _ r u he
  rw [abs_of_nonneg (price_nn ..), abs_of_pos (sigNoise_pos _)] at u
  exact r.not_ge (u.trans (mul_le_mul_of_nonneg_right he (sigNoise_pos _).le))

end Auditor

end

/-!
# Proof of the sharp pin law

To apply the pin estimate we still need the supporting inequality.
In each period we use the path constructed by detuning. This path
survives for the infinite past in the closed annulus and is thus on the
post side (at worst on the horizon). So our choice of anchor phase has
larger gap than any pre-side phase. Additionally the actual source
phase itself has larger (or equal) gap than any pre-side phase.
We linearize these inequalities; this exploits alignment of the phase
height with the limiting pin conormal. See Ai2 and Ao1.

-/

section

open Filter Set Bichar Estimate Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Obs Obs.EGain Graph Merger
open Graph.HJ (seam seam_succ seam_nonpos)
open SmoothBranching.Expansion Obs.Expansion Receiver World

def gap (F : RadGraph) (s : ℝ) (x : Phase) :=
  F.gap (tx s x.1)

/-- Convergence of horizons on successive stride seams. -/
def Approach (F : RadGraph) (T : ℝ) (G : Horizon) :=
  ∀ t x, rad x = 1 →
    TendsCAt 2 atTop (fun j => HJ.shift (seam T j) G.r) F.r (t,x)

variable {F : RadGraph} {G : Horizon}

lemma gap_limit {k : ℕ} (hk : 0 < k) {P : ℝ} (p : Function.Periodic F.r (P,0))
    (h : Approach F (k*P) G)
    {x : Phase} (hx : x.1 ≠ 0)
    {i : Hy ℕ} (hi : Near atTop i) :
    TendsCAt 1 uf (fun _ => gap G.toRadGraph (seam P i)) (gap F 0) x := by
  obtain ⟨r,e⟩ := offset hk (P := P) i
  have v := (h (seam P r) (angle x.1) (rad_angle _)).reindex (divide hk hi).tendsto
  have m := (tendsCAt_fst.post (contDiffAt_rad hx)).sub
    ((tendsCAt_fixed.prodMk (tendsCAt_fst.post (contDiffAt_angle hx))).andThen v)
  refine (m.of_le (by decide)).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually e] with z ez
    dsimp only [gap, HJ.shift]
    rw [RadGraph.gap_tx, ez, add_comm (seam P r)]
  · apply Eventually.of_forall
    intro y
    have pe := (p.nsmul r).neg (0, angle y.1)
    simp only [Prod.smul_mk, smul_zero, Prod.neg_mk, neg_zero,
      Prod.mk_add_mk, zero_add, add_zero, nsmul_eq_mul] at pe
    dsimp only
    rw [gap, RadGraph.gap_tx, seam, pe]

/-- Calibration of height by gap at the limiting graph. -/
structure Loud (c : Receiver) (F : RadGraph) (θ : V 3) : Prop where
  period : Function.Periodic F.r (c.P, 0)
  hit : ∀ t, F.gap (tx t (c.curve c.g t)) = 0
  origin : c.curve c.g 0 = sp (F.pt (0,θ))
  reg : F.Reg 1 univ
  room : ∀ t, c.curve c.g t ∈ interior annulus
  calibrated : c.Calibrated

variable {c : Receiver} {θ : V 3}

namespace Loud

variable (h : Loud c F θ)
include h

lemma origin' : c.model.center.1 = sp (F.pt (0,θ)) :=
  (c.curve_zero c.g).symm.trans h.origin

lemma base : F.pt (0,θ) = tx 0 c.model.center.1 := by
  rw [h.origin']
  exact (tx_sp _).symm

lemma diff : DifferentiableAt ℝ F.gap (tx 0 c.model.center.1) :=
  (c.curve_zero c.g ▸ (h.reg.cd_gap_zero (mem_univ _) (h.hit 0)).differentiableAt one_ne_zero :
    DifferentiableAt ℝ F.gap (tx 0 (c.state c.g).1))

lemma ne : c.model.center.1 ≠ 0 := by
  have e := h.reg.sp_ne (mem_univ _) (h.hit 0)
  rw [sp_tx, curve_zero] at e
  exact e

variable [EGain.API] (hn : LiftNull F c.g θ)
include hn

lemma eq_lift : c.model.center = EGain.lift F 0 θ :=
  EGain.API.unique hn (by rw [h.base]; exact h.diff) (h.calibrated.lives 0) h.origin'
    h.calibrated.armed.unit_state (.of_forall h.hit)

lemma signed (ht : c.model.Tune) : ∃ d < 0,
    fderiv ℝ (fun x => d * gap F 0 x) c.model.center = c.model.height := by
  obtain ⟨a,ha,f⟩ := hn
  rw [← h.eq_lift ⟨a,ha,f⟩, h.base] at f
  let u := (taut c.model.center c.model.axis)⁻¹
  refine ⟨u*a,mul_neg_of_neg_of_pos (inv_neg''.mpr ht.neg) ha,?_⟩
  have df := h.diff.hasFDerivAt.comp c.model.center
    ((txCLE 3).hasFDerivAt.comp _
      ((hasFDerivAt_const (0:ℝ) _).prodMk hasFDerivAt_fst))
  refine (df.const_mul (u*a)).fderiv.trans ?_
  refine ContinuousLinearMap.ext fun v => ?_
  change u*a*fderiv ℝ F.gap _ (tx 0 v.1) = _
  rw [mul_assoc, ← f, Bichar.cov, dot_tx_zero, sp_wav]
  rfl

end Loud

lemma loud_of_scene [Graph.SpeedAPI] [Target] [BaseStation] [ECore] [SceneData] [SceneOK]
    (hc : c.Calibrated) (hp : c.P = BaseStation.P) (hm : ECore.src = c.curve c.g) :
    Loud c ECore.Γ SceneData.src := by
  have h := SceneOK.valid.toLocal
  have hit (t : ℝ) : ECore.Γ.gap (tx t (c.curve c.g t)) = 0 := by
    rw [← hm, SceneOK.pin]
    have e : tx t (sp (SceneData.s.pinPt t)) = SceneData.s.pinPt t := tx_sp (SceneData.s.pinPt t)
    rw [e]
    exact h.gap_pinPt t
  refine ⟨by rw [hp]; exact h.Γ_period, hit, ?_, h.reg, fun t => ?_, hc⟩
  · rw [← hm, SceneOK.pin, Scene.pinPt, Scene.pin_zero]; rfl
  have r : rad (c.curve c.g t) ∈ Ioo rim stop := by
    have w := hit t
    rw [RadGraph.gap_tx, sub_eq_zero] at w
    rw [w]
    exact h.bounds _ (rad_angle _)
  exact mem_interior_iff_mem_nhds.mpr ((continuous_rad.tendsto _)
    (mem_of_superset (isOpen_Ioo.mem_nhds r) Ioo_subset_Icc_self))

/-! ## Side of the anchor -/

/-- Positive physical scale. -/
structure Physical (g g' : Met) : Prop where
  sliced (x : V 4) : Sliced (g' x)
  scale (x : V 4) : ∃ a : ℝ, 0 < a ∧ g' x = a • g x

lemma Physical.symm {g g' : Met} (h : Physical g g') (x : V 4) :
    (g x).IsSymm := by
  obtain ⟨a,ha,e⟩ := h.scale x
  exact ((sliced_smul_iff ha).mp (e ▸ h.sliced x)).isSymm

lemma causal_link [Lor.PathTheory] {g g' : Met} (h : Physical g g') (a : ℝ) {P : ℝ}
    (hp : 0 < P) (ht : a+P ≤ 0) (q : ℝ → V 3)
    (hq : ∀ t ∈ Icc 0 P,
      ContDiffAt ℝ 1 q t ∧ q t ∈ annulus ∧
      bil (g (tx (a+t) (q t))) (tx 1 (deriv q t)) (tx 1 (deriv q t)) < 0) :
    (Lor.ofSlice g').Causal (chamber (Iic 0)) (tx a (q 0)) (tx (a+P) (q P)) := by
  let p := fun t => tx (a+t) (q t)
  have d (t) (m : t ∈ Icc 0 P) : HasDerivAt p (tx 1 (deriv q t)) t :=
    (txCLE 3).hasFDerivAt.comp_hasDerivAt t <| ((hasDerivAt_id' t).const_add a).prodMk
      (((hq t m).1.differentiableAt one_ne_zero).hasDerivAt)
  rw [show tx a (q 0) = p 0 from by unfold p; rw [add_zero]]
  refine Lor.Causal.of_deriv hp.le (fun t m => (d t m).differentiableAt) ?_ (fun t m => ?_)
  · exact fun t m => ⟨(by gcongr; exact m.2 : a+t ≤ a+P).trans ht,
      by unfold p; rw [sp_tx]; exact (hq t m).2.1⟩
  · rw [(d t m).deriv]
    obtain ⟨s,hs,e⟩ := h.scale (p t)
    refine (h.sliced _).causal_iff.mpr ⟨?_, zero_le_one⟩
    rw [e, smul_bil]
    exact (mul_neg_of_pos_of_neg hs (hq t m).2.2).le

def spot (c : Receiver) [Issue] (n i : ℕ) : V 4 := tx (seam c.P i) (anchor c n i).1

lemma side_of_link [Issue] {g' : Met} {n : ℕ} (hp : 0 < c.P)
    (link : ∀ i, (Lor.ofSlice g').Causal (chamber (Iic 0)) (spot c n (i+1)) (spot c n i))
    (i : ℕ) : spot c n i ∉ safe g' := by
  rintro ⟨_, T, m⟩
  obtain ⟨j,lt,le⟩ := (((HJ.seam_tendsto hp).eventually (eventually_lt_atBot T)).and
    (eventually_ge_atTop i)).exists
  apply lt.not_ge
  refine m (spot c n j) ?_
  clear lt
  induction j, le using Nat.le_induction with
  | base => exact .refl (link i).right_mem
  | succ j _ ih => exact (link j).trans ih

variable [Era] [EngineConfig] [Issue]

lemma Accurate.link [Lor.PathTheory] [YearAPI] [DeviceAPI] {g : ℕ → Met}
    (h : Accurate c g) (room : ∀ t, c.curve c.g t ∈ interior annulus) :
    ∀ᶠ n in atTop, ∀ g', Physical (g n) g' → ∀ i,
      (Lor.ofSlice g').Causal (chamber (Iic 0)) (spot c n (i+1)) (spot c n i) := by
  obtain ⟨q,hq,e⟩ := h.arcs
  have gap := h.sequence.pinGap
  have compact := (isCompact_Icc (a := 0) (b := c.P)).image gap.cd_pin.continuous
  obtain ⟨ε,hε,r⟩ := compact.exists_thickening_subset_open isOpen_interior
    (image_subset_iff.mpr fun t _ => room t)
  filter_upwards [e,hq.good,(eventually_deeper.mp (hq.close ε hε)).1] with n en good dist
  intro g' hg i
  let k : ℤ := -((i+1:ℕ):ℤ)
  have time : k*c.P = seam c.P (i+1) := by
    rw [seam]; simp only [k, Int.cast_neg, Int.cast_natCast, neg_mul]
  have endT : k*c.P + c.P = seam c.P i := by rw [time, seam_succ]
  have step := causal_link hg _ hq.pos (endT.le.trans (seam_nonpos hq.pos.le i))
    (q (n,k)) (fun t m => ⟨((good k).2 t m).1,
      interior_subset (r (Metric.mem_thickening_iff.mpr
        ⟨_,mem_image_of_mem _ m, dist k t m⟩)),
      ((good k).2 t m).2.2⟩)
  have e₀ : q (n,k) 0 = (anchor c n (i+1)).1 := en _
  rw [e₀, endT, time, (good k).1, show k + 1 = -(i:ℤ) by omega, en] at step
  exact step

variable [EGain.API] [Lor.PathTheory] [YearAPI] [DeviceAPI]

theorem Accurate.sharp {g : ℕ → Met} (h : Accurate c g) (w : Loud c F θ)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n in atTop, ∀ g', Physical (g n) g' → ∀ G : Horizon,
      G.FinitePast g' (Iic 0) → Approach F (k*c.P) G → LiftNull F c.g θ →
      SharpPin (g n) G (k*c.P) (EGain.lift F 0 θ) (fun i => k * pitch (i*k)) := by
  filter_upwards [h.link w.room] with n link
  intro g' hg G fin lim null
  rw [← w.eq_lift null]
  have m := h.meter hg.symm
  intro Y track converges
  have sup (i : Hy ℕ) (hi : Near atTop i) (x y : Hy Phase)
      (hx : Near (𝓝 c.model.center) x) (hy : Near (𝓝 c.model.center) y)
      (e : Ev (G.gap (tx (seam c.P i) x.1) ≤ G.gap (tx (seam c.P i) y.1))) :
      Tone.Support (song c (g n) n i) x y := by
    have res := m.clock.resonant i hi
    obtain ⟨d,hd,f⟩ := w.signed null res.tune₀
    exact res.audible hx hy (tendsCAt_fixed.mul (gap_limit hk w.period lim w.ne hi)) f
      (e.mono fun a => mul_le_mul_of_nonpos_left a hd.le)
  have pos := m.calibrated.setup.pos
  have side (i : ℕ) : 0 ≤ G.gap (spot c n i) := by
    by_contra! bad
    have mem := (link _ hg i).right_mem
    exact side_of_link pos (link _ hg) i ⟨mem, fin _ mem bad⟩
  have center (i : ℕ) : G.gap (tx (seam c.P i) (listen c Y i).1) = 0 :=
    track.mem _ (seam_nonpos pos.le _)
  exact Auditor.sharp ⟨m, hk, track, converges,
    fun _ hi hx hy => sup _ hi _ _ hx hy (.of_forall ((center _).trans_le (side _))),
    fun _ hi _ hx hy e => sup _ hi _ _ hx hy (e.mono fun b => b.2.trans (center _).ge)⟩

open Stride (reps)
open EngineConfig (script)

omit [Issue] [EGain.API] [Lor.PathTheory] [YearAPI] [DeviceAPI] in
lemma pitch_eq [Stride] (i : ℕ) :
    2 * (reps:ℝ) * √(Era.cal.detune script ((i:ℤ) * reps)) = reps * pitch (i*reps) := by
  rw [pitch, Nat.cast_mul, mul_comm 2 (reps:ℝ), mul_assoc]

public theorem sharpPinLaw [Graph.SpeedAPI]
    [BaseStation] [PinChoice] [ECore] [Target] [BiSeries] [BiGauge] [Interior.Scene]
    [OnSchedule] [Era.Valid] [ConfigValid] [Pins]
    [Run] [IField] [EField] [EAccuracy] [ETracks]
    [SceneData] [SceneOK] [Stride] :
    SharpPinLaw where
  pin := by
    obtain ⟨_,_,d⟩ := Pins.data
    have w := loud_of_scene (player_calibrated d) rfl (plays d)
    filter_upwards [(accurate d).sharp w Stride.pos, ETracks.reg] with n f reg
    have hg : Physical (EField.e n) (EField.phys n) :=
      ⟨reg.2, fun _ => ⟨_,Real.exp_pos _,rfl⟩⟩
    simp only [pitch_eq]
    intro G fin lim null
    have tickets := (accurate d).tickets n
    rw [w.eq_lift null] at tickets
    exact ⟨tickets, f _ hg _ fin lim null⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Pin.Recording.sharpPinLaw

end

/-! # Sharp pin in the crease comparison problem

We sharpen the estimate on segments by comparing with a reference
ray on the edge of the predictable side. As above, the key hypothesis
to supply is one-sided support in height. Here we can't use the smooth
gap. Instead, compare directly near the limiting pin: the momenta have
the requisite supporting property since otherwise there would be a
timelike shortcut, putting a predictable point in the future of
a nonpredictable point.
-/

open Filter Set Bichar Estimate Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Extensions

open Obs Obs.EGain Graph Merger
open Graph.HJ (seam seam_succ seam_nonpos)
open SmoothBranching.Expansion Obs.Expansion Receiver World

variable {g ge g₀ : Met}

/-- Near a point in the interior, infinitesimal differences from unsafe
to closure-safe points cannot point into the open cone. Here the observation
takes place after a shift to deep negative times. -/
lemma no_jump [Lor.PathCalc] (phys : Physical g ge)
    {t r : Hy ℝ} (ht : Near atBot t) (hr : Near (𝓝[>] 0) r)
    {p d : V 4} (room : sp p ∈ interior annulus)
    (conv : TendsCAt 4 uf (fun _ => shift t g) g₀ p)
    {x y : Hy (V 4)} (hx : Ev (x + tx t 0 ∈ closure (safe ge)))
    (hy : Ev (y + tx t 0 ∉ safe ge)) (hp : Near (𝓝 p) y)
    (hop : Near (𝓝 d) (r⁻¹ • (x-y))) (dpos : 0 < d 0) :
    0 ≤ bil (g₀ p) d d := by
  by_contra! neg
  have point (z : Hy (V 4)) (hz : Near (𝓝 p) z) (v : Hy (V 4)) (hv : Near (𝓝 d) v) :
      Ev (z + tx t 0 ∈ eCoords ∧ (Lor.ofSlice ge).causal (z + tx t 0) v) := by
    have low := ht.tendsto.atBot_add (tendsto_pi_nhds.mp hz.tendsto 0)
    have loc := (hz.map_nhds continuous_sp.continuousAt).tendsto
    have b := (conv.near hz).tendsto.bil hv.tendsto hv.tendsto
    filter_upwards [low.eventually (eventually_le_atBot 0),
      loc (mem_interior_iff_mem_nhds.mp room), b (gt_mem_nhds neg),
      (tendsto_pi_nhds.mp hv.tendsto 0) (lt_mem_nhds dpos)] with _ t0 w
        (neg : bil (shift t g z) v v < 0) (pos : 0 < v 0)
    refine ⟨⟨by rwa [Pi.add_apply, tx_zero, add_comm], by rwa [sp_add, sp_tx, add_zero]⟩,
      (phys.sliced _).causal_iff.mpr ⟨?_, pos.le⟩⟩
    obtain ⟨s, spos, e⟩ := phys.scale (z + tx t 0)
    rw [e, smul_bil]
    exact (mul_neg_of_pos_of_neg spos neg).le
  have pos : Ev (0 < r) := hr.mem_of_within
  have link (v : Hy (V 4)) (hv : Near (𝓝 d) v) :
      Ev (y + r • v + tx t 0 ∉ safe ge) := by
    have all : Ev (∀ s ∈ Icc 0 r, y + s • v + tx t 0 ∈ eCoords ∧
        (Lor.ofSlice ge).causal (y + s • v + tx t 0) v) := by
      refine ev_forall.mpr (fun s => ev_imp.mpr (fun hs => point _ ?_ v hv))
      have sm : Near (𝓝 0) s := tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hr.of_within.tendsto (hs.mono And.left) (hs.mono And.right)
      simpa only [zero_smul, add_zero] using hp.add (sm.smul hv)
    filter_upwards [pos, hy, all] with _ pos bad go
    have df (s : ℝ) : HasDerivAt (fun s => y + s • v + tx t 0) v s := by
      simpa only [one_smul] using
        (((hasDerivAt_id' s).smul_const v).const_add y).add_const (tx t 0)
    have path := Lor.Causal.of_deriv pos.le (fun s _ => (df s).differentiableAt)
      (fun _ hs => (go _ hs).1)
      (G := Lor.ofSlice ge) (by intro s hs; rw [(df s).deriv]; exact (go s hs).2)
    rw [zero_smul, add_zero] at path
    rintro ⟨_, T, finite⟩
    exact bad ⟨path.left_mem, T, fun _ ca => finite _ (ca.trans path)⟩

  have all : Ev (∀ v, dist (r⁻¹ • (x-y)) v < r → y + r • v + tx t 0 ∉ safe ge) := by
    refine ev_forall.mpr fun v => ev_imp.mpr fun hv => link v
      (hop.tendsto.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
        (hv.mono fun h => h.le) hr.of_within.tendsto))
  refine ev_const.mp ?_
  filter_upwards [pos, hx, all] with _ pos cl avoid
  let dir (z : V 4) := r⁻¹ • (z - tx t 0 - y)
  have ct : Continuous dir := by unfold dir; fun_prop
  have lim : Tendsto dir (𝓝 (x + tx t 0)) (𝓝 (r⁻¹ • (x-y))) := by
    have e : dir (x + tx t 0) = r⁻¹ • (x-y) := by unfold dir; rw [add_sub_cancel_right]
    rw [← e]; exact ct.tendsto _
  obtain ⟨z, hz, safe⟩ := mem_closure_iff_nhds.mp cl _ (lim (Metric.ball_mem_nhds _ pos))
  have no := avoid (dir z) (by rw [dist_comm]; exact hz)
  unfold dir at no
  rw [smul_inv_smul₀ pos.ne', add_sub_cancel, sub_add_cancel] at no
  exact no safe

variable {c : Receiver} {t r : Hy ℝ}

local notation "z" => c.model.center
local notation "A" => (c.g (tx 0 z.1))
local notation "v" => tang A z.2

def leg (g : Met) (x : Phase) (s : ℝ) := tx s (ray g 0 x s).1

lemma leg_step (h : c.Approaches (shift t g)) {x : Hy Phase}
    (hx : Near (𝓝 z) x) (hr : Near (𝓝[>] 0) r) (K : ℝ) :
    Near (𝓝 (tx 0 z.1)) (leg (shift t g) x (r*K)) ∧
    Near (𝓝 (K • v)) (r⁻¹ • (leg (shift t g) x (r*K) - tx 0 x.1)) := by
  have l := h.toCalibrated.through 0
  have conv : TendsCAt 1 uf (fun _ => leg (shift t g) x) (leg c.g z) 0 :=
    (tendsCAt_id.prodMk (((tendsCAt_fixed.prodMk ((tendsCAt_const hx.tendsto).prodMk
      tendsCAt_id)).andThen ((h.flow l).of_le (by decide))).post contDiffAt_fst)).post
      (txCLE 3).contDiff.contDiffAt
  have d : HasDerivAt (leg c.g z) v 0 := by
    have e := l.lives.base_deriv
    rw [ray_self] at e
    exact e
  have sm := hr.of_within.mul (.const K)
  rw [zero_mul] at sm
  constructor
  · simpa only [leg, ray_self] using conv.near sm
  have lim := conv.tendsto_slope (tendsto_const_nhds (x := 0))
    (tendsto_const_nhds (x := K)) (hr.tendsto.mono_right (nhdsGT_le_nhdsNE _))
  rw [d.hasFDerivAt.fderiv] at lim
  simp only [leg, smul_eq_mul, zero_add, ray_self] at lim
  exact lim

lemma light_sign (hc : c.Calibrated) (D : Phase)
    (avoid : ∀ K : ℝ, 0 < K →
      0 ≤ bil A (tx 0 D.1 + K • v) (tx 0 D.1 + K • v)) :
    taut z D ≤ 0 := by
  obtain ⟨reg, ne⟩ := hc.lives 0 |>.start
  change z.2 ≠ 0 at ne
  have sl : Sliced A := reg.sliced
  let p := tx 0 D.1
  have sign : 0 ≤ bil A p v := by
    by_contra! neg
    obtain ⟨K, hK, big⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (eventually_gt_atTop (bil A p p / -bil A p v))).exists
    rw [div_lt_iff₀ (neg_pos.mpr neg), mul_neg] at big
    have av : 0 ≤ bil A (p + K • v) (p + K • v) := avoid K hK
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, tang_null sl ne,
      bil_comm sl.isSymm v p] at av
    rw [mul_zero, add_zero] at av
    exact (add_neg ((add_lt_add_left big _).trans_eq (neg_add_cancel _))
      (mul_neg_of_pos_of_neg hK neg)).not_ge av
  have neg : aff A z.2 < 0 := aff_neg sl ne
  have nonpos := mul_nonpos_of_nonpos_of_nonneg neg.le sign
  rw [← bil_smul_right, ← raise_wav sl ne, bil, mulVec_inv_mulVec₀ sl.det_ne] at nonpos
  unfold p at nonpos
  rwa [dotProduct_comm, dot_tx_zero, sp_wav] at nonpos

variable {x y : Hy Phase}

lemma hop_sign [Lor.PathCalc] (phys : Physical g ge)
    (ht : Near atBot t) (h : c.Approaches (shift t g))
    (room : z.1 ∈ interior annulus) (hx : Near (𝓝 z) x) (hy : Near (𝓝 z) y)
    (hr : Near (𝓝[>] 0) r)
    (slide : ∀ K : ℝ, ∃ a b : ℝ, K = a-b ∧
      Ev (leg (shift t g) x (r*a) + tx t 0 ∈ closure (safe ge)) ∧
      Ev (leg (shift t g) y (r*b) + tx t 0 ∉ safe ge))
    {D : Phase} (delta : Near (𝓝 D) (r⁻¹ • (x-y))) : taut z D ≤ 0 := by
  refine light_sign h.toCalibrated D (fun K pos => ?_)
  obtain ⟨a, b, rfl, ax, by'⟩ := slide K
  have mid : Near (𝓝 (tx 0 D.1)) (r⁻¹ • (tx 0 x.1 - tx 0 y.1)) := by
    refine (near_tx (.const 0) delta.fst).congr (.of_forall ?_)
    intro
    rw [← tx_sub, ← tx_smul, sub_self, mul_zero]; rfl
  refine no_jump phys ht hr (by rwa [sp_tx]) (h.tends _) ax by'
    (leg_step h hy hr b).1 ?_ ?_
  · rw [sub_smul]
    refine (mid.add ((leg_step h hx hr a).2.sub (leg_step h hy hr b).2)).congr (.of_forall ?_)
    intro
    rw [← smul_sub, ← smul_add, sub_sub_sub_comm
      (leg _ x _) _ (leg _ y _) _, add_sub_cancel]
  · simpa [tang] using pos

lemma blocked_support [Lor.PathCalc] (phys : Physical g ge)
    (ht : Near atBot t) (h : c.Approaches (shift t g))
    (room : z.1 ∈ interior annulus) (hx : Near (𝓝 z) x) (hy : Near (𝓝 z) y)
    (slide : ∀ s : Hy ℝ, Near (𝓝 0) s → ∀ K : ℝ, ∃ a b : ℝ, K = a-b ∧
      Ev (leg (shift t g) x (s*a) + tx t 0 ∈ closure (safe ge)) ∧
      Ev (leg (shift t g) y (s*b) + tx t 0 ∉ safe ge))
    {B : Hy Tone} (res : Tone.Resonant c.model B) :
    Tone.Support B x y := by
  let s : Hy ℝ := ‖x-y‖
  have sm : Near (𝓝 0) s := by simpa only [sub_self, norm_zero] using (hx.sub hy).norm
  have cases : Ev (x = y ∨ 0 < s) :=
    .of_forall ((eq_or_ne x y).imp_right fun ne => norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  rcases Ultrafilter.eventually_or.mp cases with eq|pos
  · exact ⟨0, .zero, eq.mono (by intro _ h; dsimp; rw [h, sub_self, map_zero])⟩
  let d : Hy Phase := s⁻¹ • (x-y)
  have small : Ev (d ∈ Metric.closedBall (0 : Phase) 1) := by
    filter_upwards [pos] with _ hp
    unfold d
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hp.le)]
    exact (inv_mul_cancel₀ hp.ne').le
  obtain ⟨D, -, close⟩ := (isCompact_closedBall ..).exists_near small
  have ok : 0 ≤ c.model.height D :=
    mul_nonneg_of_nonpos_of_nonpos (inv_neg''.mpr res.tune₀.neg).le
      (hop_sign phys ht h room hx hy (sm.within pos) (slide s sm) close)
  have lim : Near (𝓝 (c.model.height D)) (B.height d) :=
    (res.height.prodMk close).map_nhds (f := fun u => u.1 u.2) (by fun_prop)
  have diff := lim.sub (.const (c.model.height D))
  rw [sub_self] at diff
  have err := near_zero_iff.mp diff
  refine ⟨s * (B.height d - c.model.height D), ?_, ?_⟩
  · change _ ≺₀ s
    ugrow [err]
  · filter_upwards [pos] with _ hp
    unfold d
    rw [mul_sub, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hp.ne']
    exact sub_le_self _ (mul_nonneg hp.le ok)

lemma leg_zero (t s : ℝ) (x : Phase) :
    leg (shift t g) x (s*0) + tx t 0 = tx t x.1 := by
  rw [mul_zero, leg, ray_self, ← tx_add, zero_add, add_zero]

lemma leg_source {Y : ℝ → Phase} {S u} (track : Track g S Y (Iic u))
    (ht : Near atBot t) {s : Hy ℝ} (hs : Near (𝓝 0) s) (K : ℝ) :
    Ev (leg (shift t g) (Y t) (s*K) + tx t 0 ∈ S) := by
  have tend := ht.tendsto.atBot_add (hs.mul (.const K)).tendsto
  filter_upwards [ht.ev (eventually_le_atBot u), tend.eventually (eventually_le_atBot u)]
    with _ h₁ h₂
  rw [leg, ray_shift, zero_add, ← tx_add, add_zero, add_comm (s*K)]
  have mem := track.mem (t + s*K) h₂
  rw [← track.follows t h₁ _ h₂] at mem
  exact mem

variable [Era] [EngineConfig] [Issue] [YearAPI] [DeviceAPI] [Lor.PathTheory]

theorem Accurate.block {α : ℕ → Met} (h : Accurate c α)
    (room : ∀ s, c.curve c.g s ∈ interior annulus)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n in atTop, ∀ g', Physical (α n) g' →
      BlockPin g' (α n) (k*c.P) z (fun i => k * pitch (i*k)) := by
  filter_upwards [h.link room] with n link
  intro g' phys Y u track limit
  have m := h.meter phys.symm
  have pos := m.calibrated.setup.pos
  have loc := room 0
  rw [curve_zero] at loc
  refine Auditor.sharp ⟨m, hk, track, limit, ?_, ?_⟩
  · intro i hi hx hy
    have ht := hi.map (Graph.HJ.seam_tendsto pos)
    refine blocked_support phys ht (m.approaches i hi) loc hx hy ?_ (m.clock.resonant i hi)
    intro s hs K
    refine ⟨K, 0, (sub_zero K).symm, (leg_source track ht hs K).mono fun a => a.1, ?_⟩
    exact .of_forall (by intro; rw [leg_zero]; exact side_of_link pos (link _ phys) _)
  · intro i hi X hx hy safe_
    have ht := hi.map (Graph.HJ.seam_tendsto pos)
    refine blocked_support phys ht (m.approaches i hi) loc hx hy ?_ (m.clock.resonant i hi)
    intro s hs K
    refine ⟨0, -K, by rw [zero_sub, neg_neg], ?_,
      (leg_source track ht hs (-K)).mono fun a => a.2⟩
    simpa only [leg_zero] using safe_

public theorem blockPinLaw
    [BaseStation] [PinChoice] [ECore] [Target] [BiSeries] [BiGauge] [Interior.Scene]
    [OnSchedule] [Era.Valid] [ConfigValid]
    [Run] [IField] [EField] [EAccuracy] [ETracks]
    [Stride] [Pins] [FullPinClass] : BlockPinLaw where
  pin := by
    obtain ⟨Z,D,data⟩ := Pins.data
    have ann := FullPinClass.eq
    refine ⟨Z, ?_, ?_, ?_⟩
    · rw [data.src, pRay_self]
      rfl
    · rw [← ann]; exact data.tangent.uniq
    have room (s) : (player D).curve (player D).g s ∈ interior annulus := by
      have through := (player_calibrated data).tangent.enclosed.stays s
      have endpt := through.mem _ right_mem_uIcc
      rw [← ann]
      exact endpt
    filter_upwards [(accurate data).block room Stride.pos, ETracks.reg] with n f reg
    rw [← player_center data]
    simp only [pitch_eq]
    exact f _ ⟨reg.2, fun _ => ⟨_, Real.exp_pos _, rfl⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Pin.Recording.blockPinLaw

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Recording

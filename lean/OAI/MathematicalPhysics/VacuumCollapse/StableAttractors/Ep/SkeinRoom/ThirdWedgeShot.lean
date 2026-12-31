module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeBeat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.LocalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.LocalProof
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.FitsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Aligned witness and cusp

ESlow.3–4: Host estimate after retraction (in swatch notation,
`Shuttle`). Start with the remainder estimate (`Beat`), put the cusp
back in. On a 10 ppm swatch:

* Obtain the exact slot equations at the witness `part` (`seat`).
* Verify free shift, safety, profile bounds. So the local estimates
  apply at deep points (Frost).
* Combine regularity to the axis with symbol estimates at clear and
  deep points to get the cusp split (zero regular part) and thus the
  host split, both with fixed loss (`cusp_est`, `coarse`).
* Then on an 80 ppm swatch sharpen by comparison, removing the
  loss (`host`). Also control shifts of the host tail, so we're
  ready to estimate the operator residual as well (`Weft`).

Also slot equations at the host, single-draft properties (`proper`)
and some extras for linearization (`rest`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Cyl ER Gauge Set Topology Filter Function
open scoped Accelerate

variable [Epoch]

attribute [local instance] Setup.ready Setup.ladder Setup.stock

/-! ## Budget -/

section
variable [Setup]

theorem m_window : (root : ℝ) - 1 ≤ Source.m rates ∧ Source.m rates ≤ root + 1 := by
  have hs : |rates.s - (root + 1/2)| < 1/10 := Setup.flat.bg.geometry.rates
  exact ⟨le_trans (by linarith only [(abs_lt.mp hs).1]) Setup.good.m_bounds.1,
    Setup.good.m_bounds.2.trans (by linarith only [(abs_lt.mp hs).2])⟩

theorem rem_depth : (kRem : ℝ) < Source.m rates := by
  refine lt_of_lt_of_le ?_ m_window.1
  rw [lt_sub_iff_add_lt]
  room

theorem tail_margin : Source.m rates ≤ nTail := by
  refine m_window.2.trans ?_
  change _ ≤ (root : ℝ) + cfg.α * cfg.D / 1000
  linarith only [Setup.good.deep_α]

end

/-! ## Patch clear-point and deep-point estimates -/

/-- Shared domain geometry: slow data of plain spool (domain same for all spools). -/
abbrev D : ℋ Wedge.Slow := Spool.plain.slow

/-- Event where we must verify tail estimates: active, punctured. -/
def Spot (y : ℋ (X 4)) : Prop := Ev (y ∈ D.active ∩ D.punct)

/-- Deep spot: depth (ρ) small even relative to the gauge (cold box). -/
structure Frost (y : ℋ (X 4)) : Prop where
  spot : Spot y
  deep : ¬ K.g.Dom (1 : ℋ ℝ) (D.ρ y)

/-- Clear point on punctured wedge: ordinary-part event, or spot where
the tail weight need cost nothing (depth bounded below in gauge).
Not `Tail.Clear`, which is a predicate used at station. -/
def Clear (y : ℋ (X 4)) : Prop :=
  Ev (y ∈ D.ordinaryPart) ∨ (Spot y ∧ K.g.Dom (1 : ℋ ℝ) (D.ρ y))

section
variable [Setup] {y : ℋ (X 4)}

omit [Setup] in
theorem Spot.zone (h : Spot y) : Ev (y ∈ D.zone) :=
  Ev.mono h fun a ↦ a.1.1

theorem Spot.wedge (h : Spot y) : Ev (y ∈ D.wedge) := by
  evt [plain_good.active_wedge, h] with a b
  exact a b.1

theorem Spot.unit (h : Spot y) : Ev (D.ρ y ∈ Ioc (0 : ℝ) 1) := by
  evt [plain_good.active_pos, h] with a b
  exact a y b

theorem Spot.pow (hy : Spot y) {m n : ℝ} (h : n ≤ m) :
    K.g.Dom (D.ρ y ^ m) (D.ρ y ^ n) := by
  apply Dom.of_le
  evt [hy.unit] with a
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos a.1 _)]
  exact (Real.rpow_le_rpow_of_exponent_ge a.1 a.2 h).trans (le_abs_self _)

theorem Spot.lose (hy : Spot y) {m n : ℝ} (h : n ≤ m) (x : ℋ ℝ) :
    K.g.Dom (x * D.ρ y ^ m) (x * D.ρ y ^ n) :=
  (hy.pow h).mul_left x

theorem Spot.awake (hy : Spot y) (hw : K.g.Dom (1 : ℋ ℝ) (D.ρ y)) (n : ℝ) :
    K.g.Dom (1 : ℋ ℝ) (D.ρ y ^ n) := by
  apply Dom.trans _ (hy.pow (Nat.le_ceil n))
  simpa using! hw.pow ⌈n⌉₊

theorem Clear.wedge (h : Clear y) : Ev (y ∈ D.wedge) :=
  h.elim (fun hy ↦ hy.mono fun a ↦ a.1) fun hy ↦ hy.1.wedge

theorem Clear.punct (h : Clear y) : Ev (y ∈ D.punct) := by
  rcases h with hy | hy
  · evt [hy, plain_good.active_axis] with hy ha
    intro e
    have b : D.axis (y 0) = y := by
      change y.tail = D.o at e
      simp [Drum.axis, ← e]
    exact hy.2 (b ▸ ha (y 0))
  exact Ev.mono hy.1 fun a ↦ a.2

theorem Clear.region (h : Clear y) :
    (K.g.Dom (1 : ℋ ℝ) ‖D.rel y‖ ∨ K.g.Dom (1 : ℋ ℝ) (D.ρ y)) ∨
      Ev (y ∈ D.under) := by
  rcases h with hy | hy
  · by_cases far : K.g.Dom (1 : ℋ ℝ) ‖D.rel y‖
    · exact .inl (.inl far)
    right
    evt [hy, plain_good.in_zone far, plain_good.cover] with a b c
    have hx : y ∈ D.wedge ∩ D.zone := ⟨a.1, interior_subset b⟩
    change D.wedge ∩ D.zone = _ at c
    rw [c] at hx
    exact Or.resolve_right hx a.2
  exact .inl (.inr hy.2)

theorem zone_full (hy : Ev (y ∈ D.zone)) : Ev (y ∈ D.full) := by
  evt [sound, hy] with hs hy
  exact interior_subset (hs.cove_full (zone_subset hs hy))

end

namespace Swatch
open StableAttractors.Extensions
open scoped EvRW
variable {S : Spool} (P : Swatch S)

section
variable [Setup] {P} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℋ (X P.n → X 4 → E)}

/-- Aligned joint symbol gives box estimate. -/
theorem pack (hs : S.Ok) {y : ℋ (X 4)} (hy : Spot y) {s : ℋ ℝ}
    (h : P.At4 f y s) : P.Box f y s := by
  have g := hs.good Setup.rims
  refine (g.to_box_plot (f := f) (pc := P.pc (y 0)) (M := ⊤) hy
    (h.cost ?_)).cost ?_
  · rintro (i|i)
    · exact Dom.refl
    · simpa using! (g.cost_lo hy i).mul_left S.R
  · rintro (i|i)
    · exact Dom.refl
    exact g.cap_lo hy i

/-- Joining method for the split estimates (cf. `SplitPlotAt`).
Get the tail estimate on non-frost spots from aligned estimates; the
punctured regularity on frost spots from that of the tail and witness. -/
theorem join (hs : S.Ok) {k : ℕ∞} {n : ℝ} {w : ℋ (ℝ → ℝ)}
    {g : ℋ (X P.n → X 4 → E)}
    (uc : ∀ y : ℋ (X 4), Ev (y ∈ D.wedge) → UCAt k (uncurry f) (P.p, y))
    (full : ∀ y : ℋ (X 4), Clear y → P.At4 f y (w (y 0)))
    (piece : ∀ y : ℋ (X 4), Ev (y ∈ D.zone) → P.At4 g y (w (y 0)))
    (frost : ∀ y : ℋ (X 4), Frost y → P.Box (f-g) y (w (y 0) * D.ρ y ^ n))
    (below : Ev (∀ y ∈ D.under, ∀ᶠ z : X P.n × X 4 in 𝓝 (P.p, y),
      z.2 ∈ D.under → f z.1 z.2 = g z.1 z.2)) :
    P.Spl k n w f g := by
  intro y
  have tail (hy : Spot y) : P.Box (f-g) y (w (y 0) * D.ρ y ^ n) := by
    by_cases warm : K.g.Dom (1 : ℋ ℝ) (D.ρ y)
    · apply pack hs hy
      apply ((full y (.inr ⟨hy, warm⟩)).sub (piece y hy.zone)).mono
      simpa using! (hy.awake warm n).mul_left (w (y 0))
    exact frost y ⟨hy, warm⟩
  refine ⟨uc y, fun hy ↦ ?_, fun hy ↦ full y (.inl hy), piece y,
    below.mono (fun e ↦ e y), tail⟩
  by_cases act : Ev (y ∈ D.active)
  · have hz : Spot y := act.and (hy.mono fun a ↦ a.2)
    have a := ((hs.good Setup.rims).of_box_plot (M := ⊤) (f := f-g) hz (tail hz)).uc
    simpa [uncurry] using! a.add (piece y hz.zone).uc
  exact (full y (.inl ((hy.mono fun a ↦ a.1).and (Ev.not_iff.mpr act)))).uc

end

/-! ## Interface with local estimates -/

/-- Cusp calculated using the regular witness; eventually gives the actual cusp (`cusp_id`). -/
def cusp : ℋ (X P.n → TenF) :=
  fun q ↦ (P.desk q).cusp (P.part q) rates Δ (P.mail q)

/-- Use the swatch parameter cost at this time and spacetime cost R. -/
def meter (t : ℋ ℝ) (k : ℕ∞ := ⊤) : Meter P.n :=
  ⟨k, P.p, P.pc t, S.R⟩

/-- Shell on a canonically chosen box (reference time making d match ρ
if at a spot). `At` through ⊤ on this shell is `Box`. -/
def shell (y : ℋ (X 4)) : Shell P.n where
  G := K.g
  k := ⊤
  c := cfg
  b := rates
  τc := D.offset y
  p := P.p
  x := D.boxPt y
  pc := P.pc (y 0)
  R := S.R
  cap := S.slow.cap y

/-- Obligations for `LocalAPI` at a deep spot. -/
structure Boxed (y : ℋ (X 4)) : Prop where
  cradle : (P.shell y).Cradle
  lit : (P.shell y).Lit
  cribs : (P.shell y).Cribs P.desk P.part
  plays : (P.shell y).Plays Δ P.mail

theorem shell_d [Setup] {y : ℋ (X 4)} (hy : Spot y) :
    Ev ((P.shell y).d = D.ρ y) :=
  plain_good.offset hy

theorem shell_y (y : ℋ (X 4)) : Ev ((P.shell y).y = y) :=
  Ev.all (D.boxMap_boxPt y)

omit [Epoch] in
private theorem tight_cap (b : Rates) {d R l : ℝ} (hd : 0 < d) (hr : 0 ≤ R) (hl : 0 < l)
    (i : Fin 4) :
    |sVec b d i * twoCap b d R l i| ≤ R := by
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · change |1 * R| ≤ R; rw [one_mul, abs_of_nonneg hr]
  · change |1 * R| ≤ R; rw [one_mul, abs_of_nonneg hr]
  simp only [sVec, twoCap, X.cons_succ]
  have ht : 0 < tVec b d i := Real.rpow_pos_of_pos hd _
  rw [abs_of_nonneg (by positivity)]
  exact (le_div_iff₀' ht).mp (min_le_left ..)

theorem cradle [Setup] {y : ℋ (X 4)} (hy : Frost y) (hs : S.Ok) :
    (P.shell y).Cradle := by
  have d := P.shell_d hy.spot
  have reg := Meter.to_R hs.one_le
  refine ⟨⟨Setup.good, ?_, plain_good.box hy.spot, reg,
    (hs.good Setup.rims).cap_lo hy.spot⟩, rfl, ?_, ?_⟩
  · apply Dom.of_le
    evt [d, hy.spot.unit] with d hu
    rw [d, Real.norm_eq_abs, abs_of_pos hu.1, abs_one]
    exact hu.2
  · exact fun h ↦ hy.deep (h.congr_right d)
  intro i
  apply Dom.of_le
  evt [d, hy.spot.unit, hs.one_le, hs.pos] with d hu hr hp
  rw [d, Real.norm_eq_abs]
  exact (tight_cap _ hu.1 (zero_le_one.trans hr) (hp ..) _).trans (le_abs_self _)

theorem on_zone [Setup] {y z : ℋ (X 4)} (hy : Spot y) (hz : (P.shell y).On z) :
    Ev (z ∈ D.zone) := by
  evt [plain_good.segment_zone, hy.zone, P.shell_y y, hz] with h hy e hz
  rw [e] at hz
  exact h y hy hz

variable {P} in
private theorem supply {E α F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n j : ℕ} {f : ℋ (X P.n → E → F)} {x : ℋ E} {t r : ℋ ℝ}
    (h : (P.meter t).Stock j f x) (hn : n ≤ j) (he : Ev (t = r)) :
    Supplied K.g n f P.p x (P.pc r) S.R ⊤ := by
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ (h.clean w (hw.trans hn)).tame⟩
  evrw [← he]
  exact (h.clean w (hw.trans hn)).view

/-! ## Slot equations -/

/-- At the given parameter and time, our pose has arity regularity;
and at g (aligned input) the slots satisfy the slot equations,
including usability for g composed to lab variables. -/
structure Seated [Cur] (q : X P.n) (t : ℝ) (g : TenF) : Prop where
  exact : (P.desk q).ExactAt g rates t
  usable : Source.Usable cfg.arity f₀ (g ∘ (P.desk q).psi) rates t (P.slots q t)
  pose : CAt cfg.arity (P.pose q) t

section
variable {g : TenF} {t : ℝ}

theorem temporal {f : Frozen} {s : Source.Slots cfg} {k : ℕ∞}
    (hu : Source.Usable cfg.arity f g rates t s) (hk : k ≤ cfg.arity) :
    TemporalAt k (tensor g) (s.pose.event t) :=
  Shell.tempo_pack (hu.reg.lower hk) hu.temporal

variable [Setup] in
theorem skew_zero {f : Frozen} {s : ℝ → Source.Slots cfg}
    (hu : Source.Usable cfg.arity f g rates t (s t))
    (hs : HasDerivAt s (Source.velocity f g rates t (s t)) t)
    (hp : CAt 1 (fun r ↦ (s r).pose) t) :
    skew cfg rates (fun a ↦ pullMetric (Source.chart fun r ↦ (s r).pose)
      (tensor g) (X.cons t a)) = 0 := by
  exact skew_of_pose hp hu.valid (temporal hu (by room)) hs.fst_val.fst_val

variable [Cur] {P} {q : X P.n}

variable [Setup] in
theorem Seated.skew (h : P.Seated q t g) :
    skew cfg rates (fun a ↦ (P.desk q).geom g (X.cons t a)) = 0 := by
  exact skew_zero h.usable h.exact.slots (h.pose.lower (by room))

/-- Hence aligned metric also has arity regularity at the axis. -/
theorem Seated.reg (h : P.Seated q t g) : CAt cfg.arity g (X.cons t focus) := by
  let z := P.pose q
  have hv : (z t).Valid := h.usable.valid
  have r : CAt cfg.arity (g ∘ Source.unchart z) (Source.chart z (X.cons t focus)) :=
    h.usable.reg
  refine CAt.congr (r.comp _ (Source.chart_reg h.pose hv)) ?_
  have c : ContinuousAt (fun y : X 4 ↦ z (y 0)) (X.cons t focus) :=
    ContinuousAt.comp (f := fun y : X 4 ↦ y 0) (g := z) h.pose.continuousAt
      (continuous_apply _).continuousAt
  filter_upwards [c.eventually hv.eventually] with y hy
  exact congrArg g (Source.unchart_chart hy).symm

theorem Seated.of_bridge {g' : TenF} (h : P.Seated q t g)
    (hb : Bridge (g' ∘ (P.desk q).psi) (g ∘ (P.desk q).psi) ((P.pose q t).event t)) :
    P.Seated q t g' :=
  ⟨⟨(hb.velocity h.usable).symm ▸ h.exact.slots, h.exact.scale⟩,
    hb.usable h.usable, h.pose⟩

end

namespace Body

variable [Setup] {P} {y : ℋ (X 4)}

section
variable (h : P.Body 10)
include h

theorem rem_agree : Ev (∀ q, EqOn (P.rem q) (P.part q) D.under) := by
  evt [h.under] with he
  exact fun q _ hy ↦ congrArg (· + _) (he q _ hy)

/-- Slot equations for the remainder and witness, for parameters near the base
point (uniform in the past). Remainder: from trim, including regularity of trace.
Witness: arity regularity from pre-trim regularity plus that for trimmed
remainder. So it too is seated: bridge by agreement below. -/
theorem seat :
    Ev (∀ t : ℝ, ∀ᶠ q in 𝓝 P.p, ∀ r ≤ t,
      P.Seated q r (P.rem q) ∧ P.Seated q r (P.part q)) := by
  refine Ev.forall_iff.mpr fun t ↦ ?_
  have ht := (h.armed t).trim
  evt [thick, Setup.anchored, ht.germ, ht.primed.germ,
    ht.primed.trace.past cfg.arity le_top, h.rem_agree, h.raw_axial] with hd ha he hu hr hm hy
  obtain ⟨_, reg⟩ := hr cfg.arity le_rfl
  have c : ContinuousAt (fun q ↦ (q, t)) P.p :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [c.eventually he, c.eventually hu, reg] with q eq uq rq
  intro r le
  have pose : CAt cfg.arity (P.pose q) r :=
    (rq r le).1.fst.fst.fst.comp _ (f := fun s ↦ (q, s)) (by fun_prop)
  have seated : P.Seated q r (P.rem q) :=
    ⟨⟨eq r le, (uq r le).valid.scale_cov ha.host.settings.scale _⟩, uq r le, pose⟩
  refine ⟨seated, seated.of_bridge
    (bridge hd pose seated.usable.valid ?_ seated.reg (hm q).symm)⟩
  obtain ⟨hy₁, hy₂⟩ := hy q r
  have e : P.part q = P.B q + (P.rem q - (P.raw q).rem) :=
    congrArg (P.B q + ·) (add_sub_cancel_left _ _).symm
  rw [e]
  exact (hy₂.lower arity_rem).add (seated.reg.sub (hy₁.lower arity_rem))

/-- Hence voice stability too with the witness (used in `Mirror`). -/
theorem part_stable (T : ℋ ℝ) :
    Ode.UStable K.g (fun t ↦ Source.voiceLin f₀ (P.part P.p ∘ (P.desk P.p).psi) rates t
      (P.slots P.p t).1) T := by
  refine stable_of_bridge (P.slots P.p) (h.armed T).trim.primed.stable ?_
  evt [thick, h.seat, h.rem_agree] with hd seat hm
  intro t
  obtain ⟨a, b⟩ := (seat t).self_of_nhds t le_rfl
  exact ⟨bridge hd a.pose a.usable.valid b.reg a.reg (hm _).symm, a.usable⟩

/-! ## Free shifts, safety and the local hypotheses

Safety by closeness to station; likewise control through arity + 1 free
shifts. Compose also to get this control of settings read in aligned
variables (data of `f₀` read along chart). Hence `boxed`.
-/

theorem pose (t : ℋ ℝ) :
    ordinary.Safe {z : Source.Pose cfg | z.Valid} (P.pose P.p t) :=
  safe_little (StationBounds.pose_safe t) Source.Pose.isOpen_valid
    (h.slots_close t).fst.fst.val (by norm_num)

theorem part_temp (hy : Ev (y ∈ D.zone)) :
    ordinary.Safe {g | Temporal (unpack g)} (P.part P.p y) :=
  safe_little (still_safe hy) Desk.open_temporal ((h.rem_close y).regular hy).val (by norm_num)

theorem part (hy : Ev (y ∈ D.zone)) : P.At4 P.part y 1 :=
  (h.rem y).regular hy

private theorem slots_small :
    ¬ K.g.Dom (1 : ℋ ℝ) (chip 5 * S.R ^ (cfg.arity + 1 + 1)) :=
  chip.small h.ok (by room) (by norm_num)

theorem slots_pace (t : ℋ ℝ) (k : ℕ∞ := ⊤) :
    (P.meter t k).Pace (cfg.arity + 1) P.slots t :=
  .perturb h.ok.one_le ((Setup.clear.slots t).lower le_top)
    ((StationBounds.slots t).lower (by change _ ≤ (kRem : ℕ∞); room))
    ((h.slots_close t).lower le_top)
    h.slots_small

theorem posed (t : ℋ ℝ) (k : ℕ∞ := ⊤) :
    (P.meter t k).Posed (cfg.arity + 1) P.desk t :=
  ⟨((h.slots_pace t k).clm (ContinuousLinearMap.fst ..)).clm
    (ContinuousLinearMap.fst ..), h.pose t⟩

theorem part_stock (hy : Ev (y ∈ D.zone)) :
    (P.meter (y 0)).Stock (cfg.arity + 1) P.part y := by
  exact Meter.Pace.stock <| .perturb h.ok.one_le
    (((station_split.2 y).regular hy).lower le_top)
    ((still_regular y).lower (by room))
    (((h.rem_close y).regular hy).lower le_top) h.slots_small

theorem settings_stock (t : ℋ ℝ) (hy : Ev (y ∈ tube 1)) :
    (P.meter t).Stock (cfg.arity + 1) (fun _ ↦ f₀.data) y :=
  Meter.Pace.stock <| .slow h.ok.one_le
    (.of_ordinary ((data_low hy).lower le_top)) ((data_low hy).lower le_top)

theorem phi_tube (hy : Ev (y ∈ D.full)) : Ev ((P.desk P.p).phi y ∈ tube 1) := by
  evt [hy, (h.pose (y 0)).mem] with hy hv
  exact (Source.chart_mem_tube (p := P.pose P.p) (x := y) hv (by norm_num)).mpr hy.1

theorem data_stock (hy : Ev (y ∈ D.full)) :
    (P.meter (y 0)).Stock (cfg.arity + 1) (fun q ↦ (P.desk q).data) y :=
  ((h.posed _).phi (x := y) (tube_dom (hy.mono fun a ↦ a.1))).stock
    (h.settings_stock _ (h.phi_tube hy)) (g := fun _ ↦ f₀.data)

/-- Trimmed message (unchanged); price from swatch at any chosen time. -/
theorem mail (t : ℋ ℝ) (a : ℋ (X 3)) :
    P.Joint t (fun _ ↦ S.R) P.mail a 1 := by
  have b := station_split.1.cost (h.ok.plain_le Setup.rims)
  have s : P.Joint t (fun _ ↦ S.R) (fun _ ↦ still.msg) a 1 := (b.msg.bound a t).liftRight
  have := ((h.mail_close t a).mono (chip.one (by norm_num))).add s
  simpa [uncurry] using! this

/-- Check Cribs along the segment and profile tests using the common stage. -/
theorem boxed (hy : Frost y) : P.Boxed y := by
  have low : cfg.N + 4 ≤ cfg.arity + 1 := by room
  refine ⟨P.cradle hy h.ok, plain_good.box_unit hy.spot,
    ⟨supply (P := P) (h.slots_pace (y 0)).stock low (Ev.all rfl), ?_, ?_, h.pose _, ?_, ?_⟩,
    ⟨?_, h.mail (y 0)⟩⟩
  · intro z hz
    exact supply (h.part_stock (P.on_zone hy.spot hz)) low hz.time
  · intro z hz
    exact supply (h.data_stock (zone_full (P.on_zone hy.spot hz))) (by omega) hz.time
  · exact fun _ hz ↦ h.part_temp (P.on_zone hy.spot hz)
  · evt [h.seat] with seat
    filter_upwards [continuousAt_fst.eventually (seat (y 0 + 1)),
      continuousAt_snd.eventually (gt_mem_nhds (lt_add_one (y 0)))] with z hz le
    exact (hz z.2 (le_of_lt le)).2.exact
  obtain ⟨A, ha, he⟩ := h.stage
  exact ⟨A, ha, he.mono fun h ↦ .of_forall h⟩

/-! ## Coarse cusp split -/

theorem cusp_id : Ev (P.host = P.rem + P.cusp) := by
  evt [plain_good.under_axis, h.rem_agree] with ha hm
  funext q y
  exact congrArg (fun g ↦ P.rem q y + Source.cusp g _ _ _ _ _ _) (hm q (ha (y 0)))

private theorem axis_read (t : ℋ ℝ) :
    P.AtT (fun q r ↦ P.part q (X.cons r focus)) t 1 := by
  have hf : (P.meter t).Pace 0 (fun _ _ ↦ focus) t :=
    .slow h.ok.one_le (.fixed _) (.fixed _)
  have stride : (P.meter t).Stride 0 (fun _ r ↦ X.cons r focus) t :=
    ((Meter.Stride.id hf.cap).prodMk hf.toStride).clm
      (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  exact stride.read (g := P.part) (h.part (zone_axis t))

/-- Ambient regularity also across the axis (to the order needed for the split),
from `Source.cusp_reg` applied with witness values on axis. -/
theorem cusp_uc (y : ℋ (X 4)) : UCAt kRem (uncurry P.cusp) (P.p, y) := by
  obtain ⟨A, ha, he⟩ := h.stage
  let t : ℋ ℝ := y 0
  have mail : Ev (∀ a, CAt ↑(kRem + cfg.W : ℕ) (uncurry P.mail) (P.p, a)) :=
    Ev.forall_iff.mpr fun a ↦ (h.mail t a).uc _ le_top
  apply UCAt.of_ev
  evt [ha.pos, ha.tight, he, mail, (h.pose t).mem, (h.part_temp (zone_axis t)).mem,
    (h.axis_read t).uc kRem le_top, (h.slots t).uc kRem le_top] with
    pos tight sub msg hv ht axis slots
  have c : CAt kRem (fun z : X P.n × X 4 ↦ (z.1, z.2 0)) (P.p, y) := by unfold CAt; fun_prop
  refine Source.cusp_reg (v := fun _ ↦ rates) (L := fun _ ↦ Δ)
    (p := (P.p, y)) (s := fun z ↦ P.slots z.1 (z.2 0))
    (g := fun z ↦ P.part z.1 (X.cons (z.2 0) focus))
    (t := fun z ↦ z.2 0) (x := fun z ↦ X.tail z.2)
    (φ := fun z _ ↦ P.mail z.1)
    ht hv Setup.good pos (fun _ ↦ rem_depth)
    (axis.comp (P.p, y) (f := fun z ↦ (z.1, z.2 0)) c)
    (slots.comp (P.p, y) (f := fun z ↦ (z.1, z.2 0)) c)
    contDiffAt_const contDiffAt_const ?_ c.snd ?_
  · refine ⟨by simp, ⟨A, tight, .of_forall fun _ _ ↦ sub _⟩, fun _ a ↦ ?_⟩
    rw [← Nat.cast_add]
    exact (msg a).comp ((P.p, y), a) (f := fun z ↦ (z.1.1, z.2)) (by fun_prop)
  · exact contDiffAt_snd.xtail

theorem cusp_under : Ev (∀ q, EqOn (P.cusp q) 0 D.under) := by
  have off : Ev (∀ q, 0 ∉ tsupport (P.mail q)) :=
    Ev.forall_iff.mpr fun q ↦ SkeinRoom.off (h.contained q)
  evt [sound, h.fits, off] with hs hf ho
  exact fun q _ hy ↦ SkeinRoom.cusp_under hs (hf q) (ho q) hy _ _

/-- Deep: crib estimate. -/
theorem cusp_frost (hy : Frost y) :
    P.Box P.cusp y (S.R ^ cfg.W * D.ρ y ^ Source.m rates) := by
  have b := h.boxed hy
  evrw [← P.shell_d hy.spot]
  exact b.cribs.cusp b.cradle b.lit b.plays

/-- Clear: use `sym_cusp_active`, here with unit reference depth.
If away from axis or depth bounded below (both in gauge), then all
potentially contributing pulses have depth comparable to 1 in gauge.
Else, under the band, zero even in a neighborhood by message placement. -/
theorem cusp_clear (hy : Clear y) :
    P.At4 P.cusp y (S.R ^ cfg.W) := by
  rcases hy.region with far | under
  · obtain ⟨A, ha, he⟩ := h.stage
    have hx : K.g.Dom y.tail 1 :=
      .of_ordinary (tube_dom (hy.wedge.mono fun a ↦ a.1.1))
    have hd (n : ℋ ℤ) (hn : Ev (n ∈ Source.audience A rates Δ (y 0) y.tail)) :
        K.g.Dom (1 : ℋ ℝ) (depth rates (n * Δ) (y 0)) ∧
        K.g.Dom (depth rates (n * Δ) (y 0)) 1 := by
      have h₁ := ha.level.depth_dom hn (Ev.all rfl) hx
      refine ⟨?_, h₁⟩
      rcases far with b | b
      · exact ha.level.lower_of_apart hn (Ev.all rfl) h₁ b
      exact b.trans (ha.depth_rho hn (Ev.all rfl)).2
    have est := Source.sym_cusp_active (x := y) (φ := fun q _ ↦ P.mail q)
      (s := P.slots) (g := fun q t ↦ P.part q (X.cons t focus))
      (M := ⊤) (S := 1) (p := P.p)
      ha.level hy.punct hd (Ev.all one_pos) .refl h.coverR
      (h.pose _).liftFromOrdinary (h.part_temp (zone_axis _)).liftFromOrdinary
      (h.axis_read _) (h.slots _)
      (he.mono fun e ↦ .of_forall fun _ _ ↦ e _) (fun _ _ ↦ (h.mail _ _).lower le_top)
    have pulse_one (R : ℝ) : Source.pulseCost rates 1 R = fun _ ↦ R := by
      ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [Source.pulseCost]
    simpa [pulse_one] using! est
  refine Sym.zero.congr ?_
  evt [sound, h.fits, hy.punct, under] with hs hf hp hu
  filter_upwards [continuousAt_snd.eventually
    (Tail.silent_lo hs.center hs.weights hp hu.2)] with z hz
  exact (hz cfg (fun _ ↦ P.mail z.1) (fun _ ↦ hf _) Δ).2 _ _

theorem cusp_est : P.Spl kRem (Source.m rates)
    (fun _ ↦ S.R ^ cfg.W) P.cusp 0 := by
  refine join h.ok (fun y _ ↦ h.cusp_uc y) (fun _ ↦ h.cusp_clear)
    (fun _ _ ↦ Sym.zero) (fun _ hy ↦ ?_) ?_
  · simpa using h.cusp_frost hy
  evt [h.cusp_under] with e
  exact fun _ _ ↦ .of_forall fun _ hy ↦ e _ hy

/-- Coarse host split; remainder has at least as much tail depth as needed here. -/
theorem coarse : P.Spl kRem (Source.m rates)
    (fun _ ↦ S.R ^ cfg.W) P.host P.part := by
  have rem := h.rem.order (h.ok.good Setup.rims) (Ev.all tail_margin)
  -- Specify the new size to save elaboration.
  have s := (rem.mono (w' := fun _ ↦ S.R ^ cfg.W) (fun _ ↦ h.coverR_pow _)).add h.cusp_est
  evrw [h.cusp_id]
  simpa using s

theorem agree_host : Ev (∀ q, EqOn (P.host q) (P.part q) D.under) := by
  evt [h.cusp_id, h.rem_agree, h.cusp_under] with id a b
  rw [id]
  intro q y hy
  simpa using! congrArg₂ (· + ·) (a q hy) (b q hy)

/-- Bridge once more: slot equation for actual host.
At each time, use the arity regularity granted by the coarse split,
so here our neighborhood can depend on time. -/
theorem host_germ :
    Ev (∀ t : ℝ, ∀ᶠ q in 𝓝 P.p, P.Seated q t (P.host q)) := by
  refine Ev.forall_iff.mpr fun t ↦ ?_
  let y : ℋ (X 4) := X.cons t focus
  evt [thick, h.seat, h.agree_host, (h.coarse y).uc (wedge_axis t) _ arity_rem] with d seat a reg
  have c : ContinuousAt (fun q ↦ (q, y)) P.p :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [seat t, c.eventually (reg.eventually (by simp))] with q seat reg
  have s := (seat t le_rfl).2
  refine s.of_bridge (bridge d s.pose s.usable.valid ?_ s.reg (a q))
  exact reg.comp y (f := Prod.mk q) (by fun_prop)

end

/-! ## Sharpen

Upgrade estimates with fixed power loss (R^n). By `sharpen`, in the
difference from still we can spend that from the reserve gap. And for
still, the same estimate on plain spool has no loss in the first place!
-/

section
variable {i j : ℝ} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem spend (h : P.Body j) (hi : i + 1 ≤ j) (hn : n ≤ 10 * root) :
    K.g.Dom (S.R ^ n * chip (j-i)) 1 := by
  have p := chip.pay h.ok hn (show (0 : ℝ) + 1/2 ≤ j-i by linarith)
  simpa [mul_comm] using! p.trans (chip.one le_rfl)

theorem upgrade_box {s : ℋ ℝ}
    (h : P.Body j) (hi : i + 1 ≤ j) (hn : n ≤ 10 * root)
    (hy : Spot y) (f : ℋ (Draft → TenF → X 4 → E))
    (bound : ∀ {S : Spool} {Q : Swatch S}, Q.Body i →
      Q.Box (fun q ↦ f (Q.x q) (Q.B q)) y (S.R ^ n * s)) :
    P.Box (fun q ↦ f (P.x q) (P.B q)) y s := by
  have a := h.sharpen (show i ≤ j by linarith)
    (fun x b ↦ f x b ∘ D.boxMap y) (fun h ↦ bound h)
  have b : P.Box (fun _ ↦ f still stillPart) y s := by
    refine ((bound (h.plain i)).mono ?_).cost ?_
    · change K.g.Dom (1 ^ n * s) s
      simpa using Dom.refl
    rintro (l|l)
    · exact .refl
    exact (h.ok.plain_le Setup.rims).cap hy l
  refine ((a.mono ?_).add b).congr (Ev.all <| .of_forall fun _ ↦ (sub_add_cancel ..).symm)
  simpa [mul_assoc, mul_left_comm, mul_comm] using! (h.spend hi hn).mul_right s

theorem upgrade_split {k : ℕ∞} {m : ℝ}
    (h : P.Body j) (hi : i + 1 ≤ j) (hn : n ≤ 10 * root)
    (f g : ℋ (Draft → TenF → X 4 → E))
    (bound : ∀ {S : Spool} {Q : Swatch S}, Q.Body i →
      Q.Spl k m (fun _ ↦ S.R ^ n) (fun q ↦ f (Q.x q) (Q.B q)) (fun q ↦ g (Q.x q) (Q.B q))) :
    P.Spl k m 1 (fun q ↦ f (P.x q) (P.B q)) (fun q ↦ g (P.x q) (P.B q)) := by
  have a := h.sharpen_split (show i ≤ j by linarith) f g bound
  have b : P.Spl k m 1 (fun _ ↦ f still stillPart) (fun _ ↦ g still stillPart) :=
    ((bound (h.plain i)).cost (h.ok.plain_le Setup.rims)).mono fun _ ↦ by
      change K.g.Dom (1 ^ n : ℋ ℝ) 1
      simpa using Dom.refl
  have c := (a.mono (w' := 1) fun _ ↦ h.spend hi hn).add b
  simpa [Pi.add_def] using! c

end

section

variable (h : P.Body 80)
include h

omit [Setup] in
/-- Can always use the coarser estimates. -/
theorem lo : P.Body 10 := h.lower (by norm_num)

/-- The difference estimate itself (with substantial smallness left over). -/
theorem host_close : P.Spl kRem (Source.m rates) (fun _ ↦ trimOut)
    (fun q ↦ P.host q - still.host)
    (fun q ↦ P.part q - stillPart) := by
  have hs := h.sharpen_split (show (10 : ℝ) ≤ 80 by norm_num)
    (fun x _ ↦ x.trim.host) Draft.trimPart (fun h ↦ h.coarse)
  evrw [← still_facts.trim.mono (fun he ↦ congrArg (fun x : Draft ↦ x.host) he),
    ← still_facts.trim.mono (fun he ↦ Draft.trimPart_fixed he stillPart)]
  refine hs.mono fun t ↦ ?_
  have p := chip.pay h.ok (show cfg.W ≤ 10 * root by room)
    (show (50 : ℝ) + 1/2 ≤ 80-10 by norm_num)
  simpa [chip.output, mul_comm] using! p

theorem host : P.Spl kRem (Source.m rates) 1 P.host P.part := by
  exact h.upgrade_split (show (10 : ℝ) + 1 ≤ 80 by norm_num)
    (show cfg.W ≤ 10 * root by room)
    (fun x _ ↦ x.trim.host) Draft.trimPart (fun h ↦ h.coarse)

/-- Two aligned derivative shifts on the host tail, losing two in depth.
Upgrade even this estimate (no residual R² loss despite differentiating). -/
theorem host_shift (hy : Frost y) :
    (P.shell y).Shifts ⊤ (P.host - P.part) (D.ρ y ^ (Source.m rates - 2)) := by
  have shifts {S : Spool} {Q : Swatch S} (h : Q.Body 10) :=
    (h.boxed hy).cradle.shifts (k := ⊤) (u := Q.host - Q.part) ((h.coarse y).tail hy.spot)
  refine ⟨(shifts h.lo).uc, fun w hw ↦ ?_⟩
  refine h.upgrade_box (show (10 : ℝ) + 1 ≤ 80 by norm_num)
    (show cfg.W + 2 ≤ 10 * root by room)
    hy.spot (s := D.ρ y ^ (Source.m rates - 2))
    (fun x B ↦ pds w (x.trim.host - x.trimPart B)) ?_
  intro S Q h
  apply Gauge.Sym.mono ((shifts h).bound w hw)
  apply Dom.refl.congr_right
  evt [hy.spot.unit, Q.shell_d hy.spot] with pos hd
  rw [hd, Real.rpow_sub pos.1, Real.rpow_two, div_pow, pow_add]
  ring!

theorem slots_sharp (t : ℋ ℝ) :
    P.AtT (fun q ↦ P.slots q - still.slots) t trimOut := by
  evrw [← still_facts.trim]
  have hs := h.sharpen (show (10 : ℝ) ≤ 80 by norm_num) (fun x _ ↦ x.trim.slots)
    (fun h ↦ h.slots t)
  refine hs.mono ?_
  simpa [chip.output] using! chip.mono (show (50 : ℝ) ≤ 80-10 by norm_num)

theorem to_deck :
    P.Spl kRem (Source.m rates) (fun _ ↦ chip 50)
      (fun q ↦ P.host q - deck.G) (fun q ↦ P.part q - stillPart) := by
  evrw [← still_host]
  simpa [chip.output] using h.host_close

theorem host_temp (hy : Ev (y ∈ D.wedge)) :
    ordinary.Safe {g | Temporal (unpack g)} (P.host P.p y) :=
  safe_little (deck_low (hy.mono fun a ↦ a.1)).2 Desk.open_temporal
    ((h.to_deck y).sym_low (h.ok.good Setup.rims) hy le_rfl rem_depth.le).val (by norm_num)

/-! ## Consequences -/

omit h [Setup] in
/-- Periodicities needed for `Proper` and `Tie`. -/
structure Echo [Cur] (d : Draft) : Prop where
  core : d.Periodic ∧ Cyl.Periodic d.host Δ ∧ Cyl.Periodic d.lab Δ ∧
    Cyl.Periodic d.acc Δ ∧ Function.Periodic d.slots Δ
  con : Cyl.Periodic (deck.law.C d.lab ∘ d.chart) Δ
  test (f : VecF) : Cyl.Periodic f Δ →
    Cyl.Periodic (deck.law.cF d.lab (f ∘ d.back) ∘ d.chart) Δ

omit h [Setup] in
variable [Cur] in
/-- Periodicity after trim via shift covariance of the construction. -/
private theorem echo_trim (x : Draft) (hp : x.Periodic) (ha : Anchored)
    (hx : ∀ t, x.trim.conf.Reads rates f₀ t) : Echo x.trim := by
  have link : LawLink univ Δ deck.law deck.law := by
    rw [← (show deck.L = Δ from ha.period)]
    exact ha.host.settings.periodic.rep_link 0 ha.host.stage.pos
  let d := x.trim
  have shift (T) : Cfg.Shift T Δ d.conf d.conf :=
    Cfg.Shift.trim (x := x.conf) (y := x.conf)
      ⟨fun t _ ↦ hp.frame t, fun z _ ↦ hp.rem z⟩ rates
  have pd : d.Periodic :=
    ⟨fun t ↦ (shift _).frame t (lt_add_one _), fun z ↦ (shift _).rem z (lt_add_one _)⟩
  have ps : Function.Periodic d.slots Δ := fun t ↦
    (shift _).slots (f := f₀) (g := f₀) (fun z _ ↦ congrFun link.base.data.shift_eq z)
      (fun t _ ↦ hx t) t (lt_add_one _)
  have host : Cyl.Periodic d.host Δ := fun y ↦
    congrArg₂ (· + ·) (pd.rem y) (cusp_periodic pd.rem ps d.msg y)
  have pose : Function.Periodic d.conf.pose Δ := fun t ↦ congrArg Prod.fst (pd.frame t)
  have chart (y) : d.chart (y + X.cons Δ 0) = d.chart y + X.cons Δ 0 := by
    simp [Draft.chart, Cfg.chart, Source.chart, ← X.cons_add, pose (_)]
  have back (y) : d.back (y + X.cons Δ 0) = d.back y + X.cons Δ 0 := by
    simp [Draft.back, Cfg.back, Source.unchart, ← X.cons_add, pose (_)]
  have lab : Cyl.Periodic d.lab Δ := fun y ↦ (congrArg d.host (back y)).trans (host _)
  have g : Match univ Δ d.lab d.lab := .of_eq (funext lab)
  have read {E : Type} {f : X 4 → E} (e : ER.shift Δ f = f) : Cyl.Periodic (f ∘ d.chart) Δ :=
    fun y ↦ (congrArg f (chart y)).trans (congrFun e _)
  refine ⟨⟨pd, host, lab, read (link.F g).shift_eq, ps⟩, read (link.C g).shift_eq, ?_⟩
  intro f hf
  have u : Match univ Δ (f ∘ d.back) (f ∘ d.back) :=
    .of_eq (funext fun y ↦ (congrArg f (back y)).trans (hf _))
  exact read (link.cF g u).shift_eq

private theorem center_seat : Ev (∀ t, P.Seated P.p t (P.rem P.p)) :=
  h.lo.seat.mono fun hg t ↦ ((hg t).self_of_nhds t le_rfl).1

theorem echo : Ev ((P.x P.p).Periodic → Echo (P.d P.p)) := by
  evt [h.center_seat, Setup.anchored] with s a
  exact fun hp ↦ echo_trim _ hp a (fun t ↦ (s t).usable.change _)

theorem proper :
    S.Proper (P.x P.p) := by
  refine ⟨?_, ?_, h.lo.fixed, ?_, ?_, ?_⟩
  · evt [h.center_seat] with s
    funext t
    exact sub_eq_zero.mpr (s t).exact.slots.fst_val.deriv
  · evt [h.center_seat] with s
    intro t
    change ((P.raw P.p).pose t).Valid
    rw [← Cfg.pose_trim _ rates]
    exact (s t).usable.valid
  · exact h.echo.mono fun hg hp ↦ (hg hp).core
  · exact Ev.forall_iff.mpr fun _ ↦ Ev.imp_iff.mpr fun hy ↦ (h.host_temp hy).mem
  exact h.lo.host_germ.mono fun hg t ↦ (hg t).self_of_nhds.exact.slots

end
end Body
end Swatch

variable [Setup]

theorem proper {S : Spool} {x : ℋ Draft} (hs : S.Ok) (hx : S.Close x) :
    S.Proper x := by
  obtain ⟨B, hx⟩ := hx
  apply Swatch.Body.proper (P := .single S x (B + stillPart))
  apply Swatch.Body.single hs
  simp only [add_sub_cancel_right]
  apply hx.mono
  intro t
  simpa [chip.input] using! chip.mono (show (80 : ℝ) ≤ 100 by norm_num)

theorem rest : Rest := by
  intro S pc x B hs h
  have hh : (Swatch.mk (S := S) 1 pc 0 x B).Body 10 :=
    (Swatch.Body.of_plot hs h).lower (by norm_num)
  refine ⟨hh.host_germ.mono fun hg t ↦ (hg t).mono fun _ a ↦ a.exact.slots, ?_⟩
  intro v hv T
  simpa using! hh.trial T (0 : Fin 1) v hv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

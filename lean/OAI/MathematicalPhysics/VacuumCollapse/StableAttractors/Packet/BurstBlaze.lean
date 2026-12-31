module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstHeat

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafeExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Ledger -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Quiet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI

-- internal

/-!
# Beam estimates

Estimates on a pulse in comoving variables about any lit chart;
support localization is exact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

noncomputable section

open Ep (H K cfg rates α)
open Wedge ER Cyl Filter Topology Function

-- begin internal

namespace Kindle
open scoped Dominance Epoch Price VDom
open Ep (rates_good srcDepth RSolver σI σSolver cfg_alpha)
open Source Pour Gauge
open scoped Accelerate

epoch_bundle Ready where
  good := rates_good
  heat := kiln

variable [Epoch] {n : ℕ} {P : ℋ Parcel} {M : ℋ (X n → CMsg)}
  {p pc : ℋ (X n)} {a R : ℋ ℝ} {s : ℋ (X n → Stage)}
  {c : ℋ ℝ} {x : ℋ (X 4)}

theorem caged (h : Affixed P M p pc a) :
    Ev (∀ q, support (M q) ⊆ P.cage) := by
  obtain ⟨h, f, e, hf⟩ := h
  have ee : Ev (∀ i, support (f i) ⊆ P.cage) := Ev.forall_finite.mpr fun i => (hf i).caged
  evt [h.caged, e, ee] with h e h'
  intro q y hy
  contrapose! hy
  rw [notMem_support, e q, Pi.add_apply, Finset.sum_apply]
  rw [notMem_support.mp (mt (@h y) hy), zero_add]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Pi.smul_apply, notMem_support.mp (mt (@h' i y) hy), smul_zero]

theorem quiet_casing [Cur] {P : Parcel} (s : Stage) (M : CMsg)
    (h : support M ⊆ P.cage) (c : ℝ) (x : X 4) (hx : ¬ Aisle P c x)
    (L : (Fin 2 → ℂ) →L[ℝ] X 2) :
    s.casing c (L ∘ M) x = 0 := by
  unfold Stage.casing
  by_cases hn : ‖X.tail x - focus‖ ≤ 1
  · have hout : X.tail (uncom focus rates c x) ∉ P.cage := fun h => hx ⟨hn, h⟩
    rw [tail_uncom] at hout
    have sub : tsupport (L ∘ M) ⊆ P.cage :=
      closure_minimal (by
        intro y hy
        apply h
        exact fun e => hy ((congrArg L e).trans (map_zero L))) P.closed_cage
    dsimp only
    rw [shell_eq_zero (fun h => hout (sub h)), smul_zero]
  · dsimp only
    rw [cut_zero (((by norm_num : (0.01 : ℝ) ≤ 1).trans
      (le_of_not_ge hn)).trans (norm_le_len _)), zero_mul, zero_smul]

theorem loc (h : Affixed P M p pc a) :
    Ev (∀ (s : Stage) (q : X n) (c : ℝ) (y : X 4),
      s.beam c (M q) y ≠ 0 → Aisle P c (s.back y)) := by
  evt [caged h] with hm
  intro s q c y
  contrapose!
  intro hx
  apply split
  · rw [map_zero]
    exact quiet_casing s _ (hm q) _ _ hx reCLM
  · rw [map_zero]
    exact quiet_casing s _ (hm q) _ _ hx imCLM

theorem closed_aisle [Cur] (P : Parcel) (c : ℝ) :
    IsClosed {x | Aisle P c x} := by
  have ht : Continuous (fun x : X 4 => X.tail x) := by fun_prop
  exact (isClosed_le (ht.sub continuous_const).norm continuous_const).inter
    (P.closed_cage.preimage (ht.comp (continuous_iff_continuousAt.2 fun _ =>
      (uncom_reg _ _ _ _).continuousAt)))

variable [Ready]

theorem off (h : Affixed P M p pc a) (hl : Lit s p (x 0) R pc)
    (hx : Ev (¬ Aisle P c ((s p).back x))) :
    Ev ((uncurry fun q => (s q).beam c (M q)) =ᶠ[𝓝 (p, x)] 0) := by
  evt [loc h, hx, (Ready.heat.hot hl).back (x := x) (.all rfl) 0 le_top] with ht hx hr
  filter_upwards [hr.continuousAt.eventually
    ((closed_aisle P c).isOpen_compl.eventually_mem hx)] with z hz
  exact not_ne_iff.mp (mt (ht _ _ _ _) hz)

-- For simplicity carry Ladder and Ready throughout.

set_option linter.unusedSectionVars false

variable [Ladder]

theorem put_sym {M : ℋ CMsg} (hp : Shape P) (hm : Ep.Stitch.Put P M a) (y : ℋ (X 3)) :
    K.g.Sym ⊤ M y (fun _ => P.speed) a := by
  refine (put_tone hp hm y).cost fun _ => ?_
  by_cases hr : Ev (P.ribbon = true)
  · have e : Ev (P.speed = H.val ^ 6) := hr.mono fun h => ite_eq_left h
    dominance only [e, hp.tone_hi]
  · have e := Ev.not_iff.mpr hr
    have es : Ev (P.speed = 1) := e.mono fun h => ite_eq_right h
    vdom [es, (hp.slow (e.mono fun h => by simpa using h)).1]

theorem affine_sym (hp : Shape P) (ha : Affixed P M p pc a) (y : ℋ (X 3)) :
    K.g.Sym ⊤ (uncurry M) (p, y) (Sum.elim pc (fun _ => P.speed)) a := by
  obtain ⟨h, f, e, hf⟩ := ha
  refine ((put_sym hp h y).liftRight.add
    (Sym.sum Finset.univ (f := fun i z => (z.1 i - p i) • f i z.2) ?_)).congr ?_
  swap
  · evt [e] with e
    filter_upwards with z
    change M z.1 z.2 = _
    rw [e z.1, Pi.add_apply, Finset.sum_apply]
    rfl
  intro i _
  by_cases h0 : Ev (pc i = 0)
  · have hz : Ev (∀ x, f i x = 0) := Ev.forall_iff.mpr fun x => by
      evt [h0, (put_sym hp (hf i) x).val 1 zero_lt_one] with h0 hv
      simpa [h0] using hv
    refine Sym.zero.congr ?_
    evt [hz] with hz
    filter_upwards with z
    rw [hz, smul_zero]
  have hn : Ev (pc i ≠ 0) := Ev.not_iff.mpr h0
  have hs : K.g.Sym ⊤ (fun z => z.1 i - p i) (p, y)
      (Sum.elim pc (fun _ => P.speed)) (pc i)⁻¹ := by
    refine Drift.sym ?_ (by simp only [sub_self]; exact .zero)
    refine Drift.sub ?_ (.const _)
    apply Drift.coord_self (Sum.inl i)
    simp only [Sum.elim_inl]
    dominance only [hn]
  exact (hs.smul (put_sym hp (hf i) y).liftRight).mono (by dominance only [hn])

variable {t : ℋ ℝ}

theorem slots (h : Hot s p t R pc) :
    K.g.Sym ⊤ (uncurry fun q => (s q).slots) (p, t) (Sum.elim pc (fun _ => R)) 1 :=
  h.slots.sym [] (Nat.zero_le _)

theorem pose (h : Hot s p t R pc) :
    K.g.Safe {z | Pose.Valid z} (Slots.pose ((s p).slots t)) :=
  (h.safe.map (f := Slots.pose) continuous_fst.fst.continuousOn
    (fun _ hz => hz)).liftFromOrdinary

theorem temp (h : Hot s p t R pc) :
    K.g.Safe {g | Temporal (unpack g)} ((s p).axis t) := by
  have e : Wick (X.tail (X.cons t focus)) := by
    simp only [Wick, X.tail_cons, sub_self]
    vdom
  have b := (h.spot (.all (X.cons_zero _ _)) e).safe
  exact b.liftFromOrdinary.map (f := Inp.g) ((continuous_pi fun _ =>
    continuous_apply _).continuousOn) (fun _ hz => hz)

def Sent (P : ℋ Parcel) (f : ℋ (X n → Profile)) (p pc : ℋ (X n)) (a : ℋ ℝ) :=
  ∀ y : ℋ (X 3), K.g.Sym ⊤ (uncurry f) (p, y) (Sum.elim pc (fun _ => P.speed)) a

variable {f : ℋ (X n → Profile)}

theorem sent (hp : Shape P) (ha : Affixed P M p pc a)
    (L : (Fin 2 → ℂ) →L[ℝ] X 2) :
    Sent P (fun q => L ∘ M q) p pc a :=
  fun y => (affine_sym hp ha y).clm L

theorem uc_casing (h : Hot s p (x 0) R pc) (hf : Sent P f p pc a) (c : ℋ ℝ) :
    UCAt ⊤ (uncurry fun q => (s q).casing c (f q)) (p, x) := by
  intro j _
  evt [(temp h).mem, h.safe.mem, h.axis.uc j le_top, (slots h).uc j le_top, h.amp.uc j le_top,
    (hf (locate rates (x 0 - c) (X.tail x))).uc (j+cfg.W) le_top] with ht hv hg hs ha hf
  have htime : CAt j (fun z => z.2 0) (p, x) := by unfold CAt; fun_prop
  have hsl := (show CAt j (fun z => z.1) (p, x) from contDiffAt_fst).prodMk htime
  have hx : CAt j (fun z => X.tail z.2) (p, x) := by unfold CAt; fun_prop
  refine ((hx.thenPost ((cut_reg _).lower le_top)).mul (CAt.thenPost hsl ha)).smul
    (shell_reg (p := (p, x)) (v := fun _ => rates) (φ := fun z => f z.1)
      (g := fun z => (s z.1).axis (z.2 0)) (s := fun z => (s z.1).slots (z.2 0))
      ht hv Ready.good (CAt.thenPost hsl hg) (CAt.thenPost hsl hs)
      contDiffAt_const ?_ (htime.sub contDiffAt_const) hx)
  rw [Nat.cast_add] at hf
  exact CAt.thenPost (x := ((p, x), _)) (contDiffAt_fst.fst.prodMk contDiffAt_snd) hf

theorem uc_cast (h : Hot s p (x 0) R pc) (hf : Sent P f p pc a) (c : ℋ ℝ) :
    UCAt ⊤ (uncurry fun q => (s q).cast c (f q)) (p, x) := by
  have h' : Hot s p ((s p).back x 0) R pc := h
  intro j _
  evt [uc_casing h' hf c j le_top, h.back (x := x) (.all rfl) j le_top] with hc hb
  exact CAt.thenPost (contDiffAt_fst.prodMk hb) hc

def join : Ten ℝ × Ten ℝ →L[ℝ] Ten ℂ :=
  ContinuousLinearMap.pi fun i => Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.prodMap (.proj i) (.proj i))

theorem uc (hp : Shape P) (ha : Affixed P M p pc a) (hl : Lit s p (x 0) R pc)
    (c : ℋ ℝ) :
    UCAt ⊤ (uncurry fun q => (s q).beam c (M q)) (p, x) := by
  have h := Ready.heat.hot hl
  intro j hj
  evt [uc_cast h (sent hp ha reCLM) c j hj, uc_cast h (sent hp ha imCLM) c j hj] with hr hi
  exact CAt.thenPost (hr.prodMk hi) join.contDiff.contDiffAt

/-! Estimates at a lit comoving point for one real message. -/

theorem tax {w : Word} (hw : w.Small cfg) :
    K.g.Dom (P.speed ^ w.need cfg) P.tax := by
  refine .of_le (.all ?_)
  have hb : 6 * (w.need cfg : ℝ) ≤ Epoch.big 44_500_000 := by
    have h : w.order ≤ 3 * srcDepth := hw.2
    change 6 * ((10 * srcDepth + w.order : ℕ) : ℝ) ≤ _
    price only [h]
  intro
  unfold Parcel.speed Parcel.tax
  split
  · rw [← Real.rpow_natCast H.val, ← Real.rpow_mul_natCast H.pos.le]
    norm_num
    rw [abs_of_nonneg (Real.rpow_nonneg H.pos.le _)]
    exact (Real.rpow_le_rpow_of_exponent_le H.one_lt.le hb).trans (le_abs_self _)
  · simp

theorem cal : Calibrated K.g cfg rates :=
  ⟨.all Ready.good, .const _, by
    have h : 0 < rates.κ := Ready.good.pos
    dominance only [h]⟩

structure Burning (s : ℋ (X n → Stage)) (p pc : ℋ (X n)) (R : ℋ ℝ)
    (P : ℋ Parcel) (f : ℋ (X n → Profile)) (a c : ℋ ℝ) (x : ℋ (X 4)) : Prop where
  lit : Lit s p (x 0) R pc
  sent : Sent P f p pc a
  reg : Ev (∀ q, COn cfg.W (f q) Set.univ)
  bd : K.Bd 0 (depth rates c (x 0))
  tail : K.g.Dom (X.tail x) 1

namespace Burning

variable (h : Burning s p pc R P f a c x)
include h

local notation "d" => (depth rates c (x 0))
local notation "cap" => (Sum.elim pc (X.cons R fun _ => P.cost R))
local notation "ride" => (com focus rates c)

theorem hot : Hot s p (x 0) R pc := Ready.heat.hot h.lit

theorem pos : Ev (0 < d) := .all (depth_pos _ _ _)

theorem paid : Ev (1 ≤ R ∧ R ≤ RSolver ∧ R ≤ P.cost R ∧
    1 ≤ P.speed ∧ P.speed ≤ P.cost R) := by
  evt [h.lit.rate] with hr
  refine ⟨(Real.one_le_rpow H.one_lt.le (by price only : 0 ≤ σI)).trans hr.1, hr.2,
    le_max_left _ _, ?_, le_max_right _ _⟩
  unfold Parcel.speed
  split
  · exact one_le_pow₀ H.one_lt.le
  · exact le_rfl

theorem speed : K.g.Dom (1 : ℋ ℝ) P.speed := by vdom [h.paid]

theorem lo : K.g.Dom (1 : ℋ ℝ) R := by vdom [h.paid]

theorem time_drift : K.g.Drift ⊤ (fun z => z.2 0) (p, x) cap R⁻¹ := by
  apply Drift.coord_self (Sum.inr 0)
  simp only [Sum.elim_inr, X.cons_zero]
  dominance only [h.lo]

theorem time : K.g.Fits ⊤ (fun z => z.2 0) (p, x) cap (fun _ => R) :=
  h.time_drift.fits fun _ => by dominance only

omit h in
theorem locate_ride [Cur] (y : X 4) :
    locate rates (y 0 - c) (X.tail (ride y)) = X.tail y := by
  have e := tail_uncom focus rates c (ride y)
  rw [uncom_com, time_com] at e
  exact e.symm

theorem voice (w : Word) :
    K.g.Sym ⊤ (fun z => pulse cfg rates (f z.1) w (z.2 0 - c) (X.tail (ride z.2))) (p, x) cap
      (a * P.speed ^ w.need cfg * d ^ (m rates + w.gain rates)) := by
  refine sym_pulse_of_walk (p := (p, x)) (v := fun _ => rates) (t := fun z => z.2 0 - c)
    (x := fun z => X.tail (ride z.2)) (φ := fun z => f z.1)
    cal (.all rfl) h.lo (.const _) (h.time_drift.sub (.const _)) ?_
  · simp only [locate_ride]
    refine Sym.comp (x := (p, x)) (f := fun z => (z.1, X.tail z.2))
      (g := fun q => w.profile cfg (f q.1) q.2)
      (Word.sym_profile (M := ⊤) (p := p) (φ := f) (w := w) (c := cfg) (k := ⊤)
        h.speed h.tail ((h.sent _).lower le_top)) ?_
    refine Fits.fst_proj.prodMk (Drift.fits (s := P.speed⁻¹) (.pi (fun i => ?_))
      (fun _ => by dominance only))
    refine Drift.coord_self (Sum.inr i.succ) ?_
    simp only [Sum.elim_inr, X.cons_succ]
    have hb : K.g.Dom P.speed (P.cost R) := by vdom [h.paid]
    dominance only [h.speed, hb]

omit h in
theorem floor_wt (i : Fin 3) : α/4 ≤ wt rates i := by
  exact le_trans (show α/4 ≤ α/2 by price only) (Ready.good.wt_range i).1

theorem d_pow {u v : ℝ} (hu : u ≤ v) : K.g.Dom (d ^ v) (d ^ u) := by
  dominance! only [h.pos, h.bd, hu]

theorem d_near : K.g.Dom (d ^ (α/4)) 1 := by
  simpa using h.d_pow (show 0 ≤ α/4 by price only)

theorem tail_diff (i : Fin 3) :
    K.g.Sym ⊤ (fun y => X.tail (ride y) i - focus i) x (fun _ => 1)
      (d ^ wt rates i) := by
  refine (sym_com (p := x) rates c focus i
    (h.tail.mono_left (.all (norm_le_pi_norm (X.tail x) i)))).cost
    fun j => .const _

theorem tail_unit :
    K.g.Sym ⊤ (fun y => X.tail (ride y) - focus) x (fun _ => 1)
      (d ^ (α/4)) :=
  .pi fun i => (h.tail_diff i).mono (h.d_pow (floor_wt i))

theorem cut_ready :
    K.g.Sym ⊤ (fun y => cut (X.tail (ride y))) x (fun _ => 1) 1 := by
  have ht : K.g.Drift ⊤ (fun y => X.tail (ride y)) x (fun _ => 1) 1 := by
    simpa using (h.tail_unit.drift.mono h.d_near).add (.const focus)
  by_cases e : Ev (‖X.tail (ride x) - focus‖ ≤ 1)
  · apply ht.smooth (S := Metric.closedBall focus 1) (fun _ _ => cut_reg _)
    exact .of_compact (isCompact_closedBall ..)
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using e)
  · refine Sym.zero.congr ?_
    evt [Ev.not_iff.mpr e, ht.uc 0 le_top] with e ht
    filter_upwards [(ht.continuousAt.sub continuousAt_const).norm.eventually
      (lt_mem_nhds (lt_of_not_ge e))] with y hy
    exact cut_zero ((le_trans (by norm_num : (0.01 : ℝ) ≤ 1) hy.le).trans (norm_le_len _))

theorem lift_cost (i : Fin 4) :
    K.g.Dom (1 : ℋ ℝ) (X.cons R (fun _ => P.cost R) i) := by
  cases i using Fin.cases
  · simp only [X.cons_zero]
    exact h.lo
  · simp only [X.cons_succ]
    vdom [h.paid]

def branch [Cur] (s : Stage) (c : ℝ) (f : Profile) (i : Node cfg) (x : X 4) : Ten ℝ :=
  let t := x 0
  let y := X.tail (com focus rates c x)
  (cut y * s.amp t) • ∑ j, pulse cfg rates f i.word (t-c) y j •
    column (s.axis t) (s.slots t) i j

omit h in
theorem burst [Cur] (s : Stage) (c : ℝ) (f : Profile) (x : X 4) :
    s.casing c f (com focus rates c x) = ∑ i, branch s c f i x := by
  unfold Stage.casing Source.shell singular branch
  dsimp only
  rw [Finset.smul_sum, time_com]

theorem column_ready :
    K.g.Sym ⊤ (fun z => column ((s z.1).axis (z.2 0)) ((s z.1).slots (z.2 0))) (p, x) cap 1 := by
  have b := sym_column (p := (p, x 0)) (s := uncurry fun q => (s q).slots)
    (g := uncurry fun q => (s q).axis)
    (pose h.hot) (temp h.hot) (slots h.hot) h.hot.axis
  exact (Fits.fst_proj.prodMk h.time).postSym b

theorem branch_ready (i : Node cfg) :
    K.g.Sym ⊤ (fun z => branch (s z.1) c (f z.1) i z.2) (p, x) cap
      (d ^ (m rates + i.word.gain rates) * P.tax * a) := by
  have ha := (Fits.fst_proj.prodMk h.time).postSym h.hot.amp
  exact (((h.cut_ready.cost h.lift_cost).liftRight.mul ha).smul (Sym.sum Finset.univ fun j _ =>
    ((h.voice i.word).apply j).smul ((h.column_ready.apply i).apply j))).mono
      (by dominance only [tax (P := P) i.small])

omit h in
theorem cast_chart (s : Stage) (c : ℝ) (f : Profile) (x : X 4)
    (hv : (s.slots (x 0)).Valid) :
    s.cast c f (s.chart x) = s.casing c f x :=
  congrArg (s.casing c f) (unchart_chart (z := fun t => (s.slots t).pose) hv)

theorem formula : Ev (∀ᶠ z in 𝓝 (p, x),
    (s z.1).cast c (f z.1) ((s z.1).lab c z.2) = ∑ i, branch (s z.1) c (f z.1) i z.2) := by
  evt [h.lit.aligned] with ht
  have ct : ContinuousAt (fun z => (z.1, z.2 0)) (p, x) := by fun_prop
  filter_upwards [ct.eventually ht] with z hz
  exact (cast_chart _ _ _ (ride z.2) hz.1).trans (burst ..)

theorem size :
    K.g.Sym ⊤ (fun z => (s z.1).cast c (f z.1) ((s z.1).lab c z.2)) (p, x) cap
      (d ^ m rates * P.tax * a) :=
  (Sym.sum Finset.univ fun i _ => (h.branch_ready i).mono
    (((h.d_pow (le_add_of_nonneg_right (i.gain_nonneg Ready.good))).mul_right _).mul_right _)).congr
    h.formula

theorem wick (hd : ¬ K.Lo 0 d) : Wick (X.tail (ride x)) := by
  unfold Wick
  dominance! only [hd, h.pos, h.tail_unit.val, (show 0 < α/4 by price only)]

theorem wick_seg (hd : ¬ K.Lo 0 d) (y : ℋ (X 3))
    (hy : Ev (y ∈ segment ℝ focus (X.tail (ride x)))) : Wick y := by
  have b : Ev (‖y - focus‖ ≤ ‖X.tail (ride x) - focus‖) := by
    evt [hy] with hy
    rw [← dist_eq_norm, ← dist_eq_norm, ← Metric.mem_closedBall]
    exact (convex_closedBall ..).segment_subset (by simp) (by simp) hy
  have a := h.wick hd
  unfold Wick at *
  vdom [a, b]

theorem full (hd : ¬ K.Lo 0 d) :
    Ev (∀ᶠ y in 𝓝 (ride x), cut (X.tail y) = 1) := by
  have a := h.wick hd
  unfold Wick at a
  have b : Cv (X.tail (ride x) - focus) 0 :=
    cv_zero_iff.mpr fun h => by vdom [a, h.of_ordinary (G := K.g)]
  have e : Ev (len (X.tail (ride x) - focus) < 1/150) :=
    b.eventually (continuous_len.continuousAt.eventually (gt_mem_nhds (by norm_num)))
  evt [e] with e
  have c : ContinuousAt (fun y => len (X.tail y - focus)) (ride x) := by fun_prop
  filter_upwards [c.eventually (gt_mem_nhds e)] with y hy
  exact cut_one hy.le

def top (s : Stage) (c : ℝ) (f : Profile) (x : X 4) : Ten ℝ :=
  s.tip c (x 0) (pds (List.replicate cfg.moments (0 : Fin 3)) f (X.tail x))

omit h in
theorem trunk [Cur] (s : Stage) (f : Profile) (x : X 4)
    (hx : cut (X.tail (ride x)) = 1) :
    branch s c f (Source.root cfg) x = depth rates c (x 0) ^ m rates • top s c f x := by
  have e : pulse cfg rates f (Source.root cfg).word (x 0 - c) (X.tail (ride x)) =
      depth rates c (x 0) ^ m rates • rot (2*rates.ω*(x 0-c))
        (pds (List.replicate cfg.moments (0 : Fin 3)) f (X.tail x)) := by
    change depth rates c (x 0) ^ (m rates + 0) • rot _
      (Source.data cfg f 0 (locate _ _ _)) = _
    rw [add_zero, locate_ride]
    simp [Source.data]
  unfold branch top Stage.tip
  dsimp only
  rw [hx, one_mul, e, smul_comm (depth rates c (x 0) ^ m rates) (s.amp (x 0)),
    Finset.smul_sum (r := depth rates c (x 0) ^ m rates)]
  simp only [Pi.smul_apply, smul_assoc]

theorem lead (hd : ¬ K.Lo 0 d) :
    K.g.Sym ⊤ (fun z => (depth rates c (z.2 0) ^ m rates)⁻¹ •
      (s z.1).cast c (f z.1) ((s z.1).lab c z.2) - top (s z.1) c (f z.1) z.2) (p, x) cap
      (d ^ (0.3 * α) * P.tax * a) := by
  classical
  have hb := h.time.postSym ((sym_depth K.g rates c (x 0) (-m rates)).cost (fun _ => h.lo))
  refine (Sym.sum (Finset.univ.erase (Source.root cfg)) fun i hi =>
    (hb.smul (h.branch_ready i)).mono ?_).congr ?_
  · have hi : 0.3 * α ≤ i.word.gain rates :=
      (show 0.3 * α ≤ 0.4 * α by price only).trans
        (Node.gain_pos Ready.good (Finset.mem_erase.mp hi).1)
    dominance! only [hi, h.pos, h.bd]
  · evt [h.formula, h.full hd] with e hc
    filter_upwards [e, ((com_reg _ _ _ _).continuousAt.comp continuousAt_snd).eventually hc]
      with z ez hz
    rw [ez, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Source.root cfg)),
      trunk _ _ _ hz, smul_add, inv_smul_smul₀ (Real.rpow_pos_of_pos (depth_pos ..) _).ne',
      add_sub_cancel_left, Finset.smul_sum]
    simp only [Real.rpow_neg (depth_pos ..).le]

/-! Aligned residual. Use the quiet theorem at cost B = R for the
coefficients. For signals the fixed-word derivative loss is instead
charged only at the intrinsic speed, and **then** the signal cap is
replaced by the common (larger) comoving cap. -/

local notation "U" => (pulseCost rates d (P.cost R))

theorem cost : K.g.Dom R (P.cost R) := by vdom [h.paid]

theorem up (i : Fin 4) : K.g.Dom R (U i) := by
  cases i using Fin.cases
  · exact h.cost
  rename_i i
  simp only [pulseCost, X.cons_succ]
  dominance! only [h.cost, h.bd, h.pos, (Ready.good.weights.wt_mem i).1]

theorem width (i : Fin 3) : K.g.Dom (d ^ (-(α/4))) (U i.succ) := by
  simp only [pulseCost, X.cons_succ]
  dominance! only [h.lo.trans h.cost, h.bd, h.pos, floor_wt i]

theorem fee :
    K.g.Dom (R ^ (cfg.D+3)) (H.val ^ (1e-9 : ℝ)) := by
  have h₁ : K.g.Dom R RSolver := by vdom [h.paid]
  have h₂ : H.Bd (1e-9) (RSolver ^ (cfg.D + 3)) :=
    ((H.pow_mag σSolver).1.pow _).mono (by
      change σSolver * ((srcDepth + 3 : ℕ) : ℝ) ≤ _
      unfold σSolver; price only)
  exact (h₁.pow _).trans (by dominance only [h₂])

theorem signal (w : Word) (hw : w.Small cfg) :
    K.g.Sym ⊤ (fun z => single cfg rates (f z.1) c w z.2) (p, ride x)
      (Sum.elim pc U) (a * P.tax * d ^ m rates * d ^ w.gain rates) := by
  have mov : K.g.Dom P.speed (P.cost R) := by vdom [h.paid]
  have hy : K.g.Dom (locate rates (ride x 0 - c) (X.tail (ride x))) 1 := by
    simp only [time_com, locate_ride]
    exact h.tail
  have b := sym_single (k := ⊤) (p := p) (φ := f) (w := w)
    (x := ride x) (b := c) («d» := d) (v := fun _ => rates) (M := ⊤) cal (.all rfl) hy h.speed
    (.const _) ((h.sent _).lower le_top)
  refine (b.cost ?_).mono ?_
  · rintro (i|i)
    · exact .refl
    · cases i using Fin.cases
      · exact mov
      · simp only [pulseCost, X.cons_succ, Sum.elim_inr]
        exact mov.mul_right _
  · dominance! only [h.pos, tax (P := P) hw]

theorem quiet_aligned (hd : ¬ K.Lo 0 d) :
    K.g.Sym ⊤ (fun z => op (s z.1).aligned
      ((s z.1).conductor.emit (single cfg rates (f z.1) c)) z.2)
      (p, ride x) (Sum.elim pc U)
      (d ^ (m rates + α * cfg.D / 20) * P.tax * H.val ^ (1e-9 : ℝ) * a) := by
  refine (sym_quiet (M := ⊤) (p := p) (x := ride x) (S := a * P.tax * d ^ m rates) (a := 1)
    (k := ⊤) (cost := pc) («U» := U) (r := fun q => (s q).conductor)
    (A := fun q => (s q).aligned) (f := fun q => single cfg rates (f q) c)
    ?_ ?_ h.pos (by vdom [h.bd]) h.lo h.up h.width h.tail_unit.val
    (pose h.hot) (temp h.hot) ?_ ((slots h.hot).lower le_top)
    (h.hot.axis.lower le_top) (h.hot.amp.lower le_top) ?_ h.signal).mono ?_
  · exact h.hot.plays.mono fun e => e.mono fun _ hz => ⟨hz, rfl⟩
  · evt [h.reg] with hf
    exact .of_forall fun z => single_law Ready.good (hf _) _ _
  · exact Sym.const (.const _)
  · intro y hy
    have hz : Wick (X.tail (X.cons (x 0) y)) := by
      simp only [X.tail_cons]; exact h.wick_seg hd y hy
    exact (h.hot.spot (x := X.cons (x 0) y) (.all rfl) hz).wave.lower le_top
  · rw [cfg_alpha]
    dominance! only [h.pos, h.fee]

theorem fits : K.g.Fits ⊤ ride x (fun _ => P.cost R) U := by
  have lo := h.lo.trans h.cost
  refine Fits.of_inv fun j => ?_
  cases j using Fin.cases
  · apply Drift.coord_self (0 : Fin 4)
    simp only [pulseCost, X.cons_zero]
    dominance only [lo]
  rename_i i
  simp only [pulseCost, X.cons_succ]
  have g : K.g.Drift ⊤ (fun y => ride y i.succ) x (fun _ => 1) (d ^ wt rates i) := by
    simpa only [sub_add_cancel, X.tail_apply] using (h.tail_diff i).drift.add (.const (focus i))
  refine ⟨g.uc, fun w hn hw hm => (g.bound w hn hw hm).trans ?_⟩
  have hw' := List.length_pos_iff.mpr hn
  simp only [List.map_const', List.prod_replicate]
  dominance! only [lo, hw', h.pos]

omit h in
theorem cast_op (s : Stage) (c : ℝ) (f : Profile) (y : X 4)
    (hc : ∀ᶠ z in 𝓝 y, cut (X.tail z) = 1)
    (hv : ∀ᶠ z in 𝓝 y, (s.slots (z 0)).Valid)
    (hf : CAt 2 (s.cast c f) (s.chart y))
    (ht : s.Connects y) :
    s.fr.linF s.g (s.cast c f) (s.chart y) =
      op s.aligned (s.conductor.emit (single cfg rates f c)) y := by
  have e : (s.cast c f ∘ s.chart) =ᶠ[𝓝 y] s.conductor.emit (single cfg rates f c) := by
    filter_upwards [hc, hv] with z hc hv
    rw [comp_apply, cast_chart _ _ _ _ hv]
    unfold Stage.casing
    dsimp only
    rw [hc, one_mul]
    rfl
  rw [ht _ hf]
  exact congrArg₂ (· - ·) (pds_congr [0, 0] e) ((s.aligned y).acc_congr e)

theorem quiet (hd : ¬ K.Lo 0 d) :
    K.g.Sym ⊤ (fun z => (s z.1).fr.linF (s z.1).g ((s z.1).cast c (f z.1))
      ((s z.1).lab c z.2))
      (p, x) (Sum.elim pc (fun _ => P.cost R))
      (d ^ (m rates + α * cfg.D / 20) * P.tax * H.val ^ (1e-9 : ℝ) * a) := by
  have fl := h.fits.comp (x := (p, x)) (m := ⊤) (f := Prod.snd)
    (c := Sum.elim pc (fun _ => P.cost R)) Fits.snd_proj
  refine ((Fits.fst_proj.prodMk fl).postSym (h.quiet_aligned hd)).congr ?_
  have uc := uc_cast (x := (s p).chart (ride x)) h.hot h.sent c
  have wave := h.hot.spot (x := ride x) (.all rfl) (h.wick hd)
  evt [h.full hd, h.lit.aligned, (h.hot.chart (x := ride x) (.all rfl)).continuous,
    uc 2 le_top, fl.uc.continuous, wave.connects] with hc hv ha hr b op
  have e : ContinuousAt (fun z => (z.1, z.2 0)) (p, x) := by fun_prop
  have bu : ContinuousAt (fun z => (z.1, ride z.2)) (p, x) := continuousAt_fst.prodMk b
  have g := continuousAt_fst.prodMk (ha.comp (f := fun z => (z.1, ride z.2)) bu)
  filter_upwards [b.eventually hc.eventually_nhds,
    e.eventually hv.eventually_nhds, g.eventually hr.ev_nat, bu.eventually op] with z c' v w t
  refine cast_op _ _ _ (ride z.2) c' ?_ ?_ t
  · have ct : ContinuousAt (fun y => (z.1, y 0)) (ride z.2) :=
      continuousAt_const.prodMk (continuous_apply _).continuousAt
    exact (ct.eventually v).mono fun _ h => h.1
  · exact CAt.thenPost (contDiffAt_const.prodMk contDiffAt_id) w

end Burning

theorem smooth (hp : Shape P) (ha : Affixed P M p pc a) (j : ℕ) :
    Ev (∀ q, COn j (M q) Set.univ) := by
  obtain ⟨h, f, e, hf⟩ := ha
  have all {N : ℋ CMsg} {b : ℋ ℝ} (hN : Ep.Stitch.Put P N b) :
      Ev (∀ y, CAt j N y) := Ev.forall_iff.mpr fun y => (put_tone hp hN y).uc j le_top
  have of' : Ev (∀ i y, CAt j (f i) y) := Ev.forall_finite.mpr fun i => all (hf i)
  evt [e, all h, of'] with e h hf
  intro q y _
  rw [e q]
  apply (h y).add
  rw [show (∑ i, (q i - p i) • f i) = fun y => ∑ i, (q i - p i) • f i y from
    funext fun y => Finset.sum_apply ..]
  exact ContDiffAt.sum fun i _ => (hf i y).const_smul _

theorem smooth_sent (hp : Shape P) (ha : Affixed P M p pc a)
    (L : (Fin 2 → ℂ) →L[ℝ] X 2) (j : ℕ) :
    Ev (∀ q, COn j (L ∘ M q) Set.univ) := by
  evt [smooth hp ha j] with h
  intro q y hy
  exact CAt.thenPost (h q y hy) L.contDiff.contDiffAt

theorem leading_pair (s : Stage) (c : ℝ) (m : CMsg) (x : X 4)
    (h : COn cfg.moments m Set.univ) :
    join (Burning.top s c (reCLM ∘ m) x, Burning.top s c (imCLM ∘ m) x) =
      s.leading c m x := by
  have he (L : (Fin 2 → ℂ) →L[ℝ] X 2) :
      pds (List.replicate cfg.moments 0) (L ∘ m) (X.tail x) =
        L (pds (List.replicate cfg.moments 0) m (X.tail x)) :=
    pds_clm L _ (by rw [List.length_replicate]; exact h _ (Set.mem_univ _))
  unfold Burning.top
  rw [he, he]
  rfl

theorem mix (u v w k : Ten ℝ) (r : ℝ) :
    r • join (u, v) - join (w, k) = join (r • u - w, r • v - k) :=
  (congrArg (· - join (w, k)) (map_smul join r _).symm).trans (map_sub _ _ _).symm

theorem blazing (hp : Shape P) (ha : Affixed P M p pc a)
    (hl : Lit s p (x 0) R pc) (hd : K.Bd 0 (depth rates c (x 0)))
    (ht : K.Bd 0 (X.tail x)) :
    Blazing s p R pc P M a c x := by
  have h (L : (Fin 2 → ℂ) →L[ℝ] X 2) :
      Burning s p pc R P (fun q => L ∘ M q) a c x :=
    ⟨hl, sent hp ha L, smooth_sent hp ha L _, hd, by vdom [ht]⟩
  have hr := h reCLM
  have hi := h imCLM
  constructor
  · exact (hr.size.prodMk hi.size).clm join
  · intro hd
    refine (((hr.lead hd).prodMk (hi.lead hd)).clm join).congr ?_
    evt [smooth hp ha cfg.moments] with u
    filter_upwards with z
    rw [← leading_pair _ _ _ _ (u z.1)]
    exact mix _ _ _ _ _
  · intro hd
    exact ((hr.quiet hd).prodMk (hi.quiet hd)).clm join

theorem main : Blaze where
  loc := loc
  uc := uc
  off := off
  blazing := blazing

end Kindle

-- end internal

public theorem blaze : Usually Blaze := /-impl-/ by
  refine (ladder.and Kindle.Ready.usually).mono ?_
  rintro _ ⟨l, h⟩
  exact Kindle.main

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

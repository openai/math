module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Faint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepDiracAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Drain

/-!
# Venue: a good configuration for incident and reflected packets

Local variation method (ADp). Normalize the linearization about the
reference background. Record exact pointwise identities and regularity. We construct finite
amplitude expansions, transporting a pair of independent polarizations
and implementing reflection by a boundary lift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PayGrade

open _root_.Set _root_.Filter Topology Bichar CEFE Sweep
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

structure Venue where
  P : Problem
  K : Set (V 4)
  w : Staff
  s : Score
  x : V 3
  q : V 4
  grade : ℕ
  scene : Scene (volume grade) P K w
  good : s.Good (volume grade) (P.metric w) K x q

abbrev Slot := State × Frm State

def jet (a : Staff) (p : V 4) : Slot := (a p, parts a p)

namespace Venue

variable (v : Venue)

/-- Available coefficient regularity after linearization. -/
def budget := 4*v.grade + 98

attribute [fees] budget

private lemma drop (k : ℕ) : (k : ℕ∞ω) ≤ (k+1:ℕ) := by paygrade

def m := v.P.cof v.w

/-- Pointwise regular setting for linearization. -/
structure Stage (p : V 4) : Prop where
  thread : Thread (v.m p) 0
  cd : ContDiffAt ℝ (volume v.grade) v.w p
  coeff : ContDiffAt ℝ (volume v.grade) v.P.a p

def whiten (p : V 4) := Symbol.normalize (v.m p)

def timeOp (p : V 4) := Symbol.symbol (v.m p) Symbol.dt

/-- Equation on jets. -/
def eqn (x : V 4 × Slot) : State :=
  residOp (v.P.c, (v.P.a x.1, slowParts v.P.α v.P.a x.1), x.2, 0)

/-- Linearization. -/
def linear (p : V 4) :=
  (fderiv ℝ v.eqn (p, jet v.w p)).comp (ContinuousLinearMap.inr ℝ (V 4) Slot)

/-- Normalized linearization. -/
def rule (p : V 4) := (v.whiten p).comp (v.linear p)

def L (a : Staff) (p : V 4) := v.rule p (jet a p)

def sym (p : V 4) := Symbol.N (v.m p)

def normal (p : V 4) := (v.P.shadow p).normal

def B := Function.uncurry (traceL drum) ∘ (fun p => (sp p, v.normal p))

/-- Linearized boundary operator. -/
def bc (a : Staff) (p : V 4) := v.B p (a p)

variable {p : V 4} {a b : Staff}

lemma jet_add (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    jet (a+b) p = jet a p + jet b p :=
  Prod.ext rfl (funext fun _ => pd_add ha hb)

lemma jet_smul (a : Staff) (t : ℝ) :
    jet (t • a) p = t • jet a p :=
  Prod.ext rfl (funext fun _ => pd_const_smul t)

lemma jet_zero : jet 0 p = 0 := by simpa using jet_smul (p := p) 0 0

lemma cd_jet {n : ℕ} (ha : ContDiffAt ℝ (n+1:ℕ) a p) : ContDiffAt ℝ n (jet a) p :=
  (ha.of_le (drop n)).prodMk (cd_parts ha)

lemma resid (a : Staff) (p : V 4) : v.P.resid a p = v.eqn (p, jet a p) := by
  have hs : slowParts v.P.α a p = parts a p := by
    funext i
    rw [slowParts, v.scene.alpha, show slow 1 i = 1 by fin_cases i <;> rfl, one_smul]
  have z : v.P.source a p = 0 := by rw [Problem.source, v.scene.force]; rfl
  rw [Problem.resid, hs, z]; rfl

lemma L_add (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    v.L (a+b) p = v.L a p + v.L b p := by
  rw [L, jet_add ha hb, map_add]
  rfl

lemma L_zero : v.L 0 p = 0 := by rw [L, jet_zero, map_zero]

lemma gap (a b : Staff) (p : V 4) (t : ℝ) :
    v.P.gap drum (a+t • b) p = v.P.gap drum a p + t • v.bc b p := by
  rw [Problem.gap, Pi.add_apply, Pi.smul_apply, traceGap_add, map_smul]
  rfl

variable {v}

namespace Stage

variable (h : v.Stage p)
include h

lemma cd_m : ContDiffAt ℝ (v.budget+1:ℕ) v.m p :=
  (Problem.cd_cof h.cd h.coeff).of_le (drop _)

lemma time : TimeFrame (v.m p) := h.thread.toTimeFrame

lemma cd_eqn : ContDiffAt ℝ (v.budget+1:ℕ) v.eqn (p, jet v.w p) := by
  have k := ((h.coeff.of_le (drop (v.budget+1))).prodMk (cd_slowParts v.P.α h.coeff)).comp
    (p, jet v.w p) contDiffAt_fst
  refine (cd_residOp ?_).comp _ (contDiffAt_const.prodMk (k.prodMk
    (contDiffAt_snd.prodMk contDiffAt_const)))
  exact h.time.det

lemma cd_timeOp : ContDiffAt ℝ (v.budget+1:ℕ) v.timeOp p :=
  (((Symbol.cd_symbol h.time.det).of_le (cast_le_infty _)).comp _ h.cd_m).clm_apply contDiffAt_const

lemma cd_linear : ContDiffAt ℝ v.budget v.linear p :=
  ((h.cd_eqn.fderiv_right le_rfl).comp p
    (contDiffAt_id.prodMk (cd_jet (h.cd.of_le (drop _))))).clm_comp contDiffAt_const

lemma cd_rule : ContDiffAt ℝ v.budget v.rule p :=
  (((Symbol.cd_normalize h.time).of_le (cast_le_infty _)).comp p
    (h.cd_m.of_le (drop _))).clm_comp h.cd_linear

lemma cd_L {n : ℕ} (ha : ContDiffAt ℝ (n+1:ℕ) a p) (k : n ≤ v.budget) :
    ContDiffAt ℝ n (v.L a) p :=
  (h.cd_rule.of_le (by exact_mod_cast k)).clm_apply (cd_jet ha)

lemma invert (s : State) : v.timeOp p (v.whiten p s) = s :=
  DFunLike.congr_fun (Symbol.dt_normalize h.time) s

lemma linear_eq (s : Slot) : v.linear p s = v.timeOp p (v.rule p s) := (h.invert _).symm

lemma deriv (b : Slot) :
    HasDerivAt (fun t => v.eqn (p, jet v.w p + t • b)) (v.linear p b) (0:ℝ) := by
  have d := (h.cd_eqn.differentiableAt (by paygrade)).hasFDerivAt
  have k := (hasDerivAt_id' (0:ℝ)).smul_const b
  rw [one_smul] at k
  exact HasFDerivAt.comp_hasDerivAt 0 (l := v.eqn) (l' := fderiv ℝ v.eqn (p, jet v.w p))
    (by simpa only [zero_smul, add_zero]) ((hasDerivAt_const _ p).prodMk (k.const_add _))

lemma vertical (b : Frm State) :
    v.linear p (0, b) = Sweep.principal (v.m p) b := by
  apply (h.deriv (0, b)).unique
  have d := (hasDerivAt_id' (0:ℝ)).smul_const (Sweep.principal (v.m p) b)
  rw [one_smul] at d
  refine (d.const_add (v.eqn (p, jet v.w p))).congr_of_eventuallyEq
    (.of_forall fun t => ?_)
  simp only [eqn, residOp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
    add_zero, sub_zero, Symbol.principal_eq, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [add_right_comm]
  rfl

lemma vertical_rule (b : Frm State) :
    v.rule p (0, b) = ∑ i : Fin 4, v.sym p (Pi.single i 1) (b i) := by
  rw [rule, ContinuousLinearMap.comp_apply, h.vertical, Symbol.principal_eq, map_sum]
  rfl

lemma symbol (ξ : V 4) (a : State) :
    v.rule p (0, fun i => ξ i • a) = v.sym p ξ a := by
  rw [rule, ContinuousLinearMap.comp_apply, h.vertical, Symbol.principal_rank]
  rfl

end Stage

variable (v)

lemma stage (hp : p ∈ v.K) : v.Stage p where
  thread := ((v.scene.sol _ hp).self_of_nhdsWithin (v.scene.sub hp)).1.thread
  cd := (v.scene.reg _ hp).1
  coeff := (v.scene.reg _ hp).2

lemma stage_near (hp : p ∈ v.K) : ∀ᶠ y in 𝓝 p, v.Stage y := by
  have h := v.stage hp
  have t := h.cd_m.continuousAt.eventually (isOpen_thread.eventually_mem h.thread)
  have hfin : (volume v.grade : ℕ∞ω) ≠ ∞ := by paygrade
  filter_upwards [t, h.cd.eventually hfin, h.coeff.eventually hfin] with _ a b c
  exact ⟨a, b, c⟩

structure WallStage (p : V 4) : Prop extends v.Stage p where
  mem : p ∈ drum.wall
  near : ∀ᶠ y in 𝓝[drum.wall] p, v.P.Sol drum v.w y ∧ v.P.Nice drum y

lemma wallStage (hp : p ∈ v.K) (e : p ∈ drum.wall) : v.WallStage p :=
  ⟨v.stage hp, e, (v.scene.sol _ hp).filter_mono (nhdsWithin_mono _ drum.wall_subset_tube)⟩

lemma wallStage_near (hp : p ∈ v.K) (e : p ∈ drum.wall) :
    ∀ᶠ y in 𝓝[drum.wall] p, v.WallStage y := by
  filter_upwards [(v.stage_near hp).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr (v.wallStage hp e).near] with _ h k l
  exact ⟨h, k, l⟩

namespace WallStage

variable {v} (h : v.WallStage p)
include h

lemma shadow : SmoothNear v.P.shadow p :=
  (h.near.self_of_nhdsWithin h.mem).2.smooth_wall h.mem

lemma valid : ∀ᶠ y in 𝓝[drum.wall] p, v.P.Valid drum y :=
  h.near.mono fun _ x => x.1.valid

lemma gaps : ∀ᶠ y in 𝓝[drum.wall] p, v.P.gap drum v.w y = 0 :=
  (h.near.and self_mem_nhdsWithin).mono fun _ x => x.1.1.bc x.2

lemma aligned : Symbol.Aligned (v.m p) (drum.conormal p) (v.normal p) :=
  Problem.aligned h.mem h.valid (congrArg State.tr (h.gaps.self_of_nhdsWithin h.mem)) h.time.det

lemma smooth_normal : SmoothNear v.normal p :=
  h.shadow.mono fun _ x => x.fst.snd.fst.sp

lemma smooth_B : SmoothNear v.B p :=
  h.smooth_normal.mono fun y x =>
    (cd_traceL drum ∞).contDiffAt.comp y (contDiffAt_id.sp.prodMk x)

/-- Tangential transport part of the normalized residual. This identity
on the wall will automatically supply part of the boundary condition
in the amplitude induction. -/
lemma tang (d : DifferentiableAt ℝ a p)
    (g : ∀ᶠ y in 𝓝[drum.wall] p, v.bc a y = 0) :
    tangTr drum (sp p) (v.L a p).tr = 0 := by
  let restrict := (tangTrL drum (sp p)).comp Symbol.projTr
  have e (t : ℝ) :
      restrict (v.eqn (p, jet v.w p + t • jet a p)) = 0 := by
    have dw := h.cd.differentiableAt (by paygrade)
    have dt := d.const_smul t
    rw [← jet_smul, ← jet_add dw dt, ← resid]
    refine Problem.tangTr_resid h.mem h.valid (dw.add dt) ?_
    filter_upwards [h.gaps, g] with y b c
    rw [gap, b, c, smul_zero, zero_add]
  have k := restrict.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.deriv (jet a p))
  have z := k.unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq (.of_forall e))
  change tangTr drum _ ((1:ℝ) • (v.linear p (jet a p)).tr) = 0
  rw [one_smul]
  exact z

end WallStage

end Venue

/-! ## Voices -/

inductive Voice
  | direct
  | contra
  | hold
  | echo
deriving DecidableEq

namespace Venue

open Voice

variable (v : Venue) (i : Voice) {p : V 4}

def phase : Voice → V 4 → ℝ
  | direct => v.s.direct
  | contra => v.s.contra
  | hold => v.s.hold
  | echo => v.s.echo

def seat := tx 0 v.x

def issue := if i = echo then v.q else v.seat

def times := Icc 0 (v.q 0)

def core := if i = direct then v.s.ray '' v.times else {v.issue i}

def clock : V 4 → ℝ := if i = echo then depth else fun p => p 0

lemma cd_phase : ContDiff ℝ (volume v.grade) (v.phase i) := by
  cases i
  · exact v.good.direct
  · exact v.good.contra
  · exact v.good.hold
  · exact v.good.echo

lemma start_time : 0 ∈ v.times := left_mem_Icc.mpr v.good.positive.le

lemma end_time : v.q 0 ∈ v.times := right_mem_Icc.mpr v.good.positive.le

lemma phase_zero (hp : p ∈ v.K) : v.phase i p = 0 ↔ p ∈ v.core i := by
  cases i
  · exact v.good.direct_core _ hp
  · exact v.good.contra_core _ hp
  · exact v.good.hold_core _ hp
  · exact v.good.echo_core _ hp

lemma direct_seat : v.seat ∈ v.core direct := ⟨0, v.start_time, v.good.start⟩

lemma direct_q : v.q ∈ v.core direct := ⟨_, v.end_time, v.good.finish⟩

lemma issue_mem : v.issue i ∈ v.core i := by
  unfold core
  split
  · subst i; exact v.direct_seat
  · exact rfl

lemma sub_direct : v.core i ⊆ v.core direct := by
  cases i
  · exact Subset.rfl
  · exact singleton_subset_iff.mpr v.direct_seat
  · exact singleton_subset_iff.mpr v.direct_seat
  · exact singleton_subset_iff.mpr v.direct_q

lemma allowed : v.core i ⊆ v.K := by
  intro p hp
  obtain ⟨t, ht, rfl⟩ := v.sub_direct i hp
  exact v.good.mem _ ht

lemma compact : IsCompact (v.core i) := by
  unfold core
  split
  · exact isCompact_Icc.image_of_continuousOn fun _ h =>
      (v.good.deriv _ h).continuousAt.continuousWithinAt
  · exact isCompact_singleton

lemma seat_mem : v.seat ∈ v.K := v.allowed _ v.direct_seat

lemma q_mem : v.q ∈ v.K := v.allowed _ v.direct_q

lemma wall_q : v.q ∈ drum.wall := mem_wall.mpr v.good.depth_zero

lemma distinct : v.seat ≠ v.q :=
  mt (fun e => congrFun e 0) v.good.positive.ne

lemma bottom_only {y : V 3} (hp : tx 0 y ∈ v.core i) : y = v.x ∧ i ≠ echo := by
  obtain ⟨t, ht, e⟩ := v.sub_direct i hp
  have z : t = 0 := by rw [← v.good.time t ht, e]; rfl
  subst t
  rw [v.good.start] at e
  rw [← e] at hp
  refine ⟨congrArg sp e.symm, ?_⟩
  rintro rfl
  exact v.distinct hp

lemma wall_only (hp : p ∈ v.core i) (hw : p ∈ drum.wall) :
    p = v.q ∧ (i = direct ∨ i = echo) := by
  have e : p = v.q := by
    obtain ⟨t, ht, rfl⟩ := v.sub_direct i hp
    rcases ht.2.eq_or_lt with rfl|lt
    · exact v.good.finish
    · exact ((v.good.inside t ⟨ht.1, lt⟩).ne' (mem_wall.mp hw)).elim
  refine ⟨e, ?_⟩
  subst p
  cases i
  · exact .inl rfl
  · exact (v.distinct.symm hp).elim
  · exact (v.distinct.symm hp).elim
  · exact .inr rfl

def ξ := grad (v.phase i)
def N (p : V 4) := v.sym p (v.ξ i p)

lemma cd_ξ (p : V 4) : ContDiffAt ℝ (v.budget+1:ℕ) (v.ξ i) p :=
  (v.cd_phase i).contDiffAt.grad le_rfl

lemma bottom_phase (h : i ≠ echo) :
    v.phase i ∘ tx 0 =ᶠ[𝓝 v.x] v.phase direct ∘ tx 0 := by
  cases i
  · exact .rfl
  · exact v.good.contra_eq
  · exact v.good.hold_eq
  · contradiction

lemma bottom_sp (h : i ≠ echo) :
    ∀ᶠ y in 𝓝 v.x, sp (v.ξ i (tx 0 y)) = sp (v.ξ direct (tx 0 y)) := by
  filter_upwards [(v.bottom_phase i h).eventuallyEq_nhds] with y e
  have d (j) := ((v.cd_phase j).differentiable (by paygrade)) (tx 0 y)
  funext k
  exact (pd_tx_right (d i) k).symm.trans (e.pd_eq.trans (pd_tx_right (d _) k))

lemma wall_phase :
    v.phase echo =ᶠ[𝓝[drum.wall] v.q] v.phase direct :=
  v.good.echo_eq.filter_mono (nhdsWithin_mono _ fun _ h => mem_wall.mp h)

lemma wall_ξ :
    ∀ᶠ p in 𝓝[drum.wall] v.q, ∃ c : ℝ, c ≠ 0 ∧
      v.ξ echo p = v.ξ direct p + c • grad depth p :=
  v.good.reflected.filter_mono (nhdsWithin_mono _ fun _ h => mem_wall.mp h)

lemma cd_clock : ContDiff ℝ ∞ (clock i) := by
  unfold clock
  split
  · exact contDiff_depth
  · exact contDiff_pi.mp contDiff_id _

local notation "g" => Symbol.g

def project (p : V 4) :=
  if i = hold then Symbol.stillP else Symbol.nullP (v.m p) (v.ξ i p)

def rescue (p : V 4) :=
  if i = hold then Symbol.stillR (v.m p) (v.ξ i p) else Symbol.nullR (v.m p) (v.ξ i p)

def X (p : V 4) :=
  if i = hold then Symbol.dt else Symbol.nullV (v.m p) (v.ξ i p)

lemma x_eq (k : i ≠ hold) (p : V 4) :
    v.X i p = Eikonal.direction (v.P.metric v.w) (v.phase i) p := by
  rw [X, ite_eq_right k, Symbol.nullV, Symbol.g_symm, Symbol.g, bil, Symbol.dt,
    single_one_dotProduct]; rfl

lemma ray_deriv (t : ℝ) (ht : t ∈ v.times) :
    HasDerivAt v.s.ray (v.X direct (v.s.ray t)) t := by
  rw [x_eq _ _ (by decide)]
  exact v.good.deriv t ht

/-- All geometric tests needed for one voice, on ambient neighborhoods.
Clock speed will be nonzero (for echo by the angle condition). -/
structure Clear (p : V 4) : Prop extends v.Stage p where
  ne : v.ξ i p ≠ 0
  still : i = hold → v.ξ i p 0 = 0
  null : i ≠ hold → g (v.m p) (v.ξ i p) (v.ξ i p) = 0

lemma direct_wave (hp : p ∈ v.core direct) :
    ∀ᶠ y in 𝓝 p, Wav (Symbol.metric (v.m y)) (v.ξ direct y) := by
  obtain ⟨t, k, rfl⟩ := hp
  exact v.good.direct_wave t k

lemma contra_wave : ∀ᶠ y in 𝓝 v.seat, Wav (Symbol.metric (v.m y)) (-v.ξ contra y) :=
  v.good.contra_wave

lemma hold_ne : v.ξ hold v.seat ≠ 0 := by
  have k := (v.direct_wave v.direct_seat).self_of_nhds
  have t := (v.stage v.seat_mem).time
  have b : sp (v.ξ hold v.seat) = sp (v.ξ direct v.seat) :=
    (v.bottom_sp hold (by decide)).self_of_nhds
  intro z
  apply k.sp_ne (Symbol.sliced t)
  rw [← b, z]
  rfl

lemma clear_near (hp : p ∈ v.core i) : ∀ᶠ y in 𝓝 p, v.Clear i y := by
  have t := v.stage_near (v.allowed i hp)
  cases i
  · filter_upwards [t, v.direct_wave hp] with y s k
    exact ⟨s, k.ne, nofun, fun _ => k.null⟩
  · change p = v.seat at hp; subst p
    filter_upwards [t, v.contra_wave] with y s k
    exact ⟨s, neg_ne_zero.mp k.ne, nofun, fun _ => by
      simpa only [Symbol.g, bil_neg_left, bil_neg_right, neg_neg] using k.null⟩
  · change p = v.seat at hp; subst p
    filter_upwards [t, (v.cd_ξ hold _).continuousAt.eventually_ne v.hold_ne,
      v.good.hold_still] with y s k z
    exact ⟨s, k, fun _ => z, fun e => (e rfl).elim⟩
  · change p = v.q at hp; subst p
    filter_upwards [t, v.good.echo_wave] with y s k
    exact ⟨s, k.ne, nofun, fun _ => k.null⟩

lemma clear (hp : p ∈ v.core i) : v.Clear i p := (v.clear_near i hp).self_of_nhds

namespace Clear

variable {v i} (h : v.Clear i p)
include h

lemma temporal (k : i ≠ hold) : v.ξ i p 0 ≠ 0 :=
  Symbol.null_time h.thread (h.null k) h.ne

lemma mode : Symbol.Mode (v.m p) (v.ξ i p) (v.project i p) (v.rescue i p) (v.X i p) := by
  unfold project rescue X
  split
  · exact Symbol.still h.thread (h.still ‹_›) h.ne
  · exact Symbol.traveling h.thread (h.null ‹_›) h.ne

lemma regular :
    ContDiffAt ℝ (v.budget+1:ℕ) (v.project i) p ∧ ContDiffAt ℝ (v.budget+1:ℕ) (v.rescue i) p ∧
      ContDiffAt ℝ (v.budget+1:ℕ) (v.X i) p := by
  have lo := cast_le_infty (v.budget+1)
  have t := h.cd_m.prodMk (v.cd_ξ i p)
  unfold project rescue X
  by_cases e : i = hold
  · simp only [ite_eq_left e]
    have s := ((Symbol.cd_still h.thread (h.still e) h.ne).of_le lo).comp p t
    exact ⟨contDiffAt_const, s, contDiffAt_const⟩
  · simp only [ite_eq_right e]
    obtain ⟨f, r, k⟩ := Symbol.cd_traveling h.thread (h.null e) h.ne
    have hs := And.intro ((f.of_le lo).comp p t) (And.intro ((r.of_le lo).comp p t) ((k.of_le lo).comp p t))
    exact hs

lemma proj_proj (a : State) :
    v.project i p (v.project i p a) = v.project i p a :=
  DFunLike.congr_fun h.mode.idem a

lemma np (a : State) : v.N i p (v.project i p a) = 0 :=
  DFunLike.congr_fun h.mode.kernel a

lemma nr (a : State) : v.N i p (v.rescue i p a) = a - v.project i p a :=
  DFunLike.congr_fun h.mode.solve a

lemma projected {a : State} (e : v.N i p a = 0) : v.project i p a = a := by
  have b : v.rescue i p (v.N i p a) = a - v.project i p a :=
    DFunLike.congr_fun h.mode.left a
  rw [e, map_zero] at b
  exact (sub_eq_zero.mp b.symm).symm

lemma raw_kernel {a : State} (e : v.N i p a = 0) :
    Symbol.symbol (v.m p) (v.ξ i p) a = 0 := by
  rw [← h.invert (Symbol.symbol _ _ _)]
  change v.timeOp p (v.N i p a) = _
  rw [e, map_zero]

lemma pure {a : State} (k : i ≠ hold) (e : v.N i p a = 0) : a.tr = 0 := by
  have b : v.ξ i p 0 • a.tr = 0 := congrArg State.tr (h.raw_kernel e)
  exact (smul_eq_zero.mp b).resolve_left (h.temporal k)

end Clear

lemma tr_N (p : V 4) (a : State) : (v.N i p a).tr = v.ξ i p 0 • a.tr := by
  rw [N, sym, Symbol.N_eq]
  rfl

lemma echo_angle : 0 < grad depth v.q ⬝ᵥ v.X echo v.q := by
  rw [x_eq _ _ (by decide)]
  exact v.good.echo_angle

lemma clock_speed (hp : p ∈ v.core i) :
    0 < fderiv ℝ (clock i) p (v.X i p) := by
  unfold clock
  split
  · subst i
    change p = v.q at hp
    rw [hp, ← grad_dot]
    exact v.echo_angle
  · rw [show (fun p : V 4 => p 0) = ⇑(ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ) from rfl,
      ContinuousLinearMap.fderiv]
    exact one_pos.trans_eq (v.clear i hp).mode.time.symm

/-! ## Interface algebra -/

lemma seat_in (e : i ≠ echo) : v.seat ∈ v.core i := by
  simpa only [issue, ite_eq_right e] using v.issue_mem i

lemma echo_q : v.q ∈ v.core echo := v.issue_mem echo

lemma at_echo : v.Clear echo v.q := v.clear echo v.echo_q

lemma at_direct : v.Clear direct v.q := v.clear direct v.direct_q

/-- Three outgoing polarizations resolve the bottom data. -/
lemma split :
    ∀ᶠ y in 𝓝 v.x, ∀ a,
      v.project direct (tx 0 y) a + v.project contra (tx 0 y) a + v.project hold (tx 0 y) a = a := by
  have t : Tendsto (tx 0) (𝓝 v.x) (𝓝 v.seat) :=
    (cd_bottom (k := ∞)).continuousAt
  filter_upwards [t.eventually (v.direct_wave v.direct_seat), t.eventually v.contra_wave,
    t.eventually (v.clear_near direct v.direct_seat),
    t.eventually (v.clear_near contra (v.seat_in contra (by decide))),
    v.bottom_sp contra (by decide)] with y d c b k e
  have ne : v.ξ direct (tx 0 y) ≠ v.ξ contra (tx 0 y) := by
    intro z
    have u := c.neg
    rw [← z, Matrix.mulVec_neg, Pi.neg_apply, neg_lt_zero] at u
    exact d.neg.not_ge u.le
  exact DFunLike.congr_fun (Symbol.split b.time (b.null (by decide)) (k.null (by decide)) e.symm ne)

lemma crosses :
    ∀ᶠ p in 𝓝 v.q, g (v.m p) (v.ξ echo p) (drum.conormal p) ≠ 0 := by
  have f := ((contDiff_depth (k := ∞)).contDiffAt.grad (k := (v.budget+1:ℕ))
    (cast_le_infty (v.budget+2))).dotProduct
    v.at_echo.regular.2.2
  filter_upwards [f.continuousAt.eventually_ne v.echo_angle.ne'] with p angle
  rw [Symbol.g_symm]
  intro e
  apply angle
  change _ ⬝ᵥ Symbol.nullV _ _ = 0
  rw [grad_depth_conormal, smul_dotProduct, Symbol.nullV, dotProduct_smul]
  change _ • (_ • g (v.m p) (drum.conormal p) (v.ξ echo p)) = 0
  rw [e, smul_zero, smul_zero]

/-- Prepare a correction for echo initial data: subtracting its
projection cancels the spin boundary gap. The lift is applied to
the odd part, not the entire amplitude. -/
def correction (a : Staff) : Staff := fun p =>
  (0, Symbol.liftSpin (v.m p) (v.ξ echo p) (drum.conormal p) (v.bc a p).spin)

lemma cd_correction {n : ℕ} {a : Staff} (ha : ContDiffAt ℝ n a v.q)
    (k : n ≤ v.budget) : ContDiffAt ℝ n (v.correction a) v.q := by
  have w := v.wallStage v.q_mem v.wall_q
  have x := v.crosses.self_of_nhds
  have l := ((Symbol.cd_lift w.time.det x).of_le (cast_le_infty _)).comp v.q
    (w.cd_m.prodMk ((v.cd_ξ echo v.q).prodMk drum.contDiff_conormal.contDiffAt))
  have s : ContDiffAt ℝ n (v.bc a) v.q :=
    (w.smooth_B.cd.of_le (cast_le_infty _)).clm_apply ha
  exact contDiffAt_const.prodMk ((l.of_le (by paygrade [k])).clm_apply s.snd)

lemma corrects (a : Staff) :
    ∀ᶠ p in 𝓝[drum.wall] v.q,
      (v.B p (v.project echo p (v.correction a p))).spin = (v.bc a p).spin := by
  filter_upwards [v.wallStage_near v.q_mem v.wall_q,
    (v.clear_near echo v.echo_q).filter_mono nhdsWithin_le_nhds,
    v.crosses.filter_mono nhdsWithin_le_nhds] with p w t x
  have o : oddSpin (v.normal p) (v.bc a p).spin = (v.bc a p).spin :=
    DFunLike.congr_fun (Symbol.odd_idem w.aligned.unit) (a p).spin
  have k := Symbol.lift t.time.det w.aligned (t.null (by decide)) x o
  have s : Symbol.symbol (v.m p) (v.ξ echo p) (v.correction a p) = 0 :=
    Prod.ext (show v.ξ echo p 0 • (0:Tr) = 0 from smul_zero _) k.1
  have n : v.N echo p (v.correction a p) = 0 :=
    (congrArg (v.whiten p) s).trans (map_zero _)
  rw [t.projected n]
  exact k.2

lemma wall_time :
    ∀ᶠ p in 𝓝[drum.wall] v.q, v.ξ echo p 0 = v.ξ direct p 0 := by
  filter_upwards [v.wall_ξ] with p h
  obtain ⟨c, _, e⟩ := h
  have d : grad depth p 0 = 0 := by rw [grad_depth]; rfl
  rw [e, Pi.add_apply, Pi.smul_apply, d, smul_zero, add_zero]

/-- A direct polarization cannot be canceled by a reflected one. -/
lemma audible {a b : State} (ha : v.N direct v.q a = 0) (hb : v.N echo v.q b = 0)
    (hz : (a+b).spin = 0) : a = 0 := by
  have A := v.at_direct
  have B := v.at_echo
  refine Prod.ext (A.pure (by decide) ha) ?_
  have k : b.spin = -a.spin := eq_neg_of_add_eq_zero_right hz
  obtain ⟨c, n, e⟩ := v.wall_ξ.self_of_nhdsWithin v.wall_q
  have d : Symbol.spin (v.m v.q) (v.ξ direct v.q) a.spin = 0 :=
    congrArg State.spin (A.raw_kernel ha)
  have f : Symbol.spin (v.m v.q) (v.ξ echo v.q) b.spin = 0 :=
    congrArg State.spin (B.raw_kernel hb)
  rw [k, map_neg, neg_eq_zero, e, map_add, map_smul,
    add_apply, smul_apply, d, zero_add] at f
  have z := (smul_eq_zero.mp f).resolve_left n
  have p := Symbol.spatial_pos A.thread (by rw [grad_depth]; rfl)
    (grad_depth_ne (v.good.depth_zero.trans_lt (pow_pos radius_pos 2)))
  have t := DFunLike.congr_fun (Symbol.spinInv_spin A.time.det p.ne') a.spin
  rw [mul_apply_eq_comp, z, map_zero] at t
  exact t.symm

/-! ## Projected transport -/

abbrev MatrixOp := State →L[ℝ] State

def jetLift : MatrixOp × Frm MatrixOp →L[ℝ] State →L[ℝ] Slot :=
  LinearMap.toContinuousLinearMap
  { toFun := fun x => x.1.prod (ContinuousLinearMap.pi x.2)
    map_add' := by intros; ext1; rfl
    map_smul' := by intros; ext1; rfl }

def port (a : Staff) (p : V 4) := v.project i p (a p)

def lower (p : V 4) : MatrixOp :=
  (v.rule p).comp (jetLift (v.project i p, parts (v.project i) p))

/-- Evolution coefficient within the bundle. -/
def transfer (p : V 4) : MatrixOp :=
  fderiv ℝ (v.project i) p (v.X i p) - (v.project i p).comp (v.lower i p)

namespace Clear

variable {v i} (h : v.Clear i p)
include h

lemma cd_port {n : ℕ} {a : Staff} (ca : ContDiffAt ℝ n a p) (k : n ≤ v.budget) :
    ContDiffAt ℝ n (v.port i a) p :=
  (h.regular.1.of_le (by paygrade [k])).clm_apply ca

lemma cd_lower : ContDiffAt ℝ v.budget (v.lower i) p :=
  h.cd_rule.clm_comp (jetLift.contDiff.contDiffAt.comp p
    ((h.regular.1.of_le (drop _)).prodMk (cd_parts h.regular.1)))

lemma cd_transfer : ContDiffAt ℝ v.budget (v.transfer i) p :=
  ((h.regular.1.fderiv_right le_rfl).clm_apply (h.regular.2.2.of_le (drop _))).sub
    ((h.regular.1.of_le (drop _)).clm_comp h.cd_lower)

lemma diff_project : DifferentiableAt ℝ (v.project i) p :=
  h.regular.1.differentiableAt (by paygrade)

lemma row (a : State) (j : Fin 4) :
    v.project i p (v.sym p (Pi.single j 1) (v.project i p a)) =
      v.project i p (v.X i p j • a) := by
  rw [map_smul]
  have k := DFunLike.congr_fun (h.mode.group (Pi.single j 1)) a
  rw [single_one_dotProduct] at k
  exact k

/-- Projecting both input and output reduces to one directional derivative. -/
lemma transport {a : Staff} (k : DifferentiableAt ℝ a p) :
    v.project i p (v.L (v.port i a) p) =
      v.project i p (v.lower i p (a p) + fderiv ℝ a p (v.X i p)) := by
  have e : jet (v.port i a) p =
      jetLift (v.project i p, parts (v.project i) p) (a p) +
      (0, fun j => v.project i p (pd j a p)) :=
    Prod.ext (add_zero (v.port i a p)).symm
      (funext fun _ => pd_clm_apply h.diff_project k)
  rw [L, e, map_add, h.vertical_rule, map_add, map_add, fderiv_apply_eq_sum_pd, map_sum, map_sum]
  exact congrArg₂ _ rfl (Finset.sum_congr rfl fun _ _ => h.row ..)

end Clear

lemma L_congr {a b : Staff} (e : a =ᶠ[𝓝 p] b) : v.L a p = v.L b p :=
  congrArg (v.rule p) (Prod.ext e.eq_of_nhds (funext fun _ => e.pd_eq))

/-- Thus the leading polarization satisfies linear transport. -/
lemma parallel {a : Staff} (hp : p ∈ v.core i) (k : DifferentiableAt ℝ a p)
    (n : ∀ᶠ y in 𝓝 p, v.N i y (a y) = 0)
    (z : v.project i p (v.L a p) = 0) :
    fderiv ℝ a p (v.X i p) = v.transfer i p (a p) := by
  have h := v.clear i hp
  have e : v.port i a =ᶠ[𝓝 p] a :=
    ((v.clear_near i hp).and n).mono fun _ h => h.1.projected h.2
  rw [← v.L_congr e, h.transport k, map_add] at z
  have r := eq_neg_of_add_eq_zero_right z
  have f := e.fderiv_eq (𝕜 := ℝ)
  unfold port at f
  rw [fderiv_clm_apply h.diff_project k] at f
  rw [← f, add_apply, ContinuousLinearMap.comp_apply, r,
    transfer, sub_apply, ContinuousLinearMap.comp_apply, add_comm, sub_eq_add_neg]
  rfl

end Venue

/-! ## A transport solve with a local clock -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ}

/-- Extend a map near a compact set, compactly. -/
lemma extend [FiniteDimensional ℝ E] {K : Set E} (h : IsCompact K) {f : E → F}
    (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) :
    ∃ f', ContDiff ℝ n f' ∧ HasCompactSupport f' ∧ ∀ x ∈ K, f' =ᶠ[𝓝 x] f := by
  have sub : K ⊆ interior {x | ContDiffAt ℝ n f x} :=
    fun x k => mem_interior_iff_mem_nhds.mpr ((hf x k).eventually (by paygrade))
  obtain ⟨L, b, c, d⟩ := exists_compact_between h isOpen_interior sub
  obtain ⟨a, sa, ca, r⟩ := (isOpen_interior (s := L)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨e, t, k⟩ := h.exists_forall_le' ca.continuous.continuousOn fun _ x =>
    lt_of_le_of_ne (r ⟨_, rfl⟩).1 (Ne.symm (Function.mem_support.mp ((sa.symm ▸ c) x)))
  let χ := fun x => Real.smoothTransition (a x / (e/2))
  let W := fun x => χ x • f x
  have cd : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (ca.div_const _)
  have z (x) (hx : x ∉ L) : W x = 0 := by
    have : a x = 0 := by
      by_contra n; exact hx (interior_subset (sa ▸ n))
    simp [W, χ, this]
  refine ⟨W, contDiff_iff_contDiffAt.mpr (fun x => ?_), .of_support_subset_isCompact b
    (fun x n => by_contra fun hx => n (z x hx)), fun x hx => ?_⟩
  · by_cases hx : x ∈ L
    · exact (cd.of_le (cast_le_infty _)).contDiffAt.smul (interior_subset (d hx))
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((b.isClosed.isOpen_compl.eventually_mem hx).mono z)
  · filter_upwards [ca.continuous.continuousAt.eventually
      (lt_mem_nhds ((half_lt_self t).trans_le (k x hx)))] with y hy
    have : χ y = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (half_pos t)).mpr (le_of_lt hy))
    simp only [W, this, one_smul]

variable [CompleteSpace E] [CompleteSpace F]

private lemma rides (pos : 0 < n) {V : ℝ × E → E} (c : ContDiff ℝ n V) {y : ℝ → E}
    (d : ∀ t, HasDerivAt y (V (t, y t)) t) (s t : ℝ) :
    (odeC V).flowMap (s, y s, t) = y t ∧
    ContDiffAt ℝ n (odeC V).flowMap (s, y s, t) := by
  have k : (odeC V).Sol y univ :=
    fun t _ => ⟨show ContDiffAt ℝ 1 V (t, y t) from c.contDiffAt.of_le (by paygrade [pos]), (d _).hasDerivWithinAt⟩
  have h := odeC_good V
  exact ⟨h.eq_of_sol isPreconnected_univ k trivial trivial,
    h.contDiffAt_flowMap (h.lives_of_sol isPreconnected_univ k trivial trivial)
      (by paygrade [pos]) (by paygrade [pos]) (fun _ _ => c.contDiffAt)⟩

/-- A transport solution on the product with an extra time. -/
lemma mixed (pos : 0 < n) {X : E → E} {A : E → F →L[ℝ] F} {b e : E → F}
    (Y : ContDiff ℝ n X) (k : HasCompactSupport X)
    (c : ContDiff ℝ n A) (d : ContDiff ℝ n b) (a : ContDiff ℝ n e) :
    ∃ u : ℝ × E → F, ContDiff ℝ n u ∧ (∀ x, u (0, x) = e x) ∧
      ∀ t x, fderiv ℝ u (t, x) (1, X x) = A x (u (t, x)) + b x := by
  let base := fun z : ℝ × E => X z.2
  let field := fun z : ℝ × E × F => (X z.2.1, A z.2.1 z.2.2 + b z.2.1)
  have cb : ContDiff ℝ n base := Y.comp contDiff_snd
  have cf : ContDiff ℝ n field := by unfold field; fun_prop
  let foot := (odeC base).flowMap ∘ fun p : ℝ × E => (p.1, p.2, 0)
  let u := fun p : ℝ × E =>
    ((odeC field).flowMap (0, (foot p, e (foot p)), p.1)).2
  have main (t : ℝ) (x : E) :
      ContDiffAt ℝ n u (t, x) ∧ fderiv ℝ u (t, x) (1, X x) = A x (u (t, x)) + b x := by
    obtain ⟨C, h⟩ := Y.lipschitzWith_of_hasCompactSupport k (by paygrade [pos])
    obtain ⟨y, r, rfl⟩ := ode_solvable isPreconnected_univ cb.continuous.continuousOn
      (continuousOn_const (c := C)) (fun _ _ => h) (mem_univ t) x
    have dy (s) : HasDerivAt y (X (y s)) s :=
      (r s trivial).2.hasDerivAt univ_mem
    have cy : Continuous y := continuous_iff_continuousAt.mpr fun s => (dy s).continuousAt
    obtain ⟨w, l, dw⟩ := exists_linear_ode isPreconnected_univ
      (c.continuous.comp cy).continuousOn (d.continuous.comp cy).continuousOn
      (mem_univ 0) (e (y 0))
    have w' (s) : HasDerivAt w (A (y s) (w s) + b (y s)) s :=
      (dw s trivial).hasDerivAt univ_mem
    have bot := fun s => rides pos cb dy s 0
    have top := rides pos cf (y := fun s => (y s, w s)) (fun s => (dy s).prodMk (w' s)) 0
    have ey (s) : foot (s, y s) = y 0 := (bot s).1
    have ew (s) : u (s, y s) = w s := by
      unfold u; rw [ey, ← l, (top s).1]
    have cu : ContDiffAt ℝ n u (t, y t) := by
      have ck : ContDiffAt ℝ n foot (t, y t) :=
        (bot t).2.comp (t, y t) (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
      have j := ck.prodMk (a.contDiffAt.fun_comp _ ck)
      exact (ContDiffAt.comp _ (g := (odeC field).flowMap) (by rw [ey, ← l]; exact (top t).2)
        ((contDiffAt_const (c := 0)).prodMk (j.prodMk contDiffAt_fst))).snd
    refine ⟨cu, ?_⟩
    rw [ew]
    have k := (cu.differentiableAt (by paygrade [pos])).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (dy t))
    exact k.unique ((w' t).congr_of_eventuallyEq (.of_forall ew))
  refine ⟨u, contDiff_iff_contDiffAt.mpr (fun p => (main p.1 p.2).1), fun x => ?_,
    fun t x => (main t x).2⟩
  simp [u, foot, Evolution.flowMap, Evolution.flow_self]

omit [CompleteSpace E] in
/-- Normalize with a clock near K, extend, then restrict the
product-space solution to the graph of the clock. -/
lemma clockSolve [FiniteDimensional ℝ E] {K : Set E} (h : IsCompact K)
    {T : E → ℝ} (c : ContDiff ℝ ∞ T)
    {X : E → E} {A : E → F →L[ℝ] F} {b e : E → F} {q : E}
    (pos : 0 < n) (speed : ∀ x ∈ K, 0 < fderiv ℝ T x (X x))
    (hx : ∀ x ∈ K, ContDiffAt ℝ n X x)
    (ha : ∀ x ∈ K, ContDiffAt ℝ n A x)
    (hb : ∀ x ∈ K, ContDiffAt ℝ n b x)
    (he : ContDiffAt ℝ n e q) :
    ∃ u : E → F, ContDiff ℝ n u ∧
      (∀ᶠ y in 𝓝 q, T y = 0 → u y = e y) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, fderiv ℝ u y (X y) = A y (u y) + b y := by
  let rate := fun y => fderiv ℝ T y (X y)
  have rate' (x) (k : x ∈ K) : ContDiffAt ℝ n rate x :=
    (c.contDiffAt.fderiv_right (by paygrade)).clm_apply (hx x k)
  have nz (x) (k : x ∈ K) := (rate' x k).continuousAt.eventually_ne (speed x k).ne'
  have ok (x) (k : x ∈ K) := (rate' x k).inv (speed x k).ne'
  obtain ⟨X', dx, cp, x_eq⟩ := extend h fun x k => (ok x k).smul (hx x k)
  obtain ⟨A', da, _, a_eq⟩ := extend h fun x k => (ok x k).smul (ha x k)
  obtain ⟨b', db, _, b_eq⟩ := extend h fun x k => (ok x k).smul (hb x k)
  obtain ⟨e', de, _, e_eq⟩ := extend (isCompact_singleton (x := q))
    (f := e) (n := n) (by simpa)
  obtain ⟨u, d, ic, r⟩ := mixed pos dx cp da db de
  refine ⟨_, d.comp ((c.of_le (cast_le_infty _)).prodMk contDiff_id), ?_, ?_⟩
  · filter_upwards [e_eq q rfl] with y k hy
    simp only [Function.comp_apply, id_eq, hy, ic, k]
  intro x k
  filter_upwards [x_eq x k, a_eq x k, b_eq x k, nz x k] with y Xy Ay by' e0
  have xi : rate y • ((1:ℝ), X' y) = (rate y, X y) :=
    Prod.ext (mul_one _) (by rw [Xy]; exact smul_inv_smul₀ e0 _)
  rw [(((d.differentiable (by paygrade [pos])) _).hasFDerivAt.comp y
    (((c.differentiable (by decide)) y).hasFDerivAt.prodMk (hasFDerivAt_id y))).fderiv]
  change fderiv ℝ u (T y, y) (rate y, X y) = A y (u (T y, y)) + b y
  rw [← xi, map_smul, r, Ay, by']
  change _ • (((rate y)⁻¹ • A y) (u (T y, y)) + (rate y)⁻¹ • b y) = _
  rw [smul_apply, ← smul_add, smul_inv_smul₀ e0]

end

/-! ## Constructing formal amplitudes -/

abbrev Chord := Voice → Staff

def wall (a : Chord) := a .direct + a .echo
def castOff (a : Chord) := a .direct + a .contra + a .hold

namespace Venue

open Voice

variable (v : Venue) (i : Voice) {n : ℕ}

/-- Polarized transport solved, so this order can be passed on. -/
structure Calm (n : ℕ) (a : Staff) : Prop where
  cd : ContDiff ℝ (n+1:ℕ) a
  quiet : ∀ p ∈ v.core i, ∀ᶠ y in 𝓝 p, v.project i y (v.L a y) = 0

/-- Amplitude equation, one step. -/
def Next (a b : Staff) : Prop :=
  ∀ p ∈ v.core i, ∀ᶠ y in 𝓝 p, v.L a y + v.N i y (b y) = 0

def particular (a : Staff) (p : V 4) := v.rescue i p (-v.L a p)

lemma calm_zero : v.Calm i n 0 :=
  ⟨contDiff_const, fun _ _ => .of_forall fun _ => by rw [L_zero, map_zero]⟩

lemma particular_zero : v.particular i 0 = 0 := by
  funext p; simp only [particular, L_zero, neg_zero, map_zero, Pi.zero_apply]

variable {v i} {p : V 4} {a : Staff}

lemma Calm.reg (h : v.Calm i (n+2) a) (k : n+2 ≤ v.budget)
    (hp : p ∈ v.core i) :
    ContDiffAt ℝ (n+2:ℕ) (v.particular i a) p := by
  have r := v.clear i hp
  exact (r.regular.2.1.of_le (by paygrade [k])).clm_apply (r.cd_L h.cd.contDiffAt k).neg

lemma Calm.step (h : v.Calm i (n+2) a) (k : n+2 ≤ v.budget) {e : Staff}
    (he : ContDiffAt ℝ (n+1:ℕ) e (v.issue i)) :
    ∃ b, v.Calm i n b ∧ v.Next i a b ∧
      ∀ᶠ y in 𝓝 (v.issue i), clock i y = 0 →
        b y = v.particular i a y + v.project i y (e y) := by
  let c := v.particular i a
  have lo : n+1 ≤ v.budget := Nat.le_of_succ_le k
  obtain ⟨u, d, ic, eq⟩ := clockSolve (v.compact i) (cd_clock i) (X := v.X i)
    (A := fun p => -v.lower i p) (b := fun p => -v.L c p)
    (Nat.zero_lt_succ n) (fun _ => v.clock_speed i)
    (fun _ hp => (v.clear i hp).regular.2.2.of_le (by paygrade [lo]))
    (fun _ hp => (v.clear i hp).cd_lower.neg.of_le (by exact_mod_cast lo))
    (fun _ hp => ((v.clear i hp).cd_L (h.reg k hp) lo).neg) he
  obtain ⟨b, t, _, e'⟩ := extend (v.compact i) (f := c + v.port i u) fun _ hp =>
    ((h.reg k hp).of_le (drop (n+1))).add ((v.clear i hp).cd_port d.contDiffAt lo)
  have nz : (↑(n+1:ℕ):ℕ∞ω) ≠ 0 := by paygrade
  refine ⟨b, ⟨t, ?_⟩, ?_, ?_⟩
  · intro p hp
    filter_upwards [v.clear_near i hp,
      ((h.reg k hp).of_le (drop (n+1))).eventually (by paygrade), (e' p hp).eventuallyEq_nhds, eq p hp]
      with y k s l m
    rw [neg_apply] at m
    rw [v.L_congr l, v.L_add (s.differentiableAt nz)
      ((k.cd_port d.contDiffAt lo).differentiableAt nz), map_add,
      k.transport (d.differentiable nz y), m, ← add_assoc, add_neg_cancel, zero_add,
      map_neg, add_neg_cancel]
  · intro p hp
    filter_upwards [v.clear_near i hp, h.quiet p hp, e' p hp] with y k l m
    rw [m, Pi.add_apply, map_add, port, k.np, add_zero]
    unfold c particular
    rw [k.nr, map_neg,
      l, neg_zero, sub_zero, add_neg_cancel]
  · filter_upwards [ic, e' _ (v.issue_mem i)] with y k l z
    rw [l, Pi.add_apply, port, k z]

variable (v)

def Silent (a : Staff) := ∀ᶠ y in 𝓝[drum.wall] v.q, v.bc a y = 0

structure Ready (n : ℕ) (a : Chord) : Prop where
  calm (i : Voice) : v.Calm i n (a i)
  silent : v.Silent (wall a)

lemma ready_zero : v.Ready n 0 where
  calm i := v.calm_zero i
  silent := .of_forall fun y => by
    change v.B y (0 + 0) = 0
    rw [add_zero, map_zero]

structure Sends (n : ℕ) (a : Chord) (z : V 3 → State) (b : Chord) : Prop where
  ready : v.Ready n b
  next (i : Voice) : v.Next i (a i) (b i)
  bottom : castOff b ∘ tx 0 =ᶠ[𝓝 v.x] z
  start : a = 0 → b direct v.seat = v.project direct v.seat (z v.x)

namespace Ready

variable {v} {a b : Chord} (h : v.Ready (n+2) a)
include h

lemma mute (k : ∀ i, v.Next i (a i) (b i))
    (l : ∀ᶠ y in 𝓝[drum.wall] v.q, (v.bc (wall b) y).spin = 0) :
    v.Silent (wall b) := by
  filter_upwards [v.wallStage_near v.q_mem v.wall_q,
    (v.clear_near direct v.direct_q).filter_mono nhdsWithin_le_nhds,
    (k direct _ v.direct_q).filter_mono nhdsWithin_le_nhds,
    (k echo _ v.echo_q).filter_mono nhdsWithin_le_nhds, l,
    eventually_eventually_nhdsWithin.mpr h.silent, v.wall_time]
    with y w t d e s hb time
  refine Prod.ext ?_ s
  have g (i) := ((h.calm i).cd.differentiable (by paygrade)) y
  have next : v.L (wall a) y + (v.N direct y (b direct y) + v.N echo y (b echo y)) = 0 := by
    rw [wall, v.L_add (g _) (g _), add_add_add_comm, d, e, add_zero]
  have wt : (v.L (wall a) y).tr + v.ξ direct y 0 • ((wall b) y).tr = 0 := by
    change _ + _ • ((b direct y).tr + (b echo y).tr) = _
    rw [smul_add, ← v.tr_N, ← time, ← v.tr_N]
    exact congrArg State.tr next
  have z := congrArg (tangTrL drum (sp y)) wt
  have yz : tangTrL drum (sp y) (v.L (wall a) y).tr = 0 :=
    w.tang ((g _).add (g _)) hb
  rw [map_add, map_zero, yz, map_smul, zero_add] at z
  exact (smul_eq_zero.mp z).resolve_left (t.temporal (by decide))

lemma sends (k : n+2 ≤ v.budget) {z : V 3 → State} (cz : ContDiff ℝ (n+1:ℕ) z) :
    ∃ b, v.Sends n a z b := by
  have lo := Nat.le_of_succ_le k
  let c := fun i => v.particular i (a i)
  -- Data for three bottom voices.
  let entry := z ∘ sp - castOff c
  have ce : ContDiffAt ℝ (n+1:ℕ) entry v.seat :=
    (cz.contDiffAt.comp _ contDiffAt_id.sp).sub
      ((((h.calm direct).reg k v.direct_seat).add
        ((h.calm contra).reg k (v.seat_in _ (by decide)))).add
        ((h.calm hold).reg k (v.seat_in _ (by decide))) |>.of_le (drop _))
  have step {i} (ne : i ≠ echo) :
      ∃ r, v.Calm i n r ∧ v.Next i (a i) r ∧ ∀ᶠ y in 𝓝 v.x,
        r (tx 0 y) = c i (tx 0 y) + v.project i (tx 0 y) (entry (tx 0 y)) := by
    obtain ⟨r, k, m, s⟩ := (h.calm i).step k (e := entry) (by simpa [issue, ne])
    rw [issue, ite_eq_right ne] at s
    exact ⟨r, k, m, ((cd_bottom (k := ∞)).continuousAt.eventually s).mono
      fun _ k => k (by rw [clock, ite_eq_right ne]; rfl)⟩
  obtain ⟨r, cr, nr, sr⟩ := step (i := direct) (by decide)
  obtain ⟨s, cs, ns, ss⟩ := step (i := contra) (by decide)
  obtain ⟨t, ct, nt, st⟩ := step (i := hold) (by decide)
  -- Repair boundary spin with the echo freedom.
  let both := r + c echo
  have sm : ContDiffAt ℝ (n+1:ℕ) both v.q :=
    cr.cd.contDiffAt.add (((h.calm echo).reg k v.echo_q).of_le (drop _))
  obtain ⟨u, cu, nu, su⟩ := (h.calm echo).step k (v.cd_correction sm lo).neg
  let b : Chord
    | direct => r
    | contra => s
    | hold => t
    | echo => u
  have steps (i) : v.Next i (a i) (b i) := by cases i <;> assumption
  refine ⟨b, ⟨?_, h.mute steps ?_⟩, steps, ?_, ?_⟩
  · intro i; cases i <;> assumption
  · filter_upwards [su.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      v.corrects both] with y k w z
    change (v.B y (r y + u y)).spin = 0
    rw [k (mem_wall.mp w), map_neg, ← add_assoc, map_add, map_neg]
    exact add_neg_eq_zero.mpr z.symm
  · filter_upwards [sr, ss, st, v.split] with y i j k g
    change r _ + s _ + t _ = _
    rw [i, j, k, add_add_add_comm (c direct _), add_add_add_comm _ _ (c hold _), g]
    exact add_sub_cancel _ _
  · intro hz
    have zc (i) : c i v.seat = 0 := by unfold c; rw [hz, Pi.zero_apply, particular_zero]; rfl
    have e : entry v.seat = z v.x := by
      change z v.x - (c direct _ + c contra _ + c hold _) = _
      rw [zc, zc, zc, add_zero, add_zero, sub_zero]
    change r v.seat = _
    have j := sr.self_of_nhds
    unfold seat at zc e ⊢
    rw [j, zc, e, zero_add]

end Ready

lemma Ready.of_le {v : Venue} {a : Chord} (h : v.Ready n a) {l : ℕ} (k : l ≤ n) :
    v.Ready l a :=
  ⟨fun i => ⟨(h.calm i).cd.of_le (by paygrade [k]), (h.calm i).quiet⟩, h.silent⟩

/-- One script realized through the required order. -/
structure Tune (z : Script) (a : ℕ → Chord) : Prop where
  ready (n : ℕ) : v.Ready v.grade (a n)
  leading (i : Voice) : ∀ p ∈ v.core i, ∀ᶠ y in 𝓝 p, v.N i y (a 0 i y) = 0
  next (n : ℕ) (hi : n ≤ v.grade) (i : Voice) : v.Next i (a n i) (a (n+1) i)
  bottom (n : ℕ) (hi : n ≤ v.grade) : castOff (a n) ∘ tx 0 =ᶠ[𝓝 v.x] z n
  start : a 0 direct v.seat = v.project direct v.seat (z 0 v.x)

lemma tune {z : Script} (hz : ∀ n, ContDiff ℝ (volume v.grade) (z n)) :
    ∃ a, v.Tune z a := by
  let fee (n : ℕ) := v.grade + 2 * (v.grade + 2 - n)
  let D (n) := {b // v.Ready (fee n) b}
  have step (n) (b : D n) :
      ∃ c : D (n+1), n ≤ v.grade + 1 → v.Sends (fee (n+1)) b.val (z n) c.val := by
    by_cases h : n ≤ v.grade + 1
    · obtain ⟨c, t⟩ := (b.property.of_le (l := fee (n+1) + 2) (by unfold fee; omega)).sends
        (by unfold fee budget; omega) ((hz n).of_le (by unfold fee; paygrade))
      exact ⟨⟨c, t.ready⟩, fun _ => t⟩
    · exact ⟨⟨0, v.ready_zero⟩, fun k => (h k).elim⟩
  choose f h using step
  let g := Nat.rec (motive := D) ⟨0, v.ready_zero⟩ f
  have k (n) : _ → v.Sends (fee (n+1)) (g n).val (z n) (g (n+1)).val := h n (g n)
  have k0 := k 0 (Nat.zero_le _)
  refine ⟨fun n => (g (n+1)).val, fun n => (g (n+1)).property.of_le (Nat.le_add_right _ _),
    ?_, fun n hi => (k (n+1) (Nat.succ_le_succ hi)).next,
    fun n hi => (k n (Nat.le_succ_of_le hi)).bottom, k0.start rfl⟩
  intro i p hp
  have l : v.Next i 0 _ := k0.next i
  filter_upwards [l p hp] with y e
  rwa [L_zero, zero_add] at e

def heard (a : ℕ → Chord) := (wall (a 0) v.q).spin

def connect (t : ℝ) := v.transfer direct (v.s.ray t)

lemma clear_ray (t : ℝ) (ht : t ∈ v.times) : v.Clear direct (v.s.ray t) :=
  v.clear direct ⟨_, ht, rfl⟩

lemma cont_connect : ContinuousOn v.connect v.times :=
  fun t ht => ((v.clear_ray _ ht).cd_transfer.continuousAt.comp
    (v.ray_deriv t ht).continuousAt).continuousWithinAt

lemma Tune.deriv {v : Venue} {z : Script} {a : ℕ → Chord}
    (h : v.Tune z a) (t : ℝ) (ht : t ∈ v.times) :
    HasDerivAt (a 0 direct ∘ v.s.ray) (v.connect t (a 0 direct (v.s.ray t))) t := by
  have c := (h.ready 0).calm direct
  have k := c.cd.differentiable (by paygrade) (v.s.ray t)
  have r : v.s.ray t ∈ v.core direct := ⟨_, ht, rfl⟩
  rw [connect, ← v.parallel direct r k (h.leading direct _ r) (c.quiet _ r).self_of_nhds]
  exact k.hasFDerivAt.comp_hasDerivAt _ (v.ray_deriv _ ht)

theorem independent {z : Part → Script}
    (hz : Launch (volume v.grade) v.x (v.m v.seat) (v.ξ direct v.seat) z)
    {a : Part → ℕ → Chord} (ha : ∀ j, v.Tune (z j) (a j)) :
    LinearIndependent ℝ (fun j => v.heard (a j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c zero
  let W := fun i p => ∑ j, c j • a j 0 i p
  have bot :
      v.project direct v.seat (∑ j, c j • z j 0 v.x) = W direct v.seat := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, (ha j).start]
  have ker (i) (p : v.q ∈ v.core i) : v.N i v.q (W i v.q) = 0 := by
    unfold W; rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_smul, ((ha j).leading i _ p).self_of_nhds, smul_zero]
  have wq : W direct v.q = 0 := by
    refine v.audible (ker _ v.direct_q) (ker _ v.echo_q) ?_
    change Symbol.projSpin ((∑ _, _) + ∑ _, _) = 0
    rw [← Finset.sum_add_distrib, map_sum]
    simp_rw [← smul_add, map_smul]
    exact zero
  have ode (t) (ht : t ∈ v.times) :
      HasDerivAt (W direct ∘ v.s.ray) (v.connect t (W direct (v.s.ray t))) t := by
    unfold W; rw [map_sum]
    simp_rw [map_smul]
    have r (j : Part) := ((ha j).deriv _ ht).const_smul (c j)
    exact HasDerivAt.fun_sum fun j _ => r j
  have agrees : EqOn (W direct ∘ v.s.ray) (fun _ => 0) v.times :=
    unique_homogeneous_ode isPreconnected_Icc v.cont_connect
      (fun t k => (ode t k).hasDerivWithinAt)
      (fun t _ => by rw [map_zero]; exact hasDerivWithinAt_const ..)
      v.end_time (by rw [Function.comp_apply, v.good.finish, wq])
  have init := agrees v.start_time
  rw [Function.comp_apply, v.good.start] at init
  let r := v.rescue direct v.seat (∑ j, c j • z j 0 v.x)
  have h := v.clear direct v.direct_seat
  have reach : v.N direct v.seat r = ∑ j, c j • z j 0 v.x := by
    unfold r; rw [h.nr, bot, show W direct v.seat = 0 from init, sub_zero]
  apply hz.independent c r
  rw [raySymbol, raySymbol, Symbol.principal_rank, Symbol.principal_rank, ← reach]
  exact h.invert _

end Venue

/-! ## Rendering the packets -/

namespace Venue

open Voice

section

variable {n d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : V n} {A : V n → E →L[ℝ] F} {u : Step → V n → E}

lemma fiber (c : ContDiffAt ℝ d A x) : FiberLinearAt d (fun p => ⇑(A p)) x :=
  ⟨fun e => (c.comp (x, e) contDiffAt_fst).clm_apply contDiffAt_snd,
    .of_forall fun p => (A p).isLinear⟩

lemma muted (c : ContDiffAt ℝ d A x) (h : Faint d pulseFilter u x) :
    Faint d pulseFilter (fun t p => A p (u t p)) x :=
  h.post ((fiber c).cd _) (.of_forall fun _ => map_zero _)

lemma samePhase [PaintAPI] {φ ψ : V n → ℝ} {r : ℕ} {b}
    (h : PaintAt d r φ b u x) (e : φ =ᶠ[𝓝 x] ψ) :
    PaintAt d r ψ b u x :=
  h.congr e.symm (fun _ => .rfl) (by rw [sub_self]; exact .zero)

end

lemma rises_jet {ι : Type} {l : Filter ι} {u : ι → Staff} {w : Staff} {d : ℕ} {p}
    (h : Rises (d+1) l u w p) :
    Rises d l (jet ∘ u) (jet w) p :=
  (h.of_le (Nat.le_succ _)).prodMk
    (h.fderiv.post (f := fun D i => D (Pi.single i 1)) (contDiffAt_pi.mpr fun _ =>
      contDiffAt_id.clm_apply contDiffAt_const))

lemma faint_jet {u : Step → Staff} {d : ℕ} {p} (h : Faint (d+1) pulseFilter u p) :
    Faint d pulseFilter (jet ∘ u) p := by
  have k := rises_jet h.rises
  rw [show jet 0 = 0 from funext fun _ => jet_zero] at k
  exact k

variable (v : Venue) (a : ℕ → Chord) (r : ℕ) (i : Voice)

def takeVoice : Step → Staff := render r (v.phase i) (fun j => a j i)

/-- Sum of four voices. -/
def packet : Step → Staff :=
  v.takeVoice a r direct + v.takeVoice a r contra + v.takeVoice a r hold + v.takeVoice a r echo

def playL (h : Step → Staff) (p : V 4) : Prop :=
  (∀ i, ContDiff ℝ (v.grade+1:ℕ) (h i)) ∧
    Faint v.grade pulseFilter (v.L ∘ h) p

lemma diff {b : Staff} (c : ContDiff ℝ (v.grade+1:ℕ) b) :
    Differentiable ℝ b :=
  c.differentiable (by paygrade)

variable {v} {p : V 4}

namespace playL

variable {h k : Step → Staff} (hh : v.playL h p)
include hh

lemma add (hk : v.playL k p) : v.playL (h+k) p :=
  ⟨fun t => (hh.1 t).add (hk.1 t), (hh.2.add hk.2).congr
    (.of_forall fun _ => (v.L_add (v.diff (hh.1 _) _) (v.diff (hk.1 _) _)).symm)⟩

lemma linear (hp : p ∈ v.K) :
    Faint v.grade pulseFilter (fun t x => v.linear x (jet (h t) x)) p :=
  (muted ((v.stage hp).cd_timeOp.of_le (by paygrade)) hh.2).congr
    ((tendsto_snd.eventually (v.stage_near hp)).mono fun _ k => (k.linear_eq _).symm)

lemma plays (hp : p ∈ v.K) : Plays v.grade v.P.resid v.w h p := by
  intro ι l t u tt hu
  have fl := faint_linearize (l := pulseFilter) tt (Rises.id.prodMk (rises_jet hu))
    (u := fun i x => (0, jet (h i) x))
    (.of_forall fun _ => contDiffAt_const.prodMk (cd_jet (hh.1 _).contDiffAt))
    ((v.stage hp).cd_eqn.of_le (by paygrade))
  refine (fl.add ((hh.linear hp).reindex outer_tendsto)).congr ?_
  have ok := (inner_tendsto (k := l) (l := pulseFilter)).prodMap (tendsto_id (x := 𝓝 p))
  filter_upwards [ok.eventually (hu.atPoint.eventually_contDiffAt le_rfl (by paygrade))]
    with ⟨⟨i, j⟩, x⟩ d
  have du : DifferentiableAt ℝ (u j) x := d.differentiableAt (by paygrade)
  have s := jet_add du ((v.diff (hh.1 i) x).const_smul (t j))
  rw [jet_smul] at s
  simp only [Function.comp_apply, id_eq, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Venue.linear, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, sub_add_cancel]
  rw [resid, resid, s]

end playL

namespace Tune

variable [PaintAPI] {z : Script} {a} (h : v.Tune z a)
include h

lemma voice :
    (∀ t, ContDiff ℝ (v.grade+1:ℕ) (v.takeVoice a r i t)) ∧
    ∀ p, PaintAt (v.grade+1) r (v.phase i) (fun j => a j i) (v.takeVoice a r i) p :=
  PaintAPI.renders _ ((v.cd_phase i).of_le (by paygrade))
    (fun _ => ((h.ready _).calm i).cd)

lemma away (hp : p ∈ v.K) (k : p ∉ v.core i) :
    Faint (v.grade+1) pulseFilter (v.takeVoice a r i) p :=
  ((h.voice r i).2 p).away (mt (v.phase_zero i hp).mp k)

open Paint

lemma oneL (hp : p ∈ v.K) : v.playL (v.takeVoice a r i) p := by
  refine ⟨(h.voice r i).1, ?_⟩
  have c := (v.stage hp).cd_rule.of_le (m := v.grade) (by paygrade)
  by_cases k : p ∈ v.core i
  · let op : Rule 4 State State := fun y => ⇑(v.rule y)
    have sym (j) : ∀ᶠ y in 𝓝 p,
        topPart op (v.phase i) (a j i) y = v.N i y (a j i y) :=
      (v.stage_near hp).mono fun _ t => t.symbol _ _
    have lead := ((sym 0).and (h.leading i _ k)).mono fun _ e => e.1.trans e.2
    refine (((h.voice r i).2 p).operate (fiber c) lead).faint fun j hj => ?_
    filter_upwards [sym (j+1), h.next j hj i _ k] with y e u
    exact (congrArg (v.L (a j i) y + ·) e).trans u
  · exact muted c (faint_jet (h.away r i hp k))

lemma allL (hp : p ∈ v.K) : v.playL (v.packet a r) p :=
  (((h.oneL r direct hp).add (h.oneL r contra hp)).add
    (h.oneL r hold hp)).add (h.oneL r echo hp)

lemma outside (hp : p ∈ v.K) (no : p ∉ v.core direct) :
    Faint v.grade pulseFilter (v.packet a r) p :=
  have k := fun i => h.away r i hp (fun t => no (v.sub_direct i t))
  ((((k direct).add (k contra)).add (k hold)).add (k echo)).of_le (Nat.le_succ _)

/-- On any parametrized face, a two-voice expansion. -/
lemma face {n : ℕ} {f : V n → V 4} {x : V n}
    (cd : ContDiffAt ℝ v.grade f x)
    (t : Tendsto f (𝓝 x) (𝓝[drum.wall] v.q)) (e : f x = v.q) :
    PaintAt v.grade r (v.phase direct ∘ f) (fun j => wall (a j) ∘ f)
      (fun i => v.packet a r i ∘ f) x := by
  have P (i) := (((h.voice r i).2 (f x)).of_le (Nat.le_succ _)).comp cd
  have echoP := samePhase (P echo) (v.wall_phase.comp_tendsto t)
  refine ((P direct).add echoP).congr .rfl (fun _ => .rfl) ?_
  have k {i} (ne : ¬ (i = direct ∨ i = echo)) :
      Faint v.grade pulseFilter (v.takeVoice a r i) (f x) := by
    rw [e]
    exact (h.away r i v.q_mem (fun h => ne (v.wall_only i h v.wall_q).2)).of_le (Nat.le_succ _)
  refine (((k (i := contra) (by decide)).add (k (i := hold) (by decide))).comp cd).congr
    (.of_forall fun _ => ?_)
  exact (show ∀ d c h e : State, c+h = d+c+h+e-(d+e) by intros; abel) _ _ _ _

lemma boundary (hp : p ∈ v.K) (b : p ∈ drum.wall) :
    Plays v.grade (fun w => v.P.gap drum w ∘ drum.retract) v.w (v.packet a r) p := by
  have e := Drum.retract_eq b
  have t := Drum.tendsto_retract b
  have c := Drum.contDiffAt_retract b (k := v.grade)
  have cb := (v.wallStage hp b).smooth_B.cd.of_le (cast_le_infty v.grade)
  rw [← e] at cb
  have err : Faint v.grade pulseFilter
      (fun i => v.bc (v.packet a r i) ∘ drum.retract) p := by
    by_cases k : p ∈ v.core direct
    · obtain ⟨rfl, _⟩ := v.wall_only direct k b
      refine ((h.face r c t e).post (fiber (cb.comp _ c))).faint fun j _ => ?_
      exact t.eventually (h.ready j).silent
    · refine muted (cb.comp _ c) (Faint.comp (u := v.packet a r) ?_ c)
      rw [e]
      exact h.outside r hp k
  intro ι l s u st _
  refine (err.reindex outer_tendsto).congr ?_
  have nz : ∀ᶠ i in l, s i ≠ 0 := st.eventually self_mem_nhdsWithin
  filter_upwards [(inner_tendsto.comp tendsto_fst).eventually nz] with z hz
  change s z.1.2 ≠ 0 at hz
  rw [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, Function.comp_apply, gap, add_sub_cancel_left,
      inv_smul_smul₀ hz]

/-- Restriction to the initial slice. -/
lemma initial :
    PaintAt v.grade r (v.phase direct ∘ tx 0) (fun j => castOff (a j) ∘ tx 0)
      (fun i => v.packet a r i ∘ tx 0) v.x := by
  have P (i) := (((h.voice r i).2 (tx 0 v.x)).of_le (Nat.le_succ _)).comp cd_bottom
  have Q (i) (ne : i ≠ echo) := samePhase (P i) (v.bottom_phase i ne)
  refine (((P direct).add (Q contra (by decide))).add
    (Q hold (by decide))).congr .rfl (fun _ => .rfl) ?_
  exact (((h.away r echo v.seat_mem v.distinct).comp
    (f := tx 0) (z := v.x) cd_bottom).of_le (Nat.le_succ _)).congr
    (.of_forall fun _ => (add_sub_cancel_left _ _).symm)

lemma start_error (cz : ∀ j, ContDiff ℝ v.grade (z j))
    (y : V 3) (hy : tx 0 y ∈ v.K) :
    Faint v.grade pulseFilter
      (fun i => v.packet a r i ∘ tx 0 - render r (v.phase direct ∘ tx 0) z i) y := by
  have P := (PaintAPI.renders r
    ((v.cd_phase direct).of_le (by paygrade) |>.comp
      (contDiff_iff_contDiffAt.mpr fun _ => cd_bottom (t := 0))) cz).2 y
  by_cases k : tx 0 y ∈ v.core direct
  · obtain ⟨rfl, _⟩ := v.bottom_only direct k
    exact ((h.initial r).sub P).faint fun j hj =>
      (h.bottom j hj).mono fun _ e => sub_eq_zero.mpr e
  · exact ((h.outside r hy k).comp cd_bottom).sub
      (P.away (mt (v.phase_zero direct hy).mp k))

theorem performance (cz : ∀ j, ContDiff ℝ (volume v.grade) (z j)) :
    Performance v.grade v.P v.K v.w v.s v.q z (v.heard a) r (v.packet a r) where
  cd i := ((h.allL r v.q_mem).1 i).of_le (by paygrade)
  pde _ hp := (h.allL r hp).plays hp
  wall _ hp := h.boundary r hp.1 hp.2
  bottom := h.start_error r (fun _ => (cz _).of_le (by paygrade))
  trace f y s e := by
    have t : Tendsto f (𝓝 y) (𝓝[drum.wall] v.q) := by
      rw [← e]
      exact tendsto_nhdsWithin_iff.mpr
        ⟨s.smooth.continuousAt, s.on_wall.mono fun _ d => mem_wall.mpr d⟩
    refine ⟨fun j p => (wall (a j) (f p)).spin, ?_, ?_⟩
    · simp only [e]; rfl
    exact (h.face r (s.smooth.of_le (cast_le_infty _)) t e).post
      (fiber (contDiffAt_const (c := Symbol.projSpin)))

end Tune
end Venue

theorem concert [PaintAPI] : ConcertAPI where
  play m {P K w} scene {s x q} good {z} hz := by
    let v : Venue := ⟨P, K, w, s, x, q, m, scene, good⟩
    choose a h using fun j => v.tune (hz.cd j)
    exact ⟨_, v.independent hz h, fun j r => ⟨_, (h j).performance r (hz.cd j)⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Record.Pulse.concert

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Pulse

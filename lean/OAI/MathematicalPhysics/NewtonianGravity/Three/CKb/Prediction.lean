module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Density
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.NC.Calc
import OAI.MathematicalPhysics.NewtonianGravity.Perturb
import OAI.MathematicalPhysics.NewtonianGravity.NC.Special
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.Estimate
import OAI.MathematicalPhysics.NewtonianGravity.Three.RayCut.Ray

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CKb

open Two Final Filter NC Asymptotics Terminal
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord FastCenter
variable {D : Dim}

variable {α : Type}

section
variable {b : Bench D}

def Trial.lin (t : Trial b) := fderiv ℝ t.G 0

def Trial.step (t : Trial b) (w : PC D.d) := w - t.lin.inverse (t.G w)

theorem Along.iterate {K : D.Env} [b.k.Strong] {l : Filter α} {t : α → Trial b}
    (h : Along K l t) :
    Regular l (fun i => (t i).lin) ∧
    AEst l 0 1 (fun i => (t i).G) 1 ∧
    AEst l 0 1 (fun i => (t i).step) (fun i => (t i).error) := by
  obtain ⟨_, _, e⟩ := h.estimates
  refine e.regN.linearization ?_ h.error_small
  simpa only [Trial.probe_zero, Prod.snd_zero, sub_zero] using restrict_right e.eqn

end

/-! ## From fiberwise to total estimates -/

section
variable {κ E F : Type} (S : Late κ α)

def joint (f : κ → α → E) (a : α) := f (S.proj a) a

theorem joint_eq (f : κ → α → E) (p : κ) :
    f p =ᶠ[S.fiber p] joint S f := by
  filter_upwards [S.proj_ok p] with a e
  rw [joint, e]

theorem together {P : κ → α → Prop}
    (h : ∀ᶠ p in S.outer, ∀ᶠ a in S.fiber p, P p a) :
    ∀ᶠ a in S.l, P (S.proj a) a := by
  refine S.eventually_l.mpr (h.mono fun p hp => ?_)
  filter_upwards [S.proj_ok p, hp] with a e h using e.symm ▸ h

variable [FastBox E]

theorem joint_nc [Coord E] (x : κ → α → E)
    (h : ∀ᶠ p in S.outer, RunsR .nc (S.ctx p) (x p) ∧
      ∀ᶠ a in S.fiber p, ‖x p a‖ ≤ S.L a ^ (1 : ℝ)) :
    Cheap S (joint S x) :=
  let hm := together S (h.mono fun _ e => e.2)
  Cheap.of_nc ⟨_, hm⟩ (h.mono fun _ e => e.1.congr (joint_eq ..))

variable [FastBox F]

theorem joint_est {x : α → E} {d d' m m' : ℝ} (f : κ → α → E → F)
    (hd : d' < d) (hm : m < m')
    (h : ∀ᶠ p in S.outer,
      AEst (S.fiber p) x (fun a => S.L a ^ d) (f p) (fun a => S.L a ^ m)) :
    AEst S.l x (fun a => S.L a ^ d') (joint S f) (fun a => S.L a ^ m') :=
  Late.aEst_of_fiber_pow (h.mono fun p e => e.congr
    ((tendsto_fst_near.eventually (joint_eq S f p)).mono fun _ e => congrFun e.symm _)) hd hm

theorem joint_post [Coord E] [Coord F] {x : κ → α → E}
    (hx : Cheap S (joint S x)) (g : κ → E → F)
    (h : ∀ᶠ p in S.outer, Lands (x p) (S.fiber p) {z | NCAt (g p) z}) :
    Cheap S (joint S fun p a => g p (x p a)) :=
  hx.post_fiber_compact (h.mono fun p hp => hp.congr (joint_eq S x p))

end

/-! ## Cheap values -/

namespace Prediction

/-- Outer parameters: fix ranks through 21000. -/
structure Param (D : Dim) (u : Knobs) where
  late : Knobs
  b : Bench D
  k : b.k = hybrid 21001 u late
  good : b.Good
  strong : b.k.Strong
  K : D.Env
  env : Dim.Bounded b.S.idx K

variable {u : Knobs}

def outer (D : Dim) (u : Knobs) : Filter (Param D u) :=
  comap Param.late hierarchy

theorem Param.early (p : Param D u) : p.b.k.A = u.A := by rw [p.k]; rfl

structure Request (S : Late (Param D u) α) where
  s : α → Setting D
  x : α → Terminal.Args D
  X : α → Rn D.d

variable {S : Late (Param D u) α}

def Request.t (q : Request S) (p : Param D u) (a : α) : Trial p.b :=
  ⟨S.n a, q.s a, q.x a, q.X a⟩

structure DataOk (q : Request S) : Prop where
  outer : S.outer = Prediction.outer D u
  rate : S.rate = 1
  s : Free S q.s
  x : Cheap S q.x
  X : Cheap S q.X

/-- Trial requests in the outer zone, with a choice of test environment on each fiber. -/
structure Ready (q : Request S) : Prop extends DataOk q where
  along : ∀ᶠ p in S.outer, ∃ K, Along K (S.fiber p) (q.t p)

namespace Ready
variable {q : Request S} (h : Ready q)
include h

/-! ### Scales -/

theorem tau : Cheap S (joint S fun p a => p.b.t.τ (S.n a)) := by
  apply joint_nc
  filter_upwards [h.along] with p hp
  obtain ⟨_, hp⟩ := hp
  let := p.strong
  exact ⟨p.good.tau_nc _, by rates hp.L [hp.tau]⟩

theorem mag : Cheap S (joint S fun p a => p.b.mag (S.n a)) := by
  apply joint_nc
  filter_upwards [h.along] with p hp
  obtain ⟨_, hp⟩ := hp
  let := p.strong
  exact ⟨p.good.mag_nc _, by rates hp.L [hp.mag]⟩

theorem chi : Cheap S (joint S fun p a => p.b.k.chi (S.n a)) := by
  apply joint_nc
  filter_upwards [h.along] with p hp
  obtain ⟨_, hp⟩ := hp
  let := p.strong
  refine ⟨?_, by rates hp.L⟩
  change RunsR _ _ (fun a => p.b.k.chi ((S.ctx p).n a))
  apply RunsQ.runsR
  unfold Knobs.chi Knobs.h Knobs.rv grain
  nc

omit h in
theorem safe (x : Param D u → α → ℝ)
    (hx : ∀ᶠ p in S.outer, ∀ᶠ a in S.fiber p, S.L a ^ (-1 : ℝ) ≤ ‖x p a‖) :
    S.Safe (fun a => ‖joint S x a‖) :=
  let hm := together S hx
  ⟨_, hm⟩

theorem delta : Cheap S (joint S fun p a => p.b.delta (S.n a)) := by
  refine (h.tau.pow 3).mul (h.chi.div h.mag (safe (fun p a => p.b.mag (S.n a)) ?_))
  filter_upwards [h.along] with p hp
  obtain ⟨_, hp⟩ := hp
  let := p.strong
  rates hp.L [hp.mag]

theorem tilt : Cheap S (joint S fun p a => p.b.tilt (S.n a)) := by
  have hA : Cheap S (fun _ => 0.019 * u.A) := by nc [show Cheap S (fun _ => u.A) from .ratCast _]
  refine ((Cheap.L.rpow_const hA .L).mul h.chi).congr (.of_forall fun a => ?_)
  dsimp [joint, Kit.tilt]
  rw [(S.proj a).early]
  rfl

/-! ### Evaluating G -/

theorem precision : Tendsto (fun p => p.b.k.hi 21500) S.outer atTop := by
  rw [h.outer]
  exact ((tendsto_knob_hi 21500).comp tendsto_comap).congr
    (fun p => by rw [p.k]; rfl)

theorem low (c : ℝ) (hc : 0 < c) :
    ∀ᶠ p in S.outer, p.b.k.lo 21500 ≤ c * S.rate p := by
  filter_upwards [h.precision.eventually (eventually_ge_atTop c⁻¹)] with p hp
  rw [Knobs.lo_eq_inv, h.rate, Pi.one_apply, mul_one]
  exact (inv_anti₀ (inv_pos.mpr hc) hp).trans_eq (inv_inv _)

variable {w : α → PC D.d}

def Small (S : Late (Param D u) α) (w : α → PC D.d) : Prop :=
  ∀ᶠ a in S.l, ‖w a‖ ≤ S.L a ^ (-0.001 * u.A)

omit h in
theorem Small.fiber (hw : Small S w) :
    ∀ᶠ p in S.outer, ∀ r > 0, ∀ᶠ a in S.fiber p, ‖w a‖ < r :=
  (S.eventually_l.mp hw).mono fun p hp r hr => by
    growth [hp, hr, S.tendsto_L_fiber p, show 0 < u.A by positivity]

omit h in
def fields {b : Bench D} (t : Trial b) (v : PC D.d) :=
  (b.path.z b.toKit t.n t.s (t.port v), t.read v)

theorem path (hw : Cheap S w) (hs : Small S w) :
    Cheap S (joint S fun p a => fields (q.t p a) (w a)) := by
  let K p := Classical.epsilon (fun K => Along K (S.fiber p) (q.t p))
  have along : ∀ᶠ p in S.outer, Along (K p) (S.fiber p) (q.t p) :=
    h.along.mono fun _ hp => Classical.epsilon_spec hp
  have port : Cheap S (joint S fun p a => (q.t p a).port (w a)) :=
    h.x.fst.pair (h.x.snd.fst.pair (hw.fst.pair (h.X.add (h.delta.smul hw.snd))))
  refine cheap_of_predict (along.mono fun p hp => p.good.path.predict hp.env)
    h.low h.precision h.s port ?_
  refine S.eventually_l.mpr ?_
  filter_upwards [along, hs.fiber] with p hp hs
  let := p.strong
  filter_upwards [S.proj_ok p, hp.valid, hs 1 zero_lt_one] with a e hp hs
  unfold joint
  rw [e]
  exact ⟨hp _ hs.le, rfl⟩

theorem angle {F : Type} [FastBox F] [Coord F]
    (hw : Cheap S w) (hs : Small S w) (f : D.Base × D.Base → F)
    (hf : ∀ z : D.Base × D.Base, z.1.2 ≠ 0 → Spinor.dot z.1.2 z.2.2 ≠ 0 → NCAt f z) :
    Cheap S (joint S fun p a => f ((q.t p a).want, ((q.t p a).read (w a)).1)) := by
  have c : Cheap S (joint S fun p a => ((q.t p a).want, ((q.t p a).read (w a)).1)) :=
    ((h.x.snd.snd.snd.yawBase D).clm_apply h.x.snd.fst).pair (h.path hw hs).snd.fst
  refine joint_post S c (fun _ => f) ?_
  filter_upwards [h.along, hs.fiber] with p hp hs
  obtain ⟨_, hp⟩ := hp
  let := p.strong
  obtain ⟨C, hC, hz, r, hr, e⟩ := hp.align_compact
  refine (Lands.of_mem hC ?_).mono (fun z h => hf _ (hz z h).1 (hz z h).2)
  exact (e.and (hs r hr)).mono fun _ h => h.1 _ h.2

theorem G (hw : Cheap S w) (hs : Small S w) :
    Cheap S (joint S fun p a => (q.t p a).G (w a)) := by
  refine ((h.delta.inv (safe (fun p a => p.b.delta (S.n a)) ?_)).smul
    ((h.path hw hs).snd.snd.fst.sub h.x.snd.snd.fst)).pair
    ((h.angle hw hs (Function.uncurry signal) (fun _ hz _ => ncAt_signal hz _)).div
      h.tilt (safe (fun p a => p.b.tilt (S.n a)) ?_))
  all_goals
    filter_upwards [h.along] with p hp
    obtain ⟨_, hp⟩ := hp
    let := p.strong
    rates hp.L [hp.tau, hp.mag]

/-! ### Picard -/

theorem lin : Cheap S (joint S fun p a => (q.t p a).lin) := by
  have e : AEst S.l 0 (fun a => S.L a ^ (-1 : ℝ)) (joint S fun p a => (q.t p a).G)
      (fun a => S.L a ^ (1 : ℝ)) := by
    refine joint_est S _ (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 from zero_lt_one) ?_
    filter_upwards [h.along] with p hp
    obtain ⟨_, hp⟩ := hp
    let := p.strong
    simp only [Real.rpow_zero]
    exact hp.iterate.2.1
  refine Cheap.fderiv .zero e (.rpow _) (.rpow _) (-0.001 * u.A) fun w hw hs => h.G hw ?_
  exact hs.mono fun _ h => (dist_zero_right _).symm.trans_le h

theorem inv : Cheap S (joint S fun p a => (q.t p a).lin.inverse) := by
  have he : ∀ᶠ a in S.l,
      (q.t (S.proj a) a).lin.IsInvertible ∧
      ‖(q.t (S.proj a) a).lin.inverse‖ ≤ S.L a ^ (1 : ℝ) := by
    apply S.eventually_l.mpr
    filter_upwards [h.along] with p hp
    obtain ⟨_, hp⟩ := hp
    let := p.strong
    have reg := hp.iterate.1
    have hb : ∀ᶠ a in S.fiber p, ‖(q.t p a).lin.inverse‖ ≤ S.L a ^ (1 : ℝ) := by
      growth [reg.bound_inv, S.tendsto_L_fiber p]
    filter_upwards [S.proj_ok p, reg.invertible, hb] with a e hi hb
    rw [e]
    exact ⟨hi, hb⟩
  exact h.lin.clm_inverse (he.mono fun _ h => h.1) ⟨_, he.mono fun _ h => h.2⟩

theorem root_info :
    ∀ᶠ a in S.l,
      let t := q.t (S.proj a) a
      ‖t.root‖ ≤ S.L a ^ (-0.004 * u.A) ∧ t.step t.root = t.root := by
  apply S.eventually_l.mpr
  filter_upwards [h.along] with p hp
  obtain ⟨_, hp⟩ := hp
  let := p.strong
  have hb : ∀ᶠ a in S.fiber p, ‖(q.t p a).root‖ ≤ scaleL (q.t p a).n ^ (-0.004 * u.A) := by
    rw [← p.early]
    have h := hp.root_bound
    unfold Trial.error at h
    growth [hp.L, h, show 0 < p.b.k.A by positivity]
  filter_upwards [S.proj_ok p, hb, hp.solve] with a e hb hs
  rw [e]
  exact ⟨hb, by rw [Trial.step, hs, map_zero, sub_zero]⟩

theorem root : Cheap S (joint S fun p a => (q.t p a).root) := by
  have hp : 0 < u.A := by positivity
  have hd : -0.002 * u.A < 0 := by est [hp]
  have e : AEst S.l 0 (fun a => S.L a ^ (-0.002 * u.A))
      (joint S fun p a => (q.t p a).step) (fun a => S.L a ^ (-0.004 * u.A)) := by
    refine joint_est S _ hd (show -0.005 * u.A < _ by est [hp]) ?_
    filter_upwards [h.along] with p hp
    obtain ⟨_, hp⟩ := hp
    let := p.strong
    simp only [Real.rpow_zero, ← p.early]
    exact hp.iterate.2.2
  have hb := h.root_info.mono fun _ h => h.1
  refine Cheap.fixed e.mov (.rpow _) hd (by growth [S.tendsto_L]) ?_
    (h.root_info.mono fun _ h => h.2) .zero ?_
  · unfold joint
    growth [S.tendsto_L, hp, hb]
  intro w hw hs
  exact hw.sub (h.inv.clm_apply (h.G hw (by unfold Small; growth [S.tendsto_L, hp, hs])))

theorem term : Cheap S (joint S fun p a => (q.t p a).term (q.x a)) := by
  have hs : Small S (joint S fun p a => (q.t p a).root) := by
    have hb := h.root_info.mono fun _ h => h.1
    unfold Small joint
    growth [S.tendsto_L, hb, show 0 < u.A by positivity]
  have hx := h.path h.root hs
  have hy := h.angle h.root hs (Function.uncurry orient) fun _ _ h => ncAt_orient h
  have ha : Cheap S (joint S fun p a => (q.t p a).answer) :=
    hx.fst.pair (hy.pair hx.snd.snd.snd)
  refine ha.congr (S.eventually_l.mpr ?_)
  filter_upwards [h.along] with p hp
  obtain ⟨_, hp⟩ := hp
  let := p.strong
  filter_upwards [S.proj_ok p, hp.answer] with a e hx
  unfold joint
  rw [e]
  exact hx.symm

end Ready

end Prediction

/-! ## State -/

variable {b : Bench D} {K : D.Env}

abbrev Bench.scaled (b : Bench D) := RayCut.scaled b.S.idx b.a.chart

theorem Trial.state_eq (t : Trial b) :
    t.state t.x = scaleL t.n • b.scaled t.cut := by
  have hp : 0 < scaleL t.n := by positivity
  have hl : t.cut.1.lam ≠ 0 := (inv_pos.mpr hp).ne'
  unfold Bench.scaled
  rw [RayCut.scaled_eq hl]
  exact (smul_inv_smul₀ hp.ne' _).symm

section
variable [b.k.Strong] {l : Filter α} {t : α → Trial b}

theorem Along.cut_lands (h : Along K l t) :
    Lands (fun i => (t i).cut) l (RayCut.dom b.S.idx b.a.chart) := by
  obtain ⟨J, hJ, hj, _, _, _, he⟩ := h.snapshot
  exact (Lands.of_mem hJ (he.mono fun _ e => e.cut.1)).mono hj

theorem Inside.cut (h : Inside K l t) :
    AMov l (fun i => (t i).x) (fun i => (t i).radius)
      (fun i y => ((t i).vary y).cut) 1 := by
  have hx := (AMov.id (x := fun i => (t i).x) h.pos).mono (show _ =O[l] 1 by rates h.L)
  have hm := h.term_est.snd.mov
  exact ((AMov.const h.pos (fun i => (t i).cut.1.1)).prodMk hx.fst).prodMk
    (hm.fst.prodMk (hx.snd.snd.fst.prodMk hm.snd))

theorem Inside.state (h : Inside K l t) :
    AEst l (fun i => (t i).x) (fun i => (t i).radius) (fun i => (t i).state)
      (fun i => scaleL (t i).n) := by
  have g := h.cut_lands.aEst (fun _ hx => (RayCut.ncAt_scaled hx).1)
  have y := AEst.comp_mov (x := fun i => (t i).x)
    (f := fun i y => ((t i).vary y).cut) g h.cut
  exact (((AEst.const h.pos (isBigO_refl (fun i => scaleL (t i).n) _)).smul
    y).mono (by rates h.L)).congr (.of_forall fun p => ((t p.1).vary p.2).state_eq)

end

namespace Prediction

variable {u : Knobs} {S : Late (Param D u) α} {q : Request S}

theorem Ready.cut (h : Ready q) : Cheap S (joint S fun p a => (q.t p a).cut) := by
  have hl := Cheap.L.inv (S := S) (show S.Safe (fun a => ‖S.L a‖) from
    ⟨0, by growth [S.tendsto_L]⟩)
  have hm := h.term.snd
  exact ((hl.pair ((hl.smul (Cheap.clm_one (E := V D.d))).pair hl)).pair h.x.fst).pair
    (hm.fst.pair (h.x.snd.snd.fst.pair hm.snd))

theorem Ready.state (h : Ready q) :
    Cheap S (joint S fun p a => (q.t p a).state (q.x a)) := by
  refine (Cheap.L.smul (joint_post S h.cut (fun p => p.b.scaled) ?_)).congr ?_
  · filter_upwards [h.along] with p hp
    obtain ⟨_, hp⟩ := hp
    let := p.strong
    exact hp.cut_lands.mono (fun _ hx => RayCut.ncAt_scaled hx)
  · exact .of_forall fun a => (q.t (S.proj a) a).state_eq.symm

/-! ## Predicting report jets -/

end Prediction

abbrev Bench.report (b : Bench D) := b.result.report b.S b.a
abbrev Bench.jet (b : Bench D) := b.result.jet b.S b.a

theorem Inside.report [b.k.Strong] {l : Filter α} {t : α → Trial b} (h : Inside K l t) :
    AEst l (fun i => (t i).x) (fun i => (t i).radius)
      (fun i => b.report (t i).n (t i).s) (fun i => scaleL (t i).n) :=
  (h.term_est.mono (by rates h.L)).prodMk h.state

namespace Prediction

abbrev Inp (D : Dim) := Terminal.Args D × Rn D.d

/-- Query even on the prediction buffer, on a bounded-input range. -/
def Wide (b : Bench D) (K : D.Env) (n : ℕ) (s : Setting D)
    (x : Inp D) (y : ReportJet D) : Prop :=
  b.result.Zone b.S b.k b.a n s K 0.75 4 x.1 x.2 ∧
  ‖x‖ ≤ scaleL n ^ (12 : ℝ) ∧
  y = b.jet n s x.1

variable {u : Knobs} {S : Late (Param D u) α} {q : Request S}

theorem Ready.report (h : Ready q) :
    Cheap S (joint S fun p a => p.b.report (S.n a) (q.s a) (q.x a)) :=
  h.term.pair h.state

/-- On the buffer the hypotheses for cheap evaluation are stable
under small variation of the arguments, so we can also take derivatives. -/
theorem jet_cheap (h : DataOk q)
    (hi : ∀ᶠ p in S.outer, Inside p.K (S.fiber p) (q.t p)) :
    Cheap S (joint S fun p a => p.b.jet (S.n a) (q.s a) (q.x a)) := by
  have hr : Ready q := ⟨h, hi.mono fun _ hp => ⟨_, hp.toAlong⟩⟩
  let g := fun (p : Param D u) a => p.b.report (S.n a) (q.s a)
  have e : AEst S.l q.x (fun a => S.L a ^ (-2 : ℝ)) (joint S g) (fun a => S.L a ^ (2 : ℝ)) := by
    apply joint_est S _ (show (-2 : ℝ) < -1 by norm_num) (show (1 : ℝ) < 2 by norm_num)
    filter_upwards [hi] with p hp
    let := p.strong
    simp only [Real.rpow_one]
    exact hp.report.shrink (by rates hp.L) (by rates hp.L)
  refine hr.report.pair (h.x.fderiv e (.rpow _) (.rpow _) (-1) fun y hy hs => ?_)
  let q' : Request S := {q with x := y}
  apply Ready.report (q := q')
  refine ⟨⟨h.outer, h.rate, h.s, hy, h.X⟩, ?_⟩
  filter_upwards [hi, S.eventually_l.mp hs] with p hp hs
  let := p.strong
  obtain ⟨_, hk, hz⟩ := hp.ball_zone
  refine ⟨_, p.good, hk, S.big p, ?_⟩
  have hg : ∀ᶠ a in S.fiber p, S.L a ^ (-1 : ℝ) ≤ (q.t p a).radius := by rates hp.L
  filter_upwards [hz, hs, hg] with a hz hs hg using hz _ (hs.trans hg)

theorem wide (D : Dim) (u : Knobs) :
    ∀ᶠ p in outer D u, PredictExact (u.lo 21000) (u.hi 21000 + 1) (Wide p.b p.K) := by
  refine eventually_predictExact (u.lo_pos _) ⟨_, (tendsto_knob_ord 0).comp tendsto_comap⟩ 12
    (.of_forall fun _ => .of_forall fun _ _ _ _ e => e.2.1) ?_
  intro α S ho hr s x y hs hx hv
  let q : Request S := ⟨s, fun a => (x a).1, fun a => (x a).2⟩
  refine (jet_cheap (q := q) ⟨ho, hr, hs, hx.fst, hx.snd⟩ ?_).congr (hv.mono fun _ e => e.2.2.symm)
  filter_upwards [S.eventually_l.mp hv] with p hp
  have hz : ∀ᶠ a in S.fiber p, (q.t p a).Zone p.K 4 := by
    filter_upwards [hp, S.proj_ok p] with a ha e
    rw [e] at ha
    exact ha.1
  exact ⟨⟨p.good, p.env, S.big p, hz.mono fun a ha => (q.t p a).widen ha (by norm_num)⟩, hz⟩

variable [b.k.Strong] {l : Filter α} {t : α → Trial b}

theorem input (h : Along K l t) :
    ∀ᶠ i in l, |(t i).x.2.2.2| ≤ scaleL (t i).n ^ 10 →
      ‖((t i).x, (t i).X)‖ ≤ scaleL (t i).n ^ 10 := by
  obtain ⟨c, hc⟩ := h.cut_lands.bounded
  obtain ⟨d, hd⟩ := h.env.compact.isBounded.exists_norm_le
  have hh : ∀ᶠ i in l,
      max (max c d) ‖(t i).X‖ ≤ scaleL (t i).n ^ 10 := by growth [h.L, h.X_bound]
  filter_upwards [hc, h.zone, hh] with i hi z hh ht
  rw [max_le_iff, max_le_iff] at hh
  have u := hi.trans hh.1.1
  have v := (hd _ z.near.mem).trans hh.1.2
  rw [Prod.norm_def, max_le_iff] at u v
  have hp := u.1
  have ho := u.2
  rw [Prod.norm_def, max_le_iff] at hp ho
  have hor := ho.2
  rw [Prod.norm_def, max_le_iff] at hor
  exact max_le (max_le hp.2 (max_le v.2 (max_le hor.1 ht))) hh.2

theorem valid (h : Along K l t) (hz : ∀ᶠ i in l, (t i).Zone K 1) :
    ∃ K', Dim.Bounded b.S.idx K' ∧
      ∀ᶠ i in l,
        dist (t i).X b.a.X ≤ 0.5 * b.t.rad b.a →
        |(t i).x.2.2.2| ≤ scaleL (t i).n ^ 10 →
        ∀ y : Inp D, dist ((t i).x, (t i).X) y ≤ scaleL (t i).n ^ (-100 : ℝ) →
        Wide b K' (t i).n (t i).s y (b.jet (t i).n (t i).s y.1) := by
  obtain ⟨K', hk, hb⟩ := h.buffer hz
  refine ⟨_, hk, ?_⟩
  have hr := h.good.patch.pos
  have h₁ : ∀ᶠ i in l,
      scaleL (t i).n ^ (-100 : ℝ) ≤ (t i).radius := by rates h.L
  have h₂ : ∀ᶠ i in l,
      scaleL (t i).n ^ (-100 : ℝ) ≤ b.t.rad b.a / 4 := by growth [h.L, hr]
  have h₃ : ∀ᶠ i in l,
      scaleL (t i).n ^ 10 + scaleL (t i).n ^ (-100 : ℝ) ≤
        scaleL (t i).n ^ (12 : ℝ) := by growth [h.L]
  filter_upwards [hb, input h, h₁, h₂, h₃] with i hb hi h₁ h₂ h₃ hx ht y hy
  have hn := norm_le_insert ((t i).x, (t i).X) y
  rw [← dist_eq_norm_sub] at hn
  refine ⟨?_, hn.trans ((add_le_add (hi ht) hy).trans h₃), rfl⟩
  rw [dist_comm, Prod.dist_eq, max_le_iff] at hy
  have hn' := (dist_triangle y.2 (t i).X b.a.X).trans (add_le_add (hy.2.trans h₂) hx)
  exact Trial.widen _ (hb _ _ (hy.1.trans h₁) (hy.2.trans h₁)
    (hn'.trans (by est [hr]))) (by norm_num)

theorem stability (h : Inside K l t) :
    ∀ᶠ i in l,
      let L := scaleL (t i).n
      let g := b.jet (t i).n (t i).s
      let x := ((t i).x, (t i).X)
      ‖g x.1‖ ≤ L ^ (100 : ℝ) ∧
        ∀ y : Inp D, dist x y ≤ L ^ (-100 : ℝ) →
        dist (g x.1) (g y.1) ≤ L ^ (100 - 1 : ℝ) * dist x y := by
  have e := h.report
  have g : AEst l (fun i => (t i).x) (fun i => (t i).radius)
      (fun i => b.jet (t i).n (t i).s) (fun i => scaleL (t i).n ^ 2) :=
    (e.mono (by rates h.L)).prodMk (e.fderiv.mono (by rates h.L))
  obtain ⟨d, hd, C, hC, hl⟩ := g.mov.lip
  have hb : ∀ᶠ i in l,
      ‖b.jet (t i).n (t i).s (t i).x‖ ≤ scaleL (t i).n ^ (100 : ℝ) := by
    growth [h.L, g.isBigO]
  have hr : ∀ᶠ i in l,
      scaleL (t i).n ^ (-100 : ℝ) < d * (t i).radius := by rates h.L [hd]
  have hp : ∀ᶠ i in l, C * |scaleL (t i).n ^ 2| / (t i).radius ≤
      scaleL (t i).n ^ (100 - 1 : ℝ) := by rates h.L [hC]
  filter_upwards [hb, hl, hr, hp, h.pos] with i hb hl hr hp hz
  refine ⟨hb, fun y hy => ?_⟩
  have he : dist (t i).x y.1 ≤ dist ((t i).x, (t i).X) y := by
    rw [Prod.dist_eq (y := y)]; exact le_max_left ..
  have z := hl _ (Metric.mem_ball_self (mul_pos hd hz)) y.1
    (Metric.mem_ball'.mpr ((he.trans hy).trans_lt hr))
  exact z.trans (mul_le_mul hp he dist_nonneg (by positivity))

/-- From prediction of jets on the buffer with exact (NC-readable)
input, recover prediction on the actual task domain even with noisy input,
using stability. -/
theorem to_works (hg : b.Good)
    (hw : ∀ K, Dim.Bounded b.S.idx K →
      PredictExact (b.k.lo 21000) (b.k.hi 21000 + 1) (Wide b K))
    (hk : Dim.Bounded b.S.idx K) (validBranch : b.result.Valid b.S b.k b.a K) :
    b.result.Works b.S b.k b.a K := by
  have hz := b.trail_zone K 1
  have hi : Inside K (b.trail K 1) (fun t => t) :=
    ⟨hg.uniform hk _ (by norm_num), hz.mono fun t z => t.widen z (by norm_num)⟩
  refine ⟨validBranch, ?predict, ?input⟩
  case input =>
    filter_upwards [Bench.eventually_trail.mp (input hi.toAlong)] with n he s x y hy
    have hz := Trial.ofPoint (b := b) ⟨n, s, x.1, x.2⟩ hy.1 le_rfl
    exact he _ _ _ hz hy.2.1
  obtain ⟨K', hk', hv⟩ := valid hi.toAlong hz
  have he := Bench.eventually_trail.mp ((stability hi).and hv)
  apply predict_of_lipschitz (hw _ hk')
  · filter_upwards [he] with n he s x y hy
    have hz := Trial.ofPoint (b := b) ⟨n, s, x.1, x.2⟩ hy.1 le_rfl
    rw [hy.2.2]
    exact (he _ _ _ hz).1.1
  · filter_upwards [he] with n he s x y x' hy hx
    have hz := Trial.ofPoint (b := b) ⟨n, s, x.1, x.2⟩ hy.1 le_rfl
    obtain ⟨⟨-, hs⟩, hv⟩ := he _ _ _ hz
    rw [hy.2.2]
    exact ⟨_, hv hy.1.window.narrow hy.2.1 x' hx, hs x' hx⟩

/-- The computational half of `Works`: predict the joint jet. -/
public theorem works (D : Dim) :
    ∀ᶠ k in hierarchy, ∀ b : Bench D, b.k = k → b.k.Strong → b.Good →
      ∀ K, Dim.Bounded b.S.idx K → b.result.Valid b.S b.k b.a K →
        b.result.Works b.S b.k b.a K := by
  refine (hierarchy_split 21001).mpr (.of_forall fun u => ?_)
  filter_upwards [eventually_comap.mp (wide D u)] with v hv b hk hs hg K hK
  refine to_works hg (fun K' hK' => ?_) hK
  rw [hk]
  exact hv ⟨v, b, hk, hg, hs, K', hK'⟩ rfl

end Prediction

end OAI.MathematicalPhysics.NewtonianGravity.Three.CKb

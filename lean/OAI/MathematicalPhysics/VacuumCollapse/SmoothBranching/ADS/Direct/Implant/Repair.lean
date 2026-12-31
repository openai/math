module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Implant.Sym
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectDataScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Trial

/-! ADc3. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Implant

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

/-!
# Supported repair, and adjusting one obstruction

Solver on `D` contained in an open set `U`, with residual columns.

For time-symmetric repair using a single scalar column (and vector
columns), we take a two-parameter family of inputs through that
reference solution. The first parameter t is for adjustment; on
axis the constraint violation follows t times the scalar column to
first order. We then recover vacuum points also off axis, close to
the origin.
-/

section

open Constraint _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open Patch PDE Asymptotics

structure Job (w : Data) (D U : Set (V 3)) (S : Submodule ℝ Source) where
  δ : ℝ
  corr : Patch.Map
  pos : 0 < δ
  solves : Solves 0 w D U S δ corr
  good : Patch.Good U w
  smooth : ∀ x ∈ closure U, ContDiffAt ℝ ∞ w x
  reg : Patch.Region D
  op : IsOpen U
  compact : IsCompact (closure U)
  sub : D ⊆ U

variable {w : Data} {D U : Set (V 3)} {S : Submodule ℝ Source}

lemma post [Patch.API] (s : Detects 0 w D S)
    (g : Patch.Good U w) (sm : ∀ x ∈ closure U, ContDiffAt ℝ ∞ w x)
    (d : Patch.Region D) (o : IsOpen U) (c : IsCompact (closure U)) (sub : D ⊆ U) :
    Nonempty (Job w D U S) := by
  obtain ⟨δ, p, corr, h⟩ := Patch.API.solve d o sub g s
  exact ⟨δ, corr, p, h, g, sm, d, o, c, sub⟩

namespace Job
variable {ι : Type} {l : Filter ι} (J : Job w D U S)
  {v : ι → Data} {Λ : ι → ℝ} {f : ι → Source}

abbrev Works := Small 0 w D U J.δ

lemma zero : J.Works 0 w 0 :=
  ⟨by simpa using J.pos.le, J.good, by rw [sub_self]; exact CBall.zero.mono J.pos.le,
    contDiff_const, by simp, CBall.zero.mono J.pos.le⟩

lemma small_tends (tv : TendsCOn ∞ l v w (closure U))
    (tl : Tendsto Λ l (𝓝 0)) (tf : TendsCOn ∞ l f 0 D)
    (live : ∀ᶠ i in l, Patch.Good U (v i) ∧ ContDiff ℝ ∞ (f i) ∧ Function.support (f i) ⊆ D) :

    (∀ᶠ i in l, J.Works (Λ i) (v i) (f i)) ∧
    TendsCOn ∞ l (fun i => J.corr (Λ i) (v i) (f i)) 0 univ := by
  have hs : ∀ᶠ i in l, J.Works (Λ i) (v i) (f i) := by
    filter_upwards [live, cBall_sub (k := 10) J.compact
      (fun x hx => (tv x hx).of_le (by decide)) J.pos,
      cBall_zero (k := 10) J.reg.compact
      (fun x hx => (tf x hx).of_le (by decide)) J.pos,
      tl.eventually (Metric.ball_mem_nhds _ J.pos)] with i a b c d
    exact ⟨(show dist _ _ < _ from d).le, a.1, b.restrict subset_closure, a.2.1, a.2.2,
      cBall_univ c J.reg.compact.isClosed a.2.2⟩
  have c := J.solves.tendsCOn le_rfl J.reg.compact J.compact J.smooth hs J.zero tl tv tf
  rw [J.solves.zero J.zero] at c
  exact ⟨hs, c⟩

lemma corr_rate (tv : TendsCOn ∞ l v w (closure U))
    (live : ∀ᶠ i in l, J.Works (Λ i) (v i) (f i))
    {t : ι → ℝ} (tt : Tendsto t l (𝓝 0)) {g : ι → Source}
    (tg : TendsCOn ∞ l g 0 D)
    (e : ∀ᶠ i in l, f i = t i • g i)
    (x : V 3) : (fun i => jnorm 2 (J.corr (Λ i) (v i) (f i)) x) =o[l] t := by
  obtain ⟨C, p, h⟩ := J.solves.estimate 2
  refine isLittleO_iff.mpr fun ε he => ?_
  have v₀ := cBall_sub (k := 12) J.compact
    (fun x hx => (tv x hx).of_le (by decide)) zero_lt_one
  have g₀ := cBall_zero (k := 12) J.reg.compact
    (fun x hx => (tg x hx).of_le (by decide)) (div_pos he p)
  have b := tt.abs.mul_const (ε / C)
  rw [abs_zero, zero_mul] at b
  filter_upwards [v₀, g₀, e, live, b.eventually (gt_mem_nhds zero_lt_one)] with i vi gi eq s hi
  have d := cBall_univ (eq.symm ▸ gi.smul (t i)) J.reg.compact.isClosed s.supp
  have a := J.solves.bound h s le_rfl (vi.restrict subset_closure)
    (d.mono (le_of_lt hi)) (d.lower (by decide)) (by rw [one_mul]; exact d)
  rw [Real.norm_eq_abs, abs_of_nonneg (jnorm_nonneg ..), Real.norm_eq_abs]
  exact (a.bound x (mem_univ _)).trans_eq (by field_simp)

end Job

/-! ## The scalar column problem -/

lemma good_mono {v : Data} {U' : Set (V 3)} (g : Patch.Good U v) (sub : U' ⊆ U) :
    Patch.Good U' v :=
  ⟨g.smooth.mono sub, fun _ hx => g.valid _ (sub hx)⟩

lemma res_turns [Patch.API] [SecondAPI] {v : Data}
    (o : IsOpen U) (g : Patch.Good U v) (t : EqOn (turn v) v U)
    (s : Function.support (Res 0 v) ⊆ U) : turnS (Res 0 v) = Res 0 v := by
  funext x
  by_cases hx : x ∈ U
  · rw [← Patch.API.res_turn 0 o g hx]
    exact res_congr _ (t.eventuallyEq_of_mem (o.mem_nhds hx))
  · have z : Res 0 v x = 0 := Classical.byContradiction fun n => hx (s n)
    simp [turnS, z]

structure Live (D U : Set (V 3)) (v : Data) : Prop where
  good : Patch.Good univ v
  turn : EqOn (turn v) v U
  supp : Function.support (Res 0 v) ⊆ D

abbrev Plane := ℝ × ℝ
variable {C : Column D}

structure Family (w : Data) (D U : Set (V 3)) (C : Column D) where
  v : Plane → Data
  init : v (0, 0) = w
  live : ∀ᶠ p in 𝓝 (0, 0), Live D U (v p)
  tends : ∀ᶠ p in 𝓝 (0, 0), TendsCOn ∞ (𝓝 p) v (v p) univ
  slope : ℝ → Source
  axis : ∀ᶠ t in 𝓝 0, Res 0 (v (t, 0)) = t • slope t
  lead : TendsCOn ∞ (𝓝 0) slope C.src D

namespace Family
variable (F : Family w D U C) (J : Job w D U C.space)
  {p : Plane}

include F in
lemma initial : Live D U w := F.init ▸ F.live.self_of_nhds

lemma input_tend : TendsCOn ∞ (𝓝 (0, 0)) F.v w univ := by simpa only [F.init] using F.tends.self_of_nhds

def source (p : Plane) := p.1 • C.src - Res 0 (F.v p)

lemma zero : F.source (0, 0) = 0 := by simp [source, F.axis.self_of_nhds]

def out (p : Plane) := F.v p + J.corr 0 (F.v p) (F.source p)

def meter (p : Plane) := (Res 0 (F.out J p) C.point).1

variable [Change.API]

lemma source_tends :
    ∀ᶠ p in 𝓝 (0, 0), TendsCOn ∞ (𝓝 p) F.source (F.source p) D := by
  filter_upwards [F.tends, F.live.eventually_nhds] with p tv live x hx
  exact ((tendsCAt_const continuous_fst.continuousAt).smul
    C.mem.1.contDiffAt.tendsCAt).sub (res_tendsCAt le_rfl isOpen_univ (mem_univ x)
      live.self_of_nhds.good (live.mono fun _ g => g.good) (tv x (mem_univ _)) tendsto_const_nhds)

def Ok (p : Plane) := Live D U (F.v p) ∧ J.Works 0 (F.v p) (F.source p)

lemma near : (∀ᶠ p in 𝓝 (0, 0), F.Ok J p) ∧
    TendsCOn ∞ (𝓝 (0, 0)) (F.out J) w univ := by
  have g : ∀ᶠ p in 𝓝 (0, 0), Patch.Good U (F.v p) ∧

      ContDiff ℝ ∞ (F.source p) ∧ Function.support (F.source p) ⊆ D := by
    filter_upwards [F.live] with p hp
    refine ⟨good_mono hp.good (subset_univ _), (contDiff_const.smul C.mem.1).sub
      (contDiffOn_univ.mp (hp.good.res_cd isOpen_univ _)), ?_⟩
    intro x n
    by_contra z
    have a : Res 0 (F.v p) x = 0 := Classical.byContradiction fun b => z (hp.supp b)
    exact n (by simp [source, a, (Column.away C.mem.2.1 (fun h => z (interior_subset h))).self_of_nhds])
  have st := F.source_tends.self_of_nhds
  rw [F.zero] at st
  obtain ⟨o, t⟩ := J.small_tends (fun x _ => F.input_tend x (mem_univ _))
    tendsto_const_nhds st g
  refine ⟨F.live.and o, fun x hx => ?_⟩
  have l := (F.input_tend x hx).add (t x hx)
  simpa only [Pi.zero_apply, add_zero] using! l

lemma cont_meter : ∀ᶠ p in 𝓝 (0, 0), ContinuousAt (F.meter J) p := by
  filter_upwards [(F.near J).1.eventually_nhds, F.tends, F.source_tends] with p o tv ts
  have s := o.mono fun _ g => g.2
  have t := J.solves.tendsCOn le_rfl J.reg.compact J.compact J.smooth
    s s.self_of_nhds tendsto_const_nhds (fun x _ => tv x (mem_univ x)) ts
  have g := s.mono fun _ => J.solves.good
  have u := J.sub (interior_subset C.point_mem)
  have x := mem_univ C.point
  exact ((res_tendsCAt le_rfl J.op u g.self_of_nhds g
    ((tv _ x).add (t _ x)) (tendsto_const_nhds (x := 0))).tendsto_apply tendsto_const_nhds).fst_nhds

lemma slope_limit :
    Tendsto (fun t : ℝ => F.meter J (t, 0) / t) (𝓝[≠] 0) (𝓝 (C.val C.point)) := by
  have a : Tendsto (fun t : ℝ => (t, (0:ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have s := (a.eventually (F.near J).1).mono fun _ g => g.2
  have tv (x) := (F.input_tend x (mem_univ _)).reindex a
  have tg : TendsCOn ∞ (𝓝 0) (fun t => C.src - F.slope t) 0 D := by
    intro x hx
    simpa only [sub_self] using! C.mem.1.contDiffAt.tendsCAt.sub (F.lead x hx)

  have d := J.corr_rate (fun x _ => tv x) s tendsto_id tg
    (F.axis.mono fun t e => by simp [source, e, smul_sub]) C.point
  have hD := interior_subset C.point_mem
  have hu := J.sub hD
  have r := res_isBigO J.op hu (J.good.valid _ hu)
    (s.mono fun _ => J.solves.good) (s.mono fun _ b => b.good)
    ((((F.near J).2 _ (mem_univ _)).reindex a).of_le (by decide))
    ((tv _).of_le (by decide)) (tendsto_const_nhds (x := 0)) tendsto_const_nhds
  simp only [add_sub_cancel_left] at r
  have z := r.trans_isLittleO d
  have e : (fun t : ℝ => F.meter J (t, 0) - (Res 0 (F.v (t, 0)) C.point).1) =o[𝓝 0] id :=
    isLittleO_iff.mpr fun ε he => (isLittleO_iff.mp z he).mono fun _ g =>
      (norm_fst_le _).trans g
  have t := e.tendsto_div_nhds_zero.add
    ((F.lead _ hD).tendsto_apply tendsto_const_nhds).fst_nhds
  rw [zero_add] at t
  apply (t.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, F.axis.filter_mono nhdsWithin_le_nhds]
    with t (n : t ≠ 0) ht
  rw [ht, Pi.smul_apply, Prod.smul_fst, smul_eq_mul, id_eq, sub_div,
      mul_div_cancel_left₀ _ n, sub_add_cancel]

lemma crossing : ∃ᶠ p in 𝓝 (0, 0), p.2 ≠ 0 ∧ F.meter J p = 0 := by
  intro n
  obtain ⟨r, pos, g⟩ := Metric.eventually_nhds_iff.mp ((F.cont_meter J).and n)
  have q {t h : ℝ} (st : |t| < r) (sh : |h| < r) := g (y := (t, h)) (by simp [Prod.dist_eq, st, sh])
  have z : |(0 : ℝ)| < r := by simpa using pos
  have s := (F.slope_limit J).eventually (lt_mem_nhds C.pos)
  have ball : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < r :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds z)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ⟨sa, pa⟩, la⟩ := (((ball.and s).filter_mono (nhdsLT_le_nhdsNE _)).and self_mem_nhdsWithin).exists
  obtain ⟨b, ⟨sb, pb⟩, lb⟩ := (((ball.and s).filter_mono (nhdsGT_le_nhdsNE _)).and self_mem_nhdsWithin).exists
  have v {t} (st : |t| < r) : Tendsto (fun h => F.meter J (t, h)) (𝓝[≠] 0)
      (𝓝 (F.meter J (t, 0))) :=
    (q st z).1.tendsto.comp (tendsto_const_nhds.prodMk_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds))
  have la : a < 0 := la
  have lb : 0 < b := lb

  rw [lt_div_iff_of_neg la, zero_mul] at pa
  rw [lt_div_iff₀ lb, zero_mul] at pb
  have left := (v sa).eventually (gt_mem_nhds pa)
  have right := (v sb).eventually (lt_mem_nhds pb)
  obtain ⟨h, sh, neg, p, ne⟩ := (ball.and (left.and (right.and self_mem_nhdsWithin))).exists
  have st {t} (ht : t ∈ Icc a b) : |t| < r :=
    abs_lt.mpr ⟨(abs_lt.mp sa).1.trans_le ht.1, ht.2.trans_lt (abs_lt.mp sb).2⟩
  have c : ContinuousOn (fun t => F.meter J (t, h)) (Icc a b) := fun t ht =>
    ((q (st ht) sh).1.comp (f := (·, h)) (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (la.trans lb).le c ⟨neg.le, p.le⟩
  exact (q (st ht) sh).2 ⟨ne, e⟩

lemma success [SecondAPI] [Patch.API] :
    ∃ᶠ p in 𝓝 (0, 0), p.2 ≠ 0 ∧ Patch.Good univ (F.out J p) ∧
      Res 0 (F.out J p) = 0 ∧ EqOn (F.out J p) (F.v p) Dᶜ := by
  refine ((F.crossing J).and_eventually (F.near J).1).mono ?_
  rintro p ⟨⟨n, e⟩, l, h⟩
  have o := J.solves.good h
  have m : EqOn (F.out J p) (F.v p) Dᶜ := by
    intro x hx
    have z : J.corr 0 (F.v p) (F.source p) x = 0 :=
      Classical.byContradiction fun n => hx (J.solves.supp h n)
    simp [out, z]
  have good : Patch.Good univ (F.out J p) := by
    refine ⟨(l.good.smooth.add (J.solves.smooth h).contDiffOn), ?_⟩
    intro x hx
    by_cases d : x ∈ D
    · exact o.valid x (J.sub d)
    · have v := l.good.valid x hx
      refine ⟨?_, ?_⟩
      · change (F.out J p x).1.PosDef
        rw [m d]; exact v.pos
      · change (F.out J p x).2.IsSymm
        rw [m d]; exact v.symm

  refine ⟨n, good, ?_, m⟩
  have c : Res 0 (F.out J p) ∈ C.space := by
    have r := C.space.add_mem (J.solves.col h) (C.space.smul_mem p.1 C.mem)
    change Res 0 (F.out J p) - _ - _ + _ ∈ _ at r
    unfold source at r
    rwa [sub_sub, add_comm (Res 0 (F.v p)), sub_add_cancel, sub_add_cancel] at r
  have t := res_turns J.op h.good l.turn (l.supp.trans J.sub)
  have st : turnS (F.source p) = F.source p := by
    funext x
    have neg := congrArg Prod.snd (congrFun t x)
    have z : (Res 0 (F.v p) x).2 = 0 := neg_eq_self.mp neg
    refine Prod.ext rfl ?_
    simp [source, turnS, Column.src, z]
  have tr := J.solves.turn_eq h F.initial.turn C.symm l.turn st
  refine C.vanishes c (res_turns J.op o ?_ (subset_closure.trans
    (c.2.1.trans (interior_subset.trans J.sub)))) e
  intro x hx
  have z := congrArg Prod.snd (l.turn hx)
  have r := congrArg Prod.snd (congrFun tr x)
  simp only [Patch.turn] at z r
  refine Prod.ext rfl ?_
  simp only [turn, out, Pi.add_apply, Prod.snd_add, neg_add, z, r]

end Family

end

/-!
# The mass arm and the perturbation

Outside static radius `R`, vary the conformal factor:

* a radial term `t A` with `A` convex function of inverse radius.
  This varies the inner mass; linear constraint error is
  nonnegative, furnishing our residual column.
* a quadratic STF term near an implant point, with radial cutoff.

Both have constraint error supported away from an implant ball.
-/

section

open Constraint Patch PDE _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open Real (smoothTransition)

structure Profile where
  R : ℝ
  pos : 0 < R

namespace Profile

variable (P : Profile) {u : ℝ} {x : V 3}

def a := (P.R + 40)⁻¹
def b := (P.R + 20)⁻¹

lemma ab : 0 < P.a ∧ P.a < P.b := by
  have := P.pos
  exact ⟨inv_pos.mpr (by linarith), (inv_lt_inv₀ (by linarith) (by linarith)).mpr (by linarith)⟩

def step (u : ℝ) := smoothTransition ((u - P.a) / (P.b - P.a))
def f (u : ℝ) := ∫ v in P.a..u, P.step v

lemma cd_step : ContDiff ℝ ∞ P.step :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma low (h : u ≤ P.a) : P.step u = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr P.ab.2.le))

lemma high (h : P.b ≤ u) : P.step u = 1 :=
  Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr P.ab.2)).mpr (by linarith))

lemma mono_step : Monotone P.step := fun _ _ h =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr P.ab.2.le))

lemma d_f (u : ℝ) : HasDerivAt P.f (P.step u) u :=
  intervalIntegral.integral_hasDerivAt_right (P.cd_step.continuous.intervalIntegrable _ _)
    (P.cd_step.continuous.stronglyMeasurableAtFilter _ _) P.cd_step.continuous.continuousAt

lemma cd_f : ContDiff ℝ ∞ P.f :=
  (contDiff_succ_iff_deriv (n := ∞)).mpr
    ⟨fun u => (P.d_f u).differentiableAt, by simp, by
      rw [show deriv P.f = P.step from funext fun _ => (P.d_f _).deriv]
      exact P.cd_step⟩

def γ := P.f P.b - P.b

lemma f_low (h : u ≤ P.a) : P.f u = 0 := by
  rw [f, intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  rw [uIcc_of_ge h]
  exact fun _ h => P.low h.2

lemma f_high (h : P.b ≤ u) : P.f u = P.γ + u := by
  have e : (∫ v in P.b..u, P.step v) = u - P.b := by
    rw [intervalIntegral.integral_congr (g := fun _ => 1), intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    rw [uIcc_of_le h]
    exact fun _ h => P.high h.1
  unfold γ f
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (P.cd_step.continuous.intervalIntegrable _ P.b)
    (P.cd_step.continuous.intervalIntegrable _ _), e]
  ring

def A : Field := P.f ∘ invr
def dens : Field := fun x => deriv P.step (invr x) * invr x ^ 4

lemma cd_A (n : x ≠ 0) : ContDiffAt ℝ ∞ P.A x :=
  P.cd_f.contDiffAt.comp _ (cd_invr n)

lemma lap_A (n : x ≠ 0) : lap P.A x = P.dens x :=
  lap_radial n P.d_f (P.cd_step.differentiable (by decide) _).hasDerivAt

lemma dens_nn : 0 ≤ P.dens x := mul_nonneg P.mono_step.deriv_nonneg (by positivity)

lemma dens_pos : ∃ x, 0 < P.dens x := by
  obtain ⟨t, h, e⟩ := exists_deriv_eq_slope P.step P.ab.2 P.cd_step.continuous.continuousOn
    (P.cd_step.differentiable (by decide)).differentiableOn
  have p := P.ab.1.trans h.1
  refine ⟨axis 0 t⁻¹, ?_⟩
  rw [dens, invr, rad_axis, abs_of_pos (inv_pos.mpr p), inv_inv, e, P.high le_rfl, P.low le_rfl]
  have := sub_pos.mpr P.ab.2
  positivity

lemma dens_mem (h : P.dens x ≠ 0) : x ∈ Patch.shell (P.R+20) (P.R+40) := by
  have g : deriv P.step (invr x) ≠ 0 := left_ne_zero_of_mul h
  have a : P.a ≤ invr x := by
    by_contra! z
    have e : P.step =ᶠ[𝓝 (invr x)] _ :=
      (gt_mem_nhds z).mono fun _ hz => P.low (le_of_lt hz)
    exact g (by rw [e.deriv_eq, deriv_const])
  have b : invr x ≤ P.b := by
    by_contra! z
    have e : P.step =ᶠ[𝓝 (invr x)] _ :=
      (lt_mem_nhds z).mono fun _ hz => P.high (le_of_lt hz)
    exact g (by rw [e.deriv_eq, deriv_const])
  have := P.pos
  have p := inv_pos.mp (P.ab.1.trans_le a)
  exact ⟨(inv_le_inv₀ p (by linarith)).mp b, (inv_le_inv₀ (by linarith) p).mp a⟩

lemma A_far (h : P.R + 40 ≤ rad x) : P.A x = 0 :=
  P.f_low (inv_anti₀ (by linarith [P.pos]) h)

lemma A_inner (n : x ≠ 0) (h : rad x ≤ P.R + 20) : P.A x = P.γ + invr x :=
  P.f_high (inv_anti₀ (rad_pos_iff.mpr n) h)

/-! ## Geometry -/

def offset : Field := fun x => rad x - P.R
def c := axis 0 (P.R + 70)
def hole : Set (V 3) := {x | rad (x - P.c) < 1}
def D := excise (Patch.shell (P.R+10) (P.R+90)) P.c 1
def U := P.offset ⁻¹' Ioo 8 100

lemma cont : Continuous P.offset := continuous_rad.sub continuous_const
lemma ne (h : 0 < P.offset x) : x ≠ 0 :=
  rad_pos_iff.mp (P.pos.trans (sub_pos.mp h))

lemma mem (h : x ∈ P.D) : P.offset x ∈ Icc 10 90 :=
  ⟨by unfold offset; linarith [h.1.1], by unfold offset; linarith [h.1.2]⟩

lemma c_mem : P.c ∈ P.hole := by simp [hole]
lemma openHole : IsOpen P.hole :=
  isOpen_Iio.preimage (continuous_rad.comp (continuous_id.sub continuous_const))

lemma near_c (h : rad (x - P.c) ≤ 1) : P.offset x ∈ Ioo 65 75 := by
  obtain ⟨a, b⟩ := abs_le.mp ((abs_rad_sub_rad_le _ _).trans h)
  have e : rad P.c = P.R + 70 := by rw [c, rad_axis, abs_of_pos (by linarith [P.pos])]
  unfold offset
  constructor <;> linarith

lemma in_hole (h : x ∈ P.hole) : P.offset x ∈ Ioo 65 75 := P.near_c (le_of_lt h)

lemma region [Patch.API] : Patch.Region P.D := by
  refine Patch.API.excise (Patch.API.shell (by linarith [P.pos]) (by linarith)) zero_lt_one ?_
  intro x h
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(isOpen_Ioo.preimage P.cont).eventually_mem (P.near_c h)] with
    y (hy : rad y - P.R ∈ Ioo 65 75)
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma subD : P.D ⊆ P.U := fun _ hx =>
  ⟨by linarith [(P.mem hx).1], by linarith [(P.mem hx).2]⟩

lemma openU : IsOpen P.U := isOpen_Ioo.preimage P.cont

lemma compact : IsCompact (closure P.U) :=
  (isCompact_rad_le (P.R+100)).closure_of_subset (fun x hx =>
    show rad x ≤ _ from by linarith [show rad x - P.R < 100 from hx.2])

lemma conn : IsPreconnected P.hole :=
  (Homeomorph.subRight P.c).isPreconnected_preimage.mpr
    (isPreconnected_Iio.preimage_rad (by decide))

lemma dens_band (h : P.dens x ≠ 0) : P.offset x ∈ Icc 20 40 :=
  ⟨by unfold offset; linarith [(P.dens_mem h).1], by unfold offset; linarith [(P.dens_mem h).2]⟩

lemma intoD (h : P.offset x ∈ Icc 10 90) (n : x ∉ P.hole) : x ∈ P.D := by
  unfold offset at h
  exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, not_lt.mp n⟩

lemma band_D (h : P.offset x ∈ Icc 20 40) : x ∈ interior P.D := by
  apply mem_interior_iff_mem_nhds.mpr
  have h' : P.offset x ∈ Ioo 10 50 := ⟨by linarith [h.1], by linarith [h.2]⟩
  filter_upwards [(isOpen_Ioo.preimage P.cont).eventually_mem h'] with y hy
  exact P.intoD ⟨hy.1.le, by linarith [hy.2]⟩ (fun z => by linarith [(P.in_hole z).1, hy.2])

/-! ## Conformal models -/

def B : Field := fun x =>
  smoothTransition (P.offset x - 60) * smoothTransition (80 - P.offset x) * quad x

def W (p : Plane) : Field := fun x => endW x + p.1 * P.A x + p.2 * P.B x

def driver (p : Plane) : Field := fun x => 8 * P.W p x ^ 7 * P.dens x

lemma init : P.W (0, 0) = endW := funext fun _ => by simp [W]

variable {p : Plane}

lemma cd_B (n : x ≠ 0) : ContDiffAt ℝ ∞ P.B x :=
  let d : ContDiffAt ℝ ∞ P.offset x := (contDiffAt_rad n).sub contDiffAt_const
  ((Real.smoothTransition.contDiffAt.comp _ (d.sub contDiffAt_const)).mul
    (Real.smoothTransition.contDiffAt.comp _ (contDiffAt_const.sub d))).mul cd_quad.contDiffAt

lemma jointW (n : x ≠ 0) : ContDiffAt ℝ ∞ (Function.uncurry P.W) (p, x) :=
  (((end_regular n).cd.comp (p, x) contDiffAt_snd).add
    (contDiffAt_fst.fst.mul ((P.cd_A n).comp (p, x) contDiffAt_snd))).add
      (contDiffAt_fst.snd.mul ((P.cd_B n).comp (p, x) contDiffAt_snd))

lemma cd_W (n : x ≠ 0) : ContDiffAt ℝ ∞ (P.W p) x :=
  (P.jointW n).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma B_low (h : P.offset x ≤ 60) : P.B x = 0 := by
  rw [B, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul, zero_mul]

lemma tail (h : 80 ≤ P.offset x) : P.W p x = endW x := by
  have a : P.R + 40 ≤ rad x := by unfold offset at h; linarith
  rw [W, P.A_far a, B, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
  simp

lemma implant (h : x ∈ P.hole) : P.W p x = model (1/2) p.2 x := by
  obtain ⟨l, r⟩ := P.in_hole h
  have a : P.R + 40 ≤ rad x := by unfold offset at l; linarith
  rw [W, P.A_far a, mul_zero, add_zero, B, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul, model, endW]

lemma ev_pos : ∀ᶠ p in 𝓝 (0, 0), ∀ x : V 3, 1 ≤ P.offset x → 0 < P.W p x := by
  let K := P.offset ⁻¹' Icc 1 80
  have c : IsCompact K :=
    (isCompact_rad_le (P.R+80)).of_isClosed_subset (isClosed_Icc.preimage P.cont)
      (fun x hx => show rad x ≤ _ from by linarith [show rad x - P.R ≤ 80 from hx.2])
  have e : ∀ᶠ p in 𝓝 (0, 0), ∀ x ∈ K, 0 < P.W p x := by
    refine c.eventually_forall_of_forall_eventually fun x h => ?_
    have n := P.ne (zero_lt_one.trans_le h.1)
    exact (P.jointW n).continuousAt.eventually (lt_mem_nhds
      (show 0 < P.W (0, 0) x from P.init.symm ▸ (end_regular n).pos))
  filter_upwards [e] with p h x hx
  rcases le_total (P.offset x) 80 with l | l
  · exact h _ ⟨hx, l⟩
  · rw [P.tail l]
    exact (end_regular (P.ne (zero_lt_one.trans_le hx))).pos

lemma lap_axis (n : x ≠ 0) (t : ℝ) : lap (P.W (t, 0)) x = t * P.dens x := by
  unfold W
  simp only [zero_mul, add_zero]
  rw [lap_add (end_regular n).cd (contDiffAt_const.mul (P.cd_A n)), lap_scale, P.lap_A n,
    (end_regular n).lap, zero_add]

lemma jointD : ContDiff ℝ ∞ (Function.uncurry P.driver) := by
  refine contDiff_iff_contDiffAt.mpr ?_
  rintro ⟨p, x⟩
  by_cases b : P.offset x ∈ Icc 20 40
  · have n := P.ne (by linarith [b.1])
    have s := ((contDiff_succ_iff_deriv (n := ∞)).mp P.cd_step).2.2
    have d : ContDiffAt ℝ ∞ P.dens x := (s.contDiffAt.comp _ (cd_invr n)).mul ((cd_invr n).pow _)
    exact (contDiffAt_const.mul ((P.jointW n).pow _)).mul (d.comp (p, x) contDiffAt_snd)
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_Icc.preimage (P.cont.comp continuous_snd)).isOpen_compl.eventually_mem b]
      with ⟨q, y⟩ h
    exact mul_eq_zero_of_right _ (Classical.byContradiction fun n => h (P.dens_band n))

lemma driver_band (h : P.driver p x ≠ 0) : P.offset x ∈ Icc 20 40 :=
  P.dens_band (right_ne_zero_of_mul h)

lemma end_pos (x : V 3) : 0 < endW x :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (rad_nonneg x)))

lemma apply_smooth {g : Plane → Field}
    (h : ContDiff ℝ ∞ (Function.uncurry g)) : ContDiff ℝ ∞ (g p) :=
  h.comp ((contDiff_const (c := p)).prodMk contDiff_id)

def col : Column P.D where
  val := P.driver (0, 0)
  nn x := by
    rw [driver, P.init]
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (end_pos x).le _)) P.dens_nn
  cd := apply_smooth P.jointD
  supp := (closure_minimal (s := Function.support (P.driver (0, 0))) (fun _ => P.driver_band)
    (isClosed_Icc.preimage P.cont)).trans
    (fun _ => P.band_D)
  point := P.dens_pos.choose
  pos := by
    rw [driver, P.init]
    exact mul_pos (mul_pos (by norm_num) (pow_pos (end_pos _) _)) P.dens_pos.choose_spec

end Profile

end

/-!
# Implanting a symmetry-breaking germ

Starting with a smooth vacuum seed, exact reference outside static
radius `R`, make arbitrarily small vacuum perturbations which still
have that end (from `R+100`) and have no local adjoint kernel on a
certain implant hole.

The interior seed adjusts by scaling to the mass arm. On-axis,
constraint error has support away from the hole; the repair keeps
this property of the modification also off-axis, so the tilted
model on the hole is kept *exactly*.
-/

section

open Constraint Patch PDE _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

structure Seed (P : Profile) (w : Data) : Prop extends w.SmoothVac where
  tail : ∀ x, P.R ≤ rad x → w x = reference x

namespace Profile
variable (P : Profile) {p : Plane} {x : V 3} {w : Data}

def alpha (p : Plane) := 1 + p.1 * P.γ
def beta (p : Plane) := 1 + 2 * p.1
def k (p : Plane) := P.alpha p / beta p
def inner (w : Data) (p : Plane) := (w.zoom (P.k p)).scale (P.alpha p ^ 2)
def outer (p : Plane) := Static.data (P.W p)

structure Nice (p : Plane) : Prop where
  a : 0 < P.alpha p
  b : 0 < beta p
  scale : P.R < P.k p * (P.R + 1)
  pos : ∀ x, 1 ≤ P.offset x → 0 < P.W p x

lemma cd_alpha : ContDiff ℝ ∞ P.alpha := by unfold alpha; fun_prop
lemma cd_beta : ContDiff ℝ ∞ beta := by unfold beta; fun_prop

lemma cd_k (b : 0 < beta p) : ContDiffAt ℝ ∞ P.k p :=
  P.cd_alpha.contDiffAt.div cd_beta.contDiffAt b.ne'

lemma ev_nice : ∀ᶠ p in 𝓝 (0, 0), P.Nice p := by
  have a : 0 < P.alpha (0, 0) := by simp [alpha]
  have b : 0 < beta (0, 0) := by simp [beta]
  have c : P.R < P.k (0, 0) * (P.R + 1) := by simp [k, alpha, beta]
  filter_upwards [P.cd_alpha.continuous.continuousAt.eventually (lt_mem_nhds a),
    cd_beta.continuous.continuousAt.eventually (lt_mem_nhds b),
    ((P.cd_k b).continuousAt.mul continuousAt_const).eventually (lt_mem_nhds c),
    P.ev_pos] with p a b c d
  exact ⟨a, b, c, d⟩

variable (S : Seed P w)

include S in
lemma inner_cd (g : P.Nice p) :
    ContDiffAt ℝ ∞ (Function.uncurry (P.inner w)) (p, x) := by
  have a := (P.cd_alpha.contDiffAt.comp (p, x) contDiffAt_fst).pow 2
  have d := (P.cd_k g.b).comp (p, x) contDiffAt_fst
  have h := S.cd.contDiffAt.comp (p, x) (d.smul contDiffAt_snd)
  exact ((a.pow 2).smul h.fst).prodMk (a.smul (d.smul h.snd))

lemma outer_cd (n : x ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry P.outer) (p, x) :=
  (((P.jointW (p := p) n).pow 4).smul contDiffAt_const).prodMk contDiffAt_const

include S in
lemma overlap (g : P.Nice p) (l : 1 < P.offset x) (r : P.offset x < 15) :
    P.inner w p x = P.outer p x := by
  have pk : 0 < P.k p := div_pos g.a g.b
  have d : P.R + 1 < rad x := by unfold offset at l; linarith
  have tail : P.R ≤ rad (P.k p • x) := by
    rw [rad_smul, abs_of_pos pk]
    exact (g.scale.trans (mul_lt_mul_of_pos_left d pk)).le
  have n := P.ne (zero_lt_one.trans l)
  have h : P.W p x = P.alpha p * endW (P.k p • x) := by
    rw [W, P.A_inner n (by unfold offset at r; linarith),
      P.B_low (by linarith), mul_zero, add_zero]
    unfold endW mono invr
    rw [rad_smul, abs_of_pos pk, mul_inv]
    have z : P.alpha p * (P.k p)⁻¹ = beta p := by
      rw [k, inv_div, mul_div_cancel₀ _ g.a.ne']
    unfold alpha beta at *
    linear_combination -(rad x)⁻¹ * z / 2
  simp only [inner, Data.scale, Data.zoom, Data.h, Data.k, S.tail _ tail, outer, reference,
    Static.data, h, smul_zero, smul_smul, mul_pow, ← pow_mul]

def v (w : Data) (p : Plane) : Data := fun x =>
  if 1 < P.offset x then P.outer p x else P.inner w p x

lemma out (l : 1 < P.offset x) : P.v w p x = P.outer p x := ite_eq_left l

include S in
lemma inside (g : P.Nice p) (r : P.offset x < 15) :
    P.v w p x = P.inner w p x := by
  unfold v
  split
  · exact (P.overlap S g ‹_› r).symm
  · rfl

include S in
lemma zero : P.v w (0, 0) = w := by
  funext x
  unfold v
  split
  · rw [outer, P.init]
    exact (S.tail x (by rename_i h; unfold offset at h; linarith)).symm
  · simp [inner, k, alpha, beta, Data.scale, Data.zoom, Data.h, Data.k]

include S in
lemma tends (g : ∀ᶠ q in 𝓝 p, P.Nice q) :
    TendsCOn ∞ (𝓝 p) (P.v w) (P.v w p) univ := by
  intro x _
  apply joint
  have t := P.cont.continuousAt.comp (continuousAt_snd (p := (p, x)))
  by_cases l : 1 < P.offset x
  · exact (P.outer_cd (P.ne (zero_lt_one.trans l))).congr_of_eventuallyEq
      ((t.eventually (lt_mem_nhds l)).mono fun _ => P.out)
  · have r : P.offset x < 15 := by linarith
    exact (P.inner_cd S g.self_of_nhds).congr_of_eventuallyEq
      (((continuousAt_fst.eventually g).and (t.eventually (gt_mem_nhds r))).mono fun _ h =>
        P.inside S h.1 h.2)

include S in
lemma warm (g : P.Nice p) : Data.SmoothVac (P.inner w p) :=
  (S.toSmoothVac.zoom _).scale (pow_ne_zero _ g.a.ne')

include S in
lemma good (g : ∀ᶠ q in 𝓝 p, P.Nice q) : Patch.Good univ (P.v w p) := by
  refine ⟨fun _ h => (P.tends S g _ h).contDiffAt.contDiffWithinAt, ?_⟩
  have n := g.self_of_nhds
  intro x _
  by_cases l : 1 < P.offset x
  · exact (valid_data (n.pos x l.le)).congr (P.out l)
  · exact ((P.warm S n).vac x).toValidAt.congr (ite_eq_right l)

lemma time : EqOn (turn (P.v w p)) (P.v w p) P.U := by
  intro x hx
  rw [turn, P.out (by linarith [hx.1]), outer, Static.data]
  simp

lemma far (r : 80 ≤ P.offset x) : P.v w p x = reference x := by
  rw [P.out (by linarith), outer, Static.data, P.tail r]; rfl

abbrev tile (p : Plane) := model (1/2) p.2

lemma hole_gt (h : x ∈ P.hole) : 1 < P.offset x := by linarith [(P.in_hole h).1]

lemma tile_eq (h : x ∈ P.hole) : P.v w p x = Static.data (tile p) x := by
  rw [P.out (P.hole_gt h), outer, Static.data, P.implant h]; rfl

lemma tile_reg (g : P.Nice p) (h : x ∈ P.hole) : Regular (tile p) x :=
  regular_model (.inl (P.ne (zero_lt_one.trans (P.hole_gt h))))
    (by simpa only [P.implant h] using g.pos x (P.hole_gt h).le)

def slope (t : ℝ) : Source := fun x => (P.driver (t, 0) x, 0)

lemma jointSlope : ContDiff ℝ ∞ (Function.uncurry P.slope) := by
  have h {f : Plane → Field} (c : ContDiff ℝ ∞ (Function.uncurry f)) :
      ContDiff ℝ ∞ (fun z : ℝ × V 3 => ((f (z.1, 0) z.2, 0) : ℝ × V 3)) :=
    (c.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).prodMk contDiff_const
  exact h P.jointD

variable [SecondAPI]
include S

lemma in_zero (g : P.Nice p) (r : P.offset x < 15) :
    Res 0 (P.v w p) x = 0 := by
  rw [res_congr _ (((P.cont.continuousAt.eventually (gt_mem_nhds r))).mono fun _ => P.inside S g)]
  have v := (P.warm S g).vac x
  exact (vac_iff v.toValidAt).mp v

variable [CurvatureAPI] [Change.API]

lemma supp (g : P.Nice p) : Function.support (Res 0 (P.v w p)) ⊆ P.D := by
  intro x h
  have l : 15 ≤ P.offset x := not_lt.mp fun r => h (P.in_zero S g r)
  have r : P.offset x ≤ 80 := by
    by_contra! r
    apply h
    rw [res_congr _ ((P.cont.continuousAt.eventually (lt_mem_nhds r)).mono fun _ h => P.far h.le)]
    have v := (end_regular (P.ne (by linarith))).vac
    exact (vac_iff v.toValidAt).mp v
  refine P.intoD ⟨by linarith, by linarith⟩ fun z => h ?_
  rw [res_congr _ ((P.openHole.eventually_mem z).mono fun _ => P.tile_eq)]
  have v := (P.tile_reg g z).vac
  exact (vac_iff v.toValidAt).mp v

lemma axial {t : ℝ} (g : P.Nice (t, 0)) : Res 0 (P.v w (t, 0)) = t • P.slope t := by
  funext x
  rw [Pi.smul_apply, slope]
  by_cases l : 1 < P.offset x
  · have n := P.ne (zero_lt_one.trans l)
    rw [res_congr _ ((P.cont.continuousAt.eventually (lt_mem_nhds l)).mono fun _ => P.out),
      outer, Static.res (g.pos _ l.le) ((P.cd_W n).of_le (by decide)), ← lap, P.lap_axis n]
    exact Prod.ext (by simp [driver]; ring) (by simp)
  · have z : P.driver (t, 0) x = 0 := by
      by_contra h
      linarith [(P.driver_band h).1]
    rw [P.in_zero S g (by linarith), z]
    exact (smul_zero t).symm

def family (S : Seed P w) : Family w P.D P.U P.col where
  v := P.v w
  init := P.zero S
  live := P.ev_nice.eventually_nhds.mono fun _ g =>
    ⟨P.good S g, P.time, P.supp S g.self_of_nhds⟩
  tends := P.ev_nice.eventually_nhds.mono fun _ => P.tends S
  slope := P.slope
  axis := ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually P.ev_nice).mono fun _ =>
    P.axial S
  lead := fun _ _ => show TendsCAt _ _ _ (P.slope 0) _ from joint P.jointSlope.contDiffAt

end Profile

structure New (P : Profile) (w : Data) : Prop where
  good : Patch.Good univ w
  vacuum : Res 0 w = 0
  far : ∀ x, 100 ≤ P.offset x → w x = reference x
  none : ∀ y, AdjKernel 0 w y P.hole → EqOn y 0 P.hole

variable [Static.API] [Change.API] [Patch.API] {P : Profile} {w : Data}

lemma Seed.setup (S : Seed P w) : Nonempty (Job w P.D P.U P.col.space) := by
  refine post ?_ ⟨S.cd.contDiffOn, fun _ _ => (S.vac _).toValidAt⟩ (fun _ _ => S.cd.contDiffAt)
    P.region P.openU P.compact P.subD
  have d := P.col.detector P.region (fun x hx => by
    have h := (P.mem hx).1
    unfold Profile.offset at h
    linarith [P.pos])
  have e : EqOn w reference (interior P.D) := by
    intro x hx
    have h := (P.mem (interior_subset hx)).1
    unfold Profile.offset at h
    exact S.tail x (by linarith)
  exact ⟨d.cols, fun y g => d.detects y (g.congr isOpen_interior e)⟩

variable [SecondAPI] [CurvatureAPI]

lemma Seed.approx (S : Seed P w) {K : Set (V 3)} (c : IsCompact K) (j : ℕ)
    {ε : ℝ} (h : 0 < ε) :
    ∃ v, New P v ∧ CBall j K (v - w) ε := by
  obtain ⟨J⟩ := S.setup
  let F := P.family S
  have cb := cBall_sub (k := j) c
    (fun _ _ => ((F.near J).2 _ (mem_univ _)).of_le (WithTop.coe_le_coe.mpr le_top)) h

  have d : ∀ᶠ p in 𝓝 (0, 0), p.2 ≠ 0 → Simple (Profile.tile p) P.c :=
    let ev := eventually_nhdsWithin_iff.mp
      (simple_mono (m := 1/2) (r := P.R + 70) (by norm_num) (by linarith [P.pos]))
    (continuousAt_snd (p := ((0, 0) : Plane))).eventually ev
  obtain ⟨p, ⟨n, good, vac, e⟩, b, g, s⟩ :=
    ((F.success J).and_eventually (cb.and (P.ev_nice.and d))).exists
  change EqOn _ (P.v w p) _ at e
  refine ⟨_, ⟨good, vac, ?_, ?_⟩, b⟩
  · intro x hx
    exact (e (fun h => by linarith [(P.mem h).2])).trans (P.far (by linarith))
  · intro y a
    apply tilted_vanish n P.openHole P.conn (fun _ => P.tile_reg g) P.c_mem (s n)
    refine a.congr P.openHole (fun x hx =>
      (e (fun h => (not_lt.mpr h.2) hx)).trans (P.tile_eq hx))

end

/-!
# Static-seed insertion

Final repair, supported in the core and inner annulus, followed by
diagonal choice. Here the reference already contains a
symmetry-breaking germ and no columns are needed.
-/

open Constraint Patch PDE _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open Ultra

variable {w z : Data} {x : V 3}

lemma schr : Data.schwarzschild 1 = reference := by
  unfold Data.schwarzschild reference Static.data endW mono invr

  simp only [one_div, mul_inv]

namespace Profile

variable (P : Profile)

def ball (b : ℝ) := P.offset ⁻¹' Iic b
def openBall := P.offset ⁻¹' Iio 320
def K := P.ball 310

lemma ball_eq (b : ℝ) : P.ball b = {x | rad x ≤ b + P.R} :=
  Set.ext fun x => show rad x - P.R ≤ b ↔ _ from sub_le_iff_le_add

lemma c_ball (b : ℝ) : IsCompact (P.ball b) := by
  rw [P.ball_eq]
  exact isCompact_rad_le _

lemma patch [Patch.API] : Patch.Region (P.ball 300) := by
  have p : 0 < 300 + P.R := by linarith [P.pos]
  rw [P.ball_eq]
  convert Patch.API.shell p p using 1
  exact Set.ext fun x => ⟨fun h => ⟨rad_nonneg _, h⟩, fun h => h.2⟩

lemma op : IsOpen P.openBall := isOpen_Iio.preimage P.cont
lemma cK : IsCompact P.K := P.c_ball 310

lemma Ksub : P.K ⊆ P.openBall :=
  fun x h => show P.offset x < 320 from (show P.offset x ≤ 310 from h).trans_lt (by norm_num)
lemma sub : P.ball 300 ⊆ P.openBall :=
  fun x h => show P.offset x < 320 from (show P.offset x ≤ 300 from h).trans_lt (by norm_num)

lemma setup [Patch.API] (h : New P w) : Nonempty (Job w (P.ball 300) P.openBall ⊥) :=
  post (Patch.API.none P.patch (good_mono h.good (subset_univ _)) P.openHole
    ⟨_, P.c_mem⟩ (fun _ hx => (P.in_hole hx).2.le.trans (by norm_num)) h.none)
    (good_mono h.good (subset_univ _)) (fun _ _ => (contDiffOn_univ.mp h.good.smooth).contDiffAt)
    P.patch P.op ((P.c_ball 320).closure_of_subset (fun x hx => (show P.offset x < 320 from hx).le)) P.sub

/-- Smooth convex paste. -/
def cut (x : V 3) := Real.smoothTransition (P.offset x - 150)
def paste (w z : Data) : Data := fun x => (1 - P.cut x) • w x + P.cut x • z x

lemma paste_valid (g : w.ValidAt x) (h : z.ValidAt x) : (P.paste w z).ValidAt x := by
  have l : 0 ≤ P.cut x := Real.smoothTransition.nonneg _
  have r : P.cut x ≤ 1 := Real.smoothTransition.le_one _
  rcases lt_or_eq_of_le l with l | l
  · rcases lt_or_eq_of_le r with r | r
    · exact ⟨(g.pos.smul (sub_pos.mpr r)).add (h.pos.smul l),
        (g.symm.smul _).add (h.symm.smul _)⟩
    · exact h.congr (by simp [paste, r])
  · exact g.congr (by simp [paste, ←l])

lemma cd_cut (h : 100 < P.offset x) : ContDiffAt ℝ ∞ P.cut x :=
  Real.smoothTransition.contDiffAt.comp _
    (((contDiffAt_rad (P.ne (by linarith))).sub contDiffAt_const).sub contDiffAt_const)

lemma low_paste (h : P.offset x < 150) : P.paste w z x = w x := by
  rw [paste, cut, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

lemma high_paste (h : 300 < P.offset x) : P.paste w z x = z x := by
  rw [paste, cut, Real.smoothTransition.one_of_one_le (by linarith)]
  simp

structure Ready (L : ℝ) (v : Data) : Prop where
  good : Patch.Good P.openBall v
  free : ∀ x ∈ P.openBall, 300 < P.offset x → v.VacAtΛ L x

def err (L : ℝ) (v : Data) := P.openBall.indicator (-Res L v)

variable {v : Data} {L : ℝ}

lemma support (r : P.Ready L v) : Function.support (P.err L v) ⊆ P.ball 300 := by
  intro x h
  change P.offset x ≤ 300
  by_contra! l
  apply h
  by_cases m : x ∈ P.openBall
  · have g := r.free x m l
    have z := (res_zero_at L g.toValidAt).mpr ⟨g.ham, g.mom⟩
    rw [err, indicator_of_mem m, Pi.neg_apply, z, neg_zero]
  · exact indicator_of_notMem m _

lemma smooth [Change.API] (r : P.Ready L v) : ContDiff ℝ ∞ (P.err L v) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases h : x ∈ P.openBall
  · exact ((r.good.res_cd P.op L).neg.contDiffAt (P.op.mem_nhds h)).congr_of_eventuallyEq
      ((P.op.eventually_mem h).mono fun _ h => indicator_of_mem h _)
  · have z := mt (@sub P x) h
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [(P.c_ball 300).isClosed.isOpen_compl.eventually_mem z] with y hy
    exact Classical.byContradiction fun n => hy (P.support r n)

variable (J : Job w (P.ball 300) P.openBall ⊥)

structure Result (L : ℝ) (z out : Data) : Prop where
  reg : ∀ x ∈ P.openBall, ContDiffAt ℝ ∞ out x ∧ out.VacAtΛ L x
  eq : ∀ x, 300 < P.offset x → out x = z x

lemma fixed (s : J.Works L v (P.err L v))
    (e : ∀ x, 300 < P.offset x → v x = z x) :
    P.Result L z (v + J.corr L v (P.err L v)) := by
  let f := P.err L v
  have c := J.solves.good s
  have r : Res L (v + J.corr L v f) = f + Res L v :=
    sub_eq_iff_eq_add.mp (sub_eq_zero.mp (Submodule.mem_bot ℝ |>.mp (J.solves.col s)))
  constructor
  · intro x hx
    have valid := c.valid x hx
    have rr := (res_zero_at L valid).mp (by
      change Res _ (_ + J.corr _ _ f) _ = _
      rw [r, Pi.add_apply, show f x = -Res L v x from indicator_of_mem hx _, neg_add_cancel])
    exact ⟨c.smooth.contDiffAt (P.op.mem_nhds hx), valid, rr.1, rr.2⟩
  · intro x hx
    have zero : J.corr L v (P.err L v) x = 0 :=
      Classical.byContradiction fun n => hx.not_ge (J.solves.supp s n)
    rw [Pi.add_apply, zero, add_zero, e x hx]

variable [Request] [Design] [Scene]

def cosmo [UIdx] : ℝ := -3 * m ^ 2

def param (i : UIdx) : ℝ :=
  letI := i
  cosmo

lemma tend_param : Tendsto param uf (𝓝 0) := by
  have t : Tendsto (fun (i : UIdx) => letI := i; m) uf (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((Asymptotics.isLittleO_one_iff ℝ).mp (little_iff_isLittleO.mp (little_one_iff.mpr d_small)))
      (fun i => letI := i; m_pos.le)
      (fun i => letI := i; (m_lt_M.trans (M_lt_h.trans h_lt_d)).le)
  have h := (t.pow 2).const_mul (-3)
  rw [zero_pow (by decide), mul_zero] at h
  exact h

variable {Z : UIdx → Data} (N : New P w)
  (E : ∀ x, 0 < P.offset x → TracksAt ∞ (fun [i : UIdx] => Z i) reference x)
include N E

lemma paste_tends : TendsCOn ∞ uf (fun i => P.paste w (Z i)) w univ := by
  intro x _
  have t : TendsCAt ∞ uf (fun _ => w) w x :=
    (contDiffOn_univ.mp N.good.smooth).contDiffAt.tendsCAt
  by_cases h : 100 < P.offset x
  · have c := P.cd_cut h
    refine (((contDiffAt_const.sub c).tendsCAt.smul t).add
      (c.tendsCAt.smul (E x (by linarith)).tends)).congr (.of_forall fun _ => rfl) ?_
    filter_upwards [P.cont.continuousAt.eventually (lt_mem_nhds h)] with y hy
    rw [N.far y hy.le, ← add_smul, sub_add_cancel, one_smul]

  · have l : P.offset x < 150 := by linarith
    exact t.congr (((P.cont.continuousAt.tendsto.comp tendsto_snd).eventually
      (gt_mem_nhds l)).mono fun _ hy => (P.low_paste hy).symm) .rfl

variable [SecondAPI]

lemma ready : ∀ᶠ i in uf, P.Ready (param i) (P.paste w (Z i)) := by
  let B := P.offset ⁻¹' Icc 100 320
  have c : IsCompact B :=
    (P.c_ball 320).of_isClosed_subset (isClosed_Icc.preimage P.cont) fun _ h => h.2
  have g : ∀ᶠ i in uf, ∀ x ∈ B, ContDiffAt ℝ ∞ (Z i) x ∧ (Z i).VacAtΛ (param i) x :=
    c.eventually_all fun x h =>
      (E x (by linarith [h.1])).regular
  filter_upwards [g] with i a
  have s (x) (hx : x ∈ P.openBall) : ContDiffAt ℝ ∞ (P.paste w (Z i)) x ∧
      Data.ValidAt (P.paste w (Z i)) x := by
    have d := (contDiffOn_univ.mp N.good.smooth).contDiffAt (x := x)
    have v := N.good.valid x (mem_univ _)
    by_cases h : 100 < P.offset x
    · obtain ⟨dz, vac⟩ := a x ⟨h.le, le_of_lt hx⟩
      have k := P.cd_cut h
      exact ⟨((contDiffAt_const.sub k).smul d).add (k.smul dz), P.paste_valid v vac.toValidAt⟩
    · have l : P.offset x < 150 := by linarith
      exact ⟨d.congr_of_eventuallyEq ((P.cont.continuousAt.eventually (gt_mem_nhds l)).mono
        fun _ => P.low_paste), v.congr (P.low_paste l)⟩

  refine ⟨⟨fun x hx => (s x hx).1.contDiffWithinAt, fun x hx => (s x hx).2⟩, ?_⟩
  intro x hx h
  exact (a x ⟨by linarith, le_of_lt hx⟩).2.congr
    ((P.cont.continuousAt.eventually (lt_mem_nhds h)).mono fun _ => P.high_paste)

variable [Change.API] [Patch.API]

lemma after_new (j : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in uf, ∃ out, P.Result (param i) (Z i) out ∧ CBall j P.K (out - w) ε := by
  obtain ⟨J⟩ := P.setup N
  have r := P.ready N E
  let v i := P.paste w (Z i)
  let f i := P.err (param i) (v i)
  have tv (x) : TendsCAt ∞ uf v w x := P.paste_tends N E x (mem_univ x)
  have tf : TendsCOn ∞ uf f 0 (P.ball 300) := by
    intro x hx
    have h := res_tendsCAt le_rfl P.op (P.sub hx) J.good (r.mono fun _ b => b.good)
      (tv x) tend_param
    refine h.neg.congr ((tendsto_snd.eventually (P.op.eventually_mem (P.sub hx))).mono
      fun y m => (indicator_of_mem m (-Res (param y.1) (v y.1))).symm) ?_
    simp [N.vacuum]
    exact .rfl
  obtain ⟨live, t⟩ := J.small_tends (fun x _ => tv x) tend_param tf
    (r.mono fun _ g => ⟨g.good, P.smooth g, P.support g⟩)
  let out i := v i + J.corr (param i) (v i) (f i)
  have s : TendsCOn j uf out w P.K := by
    intro x _
    have c := (tv x).add (t x (mem_univ x))
    simp only [Pi.zero_apply, add_zero] at c
    exact c.of_le (WithTop.coe_le_coe.mpr le_top)
  filter_upwards [live, cBall_sub P.cK s p] with i a b
  exact ⟨_, P.fixed J a (fun _ => P.high_paste), b⟩

omit N

variable [Static.API] [CurvatureAPI]

lemma any_step (S : Seed P w) (j : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in uf, ∃ out, P.Result (param i) (Z i) out ∧ CBall j P.K (out - w) ε := by
  obtain ⟨w', n, b⟩ := S.approx P.cK j (half_pos p)
  filter_upwards [P.after_new n E j (half_pos p)] with i ⟨out, g, c⟩
  exact ⟨out, g, by simpa using c.add b⟩

lemma diag (S : Seed P w) :
    ∃ out : UIdx → Data, (∀ᶠ i in uf, P.Result (param i) (Z i) (out i)) ∧
      ∀ j ε, 0 < ε → ∀ᶠ i in uf, CBall j P.K (out i - w) ε := by
  let ok : Hy (ℕ → Data → Prop) := fun [i : UIdx] j o =>
    P.Result (param i) (Z i) o ∧ CBall j P.K (o - w) (1 / (j + 1 : ℝ))
  have c (j) : Ev (∃ o, ∀ k ≤ j, ok k o) := by
    have p : 0 < 1 / (j + 1 : ℝ) := by positivity
    exact (P.any_step E S j p).mono fun i ⟨o, g, b⟩ =>
      ⟨o, fun _ hk => ⟨g, (b.lower hk).mono (by gcongr)⟩⟩
  obtain ⟨o, h⟩ := sat ok c
  refine ⟨@o, (h 0).mono (fun g => g.1), ?_⟩

  intro j ε p
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt p
  exact (h (max j k)).mono fun g =>
    (g.2.lower (le_max_left ..)).mono ((one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (le_max_right ..)) _)).trans hk.le)

lemma track (S : Seed P w) :
    ∃ out : Hy Data, (∀ x, TracksAt ∞ out w x) ∧
      Ev (∀ x, 300 < P.offset x → out x = Z inferInstance x) := by
  obtain ⟨o, g, c⟩ := P.diag E S
  refine ⟨fun [i : UIdx] => o i, fun x => ?_, g.mono fun _ a => a.eq⟩
  by_cases hx : P.offset x < 310
  · have l : P.K ∈ 𝓝 x := P.cont.continuousAt (ge_mem_nhds hx)
    exact ⟨.of_forall_nat le_rfl fun j hj => tend_sub (c j) l (S.cd.contDiffAt.of_le hj),
      ((tendsto_fst.eventually g).and (tendsto_snd.eventually l)).mono fun _ h =>
        h.1.reg _ (P.Ksub h.2)⟩
  · have t := E x (by linarith)
    have a {y} (hy : 300 < P.offset y) := P.cont.continuousAt.eventually (lt_mem_nhds hy)
    have b := a (by linarith : 300 < P.offset x)
    have d := (tendsto_fst.eventually g).and (tendsto_snd.eventually b)
    refine ⟨t.tends.congr (d.mono fun _ h => (h.1.eq _ h.2).symm) ?_, (d.and t.regular).mono ?_⟩

    · exact b.mono fun _ hy => (S.tail _ (by unfold offset at hy; linarith)).symm
    · rintro ⟨i, y⟩ ⟨⟨r, l⟩, cd, vac⟩
      have eq : o i =ᶠ[𝓝 y] Z i := (a l).mono r.eq
      exact ⟨cd.congr_of_eventuallyEq eq, vac.congr eq⟩

end Profile

theorem makeInsertAPI [Static.API] [Change.API] [CurvatureAPI] [SecondAPI] [Patch.API] :
    InsertAPI := by
  constructor
  intro _ _ _ s z seed ext
  have r := seed.radius
  let P : Profile := ⟨s.R, by linarith⟩
  have S : Seed P s.d :=
    ⟨seed.toSmoothVac, fun x hx => (seed.tail x hx).trans (congrFun schr x)⟩
  rw [schr] at ext
  obtain ⟨out, g, e⟩ := P.track (Z := @z) (fun x hx => ext x (sub_pos.mp hx)) S
  exact ⟨out, g, e.mono fun h x hx => h x (show 300 < rad x - s.R by linarith)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Direct.Implant.makeInsertAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Implant

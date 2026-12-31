module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.OnFiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Cartoon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reading variation

Ci4.3: the sensor reads a transverse derivative of a ray integral.
We need two things about this primitive:

* In bounded time it is continuous for the metric (`C²`), perturbation
  (`C¹`) and ray launch data (through one derivative).
* It is differentiable in the end time. We use this for estimating tails.

Also, a trapped sequence leads to trapping in the limit (and hence
convergence of the readings) provided the metrics are converging on
an open set containing the trap and the limiting launch has nonzero
momentum. Use this on fixed finite subsegments (`tends_reading_disc`).

`Fades.hear`: put the estimates and convergence together about an
echo, on one of the two wings of the sensor. Under the given field
and launch convergence and decay of ray variations, limit
readings on sufficiently long (standard) segments approximate the
readings on actual long legs. We do this "on fibers" at the model
level YY (cf. `Ultra.OnFiber`); see also `Heard.zero` for passing a
vanishing sensor reading to its limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Acoustic

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll

section

open Bichar _root_.Filter _root_.Set
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev AimPath := ℝ → Phase

def reading (g m : Met) (s : ℝ) (p : AimPath) (t : ℝ) : ℝ :=
  deriv (fun x => action g m s (p x) t) 0

def density (g m : Met) (s : ℝ) (p : AimPath) (t : ℝ) : ℝ :=
  deriv (fun x => actionRate g m t (ray g s (p x) t)) 0

lemma reading_self (g m : Met) (s : ℝ) (p : AimPath) :
    reading g m s p s = 0 := by simp [reading, action]

section primitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s t : ℝ} {e : E} {f : E × ℝ → ℝ}

def prim (s : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) : ℝ :=
  ∫ t in s..z.2, f (z.1, t)

def Band (s : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) : Prop :=
  ∀ t ∈ uIcc s z.2, ContDiffAt ℝ 1 f (z.1, t)

variable (hf : Band s f (e, t))
include hf

lemma band_near :
    ∀ᶠ z in 𝓝 (e, t), Band s f z :=
  Evolution.eventually_uIcc tendsto_const_nhds continuous_snd.continuousAt (fun u h =>
    ((continuous_fst.continuousAt.tendsto.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually
      ((hf u h).eventually (by simp)))

lemma prim_diff :
    DifferentiableAt ℝ (prim s f) (e, t) ∧ fderiv ℝ (prim s f) (e, t) (0, 1) = f (e, t) := by
  have h : ContDiffAt ℝ 1 (prim s f) (e, t) :=
    (contDiffAt_const.integral contDiffAt_snd
      (fun u hu => cdComp (contDiffAt_fst.fst.prodMk contDiffAt_snd) (hf u hu))
      (by simp))
  have d := h.differentiableAt (by simp)
  refine ⟨d, ((d.hasFDerivAt).comp_hasDerivAt t (f := fun u => (e, u))
    ((hasDerivAt_const t e).prodMk (hasDerivAt_id' t))).unique ?_⟩
  have a (u) (hu : u ∈ uIcc s t) : ContDiffAt ℝ 1 (fun u => f (e, u)) u :=
    cdComp (contDiffAt_const.prodMk contDiffAt_id) (hf u hu)
  refine intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable fun u hu => (a u hu).continuousAt.continuousWithinAt)
    ?_ (a t right_mem_uIcc).continuousAt
  obtain ⟨_, g, o, m⟩ := mem_nhds_iff.mp ((a t right_mem_uIcc).eventually (by simp))
  refine ContinuousAt.stronglyMeasurableAtFilter o (fun _ h => ?_) _ m
  specialize g h
  simp only [mem_ofPred_eq] at g
  exact g.continuousAt

omit hf in
lemma prim_tangent {p : ℝ → E} (hp : DifferentiableAt ℝ p 0)
    (hf : Band s f (p 0, t)) :
    HasDerivAt (fun t => deriv (fun x => prim s f (p x, t)) 0)
      (deriv (fun x => f (p x, t)) 0) t := by
  have intro' {g : E × ℝ → ℝ} {u : ℝ} (h : DifferentiableAt ℝ g (p 0, u)) :
      deriv (fun x => g (p x, u)) 0 = fderiv ℝ g (p 0, u) (deriv p 0, 0) :=
    (h.hasFDerivAt.comp_hasDerivAt 0 (f := fun x => (p x, u))
      (hp.hasDerivAt.prodMk (hasDerivAt_const _ _))).deriv
  have c := hf _ right_mem_uIcc
  have h := mixed (t := t) (c := fun u => (p 0, u)) c (.of_forall fun _ =>
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    ((band_near hf).mono fun _ => prim_diff)
  rw [intro' (c.differentiableAt (by simp))]
  refine ((ContinuousLinearMap.apply ℝ ℝ (deriv p 0, 0)).hasFDerivAt.comp_hasDerivAt t
    h).congr_of_eventuallyEq ?_
  exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (band_near hf)).mono fun _ g => intro' (prim_diff g).1

end primitive

variable {g m : Met} {s t : ℝ} {p : AimPath}
variable {ι : Type*} {l : Filter ι} {G M : ι → Met}

structure RateLimit (l : Filter ι) (G M : ι → Met) (g m : Met) (z : V 4) : Prop where
  metric : TendsCAt 2 l G g z
  regular : ∀ᶠ y in l ×ˢ 𝓝 z, Bichar.Regular (G y.1) y.2
  perturb : TendsCAt 1 l M m z

def play (g m : Met) (s : ℝ) (x : Phase × ℝ) :=
  actionRate g m x.2 (ray g s x.1 x.2)

lemma tends_play {e : Phase} (h : Lives g s e t)
    (lim : Along g s e t (RateLimit l G M g m)) :
    TendsCAt 1 l (fun i => play (G i) (M i) s) (play g m s) (e, t) := by
  have d := (h.tends le_rfl (by simp) (fun u hu => (lim u hu).metric)
    (fun u hu => (lim u hu).regular)).1
  have r := ((tendsCAt_fixed (c := s)).prodMk (tendsCAt_id (x := (e, t)))).andThen d
  have z := (tendsCAt_snd.prodMk r.fst).andThen
    (txCLE 3).contDiff.contDiffAt.tendsCAt
  exact ((z.andThen (lim.finish.metric.of_le (by norm_num))).prodMk
    (r.snd.prodMk (z.andThen lim.finish.perturb))).andThen
      (cd_hamVar h.finish.1.sliced h.finish.2).tendsCAt

lemma deriv_reading (h : Lives g s (p 0) t) (hp : DifferentiableAt ℝ p 0)
    (hm : Along g s (p 0) t (fun z => ContDiffAt ℝ 1 m z)) :
    HasDerivAt (reading g m s p) (density g m s p t) t := by
  have lim : Along g s (p 0) t (RateLimit (pure ()) (fun _ => g) (fun _ => m) g m) := by
    intro u hu
    have r := (h.sub hu).finish.1
    exact ⟨r.cd.tendsCAt, tendsto_snd.eventually r.eventually, (hm u hu).tendsCAt⟩
  exact prim_tangent (s := s) (f := play g m s) hp fun _ hu =>
    (tends_play (h.sub hu) (lim.sub hu)).contDiffAt

structure LaunchLimit (l : Filter ι) (P : ι → AimPath) (p : AimPath) : Prop where
  diff : DifferentiableAt ℝ p 0
  regular : ∀ᶠ i in l, DifferentiableAt ℝ (P i) 0
  origin : Tendsto (fun i => P i 0) l (𝓝 (p 0))
  tangent : Tendsto (fun i => deriv (P i) 0) l (𝓝 (deriv p 0))

variable {P : ι → AimPath}

lemma tends_reading (h : Lives g s (p 0) t)
    (lim : Along g s (p 0) t (RateLimit l G M g m))
    (hp : LaunchLimit l P p) :
    Tendsto (fun i => reading (G i) (M i) s (P i) t) l (𝓝 (reading g m s p t)) := by
  have d : TendsCAt 1 l (fun i e => action (G i) (M i) s e t)
      (fun e => action g m s e t) (p 0) :=
    (tendsCAt_fixed (c := s)).integral (tendsCAt_fixed (c := t))
      (fun u hu => tends_play (h.sub hu) (lim.sub hu)) (by simp)
  have r {p : AimPath} {g m : Met} (dp : DifferentiableAt ℝ p 0)
      (d : ContDiffAt ℝ 1 (fun e => action g m s e t) (p 0)) :
      reading g m s p t = fderiv ℝ (fun e => action g m s e t) (p 0) (deriv p 0) :=
    ((d.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dp.hasDerivAt).deriv
  rw [r hp.diff d.contDiffAt]
  have e := tendsto_id.prodMk hp.origin
  have c := (continuous_fst.continuousAt.clm_apply continuous_snd.continuousAt).tendsto.comp
    (((d.tendsto_fderiv le_rfl).comp e).prodMk_nhds hp.tangent)
  refine c.congr' ?_
  filter_upwards [hp.regular, e.eventually (d.eventually_contDiffAt le_rfl (by simp))] with i a b
  exact (r a b).symm

lemma tends_reading_compact [l.NeBot] {U K : Set (V 4)}
    (ho : IsOpen U) (hk : IsCompact K) (hK : K ⊆ U)
    (hr : ∀ z ∈ U, Bichar.Regular g z)
    (lim : ∀ z ∈ U, RateLimit l G M g m z)
    (hp : LaunchLimit l P p) (ne : (p 0).2 ≠ 0)
    (h : ∀ᶠ i in l, Through (G i) K s (P i 0) t) :
    Tendsto (fun i => reading (G i) (M i) s (P i) t) l (𝓝 (reading g m s p t)) := by
  have a := hK (hk.isClosed.mem_of_tendsto (((txCLE 3).continuous.tendsto _).comp
    ((tendsto_const_nhds (x := s)).prodMk_nhds hp.origin.fst_nhds)) (h.mono fun _ h => h.start))
  have ht : Through g U s (p 0) t := by
    refine trap_compact hk (fun z m => hr z (hK m)) ho hK isPreconnected_uIcc
      left_mem_uIcc right_mem_uIcc ⟨hr _ a, ne⟩ a ?_
    intro u hu b
    have c := (b.lives.tends le_rfl (by simp) (fun v hv => (lim _ (b.mem v hv)).metric)
      (fun v hv => (lim _ (b.mem v hv)).regular)).1.tendsto.comp
        (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds
          (hp.origin.prodMk_nhds tendsto_const_nhds)))
    exact hk.isClosed.mem_of_tendsto (((txCLE 3).continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds c.fst_nhds)) (h.mono fun _ h => h.mem _ hu)
  exact tends_reading ht.lives (fun v hv => lim _ (ht.mem v hv)) hp

def disc (r : ℝ) : Set (V 4) := {z | rad (sp z) ≤ r}

lemma tends_reading_disc [l.NeBot] {U : Set (V 4)} {r : ℝ}
    (ho : IsOpen U) (hK : disc r ⊆ U)
    (hr : ∀ z ∈ U, Bichar.Regular g z)
    (lim : ∀ z ∈ U, RateLimit l G M g m z)
    (hp : LaunchLimit l P p) (ne : (p 0).2 ≠ 0)
    (h : ∀ᶠ i in l, Through (G i) (disc r) s (P i 0) t) :
    Tendsto (fun i => reading (G i) (M i) s (P i) t) l (𝓝 (reading g m s p t)) := by
  have b : IsCompact {x : V 3 | rad x ≤ r} :=
    (isCompact_closedBall (0 : V 3) r).of_isClosed_subset
      (isClosed_le continuous_rad continuous_const) fun x m => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_rad x).trans m
  refine tends_reading_compact ho ((isCompact_uIcc (a := s) (b := t)).prod b |>.image
    (txCLE 3).continuous) ?_ hr lim hp ne (h.mono fun _ h =>
      ⟨h.lives, fun u hu => ⟨(_, _), ⟨hu, ?_⟩, rfl⟩⟩)
  · rintro _ ⟨⟨t, x⟩, ⟨-, m⟩, rfl⟩
    apply hK
    simpa only [disc, mem_ofPred_eq, txCLE_apply, sp_tx]
  · have m := h.mem u hu
    simpa only [disc, mem_ofPred_eq, sp_tx] using m

lemma through_disc_shift {r a : ℝ} {e : Phase} :
    Through (Bichar.shift a g) (disc r) s e t ↔ Through g (disc r) (s + a) e (t + a) :=
  through_shift a (by simp [disc, sp_add])

lemma reading_shift (a : ℝ) :
    reading (Bichar.shift a g) (Bichar.shift a m) s p t = reading g m (s + a) p (t + a) := by
  unfold reading action
  conv => rhs; arg 1; ext; rw [← intervalIntegral.integral_comp_add_right]
  simp only [ray_shift, actionRate, shift_tx]

end

/-! ## Scalar tail estimates and two-limit passages -/

section
open _root_.Filter _root_.Set Real
open scoped Topology

private lemma fence {a b : ℝ} {f f' g g' : ℝ → ℝ} (h : a ≤ b)
    (d : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x ∧ |f' x| ≤ g' x)
    (e : ∀ x, HasDerivAt g (g' x) x) :
    |f b - f a| ≤ g b - g a :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun x => f x - f a)
    (fun x m => ((d x m).1.sub_const _).continuousAt.continuousWithinAt)
    (fun x m => ((d x (Ico_subset_Icc_self m)).1.sub_const _).hasDerivWithinAt)
    (B := fun x => g x - g a) (by simp) (fun x => (e x).sub_const _)
    (fun x m => (d x (Ico_subset_Icc_self m)).2) (right_mem_Icc.mpr h)

variable {s t C : ℝ} {f g : ℝ → ℝ}

def Quiet (s t : ℝ) (f : ℝ → ℝ) (C : ℝ) :=
  ∀ x ∈ uIcc s t, |f t - f x| ≤ C * exp (-|x - s|)

lemma quiet (pos : 0 ≤ C)
    (d : ∀ x ∈ uIcc s t, HasDerivAt f (g x) x ∧ |g x| ≤ C * exp (-|x - s|)) :
    Quiet s t f C := by
  intro x hx
  rcases le_total s t with h | h
  · rw [uIcc_of_le h] at d hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1), neg_sub]
    refine (fence (g := fun y => -(C * exp (s - y))) (g' := fun y => C * exp (s - y))
      (f' := g) hx.2 ?_ ?_).trans (by
        rw [neg_sub_neg]
        exact sub_le_self _ (by positivity))
    · intro y m
      simpa only [abs_of_nonneg (sub_nonneg.mpr (hx.1.trans m.1)), neg_sub] using
        d y ⟨hx.1.trans m.1, m.2⟩
    · intro y
      simpa using! (((hasDerivAt_id' y).const_sub s).exp.const_mul C).neg
  · rw [uIcc_of_ge h] at d hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_neg, abs_sub_comm]
    refine (fence (g := fun y => C * exp (y - s)) (g' := fun y => C * exp (y - s))
      (f' := g) hx.1 ?_ ?_).trans (sub_le_self _ (by positivity))
    · intro y m
      simpa only [abs_of_nonpos (sub_nonpos.mpr (m.2.trans hx.2)), neg_neg] using
        d y ⟨m.1, m.2.trans hx.2⟩
    · intro y
      simpa using! ((hasDerivAt_id' y).sub_const s).exp.const_mul C

lemma Quiet.bound (h : Quiet s t f C) (e : f s = 0) : |f t| ≤ C := by
  simpa [e] using h s left_mem_uIcc

variable {ι : Type*} {l : Filter ι} {a b : ι → ℝ}

def Heard (l : Filter ι) (d : Filter ℝ) (a : ι → ℝ) (f : ℝ → ℝ) :=
  ∀ ε > 0, ∀ᶠ x in d, ∀ᶠ i in l, dist (a i) (f x) < ε

lemma Heard.zero {d e} [l.NeBot] (h : Heard l d a f) (g' : Heard l e b g)
    (t : Tendsto (fun i => a i - b i) l (𝓝 0)) :
    Tendsto (fun x => f x.1 - g x.2) (d ×ˢ e) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have v : 0 < ε / 3 := by positivity
  filter_upwards [tendsto_fst.eventually (h _ v), tendsto_snd.eventually (g' _ v)]
    with ⟨x, y⟩ p q
  obtain ⟨i, ⟨hx, hy⟩, hi⟩ := ((p.and q).and (Metric.tendsto_nhds.mp t _ v)).exists
  dsimp only at *
  simpa [Real.dist_eq, sub_zero] using
    ((dist_triangle4 (f x) (a i) (b i) (g y)).trans_lt (by
      rw [dist_comm (f x)]
      simp only [Real.dist_eq, sub_zero] at *
      linarith) : dist (f x) (g y) < ε)

def wing : Bool → Filter ℝ
  | true => atTop
  | false => atBot

lemma Quiet.shift (d : ℝ) (h : Quiet (s + d) (t + d) f C) :
    Quiet s t (fun x => f (x + d)) C := by
  intro x hx
  simpa using h (x + d) (by simpa only [mem_uIcc, add_le_add_iff_right] using hx)

variable {w : Bool} {T : ι → ℝ}

lemma broad (h : Tendsto T l (wing w)) :
    ∀ᶠ x in wing w, ∀ᶠ i in l, x ∈ uIcc s (T i) := by
  cases w
  · refine (eventually_le_atBot s).mono fun x hx => ?_
    exact (h.eventually (eventually_le_atBot x)).mono fun _ hi =>
      mem_uIcc.mpr (.inr ⟨hi, hx⟩)
  · refine (eventually_ge_atTop s).mono fun x hx => ?_
    exact (h.eventually (eventually_ge_atTop x)).mono fun _ hi =>
      mem_uIcc.mpr (.inl ⟨hx, hi⟩)

lemma heard {F : ι → ℝ → ℝ} (h : Tendsto T l (wing w))
    (q : ∀ᶠ i in l, Quiet s (T i) (F i) C ∧ a i = F i (T i))
    (fin : ∀ x, (∀ᶠ i in l, x ∈ uIcc s (T i)) → Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Heard l (wing w) a f := by
  intro ε hε
  have d : Tendsto (fun x => |x - s|) (wing w) atTop := by
    cases w
    · exact tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
    · exact tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have b : Tendsto (fun x => C * exp (-|x - s|)) (wing w) (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp d).const_mul C
  filter_upwards [b.eventually (eventually_lt_nhds (half_pos hε)), broad (s := s) h] with x b hx
  filter_upwards [hx, q, Metric.tendsto_nhds.mp (fin x hx) _ (half_pos hε)] with i m q d
  rw [q.2]
  exact dist_triangle _ (F i x) _ |>.trans_lt (by
    simpa using add_lt_add ((show dist (F i (T i)) (F i x) < _ from
      (q.1 _ m).trans_lt b)) d)

end

/-! ## The decoded variation and locality of readings -/

section
open scoped Ultra.UPar

open Bichar _root_.Filter _root_.Set Ultra Param
open Ch (picture)
open EAlg.Reduced
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev vary (u m : Fld) : Met := fun x => fderiv ℝ decode (u x) (m x)
abbrev record (u m : Fld) := reading (picture u) (vary u m)

lemma decode_scale (u : EAlg.Ten ℝ) : fderiv ℝ decode u scale = (2 : ℝ) • decode u := by
  rw [fderiv_decode, lift_scale, map_smul, smul_comm]
  rfl

lemma action_eq {u m n : Fld} {s t : ℝ} {e : Phase}
    (h : Lives (picture u) s e t)
    (g : Along (picture u) s e t (fun z => ∃ c : ℝ, m z = n z + c • scale)) :
    action (picture u) (vary u m) s e t = action (picture u) (vary u n) s e t := by
  refine intervalIntegral.integral_congr fun v hv => ?_
  obtain ⟨c, k⟩ := g v hv
  have l := (h.sub hv).finish
  unfold event at k
  rw [actionRate, actionRate, vary, k, map_add, map_smul, decode_scale, hamVar_add,
    hamVar_smul, hamVar_smul, hamVar, hamVar, tang_null l.1.sliced l.2]
  simp

def port : Set (V 4) := {z | rad (sp z) < 0.130}

lemma open_port : IsOpen port :=
  isOpen_lt (continuous_rad.comp continuous_id.sp) continuous_const

lemma disc_port : disc 0.1289 ⊆ port :=
  fun z m => (show rad (sp z) ≤ 0.1289 from m).trans_lt (by norm_num : (0.1289 : ℝ) < 0.130)

lemma record_eq {u m n : Fld} {s t : ℝ} {p : AimPath} (d : ContinuousAt p 0)
    (h : Through (picture u) (disc 0.1289) s (p 0) t)
    (g : ∀ z ∈ port, z 0 ∈ uIcc s t → ∃ c : ℝ, m z = n z + c • scale) :
    record u m s p t = record u n s p t := by
  refine EventuallyEq.deriv_eq ?_
  have b : ∀ᶠ x in 𝓝 0, Through (picture u) port s (p x) t :=
    (tendsto_const_nhds.prodMk_nhds (d.tendsto.prodMk_nhds tendsto_const_nhds)).eventually
      ((h.mono disc_port).eventually open_port)
  exact b.mono fun _ h => action_eq h.lives fun v m => g _ (h.mem v m) m

/-! ## Bound on density -/

local notation "ly" => Budget.level YY

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

structure Speed (p : Hy (ℝ → E)) (k : Hy ℝ) : Prop where
  diff : Ev (DifferentiableAt ℝ p 0)
  bound : ‖deriv p 0‖ ≲[ly] k

namespace Speed
open scoped Ultra.Grow
variable {p : Hy (ℝ → E)} {k l : Hy ℝ} (h : Speed p k)
include h

lemma has : Ev (HasDerivAt p (deriv p 0) 0) := h.diff.mono fun d => d.hasDerivAt

lemma mono (e : k ≲[ly] l) : Speed p l := ⟨h.diff, h.bound.trans e⟩

omit h in
lemma mk' {d : Hy E} (e : Ev (HasDerivAt p d 0)) (b : ‖d‖ ≲[ly] k) : Speed p k :=
  ⟨e.mono fun d => d.differentiableAt, .trans (.of_ev_eq (e.mono fun d => congrArg norm d.deriv)) b⟩

lemma prod {q : Hy (ℝ → F)} (g : Speed q k) : Speed (fun x => (p x, q x)) k :=
  .mk' (filter_all _ => (¡h.has).prodMk ¡g.has) (h.bound.max g.bound)

lemma smul (c : Hy ℝ) : Speed (fun x => c • p x) (c * k) := by
  refine .mk' (h.has.mono fun d => d.const_smul c) ?_
  simp only [norm_smul, Real.norm_eq_abs]
  exact .mul (by ugrow []) h.bound

lemma map {f : Hy (E → F)} (j : JetAt ly 1 1 f (p 0)) : Speed (fun x => f (p x)) k := by
  refine .mk' (filter_all _ => ((¡j.cd).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 ¡h.has) ?_
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (ContinuousLinearMap.le_opNorm _ _))) ?_
  simpa only [one_mul] using (j.fderiv (k := 0)).val.mul h.bound

lemma congr {q : Hy (ℝ → E)} (e : Ev (p = q)) : Speed q k :=
  .mk' (filter_all _ => show HasDerivAt q (deriv p 0) 0 from by rw [← ¡e]; exact ¡h.has) h.bound

end Speed
end

local notation "InkVar" => EAlg.Ten ℝ

def markRate (z : InkVar × V 3 × InkVar) :=
  hamVar (decode z.1) z.2.1 (fderiv ℝ decode z.1 z.2.2)

lemma mark_cd (z : InkVar × V 3 × InkVar) (h : Good z.1) (p : z.2.1 ≠ 0) :
    ContDiffAt ℝ 1 markRate z := by
  have j : ContDiffAt ℝ (1 + 1) decode z.1 := decode_cd contDiffAt_id
  have v := (j.fderiv_right le_rfl).comp z contDiffAt_fst
  exact cdComp ((decode_cd contDiffAt_fst).prodMk
    (contDiffAt_snd.fst.prodMk (v.clm_apply contDiffAt_snd.snd)))
      (cd_hamVar ((sliced_decode _).mpr h) p)

lemma mark_rate (u m : Fld) (t : ℝ) (e : Phase) (c d : ℝ)
    (hc : 0 < c) (hd : 0 < d) :
    (c * d) • markRate (u (tx t e.1), c⁻¹ • e.2, d⁻¹ • m (tx t e.1)) =
      actionRate (picture u) (vary u m) t e := by
  rw [smul_eq_mul, markRate, map_smul, hamVar_smul, mul_assoc, mul_inv_cancel_left₀ hd.ne']
  change c * actionRate (picture u) (vary u m) t (rescale c⁻¹ e) = _
  rw [actionRate_rescale _ _ _ _ (inv_pos.mpr hc), mul_inv_cancel_left₀ hc.ne']

lemma warm_unit (p : Hy (V 3)) (h : Ev (‖p‖ = 1)) : Warm (· ≠ 0) p := by
  refine (Warm.of_compact (.const (Metric.sphere 0 1))
    (.of_forall (by intro; exact isCompact_sphere ..))
    (x := p) ?_).mono ?_
  · simpa only [Metric.mem_sphere, dist_zero_right]
  · exact .of_forall (by intro i x h; rintro rfl; simp at h)

/-- Sensitivity of the action rate at a fixed time. To deal with potentially
tiny frequency `c`, first use the positive homogeneous dependence on
momentum to pass to the normalized rate, with size parameter
for ray variations adjusted by the factor b/c (here b controls
one and c). Thus returning to actual frequencies costs in total
a factor b. -/
lemma Speed.tail (u m : Hy Fld) (t : Hy ℝ) {q : Hy (ℝ → Phase)}
    {a b d : Hy ℝ} (hd : Ev (0 < d)) (hb : Ev (1 ≤ b))
    (hp : Speed q a) (nz : Ev ((q 0).2 ≠ 0)) (freq : ‖(q 0).2‖ ≲[ly] b)
    (hu : JetAt ly 1 1 u (tx t (q 0).1)) (safe : Warm Good (u (tx t (q 0).1)))
    (hm : JetAt ly 1 d m (tx t (q 0).1)) :
    Speed (fun x => actionRate (picture u) (vary u m) t (q x)) (a * b * d) := by
  let c : Hy ℝ := ‖(q 0).2‖
  have hc : Ev (0 < c) := nz.mono norm_pos_iff.mpr
  have w := warm_unit (c⁻¹ • (q 0).2) (hc.mono fun h => by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le]
    exact inv_mul_cancel₀ h.ne')
  have jm := (hm.const_smul (.refl (d⁻¹))).mono (.of_ev_eq
    (hd.mono fun h => inv_mul_cancel₀ h.ne'))
  have j := (safe.prodMk (w.prodMk (Warm.of_lim jm.val))).jetAt (.const markRate)
    (.const 1) (.of_forall (by intro i z h; exact mark_cd z h.1 h.2.1))
  have l : 1 ≲[ly] c⁻¹ * b :=
    .trans (.of_ev_eq (hc.mono fun h => (inv_mul_cancel₀ h.ne').symm)) (.mul (.refl _) freq)
  have x : Speed (fun x => tx t (q x).1) ((c⁻¹ * b) * a) := by
    refine .mk' (hp.has.mono fun d => (hasDerivAt_const _ t).tx d.fst) (.trans ?_
      (.trans hp.bound (by simpa using l.mul (.refl a))))
    simp only [norm_tx, norm_zero, max_eq_right (norm_nonneg _)]
    exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_left _ _))
  have k : Speed (fun x => (q x).2) a :=
    .mk' (hp.has.mono fun d => d.snd) (.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (le_max_right _ _))) hp.bound)
  have lk : c⁻¹ ≲[ly] c⁻¹ * b := by
    simpa using (Budget.Bound.refl (b := ly) (c⁻¹)).mul
      (.of_le (.of_forall zero_le_one) hb)
  have z := (k.smul (c⁻¹)).mono (lk.mul (.refl a))
  have y := (((x.map hu).prod (z.prod (x.map jm))).map j).smul (c * d)
  refine (y.mono (.of_ev_eq ?_)).congr ?_
  · exact hc.mono fun _ => by field_simp
  · exact filter_all _ => funext fun _ => mark_rate _ _ _ _ c d ¡hc ¡hd

/-! ## Passing decay of variations to readings -/

open Real (exp)

structure Solid (u : Hy Fld) : Prop where
  jet {z : Hy (V 4)} : Ev (z ∈ port) → JetAt ly 1 1 u z
  good {z : Hy (V 4)} : Ev (z ∈ port) → Warm Good (u z)

abbrev phase (u : Fld) (p : AimPath) (s v : ℝ) : AimPath :=
  fun x => ray (picture u) s (p x) v

structure Fades (u : Hy Fld) (p : Hy AimPath) (s t : Hy ℝ) : Prop where
  diff : Ev (DifferentiableAt ℝ p 0)
  through : Ev (Through (picture u) (disc 0.1289) s (p 0) t)
  freq {v : Hy ℝ} : Ev (v ∈ uIcc s t) →
    ‖(phase u p s v 0).2‖ ≲[ly] exp |v - s|
  fade {v : Hy ℝ} : Ev (v ∈ uIcc s t) →
    ‖deriv (phase u p s v) 0‖ ≲[ly] exp (-0.4 * Λ * |v - s|)

def Mild (m : Hy Fld) (s t : Hy ℝ) : Prop :=
  ∀ z : Hy (V 4), Ev (z ∈ port) → Ev (z 0 ∈ uIcc s t) →
    JetAt ly 1 (exp (0.2 * Λ * |z 0 - s|)) m z

lemma big_Λ : Ev (20 ≤ Λ) := by upar

lemma separate {r s : Hy ℝ} (hr : r - s ≲[ly] 1) (v : Hy ℝ) :
    exp (0.2 * Λ * |v - r|) ≲[ly] exp (0.2 * Λ * |v - s|) := by
  obtain ⟨d, std, _, i⟩ := Budget.bound_level_iff.mp hr
  have k : Std YY (exp (0.2 * Λ * d)) := by ustd [std, show Std YY Λ by upar]
  refine Budget.bound_level_iff.mpr ⟨_, k, .of_forall (Real.exp_pos _), ?_⟩
  filter_upwards [i, big_Λ] with _ i j
  rw [Real.abs_exp, Real.abs_exp, ← Real.exp_add, ← mul_add, Real.exp_le_exp]
  rw [abs_sub_comm, abs_one, mul_one] at i
  exact mul_le_mul_of_nonneg_left
    ((abs_sub_le v s r).trans (by linarith)) (by linarith)

namespace Fades
variable {u m : Hy Fld} {p : Hy AimPath} {s t v : Hy ℝ}
variable (h : Fades u p s t) (l : Solid u) (b : Mild m s t)
include h

lemma lives (hv : Ev (v ∈ uIcc s t)) : Ev (Lives (picture u) s (p 0) v) :=
  filter_all _ => (¡h.through).lives.sub ¡hv

lemma point (hv : Ev (v ∈ uIcc s t)) : Ev (event (picture u) s (p 0) v ∈ port) :=
  filter_all _ => disc_port ((¡h.through).mem _ ¡hv)

lemma tangent (hv : Ev (v ∈ uIcc s t)) :
    Speed (phase u p s v) (exp (-0.4 * Λ * |v - s|)) where
  diff := filter_all _ => ((cd_phase (¡(h.lives hv)).cd1).differentiableAt (by simp)).comp _ ¡h.diff
  bound := h.fade hv

include l b

lemma cut (hv : Ev (v ∈ uIcc s t)) :
    density (picture u) (vary u m) s p v ≲[ly] exp (- |v - s|) := by
  have x := h.point hv
  have g := b _ x hv

  have a : ‖density (picture u) (vary u m) s p v‖ ≲[ly]
      exp (-0.4 * Λ * |v - s|) * exp |v - s| * exp (0.2 * Λ * |v - s|) :=
    (Speed.tail u m v (.of_forall (Real.exp_pos _))
      (.of_forall (Real.one_le_exp (abs_nonneg _))) (h.tangent hv)
      ((h.lives hv).mono fun h => h.finish.2)
      (h.freq hv) (l.jet x) (l.good x) g).bound
  simp only [← Real.exp_add] at a
  refine Budget.Bound.trans (.of_abs_le (.of_forall (by intro; rw [Real.norm_eq_abs, abs_abs])))
    (a.trans (.of_le (.of_forall (Real.exp_pos _).le) ?_))
  filter_upwards [big_Λ] with _ i
  rw [Real.exp_le_exp]
  nlinarith [abs_nonneg (v - s)]

lemma varies : Ev (Along (picture u) s (p 0) t
    (fun z => ContDiffAt ℝ 1 (vary u m) z)) := by
  unfold Along
  rw [ev_forall]
  intro v
  rw [ev_imp]
  intro hv
  have x := h.point hv
  filter_upwards [(l.jet x).cd, (b _ x hv).cd] with _ j k
  exact (((decode_cd contDiffAt_id).fderiv_right le_rfl).comp _ j).clm_apply k

lemma hush :
    ∃ C : Hy ℝ, Std YY C ∧ Ev (0 < C ∧ Quiet s t (record u m s p) C) := by
  obtain ⟨c, ok, pos, g⟩ := Budget.uniform ly (fun v => v ∈ uIcc s t)
    (density (picture u) (vary u m) s p) (fun v => exp (-|v - s|))
    (fun _ k => h.cut l b k)
  obtain ⟨C, std, d⟩ := Budget.ok_level_iff.mp ok
  refine ⟨C, std, ?_⟩
  filter_upwards [d, pos, g, h.through, h.diff, h.varies l b] with _ i j k e p r
  have g := le_trans (le_abs_self _) i
  refine ⟨j.trans_le g, quiet (j.le.trans g) (fun v hv =>
    ⟨deriv_reading (e.lives.sub hv) p (r.sub hv), ?_⟩)⟩
  exact (k _ hv).trans (by rw [Real.abs_exp]; gcongr)

lemma bound : record u m s p t ≲[ly] 1 := by
  obtain ⟨C, std, q⟩ := h.hush l b
  exact Budget.bound_level_iff.mpr ⟨C, std, q.left, q.mono fun k => by
    simpa using k.2.bound (reading_self ..)⟩

end Fades

end

/-! ## Two-scale limit -/

open _root_.Filter _root_.Set Bichar Ultra Param Ch
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

def Echoic (o : Hy ℝ) (u m : Hy Fld) (g n : Hy Met) : Prop :=
  Ev (∀ z ∈ port, Bichar.Regular g z ∧
    RateLimit (onFiber YY) (fun j => Bichar.shift (@o j) (picture (@u j)))
      (fun j => Bichar.shift (@o j) (vary (@u j) (@m j))) g n z)

def Far (w : Bool) (s t : Hy ℝ) :=
  NearAt YY (wing w) (t - s)

variable {s t : Hy ℝ}

lemma far_right (h : Huge YY (t - s)) : Far true s t := by
  intro p std m
  have a : Std YY (fun x : ℝ => ∀ y ≥ x, p y) := by ustd [std]
  obtain ⟨x, sx, g⟩ := a.ev_exists.mp (m.mono fun m => eventually_atTop.1 m)
  exact filter_all _ => (¡g) _ (¡(h x sx)).le

lemma far_left (h : Huge YY (s - t)) : Far false s t := by
  intro p std m
  have a : Std YY (fun x : ℝ => ∀ y ≤ x, p y) := by ustd [std]
  obtain ⟨x, sx, g⟩ := a.ev_exists.mp (m.mono fun m => eventually_atBot.1 m)
  filter_upwards [g, h (-x) (sx.map Neg.neg)] with _ i j
  exact i _ (by linarith)

private lemma wing_add {w : Bool} (x : ℝ) : Tendsto (· + x) (wing w) (wing w) := by
  cases w
  · exact tendsto_atBot_add_const_right _ x tendsto_id
  · exact tendsto_atTop_add_const_right _ x tendsto_id

variable {o σ : Hy ℝ} {u m : Hy Fld} {p q : Hy AimPath} {g n : Hy Met} {w : Bool}

lemma Fades.hear (h : Fades u p s t) (l : Solid u) (b : Mild m s t)
    (far : Far w s t)
    (std : Std YY σ) (shifted : Ev (s = σ + o))
    (echo : Echoic o u m g n)
    (launch : Ev (LaunchLimit (onFiber YY) @p q ∧ (q 0).2 ≠ 0)) :
    Ev (Heard (onFiber YY) (wing w)
      (fun j => record (@u j) (@m j) (@s j) (@p j) (@t j)) (reading g n σ q)) := by
  obtain ⟨C, c, endpt⟩ := h.hush l b
  have endwise := (endpt.right.and h.through).and shifted
  have broad := (fiber_near (.const (wing w))).mpr far
  filter_upwards [endwise.fiber YY, c.fiber_eq, std.fiber_eq, broad, echo, launch]
    with i endwise fixC fixTime broad echo launch
  let g' j := Bichar.shift (@o j) (picture (@u j))
  let n' j := Bichar.shift (@o j) (vary (@u j) (@m j))
  let T j := @t j - @s j + (@σ i)
  have ends : ∀ᶠ j in onFiber YY, Through (g' j) (disc 0.1289) (@σ i) (@p j 0) (T j) ∧
      Quiet (@σ i) (T j) (reading (g' j) (n' j) (@σ i) (@p j)) (@C i) ∧
      record (@u j) (@m j) (@s j) (@p j) (@t j) =
        reading (g' j) (n' j) (@σ i) (@p j) (T j) := by
    filter_upwards [endwise, fixC, fixTime] with j endpt c k
    obtain ⟨⟨a, r⟩, g⟩ := endpt
    rw [c] at a
    rw [k] at g
    have right : T j + @o j = @t j := by unfold T; rw [add_assoc, ← g, sub_add_cancel]
    have eq : reading (g' j) (n' j) (@σ i) (@p j) =
        fun x => record (@u j) (@m j) (@s j) (@p j) (x + @o j) := by
      funext x
      rw [g]
      exact reading_shift _
    rw [eq, through_disc_shift, right, ← g]
    exact ⟨r, Quiet.shift _ (by rwa [right, ← g]), congrArg _ right.symm⟩
  refine heard ((wing_add σ).comp broad) (ends.mono fun _ => And.right) ?_
  intro x m
  refine tends_reading_disc open_port disc_port
    (fun z v => (echo z v).1) (fun z v => (echo z v).2) launch.1 launch.2 ?_
  filter_upwards [ends, m] with j e v using e.1.sub v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Acoustic

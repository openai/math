module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Flow
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Flow
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoundedProp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstRadialJointEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobEndSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff

-- end internal

/-!
# Duhamel formulas on long cylinder trajectories

A common solver handles radiation/variation amplitudes, plateaux
and matrix correction. Inherits support without any global assumptions
on cylinder flows or generators. The transport equation holds at
early times; late times are negligible.

* `cut` solves `transport g v - A·v = f` (residual `res`) until cutoff.
  `l` is the launch amplitude; using damping, set launch value
  to `weight • l` and conjugate away `C`.
* `Payload`: support hypotheses. The tube `track` carries solutions.
* `Ready.res_eq`: Duhamel along trajectory gives exact transport.
  We apply it on `track` once we have established smoothness there.
* `Data`: symbol hypotheses including control of the homogeneous propagator
  to order zero; yields damping bounds through all fixed derivatives
  (`Data.damped`) and negligible residual (`Data.tiny`).
* `Scene.joint_cut`: continuity version.
* The matrix coefficient (`SkewOn.generator`) and plateaux.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll

open scoped Dominance Est Price

open Set Filter
open scoped Topology Accelerate FastAdditive

set_option autoImplicit false

attribute [local instance] Run.curr

-- begin internal

open Gauge
open scoped EstAuto

/-! ## Time masks -/

section
open SmoothStep
variable [Trial]

lemma knob_smooth {n : ℕ∞} (j : Chunk) : ContDiff ℝ n (knob j) := by
  unfold knob; fun_prop

lemma hood_smooth {n : ℕ∞} (j : Chunk) : ContDiff ℝ n (hood j) := by
  refine ContDiff.mul (show ContDiff ℝ n terminal from ?_) ((step_contDiff _ _).comp (knob_smooth j))
  exact contDiff_const.sub ((step_contDiff _ _).comp (by fun_prop))

lemma ramp_gap : d*0.25 < d*0.3 := by price only [d_pos]

lemma hood_window {z : Plan} {t : ℝ} (ht : hood z.chunk t ≠ 0) :
    t ∈ z.window := by
  obtain ⟨ht, hr⟩ := mul_ne_zero_iff.mp ht
  refine ⟨abs_le.mp ?_, ?_⟩
  · by_contra! h
    exact ht (cap_zero (by norm_num) (by norm_num) (by price only [h]))
  have gap : d/4 ≤ knob z.chunk t := by
    by_contra! h; exact hr (step_zero ramp_gap (by price only [h]))
  have ok := gap.trans (Real.self_le_sinh_iff.mpr (by price only [gap, d_pos]))
  unfold Plan.outward Plan.start
  revert ok
  cases z.chunk
  · exact fun _ => trivial
  · intro ok
    rw [mem_Ici, ← q_strictMono.le_iff_le, launchT, q_iq]
    simpa [knob, Chunk.sign, q] using ok
  · intro ok
    rw [mem_Iic, ← q_strictMono.le_iff_le, launchT, q_iq, le_neg]
    simpa [knob, Chunk.sign, q] using ok

lemma over_work (j : Chunk) : j.over ⊆ j.working := by
  cases j
  · exact subset_univ _
  · exact Ici_subset_Ici.mpr (by linarith only [d_pos])
  · exact Iic_subset_Iic.mpr (by linarith only [d_pos])

/-- Early working region avoids both cutoffs. -/
lemma hood_one {j : Chunk} {t : ℝ} (ht : |t| < 1/2) (hw : q t ∈ j.working) :
    ∀ᶠ r in 𝓝 t, hood j r = 1 := by
  have gap : d*0.3 < knob j t := by
    rw [← Real.sinh_lt_sinh]
    have h : Real.sinh (d*0.3) < d/2 := by
      -- sinh x ≤ exp x - 1 ≤ x / (1-x)
      have e := Real.exp_bound_div_one_sub_of_interval (x := d*0.3)
        (by price only [d_pos]) (by price only [d_le])
      rw [← Real.cosh_add_sinh] at e
      price only [d_pos, d_le, e, Real.one_le_cosh (d*0.3)]
    refine h.trans_le ?_
    cases j
    · simpa [knob, Chunk.sign] using
        le_trans (by price only [d_pos]) (Real.self_le_sinh_iff.mpr d_pos.le)
    · simpa [knob, Chunk.sign, q] using (show d/2 ≤ q t from hw)
    · simpa [knob, Chunk.sign, q] using le_neg.mp (show q t ≤ -(d/2) from hw)
  filter_upwards [(continuous_abs.tendsto t).eventually (ge_mem_nhds ht),
    ((knob_smooth (n := 0) j).continuous.tendsto t).eventually (le_mem_nhds gap)] with r h k
  rw [hood, terminal, cap_one (by norm_num) h, step_one ramp_gap k, mul_one]

end

lemma hood_sym [Run] (j : ℋ Chunk) {t : ℋ ℝ} (ht : N.g.Dom t 1) :
    N.g.Sym ⊤ (hood j) t (fun _ => 1) 1 := by
  have sign : Ev (|j.sign| ≤ 1) := by evt []; cases j <;> norm_num [Chunk.sign]
  have off : Ev (|(if j = .center then d else 0)| ≤ 1) := by
    evt []; split
    · price only [d_pos, d_le]
    · simp
  have hs := cap_sym (a := 1/2) (b := 3/4) (unit_id ht)
    (Gap.const (by norm_num) (by norm_num))
  have knob' : N.g.Sym ⊤ (knob j) t (fun _ => 1) 1 := by
    unfold knob
    est [T_mag, unit_id ht]
  simpa only [mul_one] using!
    hs.mul (step_sym (a := d*0.25) (b := d*0.3) knob' (by
      simp only [← mul_sub]; dominance [d_mag]))

/-! ## Weight -/

section
variable [Trial]

def W (t : ℝ) := (Real.cosh (T*t))⁻¹

lemma W_pos (t : ℝ) : 0 < W t := inv_pos.mpr (Real.cosh_pos _)

lemma W_smooth {n : ℕ∞} : ContDiff ℝ n W := by
  unfold W; exact ContDiff.inv (by fun_prop) (fun _ => (Real.cosh_pos _).ne')

lemma W_deriv (t : ℝ) : HasDerivAt W (-C t * W t) t := by
  have nz := (Real.cosh_pos (T*t)).ne'
  convert! (((hasDerivAt_id' t).const_mul T).cosh).inv nz using 1
  rw [C, Real.tanh_eq_sinh_div_cosh, W]
  ring

lemma weight_pos (p : P) : 0 < weight p := W_pos _

lemma weight_smooth {n : ℕ∞} : ContDiff ℝ n weight :=
  W_smooth.comp timeL.contDiff

end

lemma W_negl [Run] {t : ℋ ℝ} (ht : Ev (1/2 ≤ |t|)) : N.Negl (W t) := by
  intro a
  obtain ⟨k, hk⟩ := exists_nat_gt (-2*a)
  have h : Ev (|W t| ≤ 2 * freq^a) := by
    evt [ht, depth_large k] with ht hd
    rw [abs_of_pos (W_pos _), W, ← Real.cosh_abs, abs_mul, abs_of_pos T_pos,
      Real.cosh_eq, Real.rpow_def_of_pos freq_pos]
    have : Real.exp (-(Real.log freq * a)) ≤ Real.exp (T * |t|) := by
      apply Real.exp_le_exp.mpr
      unfold T
      price [Real.log_pos one_lt_freq, depth_pos]
    rw [Real.exp_neg] at this
    rw [inv_le_comm₀ (by positivity) (by positivity), mul_inv_rev]
    linarith only [this, Real.exp_pos (-(T * |t|))]
  have : N.Mag a (freq ^ a) := N.pow_mag a
  dominance

/-! ## Duhamel formula -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable [Trial] (z : Plan) (g : Met) (A : P → E →L[ℝ] E) (l f : P → E)

def res (p : P) : E :=
  transport g (cut z g A l f) p - A p (cut z g A l f p) - f p

lemma cut_eq {p : P} (hp : Good g p z.start) :
    cut z g A l f p =
      hood z.chunk (time p) • weight p • formula z g A l f p (time p) := by
  rw [cut, ite_eq_left hp]

/-- Localization hypotheses. No regularity needed. -/
structure Payload (z : Plan) (g : Met) (l f : P → E) : Prop where
  launch : ∀ p : P, time p = z.start → p ∉ z.box → l p = 0
  force : ∀ p : P, p ∉ z.track g → f p = 0

end

section
variable [Trial] {z : Plan} {g : Met} {A : P → E →L[ℝ] E} {l f : P → E} {p : P} {s t : ℝ}

namespace Payload

variable (hg : Ready g) (pay : Payload z g l f)
include hg pay

/-- If the mask allows a nonzero solution, the time is in the window.
So if p isn't on the track, no point back along its trajectory was either. -/
lemma off (hp : p ∉ z.track g) : cut z g A l f p = 0 := by
  by_cases hh : hood z.chunk (time p) = 0
  · rw [cut, hh, zero_smul]
  by_cases gd : Good g p z.start
  · have hw : time p ∈ z.window := hood_window hh
    rw [cut_eq _ _ _ _ _ gd, formula, pay.launch _ gd.time_eq (fun h => hp ⟨hw, gd, h⟩),
      map_zero, zero_add]
    have e : ∀ r ∈ uIcc z.start (time p),
        U g A p r (time p) (source f (along g p r)) = 0 := by
      intro r hr
      rw [uIcc_comm] at hr
      rw [source, pay.force, smul_zero, map_zero]
      intro hy
      exact hp (by simpa only [(gd.sub hr).along_symm] using hg.stay hy hw)
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_zero, smul_zero, smul_zero]
  · rw [cut, ite_eq_right gd, smul_zero]

lemma support : tsupport (cut z g A l f) ⊆ z.track g :=
  closure_minimal (fun _ hn => by_contradiction fun hp => hn (pay.off hg hp))
    hg.compact.isClosed

lemma away (hp : p ∉ z.track g) : cut z g A l f =ᶠ[𝓝 p] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun h => hp (pay.support hg h)

lemma res_off (hp : p ∉ z.track g) : res z g A l f p = 0 := by
  rw [res, transport, (pay.away hg hp).fderiv_eq, pay.off hg hp, pay.force _ hp]
  simp only [fderiv_zero, Pi.zero_apply, zero_apply, map_zero, smul_zero, add_zero, sub_self]

lemma res_away (hp : p ∉ z.track g) : res z g A l f =ᶠ[𝓝 p] 0 :=
  (hg.compact.isClosed.isOpen_compl.eventually_mem hp).mono fun _ h =>
    pay.res_off hg h

lemma initial (hp : time p = z.start) :
    cut z g A l f p = hood z.chunk z.start • weight p • l p := by
  by_cases gd : Good g p z.start
  · rw [cut_eq _ _ _ _ _ gd, formula, U, ← hp, Ode.prop_self, along_self,
      intervalIntegral.integral_same, add_zero]
    rfl
  · have hb : p ∉ z.box := fun h => gd (hg.good_box h (z.begin hg.ht))
    rw [cut, ite_eq_right gd, pay.launch _ hp hb, smul_zero, smul_zero, smul_zero]

omit [NormedSpace ℝ E] in
lemma continuous (h : ∀ p ∈ z.track g, ContinuousAt f p) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ z.track g
  · exact h p hp
  exact continuousAt_const.congr
    ((hg.compact.isClosed.isOpen_compl.eventually_mem hp).mono fun _ hx => (pay.force _ hx).symm)

end Payload

lemma Good.reg (h : Good g p t) : CAt 0 (along g p) t := by
  have hf : ∀ᶠ r in 𝓝 t, Good g p r :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually
  exact contDiffAt_zero.mpr
    ⟨_, hf, fun _ hr => hr.deriv.continuousAt.continuousWithinAt⟩

lemma Good.src_reg (gd : Good g p t) (hf : Continuous f) :
    COn 0 (fun r => source f (along g p r)) (uIcc t (time p)) := by
  have hs : Continuous (source f) :=
    ((weight_smooth (n := 0)).continuous.inv₀ (fun q => (weight_pos q).ne')).smul hf
  rw [uIcc_comm]
  exact fun r hr => (contDiff_zero.mpr hs).contDiffAt.comp r (gd.sub hr).reg

namespace Ready
variable (hg : Ready g)
  (hA : ∀ p ∈ z.track g, CAt 0 A p)
  (hf : ∀ p ∈ z.track g, ContinuousAt f p)
include hg hA

lemma coeff (hp : p ∈ z.track g) (hs : s ∈ z.window) (ht : t ∈ z.window) :
    Ode.Coeff (A ∘ along g p) s t := by
  intro r hr
  have rin := z.conn.uIcc_subset hs ht hr
  exact (hA _ (hg.stay hp rin)).comp _ (hg.good hp rin).reg

variable [CompleteSpace E]

/-- The fundamental solution along a ray, presented using either of
two different base points: same coefficient on the interval in question. -/
lemma shift_U (hp : p ∈ z.track g) (hs : s ∈ z.window) (ht : t ∈ z.window) :
    U g A (along g p t) s t = U g A p s t := by
  rw [← sub_eq_zero, U, U, (hg.coeff hA (hg.stay hp ht) hs ht).prop_sub_prop
    (hg.coeff hA hp hs ht), ← intervalIntegral.integral_zero (a := s) (b := t)]
  refine intervalIntegral.integral_congr fun r hr => ?_
  simp only [Function.comp_apply, (hg.good hp ht).along_change
    (hg.good hp (z.conn.uIcc_subset hs ht hr)), sub_self,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

lemma shift_cut (hp : p ∈ z.track g) (ht : t ∈ z.window) :
    cut z g A l f (along g p t) =
      hood z.chunk t • W t • formula z g A l f p t := by
  have hs := z.begin hg.ht
  have gd := hg.good hp ht
  have ew : weight (along g p t) = W t := congrArg W gd.time_eq
  rw [cut_eq _ _ _ _ _ (gd.change hp.2.1), gd.time_eq, ew, formula, formula,
    hg.shift_U hA hp hs ht, gd.along_change hp.2.1]
  congr 3
  refine intervalIntegral.integral_congr fun r hr => ?_
  have rin := z.conn.uIcc_subset hs ht hr
  rw [hg.shift_U hA hp rin ht, gd.along_change (hg.good hp rin)]

include hf

lemma res_eq (pay : Payload z g l f)
    (hh : ∀ᶠ r in 𝓝 (time p), hood z.chunk r = 1)
    (hd : DifferentiableAt ℝ (cut z g A l f) p) : res z g A l f p = 0 := by
  by_cases hp : p ∉ z.track g
  · exact pay.res_off hg hp
  push Not at hp
  have hw : ∀ᶠ r in 𝓝 (time p), r ∈ z.window :=
    hh.mono fun _ e => hood_window (ne_zero_of_eq_one e)
  -- Differentiate along the characteristic two ways and compare.
  let F := formula z g A l f p
  have germ : cut z g A l f ∘ along g p =ᶠ[𝓝 (time p)] fun r => W r • F r := by
    filter_upwards [hh, hw] with r e rin
    rw [Function.comp_apply, hg.shift_cut hA hp rin, e, one_smul]
  have chain := HasFDerivAt.comp_hasDerivAt _ (l := cut z g A l f)
    (l' := fderiv ℝ (cut z g A l f) p) (by rw [along_self]; exact hd.hasFDerivAt)
    (hg.good hp hp.1).deriv
  rw [along_self] at chain
  have hs := z.begin hg.ht
  have dd : HasDerivAt F (A (along g p (time p)) (F (time p)) +
      source f (along g p (time p))) (time p) :=
    (hg.coeff hA hp hs hp.1).duhamel_hasDerivAt (hp.2.1.src_reg (pay.continuous hg hf)) _
  rw [along_self] at dd
  have de := (chain.congr_of_eventuallyEq germ.symm).unique ((W_deriv _).smul dd)
  have val : cut z g A l f p = W (time p) • F (time p) := by
    simpa only [Function.comp_apply, along_self] using germ.eq_of_nhds
  rw [res, transport, de, val, smul_add, source, show weight p = W (time p) from rfl,
    smul_inv_smul₀ (W_pos _).ne', map_smul, mul_smul, neg_smul]
  unfold time
  abel

end Ready

end

/-- Both pieces of the diagonal Duhamel formula are made from this
kernel: taking data at time s into the fiber at p. -/
def carryData [Trial] (g : Met) (A : P → E →L[ℝ] E) (l : P → E)
    (x : P × ℝ) : E :=
  U g A x.1 x.2 (time x.1) (l (along g x.1 x.2))

/-! ## Joint in families -/

section
variable {D : Type} [TopologicalSpace D] {a : D} {p : P} {k : ℕ∞} [CompleteSpace E]

omit [CompleteSpace E] in
lemma joint_time : Joint k (fun _ => time) a p :=
  joint_const_param timeL.contDiff.contDiffAt

variable [Trial] {z : Plan} {g : D → Met} {A : D → P → E →L[ℝ] E} {l f : D → P → E}

namespace Scene
variable (sc : Scene k g)
  (hA : ∀ a p, p ∈ z.track (g a) → Joint k A a p)
  (hl : ∀ a p, p ∈ z.box → Joint k l a p)
  (hf : ∀ a p, p ∈ z.track (g a) → Joint k f a p)
include sc hA

lemma joint_U (hp : p ∈ z.track (g a)) {s : ℝ} (hs : s ∈ z.window) :
    Joint k (fun b x => U (g b) (A b) x.1 x.2.1 x.2.2) a (p, s, time p) := by
  refine Ode.joint_prop_param (A := fun b x => A b ∘ along (g b) x) ?_
  intro r hr
  have hw := z.conn.uIcc_subset hs hp.1 hr
  exact (hA _ _ ((sc.ready a).stay hp hw)).comp (g := A) (x := (p, r))
    (f := fun b (x : P × ℝ) => along (g b) x.1 x.2) (sc.path hp hw).1

lemma joint_carry (hp : p ∈ z.track (g a)) {s : ℝ} (hs : s ∈ z.window)
    (h : Joint k l a (along (g a) p s)) :
    Joint k (fun b => carryData (g b) (A b) (l b)) a (p, s) := by
  have jt : Joint k (fun _ q => time q.1) a (p, s) :=
    joint_const_param (timeL.contDiff.contDiffAt.comp _ contDiffAt_fst)
  have ju := (sc.joint_U hA hp hs).comp (x := (p, s))
    (f := fun _ x => (x.1, x.2, time x.1)) (by est)
  have feed := h.comp (x := (p, s)) (g := l)
    (f := fun b (x : P × ℝ) => along (g b) x.1 x.2) (sc.path hp hs).1
  exact ju.clm_apply feed

include hl hf

lemma joint_formula (hp : p ∈ z.track (g a)) :
    Joint k (fun b x => formula z (g b) (A b) (l b) (f b) x (time x)) a p := by
  have hs := z.begin (sc.ready a).ht
  refine ((sc.joint_carry hA hp hs (hl a _ hp.2.2)).comp
    (f := fun _ x => (x, z.start)) (by est)).add ?_
  refine JointEst.integral
    (f := fun b x s => carryData (g b) (A b) (source (f b)) (x, s)) joint_const joint_time ?_
  intro r hr
  have hw := z.conn.uIcc_subset hs hp.1 hr
  have jwinv : ContDiff ℝ k (fun q => (weight q)⁻¹) :=
    weight_smooth.inv (fun x => (weight_pos x).ne')
  exact sc.joint_carry hA hp hw ((joint_const_param jwinv.contDiffAt).smul
    (hf a _ ((sc.ready a).stay hp hw)))

lemma joint_cut (pay : ∀ a, Payload z (g a) (l a) (f a)) :
    Joint k (fun b => cut z (g b) (A b) (l b) (f b)) a p := by
  by_cases hp : p ∈ z.track (g a)
  · refine ((joint_time.post' (hood_smooth z.chunk)).smul
      ((joint_const_param weight_smooth.contDiffAt).smul
        (sc.joint_formula hA hl hf hp))).congr ?_
    have tend : Tendsto (fun x : D × P => (x.1, x.2, z.start)) (𝓝 (a, p)) (𝓝 (a, p, z.start)) :=
      continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds tendsto_const_nhds)
    exact (tend.eventually (sc.path hp (z.begin (sc.ready a).ht)).2).mono fun _ h =>
      cut_eq _ _ _ _ _ h
  · apply joint_const (y := 0) |>.congr
    exact (sc.eventually_out hp).mono fun _ h =>
      (pay _).off (sc.ready _) h

end Scene

end

section

variable {D : ℋ Type} [∀ [Cur], TopologicalSpace D]

lemma Family.zero (s : ℋ (D → Set P)) : Family s (fun _ => (0 : P → E)) :=
  fun _ => Ev.all fun _ _ _ => joint_const

lemma JMet.cut_family [Run] [CompleteSpace E] [∀ [Cur], Nonempty D]
    {z : ℋ Plan} {g : ℋ (D → Met)} {A : ℋ (D → P → E →L[ℝ] E)} {l f : ℋ (D → P → E)}
    (h : JMet g) (hg : ∀ a : ℋ D, Climate (g a))
    (hA : Family (fun a => z.track (g a)) A)
    (hl : Family (fun _ => z.box) l)
    (hf : Family (fun a => z.track (g a)) f)
    (pay : Ev (∀ a, Payload z (g a) (l a) (f a))) :
    Family (fun _ => univ) (fun a => cut z (g a) (A a) (l a) (f a)) := by
  intro n
  evt [h.scene hg (n+1) (by omega), hA (n+1), hl (n+1), hf (n+1), pay] with sc hA hl hf pay
  exact fun _ _ _ => (sc.joint_cut hA hl hf pay).of_le (by norm_cast; omega)

end

/-! ## Symbol calculus helpers -/

section

variable [Run] {F ι : Type} [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℋ E} {f : ℋ (E → F)} {k : ℋ ℝ}

lemma raise_drift (hf : N.g.Sym ⊤ f x (fun _ => 1) 1) (hk : N.Lo 0 k) :
    N.g.Drift ⊤ f x (fun _ => k) k⁻¹ :=
  hf.drift.raise_unit (by dominance)

lemma fits_raise_one {κ : Type} [Axes F κ]
    (hf : N.g.Sym ⊤ f x (fun _ => 1) 1) (hk : N.Lo 0 k) :
    N.g.Fits ⊤ f x (fun _ => k) (fun _ => k) :=
  (raise_drift hf hk).fits_inv

lemma raise_cost {b : ℋ ℝ} (hf : N.g.Sym ⊤ f x (fun _ => 1) b) (hk : N.Lo 0 k) :
    N.g.Sym ⊤ f x (fun _ => k) b :=
  hf.cost fun _ => by dominance

end

/-! ## Propagation of symbol estimates -/

section
variable [Run]

/-- Besides symbol control on A, assume control on the propagator U
to order zero on all relevant intervals. -/
structure Generator (z : ℋ Plan) (g : ℋ Met) (A : ℋ (P → E →L[ℝ] E)) : Prop where
  sym (p : ℋ P) : Ev (p ∈ z.track g) → N.g.Sym ⊤ A p (fun _ => 1) 1
  bd (p : ℋ P) (s t : ℋ ℝ) : Ev (p ∈ z.track g) → Ev (s ∈ z.window) → Ev (t ∈ z.window) →
    N.g.Dom (U g A p s t) 1

/-- Hypotheses to propagate symbols at cost k and size b, with
damping; one needs estimates only along the track. -/
structure Data (z : ℋ Plan) (g : ℋ Met) (A : ℋ (P → E →L[ℝ] E))
    (l f : ℋ (P → E)) (k b : ℋ ℝ) : Prop where
  play : Play z g
  lo : N.Lo 0 k
  gen : Generator z g A
  pay : Ev (Payload z g l f)
  launch (p : ℋ P) : Ev (p ∈ z.box) → N.g.Sym ⊤ l p (fun _ => k) b
  force (p : ℋ P) : Ev (p ∈ z.track g) → N.g.Sym ⊤ f p (fun _ => k) (weight p * b)

lemma time_sym {p : ℋ P} (hp : N.g.Dom p 1) :
    N.g.Sym ⊤ time p (fun _ => 1) 1 := by
  unfold time
  est [unit_id hp]

lemma wsym {p : ℋ P} (hp : N.g.Dom p 1) : N.g.Sym ⊤ weight p (fun _ => 1) (weight p) :=
  viaOne (unit_id hp).fst (w_sym _)

variable {z : ℋ Plan} {g : ℋ Met} {A : ℋ (P → E →L[ℝ] E)}
  {l f : ℋ (P → E)} {k b : ℋ ℝ} {p : ℋ P}

namespace Data
variable (H : Data z g A l f k b)
include H

lemma source_sym (hp : Ev (p ∈ z.track g)) :
    N.g.Sym ⊤ (source f) p (fun _ => k) b := by
  have w := raise_cost (wsym (H.play.dom hp)) H.lo
  have nz : Ev (weight p ≠ 0) := by evt []; exact (weight_pos _).ne'
  unfold source
  est [H.force p hp]

lemma support : Ev (tsupport (cut z g A l f) ⊆ z.track g) := by
  evt [H.pay, H.play.climate.ready] with h c
  exact h.support c

variable [CompleteSpace E]

/-- Derivatives in the phase point and both endpoint times.
The higher variation estimate of ODE/Sym: integrate with U itself
to avoid incurring a Gronwall loss. -/
lemma prop_sym (hp : Ev (p ∈ z.track g)) {s t : ℋ ℝ}
    (hs : Ev (s ∈ z.window)) (ht : Ev (t ∈ z.window)) :
    N.g.Sym ⊤ (fun q => U g A q.1 q.2.1 q.2.2) (p, s, t) (fun _ => 1) 1 := by
  have step := Ode.sym_prop_one (k := ⊤) (c := fun _ => 1) (p := p)
    (A := fun x => A ∘ along g x) ((Play.window_dom ht).sub (Play.window_dom hs)) .refl
  simp only [Sum.elim_lam_const_lam_const] at step
  refine step ?_ ?_
  · intro r hr
    have rin := Play.window_between hs ht hr
    exact viaOne (H.play.along_sym hp rin) (H.gen.sym _ (H.play.stay hp rin))
  · intro r hr u hu
    have rin := Play.window_between hs ht hr
    exact H.gen.bd p u r hp (Play.window_between hs rin hu) rin

lemma carry_sym (hp : Ev (p ∈ z.track g)) {s : ℋ ℝ} (hs : Ev (s ∈ z.window))
    {i : ℋ (P → E)} (hi : N.g.Sym ⊤ i (along g p s) (fun _ => k) b) :
    N.g.Sym ⊤ (carryData g A i) (p, s) (fun _ => k) b := by
  have id := unit_id (x := (p, s)) ((H.play.dom hp).prodMk (Play.window_dom hs))
  have ts : N.g.Sym ⊤ (fun x => time x.1) (p, s) (fun _ => 1) 1 := by unfold time; est
  have prop := viaOne (id.fst.prodMk (id.snd.prodMk ts))
    (H.prop_sym hp hs (hp.mono fun h => h.1))
  have feed := hi.comp (x := (p, s)) (f := fun x : P × ℝ => along g x.1 x.2)
    (fits_raise_one (H.play.along_sym hp hs) H.lo)
  simpa only [one_mul] using! (raise_cost prop H.lo).eval feed

lemma formula_sym (hp : Ev (p ∈ z.track g)) :
    N.g.Sym ⊤ (fun x => formula z g A l f x (time x)) p (fun _ => k) b := by
  have hs := H.play.begin
  have ht := hp.mono fun h => h.1
  have dt := raise_drift (time_sym (H.play.dom hp)) H.lo
  refine Sym.add ?_ ?_
  · refine Sym.comp (x := p) (f := fun x => (x, z.start)) (g := carryData g A l) ?_
      (Fits.id.prodMk (Fits.const (d := fun _ => k) z.start))
    simp only [Sum.elim_lam_const_lam_const]
    exact H.carry_sym hp hs (H.launch _ (hp.mono fun h => h.2.2))
  · refine sym_integral_end (f := carryData g A (source f))
      dt (by dominance [H.lo]) (by dominance)
      ((Play.window_dom ht).sub (Play.window_dom hs)) fun r hr => ?_
    have rin := Play.window_between hs ht hr
    exact H.carry_sym hp rin (H.source_sym (H.play.stay hp rin))

lemma damped : Damped (cut z g A l f) k b := by
  intro p
  refine .of_tsupport fun hs => ?_
  have hp := (H.support.and hs).mono fun h => h.1 h.2
  have dom := H.play.dom hp
  have t := time_sym dom
  have hood' : N.g.Sym ⊤ (fun x => hood z.chunk (time x)) p (fun _ => k) 1 :=
    raise_cost (viaOne t (hood_sym z.chunk (Play.window_dom (hp.mono fun h => h.1)))) H.lo
  have weight' := raise_cost (wsym dom) H.lo
  refine ((hood'.smul (weight'.smul (H.formula_sym hp))).mono ?_).congr ?_
  · simp only [one_mul]
    exact .refl
  evt [hp]
  have tend : Tendsto (fun x => (x, z.start)) (𝓝 p) (𝓝 (p, z.start)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (tend.eventually hp.2.1.eventually).mono fun _ h => cut_eq _ _ _ _ _ h

end Data

lemma tiny_of {v : ℋ (P → E)} (hv : N.g.Sym ⊤ v p (fun _ => k) b)
    (hk : N.Modt k) (hb : N.Negl b) : TinyAt v p := by
  intro r
  exact Sym.of_one_cost hv.uc fun w hw hm =>
    (hv.bound_iso w hw hm).trans (hb.mul_modt ((hk.choose_spec.pow _).modt) r).dom

lemma tiny_zero {v : ℋ (P → E)} (h : Ev (v =ᶠ[𝓝 p] 0)) : TinyAt v p :=
  fun _ => Sym.zero.congr h

lemma Damped.reg_aux (hf : Damped f k b) (n : ℕ) : Ev (∀ p, CAt n f p) :=
  Ev.forall_iff.mpr fun p => (hf p).uc n le_top

lemma coeff_reg (hA : ∀ p : ℋ P, Ev (p ∈ z.track g) → N.g.Sym ⊤ A p (fun _ => 1) 1) :
    Ev (∀ p ∈ z.track g, CAt 0 A p) := by
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => ?_
  simpa only [Nat.cast_zero] using (hA p hp).uc 0 le_top

namespace Data
variable [CompleteSpace E] (H : Data z g A l f k b)
include H

lemma res_sym (hp : Ev (p ∈ z.track g)) :
    N.g.Sym ⊤ (res z g A l f) p (fun _ => k) (weight p * b * k) := by
  have v : N.g.Sym ⊤ (cut z g A l f) p (fun _ => k) (weight p * b) := H.damped p
  have damp : N.g.Sym ⊤ (fun x : P => C (x.1 0)) p (fun _ => k) 1 :=
    raise_cost (viaOne (time_sym (H.play.dom hp)) (C_sym _)) H.lo
  unfold res transport
  est [fderiv_sym v, raise_cost (H.play.ham_sym hp) H.lo,
    raise_cost (H.gen.sym p hp) H.lo, H.force p hp, H.lo]

lemma early (hp : Ev (|time p| < 1/2))
    (hw : Ev (tick p ∈ z.chunk.working)) :
    Ev (res z g A l f =ᶠ[𝓝 p] 0) := by
  have hf : Ev (∀ p ∈ z.track g, ContinuousAt f p) :=
    Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp =>
      ((H.force p hp).uc 0 le_top).mono fun h => h.continuousAt
  evt [hp, hw, H.play.climate.ready, H.pay, coeff_reg H.gen.sym, hf, H.damped.reg_aux 1]
    with hp hw c pay hA hf hd
  exact (time_diff.continuous.continuousAt.eventually
    (hood_one hp hw).eventually_nhds).mono fun x hh =>
      c.res_eq hA hf pay hh ((hd x).differentiableAt (by norm_num))

lemma tiny (hk : N.Modt k) (hb : N.Modt b) (hw : Ev (tick p ∈ z.chunk.working)) :
    TinyAt (res z g A l f) p := by
  by_cases hp : Ev (p ∈ z.track g)
  swap
  · apply tiny_zero
    evt [Ev.not_iff.mpr hp, H.pay, H.play.climate.ready] with hp pay c
    exact pay.res_away c hp
  by_cases ht : Ev (|time p| < 1/2)
  · exact tiny_zero (H.early ht hw)
  refine tiny_of (H.res_sym hp) hk ?_
  have negl := W_negl (t := time p) ((Ev.not_iff.mpr ht).mono fun h => le_of_not_gt h)
  exact (negl.mul_modt hb).mul_modt hk

end Data

lemma modt_one : N.Modt (1 : ℋ ℝ) := (N.const_bd _).modt

lemma lo_one : N.Lo 0 (1 : ℋ ℝ) := (N.const_mag one_ne_zero).2

lemma core_work (p : ℋ P) : Ev (tick p ∈ Plan.core.chunk.working) := by evt []; trivial

end

/-! ## Scalars -/

section
variable [Trial]

lemma initial_core {g : Met} (hg : Ready g) (A : P → E →L[ℝ] E) {l f : P → E}
    (pay : Payload .core g l f) {p : P} (hp : time p = 0) :
    cut .core g A l f p = l p := by
  have h : hood .center 0 = 1 :=
    (hood_one (by norm_num) (j := .center) (by trivial)).self_of_nhds
  have w : weight p = 1 := by change W (time p) = 1; simp [W, hp]
  rw [pay.initial hg hp, w, show Plan.core.start = 0 from rfl,
    show Plan.core.chunk = .center from rfl, h, one_smul, one_smul]

lemma res_zero (z : Plan) (g : Met) (l : P → E) :
    res z g 0 l 0 = transport g (cut z g 0 l 0) := by
  funext x; simp only [res, Pi.zero_apply, zero_apply, sub_zero]

lemma res_neg (z : Plan) (g : Met) (l f : P → E) :
    res z g 0 l (-f) = transport g (cut z g 0 l (-f)) + f := by
  funext x
  simp only [res, Pi.zero_apply, zero_apply, sub_zero, Pi.neg_apply, sub_neg_eq_add, Pi.add_apply]

variable [CompleteSpace E] {z : Plan} {g : Met} {p : P}

lemma U_zero (g : Met) (p : P) (s t : ℝ) : U g 0 p s t = .id ℝ E := by
  have hc : Ode.Coeff ((0 : P → E →L[ℝ] E) ∘ along g p) s t :=
    fun _ _ => contDiffAt_const
  refine ContinuousLinearMap.ext fun x =>
    (hc.eq_prop_apply (f := fun _ => x) (fun r _ => ?_)).symm
  simp only [Function.comp_apply, Pi.zero_apply, zero_apply]
  exact hasDerivWithinAt_const _ _ _

lemma cut_zero (l f : P → E) (hp : Good g p z.start) :
    cut z g 0 l f p =
      hood z.chunk (time p) • weight p • (l (along g p z.start) +
        ∫ r in z.start..time p, source f (along g p r)) := by
  rw [cut_eq _ _ _ _ _ hp]
  simp only [formula, U_zero, ContinuousLinearMap.id_apply]

lemma cut_homogeneous (l : P → E) (hp : Good g p z.start) :
    cut z g 0 l 0 p =
      hood z.chunk (time p) • weight p • l (along g p z.start) := by
  rw [cut_zero _ _ hp]
  simp only [source, Pi.zero_apply, smul_zero, intervalIntegral.integral_zero, add_zero]

/-- Linearity requires no smoothness assumption on launch data.
This is useful to identify the algebraic variation operator. -/
lemma cut_linear {l₁ l₂ l₃ f₁ f₂ f₃ : P → E}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (a b : ℝ) (hl : ∀ p, l₃ p = a • l₁ p + b • l₂ p)
    (hf : ∀ p, f₃ p = a • f₁ p + b • f₂ p) :
    cut z g 0 l₃ f₃ = a • cut z g 0 l₁ f₁ + b • cut z g 0 l₂ f₂ := by
  funext p
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  by_cases gd : ¬ Good g p z.start
  · simp [cut, gd]
  push Not at gd
  have e (p) : source f₃ p = a • source f₁ p + b • source f₂ p := by
    unfold source
    rw [hf, smul_add, smul_comm _ a, smul_comm _ b]
  simp only [cut_zero _ _ gd, e]
  rw [intervalIntegral.integral_add,
    intervalIntegral.integral_smul, intervalIntegral.integral_smul, hl]
  · module
  · exact ((gd.src_reg h₁).continuousOn.const_smul _).intervalIntegrable
  · exact ((gd.src_reg h₂).continuousOn.const_smul _).intervalIntegrable

end

lemma Generator.zero [Run] [CompleteSpace E] (z : ℋ Plan) (g : ℋ Met) :
    Generator (E := E) z g 0 where
  sym _ _ := Sym.zero
  bd p s t _ _ _ := by simp only [U_zero]; dominance

/-! ## Skew commutator coefficient -/

section
variable {ι : Type} [Fintype ι]

lemma action_eq (K M : Sq ι) : action K M = -commutator K M := by
  funext i j
  rw [Pi.neg_apply, Pi.neg_apply, commutator, Finset.sum_sub_distrib, neg_sub]
  rfl

lemma comm_flip (K M : Sq ι) : -commutator K M = commutator M K := by
  funext i j
  simp only [Pi.neg_apply, commutator, Finset.sum_sub_distrib, neg_sub]

lemma skew_sum (f : Sq ι) (h : ∀ i j, f i j = -f j i) : ∑ i, ∑ j, f i j = 0 := by
  have e : ∑ i, ∑ j, f i j = -(∑ j, ∑ i, f i j) := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
  rw [Finset.sum_comm] at e
  rw [Finset.sum_comm]; linarith only [e]

def energy (x : Sq ι) := ∑ i, ∑ j, (x i j)^2

lemma energy_const {K : Sq ι} (hK : ∀ i j, K i j = -K j i)
    {x : ℝ → Sq ι} {r : ℝ} (hx : HasDerivAt x (action K (x r)) r) :
    HasDerivAt (fun t => energy (x t)) 0 r := by
  have e : ∑ i, ∑ j, 2 * x r i j * action K (x r) i j = 0 := by
    simp only [action_eq, comm_flip, commutator, Finset.mul_sum, mul_sub,
      Finset.sum_sub_distrib]
    refine sub_eq_zero.mpr (Eq.trans (b := 0) ?_ (Eq.symm ?_))
    · refine Finset.sum_eq_zero fun i _ => skew_sum _ fun j l => ?_
      rw [hK l j]; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => skew_sum _ fun i l => ?_
      rw [hK i l]; ring
  rw [← e]
  unfold energy
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  simpa using! (hasDerivAt_pi.mp (hasDerivAt_pi.mp hx i) j).pow 2

lemma energy_bd {x y : Sq ι} (h : energy x = energy y) :
    ‖x‖ ≤ Fintype.card ι * ‖y‖ := by
  have e : energy y ≤ ∑ _ : ι, ∑ _ : ι, ‖y‖^2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have : |y i j| ≤ ‖y‖ := (norm_le_pi_norm (y i) j).trans (norm_le_pi_norm y i)
    price
  rw [← h] at e
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have h1 : (x i j)^2 ≤ ∑ k, (x i k)^2 :=
    Finset.single_le_sum (f := fun k => (x i k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ k, (x i k)^2) ≤ energy x :=
    Finset.single_le_sum (f := fun i => ∑ k, (x i k)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  price

lemma steady {f : ℝ → ℝ} {s t : ℝ} (h : ∀ r ∈ uIcc s t, HasDerivAt f 0 r) : f t = f s := by
  obtain ⟨_, _, eq⟩ := mvt_uIcc h
  exact sub_eq_zero.mp (eq.trans (zero_mul _))

lemma Ready.U_bd [Trial] {z : Plan} {g : Met} {K : P → Sq ι} {p : P} {s t : ℝ}
    (hg : Ready g)
    (hA : ∀ p ∈ z.track g, CAt 0 (action ∘ K) p)
    (hK : ∀ p ∈ z.track g, ∀ i j, K p i j = -K p j i)
    (hp : p ∈ z.track g) (hs : s ∈ z.window) (ht : t ∈ z.window) :
    ‖U g (action ∘ K) p s t‖ ≤ Fintype.card ι := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => energy_bd ?_
  suffices (fun r => energy (U g (action ∘ K) p s r x)) t =
      energy (U g (action ∘ K) p s s x) by
    simpa only [U, Ode.prop_self, ContinuousLinearMap.id_apply] using this
  apply steady (f := fun r => energy (U g (action ∘ K) p s r x))
  intro r hr
  have hw := z.conn.uIcc_subset hs ht hr
  exact energy_const (hK _ (hg.stay hp hw)) ((hg.coeff hA hp hs hw).hasDerivAt_apply x)

lemma correct_pay [Trial] {g : Met} {F : P → Sq ι} (hs : tsupport F ⊆ Plan.core.track g) :
    Payload .core g 0 F :=
  ⟨fun _ _ _ => rfl, fun _ hp => by_contradiction fun hn =>
    hp (hs (subset_closure hn))⟩

variable [Run] {z : ℋ Plan} {g : ℋ Met}

lemma SkewOn.generator {K : ℋ (P → Sq ι)} (hK : SkewOn K (z.track g))
    (h : Play z g) : Generator z g (action ∘ K) := by
  let A : ℋ (P → Sq ι →L[ℝ] Sq ι) := action ∘ K
  have sym (p : ℋ P) (hp : Ev (p ∈ z.track g)) :
      N.g.Sym ⊤ A p (fun _ => 1) 1 := (hK.sym p hp).clm actionB
  refine ⟨sym, ?_⟩
  have reg := coeff_reg sym
  intro p s t hp hs ht
  have b : Ev (‖U g (action ∘ K) p s t‖ ≤ Fintype.card ι) := by
    evt [h.climate.ready, reg, hK.skew, hp, hs, ht] with c reg skew hp hs ht
    exact c.U_bd reg skew hp hs ht
  dominance

end

-- end internal

section

variable [Run] {g : ℋ Met} {ι : Type} [Fintype ι]

/-- The matrix correction solves the inhomogeneous transport
equation modulo negligible, supported on the same seed tube. -/
public theorem Climate.correct_spec (hg : Climate g) {K F : ℋ (P → ι → ι → ℝ)}
    (hK : SkewOn K (seed g)) (hF : Damped F 1 1) (hs : Ev (tsupport F ⊆ seed g)) :
    Damped (correct g K F) 1 1 ∧
    Ev (tsupport (correct g K F) ⊆ seed g) ∧
    ∀ p : ℋ P, TinyAt
      (fun x => transport g (correct g K F) x + commutator (K x) (correct g K F x) - F x) p := /-impl-/ by
  simp only [seed, correct] at hK hs ⊢
  have h : Data .core g (action ∘ K) 0 F 1 1 :=
    ⟨hg.core, lo_one, hK.generator hg.core, hs.mono fun e => correct_pay e,
      fun _ _ => Sym.zero, fun p _ => hF p⟩
  refine ⟨h.damped, h.support, fun p => ?_⟩
  have e (g : Met) (K F : P → Sq ι) [Trial] :
      res .core g (action ∘ K) 0 F =
        fun x => transport g (cut .core g (action ∘ K) 0 F) x +
          commutator (K x) (cut .core g (action ∘ K) 0 F x) - F x := by
    funext x; rw [res, Function.comp_apply, action_eq, sub_neg_eq_add]
  simpa only [e] using h.tiny modt_one modt_one (core_work p)

variable {A : ℋ Type} [∀ [Cur], TopologicalSpace A]
  {G : ℋ (A → Met)} [∀ [Cur], Nonempty A]

/-- Joint regularity of the correction. No skew needed for qualitative regularity. -/
public theorem JMet.correct_family (h : JMet G) (hg : ∀ a : ℋ A, Climate (G a))
    {K F : ℋ (A → P → ι → ι → ℝ)}
    (hK : Family (fun a => seed (G a)) K) (hF : Family (fun _ => univ) F)
    (hs : Ev (∀ a, tsupport (F a) ⊆ seed (G a))) :
    Family (fun _ => univ) (fun a => correct (G a) (K a) (F a)) := /-impl-/ by
  simp only [seed, correct] at hK hs ⊢
  refine h.cut_family hg ?_ (.zero _) ?_ (hs.mono fun hs a => correct_pay (hs a))
  · intro k
    have act := (actionB (ι := ι)).contDiff (n := ((k : ℕ∞) : WithTop ℕ∞))
    exact (hK k).mono fun h a p hp => (h a p hp).post' act
  · exact fun k => (hF k).mono fun h a p _ => h a p trivial

end

-- begin internal

/-! ## Plateaux -/

lemma gate_one {a b x : ℝ} (ha : 0 < a) (h : x ∈ Ioo (2*a) ((1/2)*b)) : gate a b x = 1 := by
  obtain ⟨_, _⟩ := h
  rw [gate, cap_zero ha.le (by price) (by price), sub_zero, one_mul]
  exact cap_one (by price) (by price)

lemma gate_mem {a b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (h : gate a b x ≠ 0) :
    x ∈ Icc a b := by
  obtain ⟨l, u⟩ := mul_ne_zero_iff.mp h
  constructor
  · by_contra! lt
    exact (sub_ne_zero.mp l) (cap_one (by price) (by price)).symm
  · by_contra! gt
    exact u (cap_zero (by price) (by price) (by price))

section
variable [Trial] {j : Chunk} {r : ℝ}

lemma plateau_pay (g : Met) (z : Plan) : Payload z g (launchPlateau z) 0 := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro p ht hp
  contrapose! hp
  obtain ⟨hx, hf⟩ := mul_ne_zero_iff.mp hp
  exact ⟨ht, gate_mem (by price only [bank_pos]) (len_nonneg _) hx,
    gate_mem z.limit_pos (len_nonneg _) hf⟩

omit [Trial] in
lemma Plan.band_scale (j : Chunk) (hr : 1 ≤ r) : (band j r).scale = r := max_eq_right hr

lemma Ready.plateau_one {g : Met} {p : P} (hg : Ready g) (hr : 1 ≤ r)
    (ht : tick p ∈ j.over) (hp : radius p ∈ Icc (1/3) 3)
    (hf : len p.2 ∈ Icc r⁻¹ r) : plateau g j r =ᶠ[𝓝 p] weight := by
  obtain ⟨ht', gd, hx, hf'⟩ := hg.cover (z := .band j r) ht hp (by rwa [Plan.band_scale j hr])
  have ho := hood_one (by linarith only [ht']) (over_work j ht)
  have t : Tendsto (fun q => (q, (Plan.band j r).start)) (𝓝 p) (𝓝 (p, (Plan.band j r).start)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have a := gd.continuous.tendsto.comp t
  have F : Continuous (fun p : P => len p.2) := continuous_len.comp continuous_snd
  filter_upwards [time_diff.continuous.continuousAt.eventually ho, t.eventually gd.eventually,
    a.eventually (radius_cont.continuousAt.eventually (isOpen_Ioo.eventually_mem hx)),
    a.eventually (F.continuousAt.eventually (isOpen_Ioo.eventually_mem hf'))]
    with p ho gd hx hf
  simp only [Function.comp_apply, Function.uncurry_apply_pair] at hx hf
  rw [plateau, cut_homogeneous _ gd, launchPlateau, gate_one (by price only [d_pos]) hx,
    gate_one (inv_pos.mpr (Plan.limit_pos _)) hf, show (Plan.band j r).chunk = j from rfl, ho,
    one_smul, mul_one, smul_eq_mul, mul_one]

end

section
variable [Run] {z : ℋ Plan} {g : ℋ Met} {r : ℋ ℝ} {p : ℋ P}

lemma Play.box (h : Play z g) (hp : Ev (p ∈ z.box)) : Ev (p ∈ z.track g) := by
  evt [h.climate.ready, hp] with c hp
  exact c.box hp

lemma Play.event_sym (h : Play z g) (hp : Ev (p ∈ z.box)) :
    N.g.Sym ⊤ event p (fun _ => 1) 1 := by
  have tr := h.box hp
  have q0 : Ev (|q (p.1 0)| ≤ d/4) := by
    evt [hp]; change |q (time p)| ≤ _; rw [hp.1]; exact z.q_start
  have s0 := S_mag (t := p.1 0) (by dominance [d_mag])
  exact (viaOne (unit_id (h.dom tr)).fst (pun_sym (h.large tr))).mono (by dominance)

lemma gate_sym {n : ℕ} {f : ℋ (P → X n)} {a b : ℋ ℝ} (hf : N.g.Sym ⊤ f p (fun _ => 1) 1)
    (ha : N.Mag 0 a) (hb : N.Mag 0 b) :
    N.g.Sym ⊤ (fun p => gate a b (len (f p))) p (fun _ => 1) 1 := by
  have sq := hf.length_sq
  simp only [one_pow] at sq
  have lo : Gap a (2*a) := by
    simpa only [one_mul] using (Gap.const (v := 1) (w := 2) (by norm_num) (by norm_num)).scale ha
  have hi : Gap ((1/2)*b) b := by
    simpa only [one_mul] using (Gap.const (v := 1/2) (w := 1) (by norm_num) (by norm_num)).scale hb
  simpa only [one_mul] using!
    ((Sym.fixed (1:ℝ)).sub (cap_sq_sym sq lo)).mul (cap_sq_sym sq hi)

lemma launchPlateau_sym (h : Play z g) (hp : Ev (p ∈ z.box)) :
    N.g.Sym ⊤ (launchPlateau z) p (fun _ => 1) 1 := by
  have x := gate_sym (a := d/16) (b := 16*bank) (h.event_sym hp)
    (by dominance [d_mag]) (by dominance [N_bank])
  have b : N.Mag 0 z.limit := by
    unfold Plan.limit
    dominance [N_bank, h.bd, Ev.all z.one_le]
  have f := gate_sym (unit_id (h.dom (h.box hp))).snd (a := z.limit⁻¹) (by dominance) b
  simpa only [one_mul] using! x.mul f

lemma Climate.plateau_data (hg : Climate g) (j : Chunk) (hr : Ev (1 ≤ r)) (hm : N.Bd 0 r) :
    Data (.band j r) g 0 (launchPlateau (.band j r)) 0 1 1 :=
  let play : Play (.band j r) g := ⟨hg, by dominance! only [hm, hr.mono (Plan.band_scale j)]⟩
  ⟨play, lo_one, Generator.zero _ _, Ev.all (plateau_pay ..),
    fun _ => launchPlateau_sym play, fun _ _ => Sym.zero⟩

lemma Data.plateau_supp {j : Chunk}
    (h : Data (.band j r) g 0 (launchPlateau (.band j r)) 0 1 1) :
    Ev (tsupport (plateau g j r) ⊆ (Plan.band j r).track g) := by
  simp only [plateau]
  exact h.support

end

-- end internal

section

variable [Run] {g : ℋ Met} {r : ℋ ℝ}

/-- Explicit control of the plateau's frequency support. -/
public theorem Climate.spread_plateau (hg : Climate g) (a : Chunk) (hr : Ev (1 ≤ r))
    (hm : N.Bd 0 r) :
    Ev (∀ p ∈ tsupport (plateau g a r), len p.2 ∈ Icc (spread r)⁻¹ (spread r)) := /-impl-/ by
  have h := hg.plateau_data a hr hm
  evt [h.plateau_supp, h.play.spread_track, hr] with s w hr
  rw [Plan.band_scale a hr] at w
  exact fun p hp => w p (s hp)

/-- The plateau for chunk `a` and frequency radius `r`:
localized as required and transported (where working) up to negligible;
equal to the weight on the desired part of the annulus. -/
public theorem Climate.plateau_spec (hg : Climate g) (a : Chunk) (hr : Ev (1 ≤ r)) (hm : N.Bd 0 r) :
    Damped (plateau g a r) 1 1 ∧
    Hard (tsupport (plateau g a r)) ∧
    Ev (∀ p ∈ tsupport (plateau g a r), Region p.1) ∧
    (∀ p : ℋ P, Ev (q (p.1 0) ∈ a.working) → TinyAt (transport g (plateau g a r)) p) ∧
    Ev (∀ p : P, q (p.1 0) ∈ a.over →
      len (pun p.1) ∈ Icc (1/3) 3 → len p.2 ∈ Icc r⁻¹ r →
        plateau g a r =ᶠ[𝓝 p] fun p' => w p'.1) := /-impl-/ by
  have h := hg.plateau_data a hr hm
  refine ⟨?_, fun p hp => h.play.hard p ?_, ?_, ?_, ?_⟩
  · simp only [plateau]; exact h.damped
  · evt [hp, h.plateau_supp] with hp s
    exact s hp
  · evt [h.plateau_supp, h.play.region] with s reg
    exact fun p hp => reg p (s hp)
  · intro p hp
    simp only [plateau]
    simpa only [res_zero] using h.tiny modt_one modt_one (p := p) hp
  · evt [hg.ready, hr] with hg hr
    exact fun _ => hg.plateau_one hr

variable {A : ℋ Type} [∀ [Cur], TopologicalSpace A]
  {G : ℋ (A → Met)} [∀ [Cur], Nonempty A]

/-- Joint regularity of the plateau. -/
public theorem JMet.plateau_family (h : JMet G) (hg : ∀ a : ℋ A, Climate (G a))
    (chunk : Chunk) (hr : Ev (1 ≤ r)) (hm : N.Bd 0 r) :
    Family (fun _ => univ) (fun a => plateau (G a) chunk r) := /-impl-/ by
  simp only [plateau]
  refine h.cut_family hg (.zero _) ?_ (.zero _) (Ev.all fun _ => plateau_pay _ _)
  intro k
  let z : ℋ Plan := .band chunk r
  have reg : Ev (∀ p ∈ z.box, CAt k (launchPlateau z) p) :=
    Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp =>
      (((hg Classical.ofNonempty).plateau_data chunk hr hm).launch p hp).uc k le_top
  exact reg.mono fun h _ p hp => joint_const_param (h p hp)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll

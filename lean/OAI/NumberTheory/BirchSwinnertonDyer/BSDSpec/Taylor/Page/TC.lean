module
public import OAI.NumberTheory.BirchSwinnertonDyer.Radii

/-!
# Taylor coefficient arithmetic
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page

open Complex Filter Set Topology
open scoped ComplexOrder

variable {f g : ℂ → ℂ}

theorem tc_succ (f : ℂ → ℂ) (n : ℕ) :
    tc f (n+1) = tc (deriv f) n / (n+1) := by
  simp [tc, iteratedDeriv_succ', Nat.factorial_succ, div_mul_eq_div_div_swap]

theorem tc_const (c : ℂ) (n : ℕ) :
    tc (fun _ => c) n = if n = 0 then c else 0 := by
  cases n <;> simp [tc, iteratedDeriv_const]

theorem tc_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    tc (fun z => c * f z) n = c * tc f n := by
  simpa only [div_eq_inv_mul, inv_inv] using tc_div_const f c⁻¹ n

theorem tc_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    tc (fun z => f z - g z) n = tc f n - tc g n :=
  congrArg (· / _) (iteratedDeriv_sub hf.contDiffAt hg.contDiffAt) |>.trans (sub_div ..)

theorem tc_affine (a b : ℂ) (n : ℕ) :
    tc (fun z => a - b*z) n = if n = 0 then a else if n = 1 then -b else 0 := by
  cases n with
  | zero => simp [tc_zero]
  | succ n =>
    have e : deriv (fun z => a - b*z) = fun _ => -b := by ext; simp
    rw [tc_succ, e, tc_const]
    cases n <;> simp

theorem tc_scale (hf : AnalyticAt ℂ f 0) (b : ℂ) (n : ℕ) :
    tc (fun z => f (b*z)) n = b^n * tc f n := by
  induction n generalizing f with
  | zero => simp [tc_zero]
  | succ n ih =>
    simp only [tc_succ]
    have e : deriv (fun z => f (b*z)) =ᶠ[𝓝 0] fun z => b * deriv f (b*z) := by
      have h : Tendsto (fun z => b*z) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (α := ℂ) (x := 𝓝 0)).const_mul b
      filter_upwards [h.eventually hf.eventually_analyticAt] with z hz
      simpa [Function.comp_def, mul_comm b] using
        (hz.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul b)).deriv
    rw [tc_congr e, tc_const_mul, ih hf.deriv]
    ring

/-- Taylor coefficient of log-germ at 0. Principal branch. -/
def lc (f : ℂ → ℂ) := tc (fun z => log (f z))

structure UnitG (f : ℂ → ℂ) : Prop where
  pos : 0 < f 0
  analytic : AnalyticAt ℂ f 0

theorem UnitG.mul (hf : UnitG f) (hg : UnitG g) : UnitG (fun z => f z * g z) :=
  ⟨mul_pos hf.pos hg.pos, hf.analytic.mul hg.analytic⟩

theorem UnitG.slit (hf : UnitG f) : f 0 ∈ slitPlane :=
  Or.inl hf.pos.1

theorem UnitG.log (hf : UnitG f) : AnalyticAt ℂ (fun z => log (f z)) 0 :=
  hf.analytic.clog hf.slit

theorem UnitG.log_real (hf : UnitG f) : (Complex.log (f 0)).im = 0 := by
  rw [log_im, arg_eq_zero_iff]
  exact ⟨hf.pos.1.le, hf.pos.2.symm⟩

theorem lc_of_exp (hg : ContinuousAt g 0) (hr : (g 0).im = 0)
    (h : f =ᶠ[𝓝 0] (fun z => exp (g z))) :
    lc f = tc g := by
  apply tc_congr
  filter_upwards [h, ((continuous_im.tendsto _).comp hg) (Ioo_mem_nhds (a := -Real.pi) (b := Real.pi)
    (by rw [hr]; simpa using Real.pi_pos) (by rw [hr]; exact Real.pi_pos))]
    with z hz ⟨hz₁,hz₂⟩
  exact (congrArg log hz).trans (log_exp hz₁ hz₂.le)

theorem lc_congr (h : f =ᶠ[𝓝 0] g) : lc f = lc g :=
  tc_congr (h.fun_comp log)

theorem lc_mul (hf : UnitG f) (hg : UnitG g) (n : ℕ) :
    lc (fun z => f z * g z) n = lc f n + lc g n := by
  rw [lc_of_exp (hf.log.continuousAt.add hg.log.continuousAt)
    (by simp [hf.log_real, hg.log_real])]
  · exact tc_add hf.log hg.log n
  · filter_upwards [hf.analytic.continuousAt.eventually_ne hf.pos.ne',
        hg.analytic.continuousAt.eventually_ne hg.pos.ne'] with z hf' hg'
    simp [exp_add, exp_log hf', exp_log hg']

theorem lc_zero (f : ℂ → ℂ) : lc f 0 = log (f 0) := tc_zero _

theorem lc_const (c : ℂ) (n : ℕ) :
    lc (fun _ => c) n = if n = 0 then log c else 0 :=
  tc_const _ _

theorem UnitG.pow (hf : UnitG f) (m : ℕ) : UnitG (fun z => f z ^ m) :=
  ⟨pow_pos hf.pos _, hf.analytic.pow _⟩

theorem lc_pow (hf : UnitG f) (m n : ℕ) :
    lc (fun z => f z ^ m) n = m * lc f n := by
  induction m with
  | zero => simp [lc_const]
  | succ m ih => simp [pow_succ, lc_mul (hf.pow _) hf, ih, add_mul]

theorem lc_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (h : ∀ i, UnitG (F i)) (n : ℕ) :
    lc (fun z => ∏ i ∈ s, F i z) n = ∑ i ∈ s, lc (F i) n := by
  classical
  induction s using Finset.induction with
  | empty => simp [lc_const]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [lc_mul (h i), ih]
    constructor
    · exact Finset.prod_pos fun i _ => (h i).pos
    · exact Finset.analyticAt_fun_prod _ fun i _ => (h i).analytic

theorem lc_affine_aux (b : ℂ) (n : ℕ) :
    lc (fun z => 1 - b*z) (n+1) = -b^(n+1) / (n+1) := by
  let d := deriv (fun z => log (1 - b*z))
  have hd : AnalyticAt ℂ d 0 :=
    ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).clog (by simp)).deriv
  have e : (fun z => d z - b * (z * d z)) =ᶠ[𝓝 0] (fun _ => -b) := by
    have hc : Continuous (fun z => 1 - b*z) := by fun_prop
    filter_upwards [(hc.tendsto 0) (isOpen_slitPlane.mem_nhds (by simp))] with z hz
    have h : 1 - b*z ≠ 0 := slitPlane_ne_zero hz
    dsimp [d]
    rw [(((hasDerivAt_id' z).const_mul b).const_sub 1).clog hz |>.deriv]
    field_simp
    ring
  unfold lc
  rw [tc_succ]
  congr 1
  change tc d n = _
  have step (k : ℕ) := congrFun (tc_congr e) k
  have ad : AnalyticAt ℂ (fun z => b * (z * d z)) 0 := by fun_prop
  simp only [tc_sub hd ad, tc_const_mul, tc_const] at step
  induction n with
  | zero => simpa [tc_zero] using step 0
  | succ n ih =>
    specialize step (n+1)
    rw [tc_shift hd, ih, _root_.ite_eq_right (Nat.succ_ne_zero _), sub_eq_zero] at step
    rw [step]; ring

theorem UnitG.const {a : ℂ} (ha : 0 < a) : UnitG (fun _ => a) :=
  ⟨ha, analyticAt_const⟩

theorem UnitG.affine {a : ℂ} (ha : 0 < a) (b : ℂ) : UnitG (fun z => a - b*z) :=
  ⟨by simpa, by fun_prop⟩

theorem lc_affine {a : ℂ} (ha : 0 < a) (b : ℂ) (n : ℕ) (hn : 0 < n) :
    lc (fun z => a - b*z) n = -(b/a)^n / n := by
  obtain _|n := n
  · omega
  have : (fun z => a - b*z) = fun z => a * (1 - b/a*z) := by
    ext; field_simp [ha.ne']
  rw [this, lc_mul (.const ha) (.affine one_pos _), lc_const, lc_affine_aux]
  simp

open Metric

theorem lc_limit {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {s : Set ℂ}
    (hs : IsOpen s) (h0 : 0 ∈ s) (hf : UnitG f)
    (h : TendstoLocallyUniformlyOn F f l s)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) s) (n : ℕ) :
    Tendsto (fun i => lc (F i) n) l (𝓝 (lc f n)) := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_slitPlane.mem_nhds hf.slit)
  obtain ⟨t,ht,htF⟩ := tendstoLocallyUniformlyOn_iff.mp h (r/2) (by positivity) 0 h0
  rw [hs.nhdsWithin_eq h0] at ht
  obtain ⟨v,hv,hvo,hv0⟩ := _root_.mem_nhds_iff.mp (inter_mem (inter_mem (hs.mem_nhds h0) ht)
    (hf.analytic.continuousAt (ball_mem_nhds (f 0) (half_pos hr))))
  have vs : v ⊆ s := fun z hz => (hv hz).1.1
  have vf {z} (hz : z ∈ v) : dist (f z) (f 0) < r/2 := (hv hz).2
  have ok : ∀ᶠ i in l, MapsTo (F i) v (closedBall (f 0) r) := by
    filter_upwards [htF] with i hi z hz
    rw [mem_closedBall]
    apply (dist_triangle _ (f z) _).trans
    rw [dist_comm (F i z)]
    linarith [vf hz, hi z (hv hz).1.2]
  apply tc_limit hvo hv0
  · have uc : UniformContinuousOn log (closedBall (f 0) r) :=
      (isCompact_closedBall ..).uniformContinuousOn_of_continuous <|
        continuousOn_id.clog fun _ hz => sub hz
    exact uc.comp_tendstoLocallyUniformlyOn (h.mono vs)
      (fun _ hz => (vf hz).le.trans (by linarith)) ok
  · filter_upwards [ok,hd] with i hov hdi
    exact (hdi.mono vs).clog fun _ hz => sub (hov hz)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page

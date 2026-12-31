module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.RedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Engine
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle

/-!
# Propagation in radial models and through the redshift slab

Proof of `RedAPI`. We also include general lemmas for constructing round
propagations; these will be useful again in the ordinary Schwarzschild
slab in the template construction.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Radial test for propagation of round fronts
-/

namespace Ham
open SmoothBranching

/-- At a given time and radius, the Hamiltonian is stationary
in angles at zero slope (and even in slope). -/
structure RadialAt (H : Ham) (t x c : ℝ) : Prop where
  cd : ∀ n, n ≠ 0 → ContDiffAt ℝ 3 H.val (t,n,x,0)
  zero : ∀ n, n ≠ 0 → H (t,n,x,0) = c
  parity : ∀ n, n ≠ 0 → ∀ p, H (t,n,x,-p) = H (t,n,x,p)

variable {H : Ham} {s t x c : ℝ}

lemma RadialAt.velocity (h : H.RadialAt t x c) {n} (hn : n ≠ 0) :
    H.velocity (t,n,x,0) = (0,c,0) := by
  have hd := (h.cd _ hn).differentiableAt (by decide)
  have e : H.dp (t,n,x,0) = 0 := by
    ext i
    let v : V 3 := Pi.single i 1
    have he' : (fun u : ℝ => H (t,n,x,0 + u • (-v))) = (fun u => H (t,n,x,0 + u • v)) :=
      funext fun u => by simp [h.parity n hn]
    have ha := d_p hd (-v)
    dsimp only at ha
    rw [he'] at ha
    have hh := ha.unique (d_p hd v)
    simp only [dotProduct_neg, v, dotProduct_single, mul_one] at hh
    simpa using neg_eq_self.mp hh
  have f : H.dn (t,n,x,0) = 0 := by
    ext i
    let v : V 3 := Pi.single i 1
    have dh := d_val hd ((d_line n v).prodMk (hasDerivAt_const 0 (x,(0:V 3)))) (by simp)
    have hn' : n + (0:ℝ) • v ≠ 0 := by simpa
    have hf : ∀ᶠ u in 𝓝 (0:ℝ), H (t,n+u • v,x,0) = c :=
      ((d_line n v).continuousAt.eventually_ne hn').mono fun u hu => h.zero _ hu
    simpa [v] using dh.unique ((hasDerivAt_const _ c).congr_of_eventuallyEq hf)
  simp [Ham.velocity, e, f, h.zero n hn]

lemma propagate_round (r : ℝ → ℝ) (hs : r s = x)
    (hr : ∀ u ∈ uIcc s t, ∃ c, HasDerivAt r c u ∧ H.RadialAt u (r u) c) :
    H.Cross s (.round x) t ∧
      ∀ u ∈ uIcc s t, H.advance s (.round x) u = .round (r u) := by
  refine propagate (fun u => .round (r u)) (by rw [hs]) (fun _ _ => Front.regular_round _) ?_
  intro u hu y
  obtain ⟨c, hd, hc⟩ := hr u hu
  have hn := nz (rad_hat y)
  refine ⟨hc.cd _ hn, ?_⟩
  simp only [Front.round_run, hc.velocity hn]
  exact (hasDerivAt_const _ _).prodMk (hd.prodMk (hasDerivAt_const _ _))

/-- Round propagation near equilibrium, via the autonomous scalar ODE. -/
lemma nearby_round (g : ℝ → ℝ) {D : Set ℝ} (hD : IsOpen D) (hx : x ∈ D) (he : g x = 0)
    (hg : ∀ y ∈ D, ContDiffAt ℝ 1 g y)
    (hr : ∀ u ∈ uIcc s t, ∀ y ∈ D, H.RadialAt u y (g y)) :
    ∀ᶠ r in 𝓝 x, ∀ u ∈ uIcc s t, ∃ y, H.advance s (.round r) u = .round y := by
  let P := ode {z | z.2 ∈ D} (fun z => g z.2)
  have hp : P.Good := ode_good_of_contDiffOn (hD.preimage continuous_snd) fun z hz =>
    ((hg _ hz).comp z contDiffAt_snd).contDiffWithinAt
  have hl : P.Lives s x t := by
    refine ⟨fun _ => x, fun u _ => ⟨hx, ?_⟩, rfl⟩
    change HasDerivWithinAt _ (g x) _ _
    rw [he]
    exact (hasDerivAt_const _ _).hasDerivWithinAt
  filter_upwards [(hp.isOpen_states s t).mem_nhds hl] with r hl u hu
  have ha := propagate_round (H := H) (s := s) (t := t) (P.flow s r) (P.flow_self ..)
    (fun v hv =>
      have hv' := hp.uIcc_life hl hv
      ⟨_, hp.hasDerivAt hv', hr v hv _ (hp.finish hv')⟩)
  exact ⟨_, ha.2 u hu⟩

lemma radial_dx {g : ℝ → ℝ} (dg : HasDerivAt g c x)
    (hr : ∀ᶠ u in 𝓝 x, H.RadialAt t u (g u)) {n} (hn : n ≠ 0) :
    H.dx (t,n,x,0) = c := by
  have dh := d_val ((hr.self_of_nhds.cd n hn).differentiableAt (by decide))
    ((hasDerivAt_const x n).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ (0:V 3)))) rfl
  simpa using dh.unique (dg.congr_of_eventuallyEq (hr.mono fun _ hu => hu.zero n hn))

end Ham

/-!
## Inverting the first integral for the redshifted fronts

We work on `|U| < 0.01`, `|t| < 2` (time covers [0,1]).
The derivative of the first integral with respect to U is positive;
an endpoint estimate gives existence; then we use implicit functions.
Of particular interest are:

* the evolution equation in t;
* negative derivative of final radius with respect to β, since the
  first integral increases linearly in this parameter;
* final radius 2 when β=0, by calibration of initial data.
-/

namespace Red
open SmoothBranching.Extensions

variable {m β t : ℝ}

lemma zero_param : (0:ℝ) ∈ params := by constructor <;> norm_num

variable (hm : m ∈ masses)
include hm

private lemma mass_pos : 0 < m := lt_of_lt_of_le (by norm_num) hm.1

private lemma pos : 0 < 2*m := mul_pos (by norm_num) (mass_pos hm)

private lemma prod_small (ht : |t| < 2) {u : ℝ} (hu : |u| ≤ 0.01) :
    |-t*u / (2*m)| < 0.1 := by
  rw [abs_div, abs_of_pos (pos hm), div_lt_iff₀ (pos hm), abs_mul, abs_neg]
  calc
    _ ≤ 2 * 0.01 := mul_le_mul ht.le hu (abs_nonneg _) (by norm_num)
    _ < 0.1 * (2 * 0.999) := by norm_num
    _ ≤ _ := by gcongr; exact hm.1

private lemma offset : |2*m-2| ≤ 0.002 := by
  rw [abs_le]
  constructor <;> linarith [hm.1, hm.2]

private lemma target (hb : β ∈ params) : |initial m β| ≤ 0.005 := by
  have he : Real.exp (-1*(2*m-2) / (2*m)) ≤ 2 := by
    have ha := prod_small hm (t := 1) (by norm_num) ((offset hm).trans (by norm_num))
    exact (Real.exp_le_exp.mpr (abs_lt.mp ha).2.le).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
  have hf : |first m 1 (2*m-2)| ≤ 0.002 * 2 := by
    rw [first, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (offset hm) he (Real.exp_pos _).le (by norm_num)
  exact (abs_add_le ..).trans ((add_le_add hf (abs_le.mpr hb)).trans (by norm_num))

omit hm in
private lemma cont (m t : ℝ) : Continuous (first m t) := by unfold first; fun_prop

private lemma branch (hb : β ∈ params) (ht : |t| < 2) :
    |U m β t| < 0.01 ∧ first m t (U m β t) = initial m β := by
  rw [abs_lt]
  apply Classical.epsilon_spec (p := fun u => u ∈ Ioo (-0.01) 0.01 ∧ first m t u = initial m β)
  refine intermediate_value_Ioo (by norm_num) (cont m t).continuousOn ?_
  have he (u : ℝ) (hu : |u| ≤ 0.01) : 0.9 < Real.exp (-t*u/(2*m)) := calc
    _ = -0.1 + 1 := by norm_num
    _ < -t*u/(2*m) + 1 := by gcongr; exact (abs_lt.mp (prod_small hm ht hu)).1
    _ ≤ _ := Real.add_one_le_exp _
  obtain ⟨a,b⟩ := abs_le.mp (target hm hb)
  constructor
  · exact lt_of_lt_of_le
      (mul_lt_mul_of_neg_left (he (-0.01) (by norm_num)) (by norm_num))
      (le_trans (by norm_num) a)
  · exact lt_of_le_of_lt (le_trans b (by norm_num))
      (mul_lt_mul_of_pos_left (he 0.01 (by norm_num)) (by norm_num))

private lemma d_first {T V : ℝ → ℝ} {dT dV a}
    (hT : HasDerivAt T dT a) (hV : HasDerivAt V dV a) :
    HasDerivAt (fun x => first m (T x) (V x))
      (((2*m-T a*V a)*dV - (V a)^2*dT) / (2*m) * Real.exp (-T a*V a/(2*m))) a := by
  have h := hV.fun_mul (((hT.fun_neg.fun_mul hV).div_const (2*m)).exp)
  exact h.congr_deriv (by field_simp [(mass_pos hm).ne']; ring)

private lemma sep (ht : |t| < 2) {u : ℝ} (hu : |u| < 0.01) : 0 < 2*m-t*u := by
  have := (lt_div_iff₀ (pos hm)).mp (abs_lt.mp (prod_small hm ht hu.le)).1
  linarith [pos hm]

private lemma deriv_pos (ht : |t| < 2) {u : ℝ} (hu : |u| < 0.01) :
    0 < deriv (first m t) u := by
  have h := d_first hm (hasDerivAt_const u t) (hasDerivAt_id' u)
  simp only [mul_one, mul_zero, sub_zero] at h
  exact h.deriv.symm ▸ mul_pos (div_pos (sep hm ht hu) (pos hm)) (Real.exp_pos _)

private lemma U_eq (ht : |t| < 2) {u} (hu : u ∈ Ioo (-0.01) 0.01)
    (he : first m t u = initial m β) : U m β t = u := by
  have hs : StrictMonoOn (first m t) (Ioo (-0.01) 0.01) :=
    strictMonoOn_of_deriv_pos (convex_Ioo ..) (cont m t).continuousOn
      fun _ hx => deriv_pos hm ht (abs_lt.mpr (by rwa [interior_Ioo] at hx))
  have hh := Classical.epsilon_spec
    (p := fun v => v ∈ Ioo (-0.01) 0.01 ∧ first m t v = initial m β) ⟨u, hu, he⟩
  exact hs.injOn hh.1 hu (hh.2.trans he.symm)

lemma radius_zero : radius m 0 = 2 := by
  have he : U m 0 1 = 2*m-2 :=
    U_eq hm (by norm_num) (abs_lt.mp (lt_of_le_of_lt (offset hm) (by norm_num)))
      (by simp [initial])
  rw [radius, he]; ring

private lemma smooth (hb : β ∈ params) (ht : |t| < 2) :
    ContDiffAt ℝ ∞ (fun z => U m z.1 z.2) (β,t) ∧
      ∀ᶠ z in 𝓝 (β,t), first m z.2 (U m z.1 z.2) = initial m z.1 := by
  obtain ⟨hu, he⟩ := branch hm hb ht
  let R (z : (ℝ × ℝ) × ℝ) := first m z.1.2 z.2 - initial m z.1.1
  have hR : ContDiffAt ℝ ∞ R ((β,t), U m β t) := by
    unfold R initial first
    fun_prop
  have hd : deriv (fun v => R ((β,t),v)) (U m β t) ≠ 0 := by
    dsimp only [R]
    rw [deriv_sub_const]
    exact (deriv_pos hm ht hu).ne'
  obtain ⟨_, g, hg, hg₀, -, hg', -⟩ := (hR.tendsCAt (l := pure ())).exists_implicit
    (by decide) (sub_eq_zero.mpr he) (scalar_invertible hd)
  rw [← hg₀] at hu
  have hsol : ∀ᶠ z in 𝓝 (β,t), U m z.1 z.2 = g z := by
    filter_upwards [hg', hg.contDiffAt.continuousAt.abs.eventually
        (gt_mem_nhds hu), continuousAt_snd.abs.eventually (gt_mem_nhds ht)]
      with z hz hu ht
    exact U_eq hm ht (abs_lt.mp hu) (sub_eq_zero.mp hz)
  refine ⟨hg.contDiffAt.congr_of_eventuallyEq hsol, ?_⟩
  filter_upwards [hsol, hg'] with z he hz
  rw [he]
  exact sub_eq_zero.mp hz

lemma radius_cd (hb : β ∈ params) : ContDiffAt ℝ ∞ (radius m) β :=
  contDiffAt_const.sub ((smooth hm hb (t := 1) (by norm_num)).1.comp
    (f := fun b => (b,1)) β (contDiffAt_id.prodMk contDiffAt_const))

lemma radius_deriv_neg (hb : β ∈ params) : deriv (radius m) β < 0 := by
  have ht : |(1:ℝ)| < 2 := by norm_num
  obtain ⟨h, he⟩ := smooth hm hb ht
  let V (b) := U m b 1
  have dv : HasDerivAt V (deriv V β) β :=
    ((h.comp (f := fun b => (b,1)) β (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by decide)).hasDerivAt
  have hf := deriv_pos hm ht (branch hm hb ht).1
  have dd := ((differentiableAt_of_deriv_ne_zero hf.ne').hasDerivAt).comp
    (h := V) β dv
  have di : HasDerivAt (initial m) 1 β := (hasDerivAt_id' β).const_add _
  have e : deriv (first m 1) (V β) * deriv V β = 1 :=
    dd.unique (di.congr_of_eventuallyEq ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he))
  have hv : 0 < deriv V β := pos_of_mul_pos_right (by rw [e]; exact one_pos) hf.le
  have dr : HasDerivAt (radius m) (-(deriv V β)) β := dv.const_sub _
  rw [dr.deriv]
  exact neg_neg_of_pos hv

omit hm in
private lemma short (ht : t ∈ Icc (0:ℝ) 1) : |t| < 2 := by
  rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt (by norm_num)

lemma U_zero (hb : β ∈ params) : U m β 0 = initial m β := by
  simpa [first] using (branch hm hb (t := 0) (by norm_num)).2

lemma U_small (hb : β ∈ params) (ht : t ∈ Icc (0:ℝ) 1) : |U m β t| < 0.01 :=
  (branch hm hb (short ht)).1

lemma U_deriv (hb : β ∈ params) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (U m β) ((U m β t)^2 / (2*m - t*U m β t)) t := by
  obtain ⟨h, he⟩ := smooth hm hb (short ht)
  have du : HasDerivAt (U m β) (deriv (U m β) t) t :=
    ((h.comp (f := fun u => (β,u)) t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by decide)).hasDerivAt
  have df := d_first hm (hasDerivAt_id' t) du
  have e := df.unique ((hasDerivAt_const t (initial m β)).congr_of_eventuallyEq
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he))
  rw [mul_one, mul_eq_zero, or_iff_left (Real.exp_pos _).ne',
    div_eq_zero_iff, or_iff_left (pos hm).ne', sub_eq_zero] at e
  exact du.congr_deriv ((eq_div_iff (sep hm (short ht) (U_small hm hb ht)).ne').mpr
    ((mul_comm ..).trans e))

end Red

/-!
## Radial models and proof of the Red API
-/

open AP

private lemma speed_neg (e L : ℝ) (s : State) (r u p)
    (h1 : s.Y r⁻¹ L 1 = 0) (h2 : s.Y r⁻¹ L 2 = 0) (hz : s.Z r⁻¹ 3 = 0) :
    speed e L s r u (-p) = speed e L s r u p := by
  have hy : pair (cov e r u (-p) 0) (s.Y r⁻¹ L) = pair (cov e r u p 0) (s.Y r⁻¹ L) := by
    simp [pair, cov, h1, h2]
  have hz' : pair (cov e r u (-p) 0) (s.Z r⁻¹) = -pair (cov e r u p 0) (s.Z r⁻¹) := by
    simp [pair, cov, hz, dyad_neg]
    ring
  rw [speed, speed, hy, hz', Complex.normSq_neg]

/-- Radial criterion for the Hamiltonian of an AP slab with constant lapse.
Useful for both redshift and ordinary Schwarzschild gauges. -/
lemma engine_radial {e L : ℝ} {s : Pt → State} {t r c : ℝ} (hr : r ≠ 0)
    (h : ∀ u : Q, u ≠ 0 →
      let z := ((t,r⁻¹),u)
      let Y := (s z).Y r⁻¹ L
      let Z := (s z).Z r⁻¹
      ContDiffAt ℝ 3 s z ∧ (s z).Good r⁻¹ L ∧
      Y 1 = 0 ∧ Y 2 = 0 ∧ Z 3 = 0 ∧ L * r^2 * (Y 3).re = c) :
    (engine e (fun _ => L) s).RadialAt t r (-c) := by
  constructor
  · intro n hn
    exact engine_cd (by decide) hn hr fun u hu =>
      ⟨(h u hu).2.1, contDiffAt_const, (h u hu).1⟩
  · intro n _
    dsimp only [engine]
    apply mix_fixed (rad_hat n)
    intro u hu _
    obtain ⟨hz,he⟩ := (h u hu).2.2.2.2
    rw [show tang n 0 = 0 by simp [tang], speed_zero, State.speed, hz, map_zero, ← he]
    ring
  · intro n _ p
    dsimp only [engine]
    apply mix_congr (rad_hat n)
    intro u hu
    obtain ⟨h1,h2,hz,_⟩ := (h u hu).2.2
    have he : tang n (-p) = -tang n p := by
      unfold tang
      rw [dotProduct_neg, neg_smul]
      abel
    rw [he, speed_neg _ _ _ _ _ _ h1 h2 hz]

namespace Red

variable {m L : ℝ} {s : Pt → State} {β t : ℝ}

private lemma inside (hm : m ∈ masses) (hb : β ∈ params) (ht : t ∈ Icc (0:ℝ) 1) :
    3 - U m β t ∈ range := by
  obtain ⟨a,b⟩ := abs_lt.mp (U_small hm hb ht)
  exact ⟨lt_trans (by norm_num) (sub_lt_sub_left b 3),
    lt_trans (sub_lt_sub_left a 3) (by norm_num)⟩

private lemma ne {x} (hx : x ∈ range) : x ≠ 0 := (lt_trans (by norm_num) hx.1).ne'

private lemma model (hm : m ∈ masses) (hs : Model m L s) (hb : β ∈ params) :
    let H := engine 1 (fun _ => L) s
    let f := Front.round (3 - initial m β)
    H.Cross 0 f 1 ∧
    ∀ t ∈ Icc (0:ℝ) 1, H.advance 0 f t = .round (3 - U m β t) := by
  dsimp only
  rw [← uIcc_of_le zero_le_one]
  refine Ham.propagate_round (fun t => 3 - U m β t) (by rw [U_zero hm hb]) ?_
  rw [uIcc_of_le zero_le_one]
  intro t ht
  refine ⟨_, ?_, engine_radial (ne (inside hm hb ht)) (hs t ht _ (inside hm hb ht))⟩
  simpa using (U_deriv hm hb ht).const_sub 3

end Red

/-! ## The API -/

theorem reds : RedAPI where
  radius_cd := fun hm _ hb => Red.radius_cd hm hb
  radius_zero := Red.radius_zero
  exact_red := by
    intro m L s hm hs β hb
    exact ⟨(Red.model hm hs hb).1, fun t ht =>
      ⟨Red.U_small hm hb ht, (Red.model hm hs hb).2 t ht⟩⟩
  stable := by
    intro P ι _ _ _ p l k h2 hk m L s hm hs β hb Li si hc F hf H
    let G := engine 1 (fun _ => L) s
    let f (q : P) := Front.round (3 - Red.initial m (β q))
    have hg := Red.model hm hs hb.self_of_nhds
    let D : Set (ℝ × Phase) := {w | w.2.2.1 ∈ Red.range}
    have ho : IsOpen D := isOpen_Ioo.preimage (by fun_prop)
    have hd : G.Clear 0 (f p) 1 D := by
      intro t ht y
      rw [uIcc_of_le zero_le_one] at ht
      rw [show G.advance 0 (f p) t = _ from hg.2 t ht, Front.round_run]
      exact Red.inside hm hb.self_of_nhds ht
    have test : Ham.Test k l H (fun _ => G) 0 F f 1 p := by
      refine ⟨h2,hk,hg.1,hf,fun t ht y => ?_⟩
      have hx := hd t ht y
      refine engine_tends (L₀ := fun _ _ => L) (s₀ := fun _ => s)
        (Ham.step_le hk) tendsto_const_nhds (nz ((hg.1.regular t ht).sphere y)) (Red.ne hx) ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact fun u hu => ⟨(hs t ht _ hx u hu).2.1, hc t ht _ hx u hu⟩
    have : CompleteSpace P := FiniteDimensional.complete ℝ P
    constructor
    · have h : Tendsto (fun z => (z.1,z.2,(1:ℝ))) (l ×ˢ 𝓝 p) (l ×ˢ 𝓝 (p,(1:ℝ))) :=
        tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
      have hdi : G.Clear 0 (f p) 1 (interior D) := by rwa [ho.interior_eq]
      filter_upwards [h.eventually test.near_cross, h.eventually (test.near_clear hdi)]
        with z hz hz' using fun h => ⟨hz h, hz'⟩
    · apply test.tends_fixed.congr (Eventually.of_forall fun _ => rfl)
      filter_upwards [hb] with q hq using (Red.model hm hs hq).2 1 (right_mem_Icc.mpr zero_le_one)
  gauge := by
    intro H H' s t s' t' f h D ho hc T a b hT hd he
    apply h.change T a b hT hd
    intro v hv y
    have hu := (hd v hv).1
    let z := H.advance s f (T v) y
    have hn : ∀ᶠ q in 𝓝 z, q.1 ≠ 0 :=
      continuousAt_fst.eventually_ne (nz ((h.regular _ hu).sphere y))
    have hx : ∀ᶠ q in 𝓝 z, q.2.1 ∈ D :=
      continuousAt_snd.fst.tendsto.eventually (ho.mem_nhds (hc _ hu y))
    filter_upwards [hn,hx] with q hn hx using he v hv _ hn _ hx _

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

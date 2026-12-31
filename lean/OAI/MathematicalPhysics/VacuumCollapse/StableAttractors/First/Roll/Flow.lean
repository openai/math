module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Width
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Coord
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Coord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Travel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Simple
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone

-- end internal

/-!
# Long cylinder trajectories

Ride punctured characteristics and reparametrize by cylinder time.
Gentleness controls first variations for all relevant segments; invoke
ODE symbol estimates for the higher derivatives.
Roadmap:

* `ride` conjugates the complete punctured flow into our chart. It
  follows the same paths as `along` with a different clock.
  `Ride.linear` is the linearized clock change.
* `Ready g`: fixed-scale consequences of `Climate`. `Ready.displacement`
  and `reach` give the basic argument for constructing safe segments.
* `Plan` specifies launch times/boxes and propagation windows, for
  central tubes (seed of the radiation field) and the plateaux.
  `track` is the propagated tube. `Ready.good_box`, `stay`, `compact`.
  Gentleness controls frequency and variations, yielding
  `Ready.spread_track` and `linear`; `Ready.cover` is the back-propagation
  from plateau points into an inner launch box.
* Return to estimates in a run with `Play` and `Play.along_sym`.
  The topology-only analogue for parameter families: `Scene`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll

open scoped Dominance Price

open Set Filter
open scoped Topology Accelerate FastAdditive

set_option autoImplicit false

attribute [local instance] Run.curr

-- begin internal

open Gauge
open scoped EstAuto

/-! ## Characteristics in cylinder time -/

section
variable [Trial] {g : Met} {p : P} {s t : ℝ}

lemma along_self (g : Met) (p : P) : along g p (time p) = p := Ode.flow_self

namespace Good

lemma deriv (h : Good g p t) :
    HasDerivAt (along g p) (ham g (along g p t)) t :=
  Ode.Flows.hasDerivAt h

lemma sub (h : Good g p t) (hs : s ∈ uIcc (time p) t) : Good g p s :=
  Ode.Flows.mono h hs

lemma time_eq (h : Good g p t) : time (along g p t) = t := by
  have d (r : ℝ) (hr : r ∈ uIcc (time p) t) : HasDerivAt (fun t => time (along g p t)) 1 r :=
    ((Moves.of_deriv (h.sub hr).deriv).map timeL).change rfl (time_ham g (along g p r)) |>.to_deriv
  obtain ⟨_, -, e⟩ := mvt_uIcc d
  simpa only [along_self, one_mul, sub_left_inj] using e

lemma change (h : Good g p s) (h' : Good g p t) : Good g (along g p s) t := by
  unfold Good
  rw [h.time_eq]
  exact Ode.Flows.change h h'

lemma along_change (h : Good g p s) (h' : Good g p t) :
    along g (along g p s) t = along g p t := by
  conv => lhs; rw [along, h.time_eq]
  exact Ode.Flows.flow_change h h'

lemma start (h : Good g p s) : Good g p (time p) := h.sub left_mem_uIcc

lemma symm (h : Good g p s) : Good g (along g p s) (time p) := h.change h.start

lemma along_symm (h : Good g p s) : along g (along g p s) (time p) = p :=
  (h.along_change h.start).trans (along_self g p)

lemma trans (h : Good g p s) (h' : Good g (along g p s) t) : Good g p t := by
  unfold Good at h'
  rw [h.time_eq] at h'
  exact Ode.Flows.trans h h'

omit [Trial] in
lemma cont_args (p : P) (s : ℝ) :
    ContinuousAt (fun z : P × ℝ => (time z.1, z.2, z.1)) (p, s) := by
  unfold time
  fun_prop

lemma continuous (h : Good g p s) :
    ContinuousAt (Function.uncurry (along g)) (p, s) :=
  (Ode.Flows.continuousAt h).comp (x := (p, s)) (f := fun z : P × ℝ => (time z.1, z.2, z.1))
    (cont_args p s)

lemma eventually (h : Good g p s) : ∀ᶠ z : P × ℝ in 𝓝 (p, s), Good g z.1 z.2 :=
  (cont_args p s).eventually (Ode.Flows.eventually h)

end Good
end

/-! ## Riding the punctured complete flow -/

section
variable [Trial] {g : Met} {p : P}

def Clear (p : P) := pun p.1 ≠ 0 ∧ p.2 ≠ 0

lemma Clear.eventually (hp : Clear p) : ∀ᶠ p' in 𝓝 p, Clear p' :=
  ((pun_contDiff.continuous.comp continuous_fst).continuousAt.eventually_ne hp.1).and
    (continuous_snd.continuousAt.eventually_ne hp.2)

lemma out_one (p : P) : out 1 p = (pun p.1, (S (time p))⁻¹ • p.2) := by
  rw [out, one_smul, one_mul]

lemma out_rays : out 1 p ∈ Red.rays ↔ Clear p := by
  simp [Clear, out_one, Red.rays, (S_pos _).ne']

lemma Clear.pos (hp : Clear p) : 0 < u p.1 :=
  div_pos (len_pos.mpr hp.1) (S_pos _)

/-- Characteristic in punctured ray clock, whose differential is
`dq / |pun|`. This is the complete flow to which gentleness applies. -/
def ride (g : Met) (σ : ℝ) (p : P) := into 1 (Red.rayFlow g σ (out 1 p))

lemma out_ride (g : Met) (σ : ℝ) (p : P) :
    out 1 (ride g σ p) = Red.rayFlow g σ (out 1 p) :=
  out_into zero_lt_one _

namespace Ride

variable (hg : Red.Wild g) (hp : Clear p)
include hg hp

lemma clear (σ : ℝ) : Clear (ride g σ p) :=
  out_rays.mp ((out_ride ..).symm ▸ (hg.flows (out_rays.mpr hp) σ).2)

lemma zero : ride g 0 p = p := by
  rw [ride, hg.zero (out_rays.mpr hp), into_out zero_lt_one]

lemma add (σ τ : ℝ) : ride g (σ+τ) p = ride g τ (ride g σ p) := by
  rw [ride, hg.add (out_rays.mpr hp), ride, out_ride]

lemma neg (σ : ℝ) : ride g (-σ) (ride g σ p) = p := by
  rw [← add hg hp, add_neg_cancel, zero hg hp]

lemma ham_reg (s : ℝ) :
    CAt 1 (fun z : ℝ × P => ham g z.2) (s, p) :=
  let h := hg.good _ hp.1
  (Roll.ham_reg (k := 1) h.eventually_temporal.self_of_nhds h.smooth hp.2).comp
    (s, p) contDiffAt_snd

/-- Conjugacy of vector fields gives the equation with change of clock. -/
lemma deriv (σ : ℝ) :
    HasDerivAt (fun r => ride g r p)
      ((u (ride g σ p).1 / c) • ham g (ride g σ p)) σ := by
  let z := Red.rayFlow g σ (out 1 p)
  have hz : z ∈ Red.rays := (hg.flows (out_rays.mpr hp) _).2
  have ht := hg.good z.1 hz.1
  have eq := conjugacy_into zero_lt_one ht.eventually_temporal.self_of_nhds
    (ht.smooth.of_le (by decide)) hz.2
  rw [one_mul, show zoom 1 g = g by funext; rw [zoom, one_smul]] at eq
  have first : pun (into 1 z).1 = z.1 := by simp only [into, inv_one, one_smul, pun_back]
  refine ((Moves.of_deriv (hg.deriv (out_rays.mpr hp) σ)).trans
    (Moves.of_diff (into_diff 1 z))).change rfl ?_ |>.to_deriv
  change fderiv ℝ (into 1) z (len z.1 • _) = (u (into 1 z).1 / c) • ham g (into 1 z)
  rw [← eq, u, first, smul_smul, ← mul_assoc, div_mul_cancel₀ _ c_pos.ne',
    ← time, div_mul_cancel₀ _ (S_pos _).ne', map_smul]

lemma time_deriv (σ : ℝ) :
    HasDerivAt (fun r => time (ride g r p)) (u (ride g σ p).1 / c) σ := by
  have h := timeL.hasFDerivAt.comp_hasDerivAt σ (deriv hg hp σ)
  rw [map_smul, show timeL (ham g _) = 1 from time_ham g (ride g σ p), smul_eq_mul, mul_one] at h
  exact h

lemma mono : StrictMono (fun r => time (ride g r p)) :=
  strictMono_of_deriv_pos fun σ => by
    rw [(time_deriv hg hp σ).deriv]
    exact div_pos (clear hg hp σ).pos c_pos

/-- Build an actual cylinder-time solution, good to the desired time,
by inverting the (strictly monotone) cylinder time of the ride. -/
lemma flows (σ : ℝ) :
    Good g p (time (ride g σ p)) ∧ along g p (time (ride g σ p)) = ride g σ p := by
  let f r := time (ride g r p)
  let i := Function.invFun f
  let y r := ride g (i r) p
  have left : Function.LeftInverse i f := Function.leftInverse_invFun (mono hg hp).injective
  have yf (r) : y (f r) = ride g r p := congrArg (ride g · p) (left r)
  have f0 : f 0 = time p := congrArg time (zero hg hp)
  have y0 : y (f 0) = p := (yf 0).trans (zero hg hp)
  suffices sol : Ode.Sol (fun _ => ham g) y (uIcc (f 0) (f σ)) by
    have h := And.intro sol.flows sol.flow_eq
    rwa [y0, yf, f0] at h
  have fc : Continuous f :=
    continuous_iff_continuousAt.mpr fun r => (time_deriv hg hp r).continuousAt
  rintro t ht
  refine ⟨Ode.regular_of_contDiffAt (ham_reg hg (clear hg hp (i t)) t) (by decide), ?_⟩
  obtain ⟨r, -, rfl⟩ := intermediate_value_uIcc fc.continuousOn ht
  have df : HasStrictDerivAt f (u (ride g r p).1 / c) r :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (.of_forall (time_deriv hg hp))
      ((u_cont.continuousAt.comp (deriv hg hp r).continuousAt.fst).div_const _)
  have nz := (div_pos (clear hg hp r).pos c_pos).ne'
  have di := df.to_local_left_inverse nz (.of_forall left)
  have d := (deriv hg hp r).scomp_of_eq (f r) di.hasDerivAt (left r).symm
  rw [inv_smul_smul₀ nz] at d
  rw [yf]
  exact d.hasDerivWithinAt

lemma diff_ray (σ : ℝ) :
    DifferentiableAt ℝ (Red.rayFlow g σ) (out 1 p) :=
  ((hg.flow_cAt_one (out_rays.mpr hp) σ).differentiableAt (by decide)).comp _
    (differentiableAt_const σ |>.prodMk differentiableAt_id)

lemma diff (σ : ℝ) : DifferentiableAt ℝ (ride g σ) p :=
  (into_diff 1 _).comp p ((diff_ray hg hp σ).comp p (out_diff zero_lt_one p))

lemma fderiv_out (σ : ℝ) (v : P) :
    fderiv ℝ (out 1) (ride g σ p) (fderiv ℝ (ride g σ) p v) =
      fderiv ℝ (Red.rayFlow g σ) (out 1 p) (fderiv ℝ (out 1) p v) := by
  exact variation_eq (.of_forall (out_ride g σ)) v
    ((Moves.of_diff (diff hg hp σ)).trans (.of_diff (out_diff zero_lt_one _)))
    ((Moves.of_diff (out_diff zero_lt_one _)).trans (.of_diff (diff_ray hg hp σ)))

lemma fderiv_surj (σ : ℝ) : Function.Surjective (fderiv ℝ (ride g σ) p) := by
  let y := ride g σ p
  have hy : Clear y := clear hg hp σ
  have e : ride g (-σ) y = p := neg hg hp σ
  have eq : ride g σ ∘ ride g (-σ) =ᶠ[𝓝 y] id :=
    hy.eventually.mono fun x hx => by simpa only [neg_neg] using! neg hg hx (-σ)
  intro v
  exact ⟨_, variation_eq eq v
    (((Moves.of_diff (diff hg hy (-σ))).change e rfl).trans (.of_diff (diff hg hp σ))) (.id ..)⟩

lemma flows₂ (σ τ : ℝ) :
    Good g (ride g σ p) (time (ride g τ p)) ∧
      along g (ride g σ p) (time (ride g τ p)) = ride g τ p := by
  have ⟨h, e⟩ := flows hg hp σ
  have ⟨h', e'⟩ := flows hg hp τ
  rw [← e]
  exact ⟨h.change h', (h.along_change h').trans e'⟩

lemma flow_diff (σ τ : ℝ) :
    DifferentiableAt ℝ
      (fun z : ℝ × P => Ode.flow (fun _ => ham g) (time (ride g σ p)) z.1 z.2)
      (time (ride g τ p), ride g σ p) := by
  let a := ride g σ p
  let b := ride g τ p
  have d := Ode.Flows.contDiffAt (k := 1) (flows₂ hg hp σ τ).1
  refine ((d ?_).differentiableAt (by decide)).comp (time b, a)
    ((differentiableAt_const (time a)).prodMk differentiableAt_id)
  intro r hr
  obtain ⟨ν, -, rfl⟩ := intermediate_value_uIcc (f := fun t => time (ride g t p))
    (fun t _ => (time_deriv hg hp t).continuousAt.continuousWithinAt) hr
  apply ham_reg hg
  change Clear (along g _ _)
  rw [(flows₂ hg hp σ ν).2]
  exact clear hg hp ν

/-- Changing clocks in the linearized flow: only pay an extra multiple
of the field at the endpoint, determined by the time components. -/
lemma linear (σ τ : ℝ) (v : P) :
    let a := ride g σ p; let b := ride g τ p
    let x := fderiv ℝ (ride g σ) p v; let y := fderiv ℝ (ride g τ) p v
    fderiv ℝ (Ode.flow (fun _ => ham g) (time a) (time b)) a x =
      y - (time y - time x) • ham g b := by
  intro a b x y
  -- Compare as launch data vary. Keep autonomous ODE's initial-time
  -- argument frozen; shift its final-time argument.
  let f := Ode.flow (fun _ => ham g) (time a)
  let t z := time (ride g τ z) + (time a - time (ride g σ z))
  have path : ride g τ =ᶠ[𝓝 p] fun z => f (t z) (ride g σ z) := by
    filter_upwards [hp.eventually] with z hz
    have h := flows₂ hg hz σ τ
    have h' := (Ode.Flows.shift (w := fun _ => ham g) (c := time a - time (ride g σ z))
      (fun _ => rfl) h.1).2.trans h.2
    rw [add_sub_cancel] at h'
    exact h'.symm
  -- Differentiate that identity.
  have dx : Moves _ _ v a x := Moves.of_diff (diff hg hp σ)
  have dy : Moves _ _ v b y := Moves.of_diff (diff hg hp τ)
  have dt : Moves t p v (time b) (time y - time x) := by
    refine ((dy.map timeL).add ((Moves.const p v (time a)).sub (dx.map timeL))).change ?_ ?_
    · change time b + (time a - time a) = _
      rw [sub_self, add_zero]
    · rw [zero_sub]; rfl
  have df : DifferentiableAt ℝ (Function.uncurry f) (time b, a) := flow_diff hg hp σ τ
  have h := variation_eq path v dy ((dt.pair dx).trans (.of_diff df))
  have ⟨good, eq⟩ := flows₂ hg hp σ τ
  have d : HasDerivAt (fun t => f t a) (ham g b) (time b) := by simpa only [eq] using! good.deriv
  rw [fderiv_uncurry df, d.hasFDerivAt.fderiv] at h
  exact eq_sub_iff_add_eq'.mpr h.symm

end Ride
end

/-! ## Speed bound -/

section

/-- Bounded speed for causal vectors at a metric, using the
propagation cone estimate for its wave coefficients. -/
lemma speed [Trial] {M : Mat 4} (hb : 1024 ≤ bank)
    (ht : Temporal M) (hm : temporalSize M ≤ bank ^ (0.01 : ℝ))
    {v : X 4} (hv : Future M dtCov v) (hv0 : v 0 = 1) (i : Fin 4) :
    |v i| ≤ bank / 4 := by
  have b : 12^2 ≤ bank := by price only [hb]
  have w : ‖Wave.wpOf M‖ ≤ bank / 12 := by
    price +logs only [ht.norm_wpOf_le, hm, b]
  have h := Wave.Energy.speed_bound ht.wpOf_good (by price only [hb]) w (ht.wpOf_future.mpr hv)
  have n : ‖v‖ ≤ bank / 4 := by
    rw [← X.cons_tail v, X.norm_cons]
    price! only [h, hv0, hb]
  exact (norm_le_pi_norm _ i).trans n

lemma wind_time (g : Met) (x : X 4) (ξ : X 3) : (Red.wind g x ξ).1 0 = 1 := by
  simp [Red.wind]

lemma wind_future {g : Met} {x : X 4} {ξ : X 3}
    (ht : TemporalAt 2 g x) (hξ : ξ ≠ 0) :
    Future (g x) dtCov (Red.wind g x ξ).1 := by
  have e : Ray.event (x 0) (x.tail, ξ) = x := by simp [Ray.event]
  have h : Ray.Good g 0 (x 0) (x.tail, ξ) := by
    refine ⟨e.symm ▸ ht, contDiffAt_const, ?_⟩
    rw [e]
    exact (Ray.radicand_zero_pos ht.eventually_temporal.self_of_nhds).mpr hξ
  have hf := h.future_base le_rfl
  rw [e] at hf
  exact hf

end

/-! ## Fixed good conditions -/

def expense [Trial] (R : ℝ) := Real.exp (R / (depth : ℝ)^2)

structure Ready [Trial] (g : Met) : Prop where
  wild : Red.Wild g
  temporal : ∀ x, x ≠ 0 → Temporal (g x) ∧ temporalSize (g x) ≤ bank ^ (0.01 : ℝ)
  gentle : Red.GentleBound g (((depth : ℝ)^2)⁻¹) bank
  hb : 1024 ≤ bank
  ht : 100 ≤ T

section
variable [Run] {g : ℋ Met}

lemma Climate.wild (hg : Climate g) : Ev (Red.Wild g) := by
  have bd : Ev (∀ x, x ≠ 0 → CAt 2 g x ∧ len x * ‖fderiv ℝ g x‖ ≤ freq ^ (1:ℝ)) := by
    refine Ev.forall_dep.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have s := hg.metric x hx
    have b : N.Bd 0 (len x * ‖fderiv ℝ g x‖) := by dominance! only [(fderiv_sym s).val]
    evt [s.uc 2 le_top, b 1 zero_lt_one] with hreg hb
    exact ⟨hreg, le_trans (le_abs_self _) hb⟩
  evt [bd, hg.temporal] with b t
  exact ⟨fun x hx => ⟨(b x hx).1, (eventually_ne_nhds hx).mono fun y hy => (t y hy).1⟩,
    max (bank ^ (0.01:ℝ)) (freq ^ (1:ℝ)), fun x hx =>
      ⟨le_max_of_le_left (t x hx).2, le_max_of_le_right (b x hx).2⟩⟩

lemma Climate.ready (hg : Climate g) : Ev (Ready g) := by
  evt [hg.wild, hg.temporal, hg.gentle, bank_large 1024, T_large 100] with w t v b r
  exact ⟨w, t, v, b, r⟩

lemma expense_bd : N.Bd 0 (expense T) := by
  intro r hr
  obtain ⟨k, hk⟩ := exists_nat_gt (1/r)
  evt [depth_large k] with hd
  change ‖Real.exp _‖ ≤ freq ^ r
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos freq_pos,
    Real.exp_le_exp, T]
  have h : 1/r < (depth:ℝ) := hk.trans_le (by exact_mod_cast hd)
  price! +logs only [h, hr, Real.log_pos one_lt_freq]

end

-- end internal

/-- Frequency enlargement still subpower. -/
public theorem spread_bd [Run] {r : ℋ ℝ} (hr : N.Bd 0 r) : N.Bd 0 (spread r) := /-impl-/ by
  unfold spread
  change N.Bd 0 (max 1 ((bank^200 * expense T) * r))
  dominance [expense_bd, N_bank]

-- begin internal

/-! ## Displacement bound -/

def tick [Trial] (p : P) := q (time p)

section
variable [Trial] {g : Met} {p : P}

lemma abs_tick_le (p : P) : |tick p| ≤ radius p := abs_q_le _
lemma len_pos_le (p : P) : len (pos p) ≤ radius p := len_y_le _
lemma radius_le (p : P) : radius p ≤ |tick p| + len (pos p) := len_pun_le _

lemma radius_pos : 0 < radius p ↔ pun p.1 ≠ 0 := len_pos
lemma radius_eq (p : P) : radius p = u p.1 * S (time p) :=
  (div_mul_cancel₀ _ (S_pos _).ne').symm

lemma out_coord (p : P) : (out 1 p).1 = event p :=
  congrArg Prod.fst (out_one _)

lemma event_time (p : P) : event p 0 = tick p := X.cons_zero (tick p) (pos p)

lemma radius_cont : Continuous radius :=
  continuous_len.comp (pun_contDiff.continuous.comp continuous_fst)

namespace Ready
variable (hg : Ready g) (hp : Clear p)
include hg hp

def vel (g : Met) (i : Fin 4) (p : P) := (Red.wind g (out 1 p).1 (out 1 p).2).1 i

lemma vel_bd (i : Fin 4) : |vel g i p| ≤ bank / 4 :=
  let hx := (out_rays.mpr hp).1
  speed hg.hb (hg.temporal _ hx).1 (hg.temporal _ hx).2
    (wind_future (hg.wild.good _ hx) (out_rays.mpr hp).2) (wind_time ..) _

lemma vel_deriv (σ : ℝ) (i : Fin 4) :
    HasDerivAt (fun r => event (ride g r p) i)
      (radius (ride g σ p) * vel g i (ride g σ p)) σ := by
  have h := hg.wild.deriv (out_rays.mpr hp) σ
  simp only [← out_ride] at h
  simp only [radius, ← out_coord]
  exact ((Moves.of_deriv h).fst.apply i).to_deriv

lemma tick_deriv (σ : ℝ) :
    HasDerivAt (fun r => tick (ride g r p)) (radius (ride g σ p)) σ := by
  simpa only [event_time, vel, wind_time, mul_one] using hg.vel_deriv hp σ 0

lemma tick_mono : StrictMono (fun r => tick (ride g r p)) :=
  q_strictMono.comp (Ride.mono hg.wild hp)

lemma displacement (σ : ℝ) :
    len (event (ride g σ p) - event p) ≤ bank * |tick (ride g σ p) - tick p| := by
  have bd (i : Fin 4) :
      |event (ride g σ p) i - event p i| ≤ bank / 4 * |tick (ride g σ p) - tick p| := by
    obtain ⟨t, -, e⟩ := cauchy_mvt_uIcc (a := 0) (b := σ)
      (fun t _ => hg.vel_deriv hp t i) (fun t _ => hg.tick_deriv hp t)
    have c := Ride.clear hg.wild hp t
    rw [Ride.zero hg.wild hp, mul_comm _ (vel ..), ← mul_assoc _ (vel ..)] at e
    rw [mul_right_cancel₀ (radius_pos.mpr c.1).ne' e, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg.vel_bd c i) (abs_nonneg _)
  have b : 0 < bank := bank_pos
  have n : ‖event (ride g σ p) - event p‖ ≤ bank / 4 * |tick (ride g σ p) - tick p| :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr bd
  exact (len_le_double _).trans (by price only [b, n])

lemma shift (σ : ℝ) :
    |radius (ride g σ p) - radius p| ≤ bank * |tick (ride g σ p) - tick p| :=
  (abs_len_sub_len_le _ _).trans (hg.displacement hp σ)

/-- Reach target cylinder time if, until then, radius has a positive
lower bound. Indeed radius is the derivative of punctured time in
the (complete) ride clock, so just use MVT. -/
lemma reach (t : ℝ) {r : ℝ} (hr : 0 < r)
    (h : ∀ σ, tick (ride g σ p) ∈ uIcc (tick p) (q t) → r ≤ radius (ride g σ p)) :
    ∃ σ, time (ride g σ p) = t := by
  let b := (q t - tick p) / r
  let f σ := tick (ride g σ p)
  have f0 : f 0 = tick p := congrArg tick (Ride.zero hg.wild hp)
  have eq : b * r + f 0 = q t := by rw [f0]; unfold b; rw [div_mul_cancel₀ _ hr.ne', sub_add_cancel]
  suffices q t ∈ uIcc (f 0) (f b) by
    obtain ⟨σ, -, e⟩ := intermediate_value_uIcc (f := f)
      (fun s _ => (hg.tick_deriv hp s).continuousAt.continuousWithinAt) this
    exact ⟨σ, q_strictMono.injective e⟩
  obtain ⟨σ, hs, e⟩ := mvt_uIcc (f := f) (a := 0) (b := b) (fun s _ => hg.tick_deriv hp s)
  let R := radius (ride g σ p)
  -- If R were smaller, even f b would be before the target; so h would apply.
  have hm : r ≤ R := by
    by_contra! lt
    have i : f b ∈ uIcc (f 0) (q t) := by
      rw [mem_uIcc]
      price! only [eq, e, lt, (show 0 ≤ R from len_nonneg _)]
    apply lt.not_ge
    apply h σ
    rw [← f0]
    exact uIcc_subset_uIcc_left i ((hg.tick_mono hp).monotone.mapsTo_uIcc hs)
  rw [mem_uIcc]
  price! only [eq, e, hr, hm]

end Ready
end

/-! ## Windows and launch boxes -/

lemma d_le [Trial] : d ≤ 1 := by unfold d; price +logs only [one_le_bank]

namespace Plan

section

variable [Trial] (z : Plan)

lemma compact_window : IsCompact z.window :=
  isCompact_Icc.inter_right (by
    unfold outward
    split
    · exact isClosed_univ
    · exact isClosed_Ici
    · exact isClosed_Iic)

lemma conn : OrdConnected z.window :=
  ordConnected_Icc.inter (by unfold outward; split <;> exact inferInstance)

lemma limit_pos : 0 < z.limit := mul_pos (pow_pos bank_pos _) (zero_lt_one.trans_le z.one_le)

lemma q_start : |q z.start| ≤ d/4 := by
  have hd := d_pos
  unfold start launchT
  split
  · rw [q_zero, abs_zero]; positivity
  · rw [q_iq, abs_of_pos (by positivity)]
  · rw [q_iq, abs_neg, abs_of_pos (by positivity)]

lemma begin (ht : 100 ≤ T) : z.start ∈ z.window := by
  exact ⟨abs_le.mp (by price only [ht, abs_le_abs_q z.start, z.q_start, d_le]),
    by unfold outward; split <;> simp⟩

variable {z} {p : P} {t : ℝ}

lemma between (ht : t ∈ z.outward) : q z.start ∈ uIcc 0 (q t) := by
  unfold outward at ht
  split at ht
  · rename_i e; rw [start, e, launchT, q_zero]; exact left_mem_uIcc
  · refine mem_uIcc_of_le ?_ (q_strictMono.monotone ht)
    rename_i e; rw [start, e, launchT, q_iq]; price only [d_pos]
  · refine mem_uIcc_of_ge (q_strictMono.monotone ht) ?_
    rename_i e; rw [start, e, launchT, q_iq]; price only [d_pos]

lemma clear (hp : p ∈ z.box) : Clear p :=
  ⟨radius_pos.mp ((show 0 < d/16 by price only [d_pos]).trans_le hp.2.1.1),
    len_pos.mp ((inv_pos.mpr z.limit_pos).trans_le hp.2.2.1)⟩

lemma closed_box (z : Plan) : IsClosed z.box :=
  (isClosed_eq time_diff.continuous continuous_const).inter
    ((isClosed_Icc.preimage radius_cont).inter
      (isClosed_Icc.preimage (continuous_len.comp continuous_snd)))

end
end Plan

section
variable [Trial] {g : Met} {z : Plan} {p : P} {t : ℝ}

lemma region_of (hb : 1024 ≤ bank) (ht : time p ∈ Icc (-1) 1)
    (lo : (bank^4)⁻¹ ≤ radius p)
    (hi : radius p ≤ 16 * bank + bank * |tick p|) : Region p.1 := by
  have sp := S_pos (time p)
  refine ⟨abs_le.mpr ht, ?_, ?_⟩
  · have a : 16 * bank ≤ S (time p) / 2 := by price only [hb, bank_sq_le (time p)]
    have b : bank * |tick p| ≤ S (time p) / 2 := by
      unfold tick; price only [hb, mul_abs_q_le (time p)]
    have hx := len_pos_le p
    rw [pos, len_y, ← time] at hx
    price only [a, b, hx, sp, hi]
  · have s := S_le (time p)
    rw [← tick] at s
    have r : 1 ≤ bank^4 * radius p := by price +logs only [hb, lo]
    have b : 1 + |tick p| ≤ bank^6 * radius p := by price only [hb, r, abs_tick_le p]
    have h := s.trans (mul_le_mul_of_nonneg_left b (sq_nonneg _))
    change _ ≤ radius p / S (time p)
    price +logs only [h, hb, sp]

namespace Ready
variable (hg : Ready g)
include hg

/-- Moving outwards from a launch box, the ray stays in our region
and a definite spacetime distance away from zero. Indeed punctured
time is moving outwards, and the ray speed bound applies both ways. -/
lemma safe (hp : p ∈ z.box) {σ : ℝ}
    (ht : time (ride g σ p) ∈ z.window) :
    (bank^4)⁻¹ ≤ radius (ride g σ p) ∧ Region (ride g σ p).1 := by
  have bt : tick p ∈ uIcc 0 (tick (ride g σ p)) := by
    unfold tick; rw [hp.1]; exact Plan.between ht.2
  have h := abs_sub_right_of_mem_uIcc bt
  rw [sub_zero] at h
  have shift := (hg.shift (Plan.clear hp) σ).trans (mul_le_mul_of_nonneg_left h bank_pos.le)
  have a : d/16 ≤ 2 * bank * radius (ride g σ p) := by
    price only [hg.hb, shift, abs_tick_le (ride g σ p), hp.2.1.1]
  have lo : (bank^4)⁻¹ ≤ radius (ride g σ p) := by
    unfold d at a
    price only [hg.hb, a]
  exact ⟨lo, region_of hg.hb ht.1 lo (by price only [hp.2.1.2, shift])⟩

/-- Every target time in the window can be reached: uniform positive
lower bound on radius along the way. -/
lemma depart (hp : p ∈ z.box) (ht : t ∈ z.window) : ∃ σ, time (ride g σ p) = t := by
  refine hg.reach (Plan.clear hp) t (inv_pos.mpr (pow_pos bank_pos 4))
    (fun σ h => (hg.safe hp ?_).1)
  have h' : time (ride g σ p) ∈ uIcc z.start t := by
    simpa only [tick, hp.1, mem_uIcc, q_strictMono.le_iff_le] using h
  exact z.conn.uIcc_subset (z.begin hg.ht) ht h'

/-- Launch points flow regularly throughout window. -/
lemma good_box (hp : p ∈ z.box) (ht : t ∈ z.window) : Good g p t := by
  obtain ⟨σ, rfl⟩ := hg.depart hp ht
  exact (Ride.flows hg.wild (Plan.clear hp) σ).1

lemma track_in (hp : p ∈ z.box) (ht : t ∈ z.window) : along g p t ∈ z.track g := by
  have h := hg.good_box hp ht
  refine ⟨by rwa [h.time_eq], ?_⟩
  rw [← hp.1]
  exact ⟨h.symm, by rwa [h.along_symm]⟩

lemma good (hp : p ∈ z.track g) (ht : t ∈ z.window) : Good g p t :=
  hp.2.1.trans (hg.good_box hp.2.2 ht)

lemma stay (hp : p ∈ z.track g) (ht : t ∈ z.window) : along g p t ∈ z.track g := by
  rw [← hp.2.1.along_change (hg.good hp ht)]
  exact hg.track_in hp.2.2 ht

lemma box : z.box ⊆ z.track g := by
  intro p hp
  simpa only [along_self] using hg.track_in hp (t := time p)
    (by rw [hp.1]; exact z.begin hg.ht)

lemma track_ride (hp : p ∈ z.track g) :
    ∃ σ, ride g σ (along g p z.start) = p := by
  obtain ⟨σ, e⟩ := hg.depart hp.2.2 hp.1
  exact ⟨σ, by rw [← (Ride.flows hg.wild (Plan.clear hp.2.2) σ).2, e, hp.2.1.along_symm]⟩

lemma region (hp : p ∈ z.track g) : Region p.1 := by
  obtain ⟨σ, e⟩ := hg.track_ride hp
  rw [← e]
  exact (hg.safe hp.2.2 (by rw [e]; exact hp.1)).2

lemma clear (hp : p ∈ z.track g) : Clear p := by
  obtain ⟨σ, e⟩ := hg.track_ride hp
  rw [← e]
  exact Ride.clear hg.wild (Plan.clear hp.2.2) σ

lemma track_eq : z.track g = Function.uncurry (along g) '' (z.box ×ˢ z.window) := by
  refine Set.Subset.antisymm (fun p hp => ?_) ?_
  · exact ⟨(along g p z.start, time p), ⟨hp.2.2, hp.1⟩, hp.2.1.along_symm⟩
  · rintro _ ⟨pt, hpt, rfl⟩
    exact hg.track_in hpt.1 hpt.2

lemma compact_box : IsCompact z.box := by
  apply (compact_region.prod (isCompact_closedBall 0 z.limit)).of_isClosed_subset z.closed_box
  intro p hp
  exact ⟨hg.region (hg.box hp), mem_closedBall_zero_iff.mpr ((norm_le_len _).trans hp.2.2.2)⟩

lemma compact : IsCompact (z.track g) := by
  rw [hg.track_eq]
  exact (hg.compact_box.prod z.compact_window).image_of_continuousOn
    (fun _ h => (hg.good_box h.1 h.2).continuous.continuousWithinAt)

lemma sign (hc : Clear p) (e0 : time p = z.start) {σ : ℝ}
    (ht : time (ride g σ p) ∈ z.window) :
    0 ≤ σ * (out 1 p).1 0 := by
  have bt : tick (ride g 0 p) ∈ uIcc 0 (tick (ride g σ p)) := by
    unfold tick; rw [Ride.zero hg.wild hc, e0]; exact Plan.between ht.2
  rw [out_coord, event_time]
  suffices 0 ≤ σ * tick (ride g 0 p) by rwa [Ride.zero hg.wild hc] at this
  rw [mem_uIcc, (hg.tick_mono hc).le_iff_le, (hg.tick_mono hc).le_iff_le] at bt
  exact bt.elim (fun h => mul_nonneg h.2 h.1) (fun h => mul_nonneg_of_nonpos_of_nonpos h.1 h.2)

end Ready
end

/-! ## Explicit gentle costs -/

section
variable [Trial] {g : Met} {z : Plan} {p : P} {σ R : ℝ}

def loss (R : ℝ) := bank^30 * expense R

/-- Size of a cylinder variation in normalized punctured phase space. -/
def width (p v : P) := Red.width (out 1 p) (fderiv ℝ (out 1) p v)

def comparable (k a b : ℝ) := a ≤ k*b ∧ b ≤ k*a

lemma expense_pos (R : ℝ) : 0 < expense R := Real.exp_pos _

lemma width_nonneg (p v : P) : 0 ≤ width p v :=
  le_max_of_le_left (div_nonneg (len_nonneg _) (len_nonneg _))

lemma Region.ub {z : X 4} (hz : Region z) : u z ≤ 2 :=
  (u_le _).trans (by price only [hz.space])

lemma Region.lo (hp : Region p.1) : (bank^6)⁻¹ ≤ radius p := by
  rw [radius_eq]
  price +logs only [hp.safe, bank_sq_le (Roll.time p), bank_pos]

lemma Region.hi (hp : Region p.1) (hb : 1024 ≤ bank) : radius p ≤ bank^3 * Real.exp T := by
  have h := S_le_exp (t := Roll.time p) hp.time
  rw [mul_one] at h
  rw [radius_eq]
  price +logs only [hp.ub, S_pos (Roll.time p), h, (show 2 ≤ bank by price only [hb])]

/-- The factor from gentleness is controlled by an exp cost at the small
rate multiplied by an ample power of the bank for endpoint scales.
R=T for full range, R=0 for shorter ranges. -/
lemma cost_est {p' : P} {μ : ℝ} (hμ : μ ∈ Icc 0 (((depth:ℝ)^2)⁻¹ - 1/bank))
    (hp : Region p.1) (hR : 0 ≤ R) (hr : radius p' ≤ bank^3 * Real.exp R) :
    bank * (radius p' / radius p)^μ ≤ bank^10 * expense R := by
  have rat : 0 ≤ radius p' / radius p := div_nonneg (len_nonneg _) (len_nonneg _)
  have hi : radius p' / radius p ≤ bank^9 * Real.exp R := by
    price +logs only [hp.lo, hr, bank_pos, Real.exp_pos R]
  have d : 1 ≤ (depth:ℝ) := by exact_mod_cast (show 1 ≤ depth from depth_pos)
  have ub : μ ≤ ((depth:ℝ)^2)⁻¹ := by price +logs only [hμ.2, bank_pos]
  have m : μ ≤ 1 := by price +logs only [ub, d]
  have h := Real.rpow_le_rpow rat hi hμ.1
  refine (mul_le_mul_of_nonneg_left h bank_pos.le).trans ?_
  rw [expense, div_eq_mul_inv]
  price +logs only [m, ub, hR, one_le_bank]

/-- Two-way estimates on frequency and on first variations with respect
to cylinder data taken *at fixed ride clock*. Compare Ride.linear. -/
def Tame (R : ℝ) (g : Met) (p : P) (σ : ℝ) :=
  comparable (loss R) (len p.2) (len (ride g σ p).2) ∧
    ∀ v, comparable (loss R) (width p v)
      (width (ride g σ p) (fderiv ℝ (ride g σ) p v))

namespace Ready
variable (hg : Ready g)
include hg

lemma tame (hc : Clear p) (hs : 0 ≤ σ * (out 1 p).1 0)
    (hp : Region p.1) (h' : Region (ride g σ p).1)
    (hR : 0 ≤ R) (hr : radius (ride g σ p) ≤ bank^3 * Real.exp R) :
    Tame R g p σ := by
  obtain ⟨μ, hμ, h⟩ := hg.gentle.2
  specialize h _ (out_rays.mpr hc) _ hs
  have rad (x : P) : len (out 1 x).1 = radius x := by rw [out_one]; rfl
  simp only [Red.gentleStep, ← out_ride, rad, freq_out zero_lt_one] at h
  let k := bank * (radius (ride g σ p) / radius p) ^ μ
  have cost : k ≤ bank^10 * expense R := cost_est hμ hp hR hr
  have upper : k ≤ loss R := cost.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_bank (by decide)) (expense_pos R).le)
  constructor
  · have aux {x y : P} (hx : Region x.1) (hy : Region y.1)
        (a : u x.1 * len x.2 ≤ k * (u y.1 * len y.2)) :
        len x.2 ≤ loss R * len y.2 := by
      unfold loss
      price +logs only [a, hx.safe, hy.ub, hy.large.u_pos, cost,
        len_nonneg y.2, (show 2 ≤ bank by price only [hg.hb]), one_le_bank, expense_pos R]
    exact ⟨aux hp h' h.2.1, aux h' hp h.1⟩
  · intro v
    have hw := h.2.2 (fderiv ℝ (out 1) p v)
    rw [← Ride.fderiv_out hg.wild hc] at hw
    exact ⟨hw.2.trans (mul_le_mul_of_nonneg_right upper (width_nonneg _ _)),
      hw.1.trans (mul_le_mul_of_nonneg_right upper (width_nonneg _ _))⟩

lemma tame_box (hp : p ∈ z.box) (ht : time (ride g σ p) ∈ z.window) :
    Tame T g p σ :=
  let h := (hg.safe hp ht).2
  let c := Plan.clear hp
  hg.tame c (hg.sign c hp.1 ht) (hg.region (hg.box hp)) h T_pos.le (h.hi hg.hb)

lemma spread_track (hp : p ∈ z.track g) :
    len p.2 ∈ Icc (spread z.scale)⁻¹ (spread z.scale) := by
  obtain ⟨σ, e⟩ := hg.track_ride hp
  have h := (hg.tame_box hp.2.2 (σ := σ) (by rw [e]; exact hp.1)).1
  rw [e] at h
  have ls : 0 < loss T := mul_pos (pow_pos bank_pos _) (expense_pos _)
  have pz := z.limit_pos
  have hi : loss T * z.limit ≤ spread z.scale := by
    refine le_max_of_le_right ?_
    change _ ≤ bank ^ 200 * expense T * z.scale
    unfold loss Plan.limit
    price +logs only [z.one_le, one_le_bank, expense_pos T]
  obtain ⟨lo, up⟩ := hp.2.2.2.2
  exact ⟨by price +logs only [h.1, lo, hi, pz, ls],
    (h.2.trans (mul_le_mul_of_nonneg_left up ls.le)).trans hi⟩

end Ready
end

/-! ## Tracing plateaux back to launch -/

section
variable [Trial] {g : Met} {p : P} {z : Plan}

lemma over_outward (ht : tick p ∈ z.chunk.over) :
    time p ∈ z.outward ∧ (|q z.start - tick p| ≤ 2*d ∨ |q z.start| = d/4) := by
  unfold Plan.outward Plan.start
  revert ht
  cases z.chunk
  · intro ht
    exact ⟨trivial, .inl (by rw [launchT, q_zero, zero_sub, abs_neg]; exact abs_le.mpr ht)⟩
  · intro (ht : d ≤ q (time p))
    rw [mem_Ici, ← q_strictMono.le_iff_le, launchT, q_iq]
    price only [ht, d_pos]
  · intro (ht : q (time p) ≤ -d)
    rw [mem_Iic, ← q_strictMono.le_iff_le, launchT, q_iq]
    price only [ht, d_pos]

namespace Ready

/-- Trace back from a plateau point to launch. Stays in the interior
spacetime annulus: for center the propagation is short; otherwise the
punctured time can't get too close to zero yet. -/
lemma inner (hg : Ready g) (hp : Clear p) (ht : tick p ∈ z.chunk.over)
    (hr : radius p ∈ Icc (1/3) 3) {σ : ℝ}
    (hs : tick (ride g σ p) ∈ uIcc (tick p) (q z.start)) :
    radius (ride g σ p) ∈ Ioo (2 * (d/16)) ((1/2) * (16*bank)) := by
  have b : bank*d ≤ 1/1024 := by unfold d; price only [hg.hb]
  have diff := abs_sub_left_of_mem_uIcc hs
  have shift := (hg.shift hp σ).trans (mul_le_mul_of_nonneg_left diff bank_pos.le)
  constructor
  · obtain ⟨out, h|h⟩ := over_outward ht
    · price only [h, b, d_le, shift, hr.1, bank_pos]
    · have bt : q z.start ∈ uIcc 0 (tick p) := Plan.between out
      price only [mem_uIcc.mp hs, mem_uIcc.mp bt, h, abs_tick_le (ride g σ p), d_pos]
  · have hi : |q z.start - tick p| ≤ 4 := by
      price only [z.q_start, (abs_tick_le p).trans hr.2, d_le]
    price only [hi, shift, hg.hb, hr.2]

/-- Every point where a plateau is desired traces back to launch,
even into the inner annuli where the launch profile is set to one. -/
lemma cover (hg : Ready g) (ht : tick p ∈ z.chunk.over)
    (hr : radius p ∈ Icc (1/3) 3)
    (hf : len p.2 ∈ Icc z.scale⁻¹ z.scale) :
    |time p| ≤ 1/4 ∧ Good g p z.start ∧
    radius (along g p z.start) ∈ Ioo (2 * (d/16)) ((1/2) * (16*bank)) ∧
    len (along g p z.start).2 ∈ Ioo (2 * z.limit⁻¹) ((1/2) * z.limit) := by
  obtain ⟨hp, small⟩ := unit_bounds (z := p.1) (by price only [hg.hb]) hg.ht
    (show radius p ∈ _ from ⟨by price only [hr.1], by price only [hr.2]⟩)
  have window : time p ∈ z.window := ⟨abs_le.mp hp.time, (over_outward ht).1⟩
  have r0 := zero_lt_one.trans_le z.one_le
  have hc : Clear p := ⟨hp.large.ne, len_pos.mp ((inv_pos.mpr r0).trans_le hf.1)⟩
  obtain ⟨σ, e⟩ := hg.reach hc z.start (show 0 < 2 * (d/16) by price only [d_pos])
    (fun σ hs => (hg.inner hc ht hr hs).1.le)
  let y := ride g σ p
  have ey : ride g (-σ) y = p := Ride.neg hg.wild hc σ
  have cy := Ride.clear hg.wild hc σ
  have inn := hg.inner hc ht hr (σ := σ) (by rw [tick, tick, e]; exact right_mem_uIcc)
  obtain ⟨h, along_eq⟩ := Ride.flows hg.wild hc σ
  rw [e] at h along_eq
  rw [along_eq]
  refine ⟨small, h, inn, ?_⟩
  -- For frequency compare by gentleness from y out to p.
  -- Only need the short-range version R=0.
  have lo : (bank^4)⁻¹ ≤ d/16 := by
    unfold d; price +logs only [show 16 ≤ bank by price only [hg.hb]]
  have hy : Region (ride g σ p).1 := region_of hg.hb
    (by rw [e]; exact (z.begin hg.ht).1) (by price only [lo, inn.1, d_pos])
    (by price only [inn.2, bank_pos])
  have sy := hg.sign (p := y) (σ := -σ) (z := z) cy e (by rwa [ey])
  have cmp := (hg.tame (p := y) cy sy hy (by rwa [ey]) (le_refl 0) (by
    rw [ey, Real.exp_zero, mul_one]; price only [hg.hb, hr.2])).1
  rw [ey, loss, expense, zero_div, Real.exp_zero, mul_one] at cmp
  have b : 2 < bank := by price only [hg.hb]
  change len y.2 ∈ _
  unfold Plan.limit
  exact ⟨by price +logs only [b, r0, hf.1, cmp.2], by price +logs only [b, r0, hf.2, cmp.1]⟩

end Ready
end

/-! ## Linear flow bound -/

lemma Ready.linear [Trial] {g : Met} {z : Plan} {p : P} {t : ℝ} (hg : Ready g)
    (hp : p ∈ z.track g) (ht : t ∈ z.window) (x : P) :
    ∃ y, width (along g p t) y ≤ (loss T)^2 * width p x ∧
      fderiv ℝ (Ode.flow (fun _ => ham g) (time p) t) p x =
        y - (time y - time x) • ham g (along g p t) := by
  -- Compare both points to launch, paying loss twice (fields at fixed
  -- ride clock). Any variation at p is induced by varying launch. Then
  -- add the clock term determined explicitly by the time components.
  let o := along g p z.start
  have ho : o ∈ z.box := hp.2.2
  have c := Plan.clear ho
  obtain ⟨σ, e⟩ : ∃ σ, ride g σ o = p := hg.track_ride hp
  obtain ⟨τ, hτ⟩ := hg.depart ho ht
  have e' := (Ride.flows₂ hg.wild c σ τ).2
  rw [e, hτ] at e'
  obtain ⟨v, rfl⟩ := Ride.fderiv_surj hg.wild c σ x
  rw [e']
  refine ⟨fderiv ℝ (ride g τ) o v, ?_, ?_⟩
  · have h := (hg.tame_box ho (σ := σ) (by rw [e]; exact hp.1)).2 v
    rw [e] at h
    rw [sq, mul_assoc]
    exact ((hg.tame_box ho (σ := τ) (by rwa [hτ])).2 v).2.trans
      (mul_le_mul_of_nonneg_left h.1 (mul_pos (pow_pos bank_pos _) (expense_pos _)).le)
  · rw [← e, ← hτ]
    exact Ride.linear hg.wild c σ τ v

/-! ## Estimates in a run -/

section
variable [Run] {g : ℋ Met} {z : ℋ Plan} {p : ℋ P} {t : ℋ ℝ}

/-- Hypotheses for the propagation plan: climate of the reference
metric, target frequency radius of subpower size. -/
structure Play (z : ℋ Plan) (g : ℋ Met) : Prop where
  climate : Climate g
  bd : N.Bd 0 z.scale

lemma Climate.core (hg : Climate g) : Play .core g :=
  ⟨hg, show N.Bd 0 (fun [Cur] => (1:ℝ)) by dominance⟩

namespace Play
open scoped Est

variable (h : Play z g)
include h

lemma compact : Ev (IsCompact (z.track g)) :=
  h.climate.ready.mono fun c => c.compact

lemma spread_track : Ev (∀ p ∈ z.track g,
    len p.2 ∈ Icc (spread z.scale)⁻¹ (spread z.scale)) :=
  h.climate.ready.mono fun c _ => c.spread_track

lemma hard : Hard (z.track g) := by
  intro p hp
  have eq := (h.spread_track.and hp).mono (fun e => e.1 p e.2)
  apply Scale.Mag.of_len
  dominance only [eq.mono (fun e => e.1), eq.mono (fun e => e.2),
    Ev.all (one_le_spread z.scale), spread_bd h.bd]

lemma region : Ev (∀ p ∈ z.track g, Region p.1) :=
  h.climate.ready.mono fun c _ => c.region

lemma large (hp : Ev (p ∈ z.track g)) : Ev (Large p.1) :=
  (h.region.and hp).mono fun e => (e.1 _ e.2).large

lemma dom (hp : Ev (p ∈ z.track g)) : N.g.Dom p 1 :=
  phase_dom (h.large hp) (h.hard _ hp)

lemma ham_sym (hp : Ev (p ∈ z.track g)) : N.g.Sym ⊤ (ham g) p (fun _ => 1) 1 :=
  h.climate.ham_sym (h.large hp) (h.hard _ hp)

lemma width_iff (hp : Ev (p ∈ z.track g)) (x : ℋ P) :
    N.g.Dom (width p x) 1 ↔ N.g.Dom x 1 :=
  width_out_iff (h.large hp) (h.hard _ hp) x

lemma good (hp : Ev (p ∈ z.track g)) (ht : Ev (t ∈ z.window)) : Ev (Good g p t) := by
  evt [h.climate.ready, hp, ht] with c hp ht
  exact c.good hp ht

lemma stay (hp : Ev (p ∈ z.track g)) (ht : Ev (t ∈ z.window)) :
    Ev (along g p t ∈ z.track g) := by
  evt [h.climate.ready, hp, ht] with c hp ht
  exact c.stay hp ht

lemma begin : Ev (z.start ∈ z.window) := h.climate.ready.mono fun c => z.begin c.ht

/-- Linearization of the flow has subpower cost for any segment in
the tube: convert the explicit estimate in width, then the endpoint
field term is harmless too. -/
lemma linear (hp : Ev (p ∈ z.track g)) (ht : Ev (t ∈ z.window)) :
    N.g.Dom (fderiv ℝ (Ode.flow (fun _ => ham g) (time p) t) p) 1 := by
  apply Dom.of_clm
  intro x hx
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp (((h.climate.ready.and hp).and ht).mono
    (fun e => e.1.1.linear e.1.2 e.2 x))
  have bd : N.Bd 0 (loss T) := by
    unfold loss; dominance only [N_bank, expense_bd]
  have hd : N.g.Dom y 1 := by
    rw [← h.width_iff (h.stay hp ht)]
    dominance only [hy.mono (fun e => e.1), Ev.all (width_nonneg (along g p t) y),
      (h.width_iff hp x).mpr hx, bd]
  have tx : N.g.Dom (time x) 1 := hx.clm timeL
  have ty : N.g.Dom (time y) 1 := hd.clm timeL
  have v := (h.ham_sym (h.stay hp ht)).val
  have r : N.g.Dom (y - (time y - time x) • ham g (along g p t)) 1 := by est
  exact r.congr (hy.mono (fun e => e.2.symm))

omit h in
lemma window_dom (ht : Ev (t ∈ z.window)) : N.g.Dom t 1 := by
  dominance only [ht.mono (fun e => abs_le.mpr e.1)]

omit h in
lemma window_between {s r : ℋ ℝ} (hs : Ev (s ∈ z.window)) (ht : Ev (t ∈ z.window))
    (hr : Ev (r ∈ uIcc s t)) : Ev (r ∈ z.window) := by
  evt [hs, ht, hr] with a b c
  exact z.conn.uIcc_subset a b c

/-- Higher estimates by standard ODE since the linear flow and all
vector field derivatives are controlled throughout. -/
lemma flow_sym (hp : Ev (p ∈ z.track g)) (ht : Ev (t ∈ z.window)) :
    N.g.Sym ⊤ (fun a : ℝ × ℝ × P => Ode.flow (fun _ => ham g) a.1 a.2.1 a.2.2)
      (time p, t, p) (fun _ => 1) 1 := by
  have hs := hp.mono (fun e => e.1)
  have d := Ode.drift_flow (G := N.g) (v := fun _ => ham g) (τ := 1) (d := 1) (b := fun _ => 1)
    le_top (h.good hp ht) (Ev.all one_ne_zero)
  simp only [Sum.elim_lam_const_lam_const, inv_one, div_one] at d
  refine (d (Ode.Mass.const ?_) ?_ ?_).sym (h.dom (h.stay hp ht))
  · est [window_dom ht, window_dom hs]
  · intro r hr
    have rw := window_between hs ht hr
    have mem := h.stay hp rw
    have ham := h.ham_sym mem
    have id := unit_id (x := (r, along g p r)) ((window_dom rw).prodMk (h.dom mem))
    exact ⟨viaOne id.snd ham, ham.drift⟩
  · intro r hr u hu
    have rw := window_between hs ht hr
    have uw := window_between hs rw hu
    exact (h.linear (h.stay hp uw) rw).congr
      ((h.good hp uw).mono (fun e => by rw [e.time_eq]; rfl))

/-- Smooth two-points map along the tube at subpower cost. -/
lemma along_sym (hp : Ev (p ∈ z.track g)) (ht : Ev (t ∈ z.window)) :
    N.g.Sym ⊤ (fun a : P × ℝ => along g a.1 a.2) (p, t) (fun _ => 1) 1 := by
  have id := unit_id (x := (p, t)) ((h.dom hp).prodMk (window_dom ht))
  have S := (id.fst.fst.apply 0).prodMk (id.snd.prodMk id.fst)
  exact viaOne S (h.flow_sym hp ht)

end Play

end

-- end internal

/-- Radiation tube: compact, in the true region, and frequency-hard. -/
public theorem Climate.seed_spec [Run] {g : ℋ Met} (hg : Climate g) :
    Ev (IsCompact (seed g)) ∧ Ev (∀ p ∈ seed g, Region p.1) ∧ Hard (seed g) := /-impl-/ by
  exact ⟨hg.core.compact, hg.core.region, hg.core.hard⟩

/-- Explicit frequency control on the radiation tube. -/
public theorem Climate.spread_seed [Run] {g : ℋ Met} (hg : Climate g) :
    Ev (∀ p ∈ seed g, len p.2 ∈ Icc (spread 1)⁻¹ (spread 1)) := /-impl-/ by
  exact hg.core.spread_track

-- begin internal

/-! ## Tube families and closed graphs -/

section
variable {A : Type} [TopologicalSpace A] {k : ℕ∞} {a : A} {p : P}

lemma joint_vh {v : A → P → ℝ} (hv : Joint (k+1) v a p) (t : ℝ) :
    Joint k (fun a => vh t (v a)) a p :=
  ((joint_const (y := t)).prodMk (hv.fderiv le_rfl)).post' vhL.contDiff

variable [Trial]

/-- Climate at fixed parameters, in a continuous family. -/
structure Scene (k : ℕ∞) (g : A → Met) : Prop where
  reg : 1 ≤ k
  ready : ∀ a, Ready (g a)
  metric : ∀ a x, x ≠ 0 → Joint (k+1) g a x

namespace Scene
variable {z : Plan} {g : A → Met} {t : ℝ} (sc : Scene k g)
include sc

lemma ham_reg (hp : Clear p) : Joint k (fun a => ham (g a)) a p := by
  refine joint_vh (v := fun a => h (g a)) ?_ _
  have m := (sc.metric a _ hp.1).comp (x := p) (f := fun _ p => pun p.1)
    (joint_id.fst.post' pun_smooth)
  exact (m.prodMk joint_id).post ((H_reg ((sc.ready a).temporal _ hp.1).1 hp.2).of_le
    (WithTop.coe_le_coe.mpr le_top))

lemma path (hp : p ∈ z.track (g a)) (ht : t ∈ z.window) :
    Joint k (fun b (pt : P × ℝ) => along (g b) pt.1 pt.2) a (p, t) ∧
    ∀ᶠ x : A × P × ℝ in 𝓝 (a, p, t), Good (g x.1) x.2.1 x.2.2 := by
  have rd := sc.ready a
  have H := Ode.joint_flow (v := fun b _ => ham (g b)) (p := a) sc.reg (rd.good hp ht)
    (fun r hr =>
      let mem := rd.stay hp (z.conn.uIcc_subset hp.1 ht hr)
      (sc.ham_reg (a := a) (rd.clear mem)).comp (f := fun _ => Prod.snd)
        (x := (r, along (g a) p r)) joint_id.snd)
  let f (_ : A) (pt : P × ℝ) := (time pt.1, pt.2, pt.1)
  have hf : Joint k f a (p, t) :=
    (joint_id.fst.post' timeL.contDiff).prodMk (joint_id.snd.prodMk joint_id.fst)
  exact ⟨H.1.comp (f := f) (x := (p, t)) hf,
    (continuous_fst.continuousAt.prodMk_nhds hf.continuousAt).eventually H.2⟩

/-- Closed graph of the tubes, by compactness of the fixed launch box and window. -/
lemma eventually_out (hp : p ∉ z.track (g a)) :
    ∀ᶠ x : A × P in 𝓝 (a, p), x.2 ∉ z.track (g x.1) := by
  simp only [(sc.ready _).track_eq, mem_image, not_exists, not_and] at hp ⊢
  refine ((sc.ready a).compact_box.prod z.compact_window).eventually_forall_of_forall_eventually ?_
  intro y hy
  have h := (sc.path (a := a) ((sc.ready a).box hy.1) hy.2).1.continuousAt
  exact ((h.comp (x := ((a, p), y)) (f := fun p : (A × P) × P × ℝ => (p.1.1, p.2))
    (continuous_fst.fst.prodMk continuous_snd).continuousAt).prodMk
      continuous_fst.snd.continuousAt).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem (hp y hy))

end Scene
end

section
variable [Run] {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]
  {g : ℋ (A → Met)}

lemma JMet.scene (h : JMet g) (hg : ∀ a : ℋ A, Climate (g a))
    (k : ℕ) (hk : 1 ≤ k) : Ev (Scene k g) := by
  have rd : Ev (∀ a, Ready (g a)) := Ev.forall_dep.mpr fun a => (hg a).ready
  evt [rd, h (k+1)] with ready joint
  exact ⟨by exact_mod_cast hk, ready, by simpa only [Nat.cast_add, Nat.cast_one] using! joint⟩

end

-- end internal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll

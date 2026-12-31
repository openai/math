module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lilt
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Well
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Feedback
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Capstan
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tools
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.DensityOfSmoothInputs
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Real
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TilePassenger
import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds

/-!
# Room duty

Uncut deployment of a memory room (IV §GM).
With score fixed. In Minus this is for **one** of the
two pieces (before or after vorticity assignment);
in Main, from entry through writing.

A successful room trajectory with an appropriate emission and
a passive-gain certificate suffices; we can also charge high-order
jets (Fee). These hypotheses are on *one exact call*: they result
from shadow recovery. No activation, model/residual compatibility or
field-wide aperture assumptions needed here.

* Receipt: real-side benefits on the whole call — exact play,
  reporting compatibility with Feedback, ink assay.
* `receipt`: paid-scale theorem for either chamber.
-/

open OAI.Analysis.IncompressibleFlow.Vorticity.Chamber

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Duty

open LocalizedVorticity MemoryGeometry Set Analysis.AsymptoticField Chamber
open scoped FastVector FastNormed ContDiff Finance

@[expose] public section

abbrev Field := R3 → R3
abbrev order : ℕ := 1000000

/-- Real weather by a velocity discrepancy and viscosity. -/
def env (b : ℝ → Field) (ν : ℝ → ℝ) : Env where
  w t y := ofRealVec ℂ (b t y)
  ν t := ν t

section
variable (c : Caps) (S : MotionSchedule) (e : Env) (f : VF)

/-- Room trajectory (complex). -/
abbrev traj : ℝ → VF := run c.toRoom S e f

/-- The room display is always computed via the real part. -/
abbrev whirl : ℝ → Field := fun t y => reVec ℂ (traj c S e f t y)

abbrev ink (z : Field) : ℝ → Field :=
  fun t y => reVec ℂ
    (probe c.toRoom S e f (fun x => ofRealVec ℂ (z x)) t y)

abbrev report : Feedback.Fax c := Feedback.send c S (traj c S e f)

end

abbrev pool (c : Caps) := c.u 100000

/-- A call eligible for duty. No seats needed (one can use the tail
kit separately). The solo condition includes general passive control;
we ask for that control also at a better cost suited to ink assay. -/
structure Fit (c : Caps) (S : MotionSchedule) (e : Env) (f : VF) : Prop where
  grade : Grade c S
  solo : Shield.Solo c S e f
  pool_gain : Shield.BareGain c S e f (pool c)

/-- Price for through-heating and passive probes; between one
and a fixed budget. Divide down by this price to grade outputs. -/
structure Fee (x : Root) (S : MotionSchedule) (e : Env) (f : VF) (D : ℝ) : Prop where
  one : 1 ≤ D
  upper : D ≤ x.high 950
  weather : Pace S.I order D e.w
  launch : Jets order D f

abbrev cost (x : Root) (D : ℝ) := x.high 10 * D

section
variable (x : Root) (c : Caps) (S : MotionSchedule)
  (b : ℝ → Field) (ν : ℝ → ℝ) (f : VF)

/-- Real deployment, in uncut chamber coordinates. -/
structure Receipt (D : ℝ) : Prop
    extends Lilt.Housed x S.a S.b ν (S.H + b) (whirl c S (env b ν) f)
      c.proxyRad (report c S (env b ν) f) (cost x D) where
  real : ∀ t ∈ S.I, RealVF (traj c S (env b ν) f t)
  /-- Passenger tests. Can include more precise guards for special seats
  when these are proved separately on the SDK trajectories themselves. -/
  filled {guard : Field → Field → Prop} :
    (∀ z, SpatiallyPeriodic ∞ x.L z → coordDivergence z = 0 → (∀ y, ‖z y‖ ≤ 1) →
      guard z (ink c S (env b ν) f z S.b)) →
    @PhysicalCascade.Well.Filled x.calendar x.p x.tick S.a S.b ν
      (induced x.L (S.H + b) (whirl c S (env b ν) f)) guard

end

end

/-! ### Ordinary Caps estimates -/

section
variable {c : Caps} {S : MotionSchedule} {e : Env} {f : VF} [eF : c.Funds]

/-- Qualification via shadow recovery. -/
public theorem fit [KernelTheory] {κ : Type} {B : Board κ} {y J δ E} :
    Recovered c S B e f y J (pool c) δ → Grade c S → c.Allows E →
    c.Mild E S.I e → Radiant c E S e J → δ ≤ (c.u 4900)⁻¹ → Fit c S e f :=
  fun r hg he hm hr hc =>
    ⟨hg, r.solo le_rfl (hc.trans (by finance)) ((hm.spring (B := ∅) he).breeze he) hr he.1,
      r.gain⟩

namespace Fit
variable (h : Fit c S e f)
include h

public theorem scene : Scene c S e f :=
  ⟨h.grade, h.solo.breeze.shine, h.solo.plays⟩

theorem drift_bound (t) (ht : t ∈ S.I) :
    SupLe (S.drift e t) (c.V ^ 2) :=
  (h.grade.drift_speed h.scene.calm t ht).mono (by pay [])

public theorem pace {k D} (heat : c.Heater) (hk : k ≤ c.depth) (hD : 1 ≤ D)
    (hp : Pace S.I k D e.w) (hf : Jets k D f) :
    Pace S.I k (c.tax k ^ (0.01 : ℝ) * D) (traj c S e f) :=
  (heat.active h.grade h.scene.calm h.solo.plays
    (fun t ht => ((h.solo.through t ht).size).mono (by pay [])) hk hD
    (hp.mono Ico_subset_Icc_self)).through (by rwa [run_start])

public theorem cadence : Feedback.Cadence c S (traj c S e f) :=
  Feedback.cadence (.of_plays h.grade.length h.solo.plays)

end Fit

/-! ### Prices through passive probes

Allow large inlet prices as well as large gains, but stay modest
compared with the exponential tail bills. Four spatial derivatives
are more than needed to pay the PDE derivative.
-/

theorem Fit.wind_speed (h : Fit c S e f)
    (t) (ht : t ∈ S.I) : SupLe (wind c.toRoom S e f t) (c.V ^ (1e8 : ℝ)) :=
  ((h.drift_bound t ht).add (h.solo.through t ht).speed).mono (by pay [])

theorem windPace [KernelTheory] (hd : Pace S.I order (pool c) (S.drift e))
    (ht : Pace S.I order (pool c) (traj c S e f)) :
    Pace S.I 4 (pool c ^ 2) (wind c.toRoom S e f) :=
  fun t h => (((hd t h).add (JetBoundOn.biotSavart (ht t h) (by finance))).order (by decide)).weaken
    (by finance [shellC_pos (d := 3), newtonC_pos, c.kernel_fee])

omit eF in
theorem Fit.bound (h : Fit c S e f)
    {r z w A} (hr : S.a ≤ r)
    (ride : Transport.Ride c.L e.ν (wind c.toRoom S e f) r S.b z w)
    (hb : SupLe z A) :
    ∀ t ∈ Icc r S.b, SupLe (w t) (pool c * A) :=
  fun _ ht => h.pool_gain.bound hr ht.1 ht.2 (ride.prefix' ht).toAdvects (ride.start ▸ hb)

theorem Fit.passenger (h : Fit c S e f)
    (heat : c.Heater)
    (hp : Pace S.I 4 (pool c ^ 2) (wind c.toRoom S e f))
    {r z w} (hr : S.a ≤ r) (time : c.V ^ (-1e6 : ℝ) ≤ S.b - r)
    (ride : Transport.Ride c.L e.ν (wind c.toRoom S e f) r S.b z w)
    (hz4 : Jets 4 (pool c) z) :
    Pace (Icc r S.b) 4 (pool c ^ 5) w := by
  have kept : Caps.Heater.Kept c e.ν (wind c.toRoom S e f)
      w (Icc r S.b) (pool c * pool c) :=
    ⟨ride.toAdvects, h.bound hr ride (fun x => (hz4.everywhere x).norm_le)⟩
  have dep : 4 ≤ c.depth := le_trans (by decide) eF.min_depth
  have sub : Icc r S.b ⊆ S.I := Icc_subset_Icc hr le_rfl
  have lift := heat.passive dep
    ⟨time, (sub_le_sub_left hr _).trans h.grade.length.2⟩
    h.scene.calm.ν h.scene.calm.viscosity ride.course.reg
    (fun t ht => h.wind_speed t (sub ht)) (by finance)
    (hp.mono (Ico_subset_Icc_self.trans sub)) kept
  exact (lift.through (by
    rw [ride.start]; exact hz4.weaken (by finance))).weaken
      (by finance)

end

theorem dt_price {c : Caps} [c.Funds] {v u : Field} {ν : ℝ}
    (hv : JetBoundOn 4 1 1 v univ (pool c ^ 2))
    (hu : JetBoundOn 4 1 1 u univ (pool c ^ 5))
    (hn : ‖ν‖ ≤ 1) (y) :
    ‖ν • coordLaplacian u y - lieTwo v u y‖ ≤ pool c ^ 10 := by
  have lap := ((hu.everywhere y).coordLaplacian (k := 2) zero_lt_one).norm_le
  have lie := ((hv.everywhere y).lieTwo (k := 3) (hu.everywhere y) zero_lt_one).norm_le
  norm_num [lapCost, pdCost] at lap lie
  finance [lap, lie, hn]

/-! ### Real climate -/

section
variable {c : Caps} {S : MotionSchedule} {b : ℝ → Field} {ν : ℝ → ℝ} {f : VF}

theorem drift_eq :
    S.drift (env b ν) = complexify ∘ (S.H + b) := by
  funext t y
  simp [MotionSchedule.drift, env, complexify]

theorem re_drift :
    reVF ∘ S.drift (env b ν) = S.H + b := by
  rw [drift_eq]
  exact funext fun _ => reVF_complexify _

theorem Fit.near [c.Funds] (h : Fit c S (env b ν) f) :
    Near ν S.I (c.V ^ 2)⁻¹ (1 / 2) := by
  have n := h.scene.calm.near.mono (subset_univ S.I)
  refine ⟨fun t ht => Complex.continuous_re.continuousAt.comp_continuousWithinAt
    (n.cont t ht), n.pos, n.nonneg, n.small, ?_⟩
  intro t ht
  simpa only [env, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    RCLike.ofReal_real_eq_id, id_eq] using n.close t ht

abbrev velocity (c : Caps) (S : MotionSchedule) (b : ℝ → Field) (ν : ℝ → ℝ) (f : VF) :=
  induced c.L (S.H + b) (whirl c S (env b ν) f)

end

/-! ### Licensed chamber scale -/

open ResponseSwitch (Phase)

section
variable {x : Root} [x.Tuned] {s : Capstan} {p : Phase} {S : MotionSchedule}
  {e : Env} {f : VF} {D : ℝ}

local notation "c" => s.caps x p

theorem gain_ok : pool c ≤ @PhysicalCascade.Well.gain x.calendar x.p x.tick :=
  Real.exp_le_exp.mpr (by weave)

theorem price_ok : pool c ^ 10 ≤ @PhysicalCascade.Well.tank x.calendar x.p x.tick := by
  rw [pool, Caps.u, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by weave)

theorem ceiling : x.high 952 ≤ pool c :=
  le_trans (by weave : _ ≤ Real.exp (x.e 266)) (Real.exp_le_exp.mpr (by weave))

variable (depth : order ≤ (s.caps x p).depth)
include depth

variable [(s.caps x p).Funds]

theorem driftPace (h : Fit c S e f) (g : Fee x S e f D) :
    Pace S.I order (cost x D) (S.drift e) :=
  fun t ht => (h.grade.drift_jets ht depth (g.weather t ht)).weaken
    (by rw [Caps.tax_eq _ depth]; weave [g.one])

variable (heat : (s.caps x p).Heater)
include heat

public theorem trajPace (h : Fit c S e f) (g : Fee x S e f D) :
    Pace S.I order (cost x D) (traj c S e f) :=
  (h.pace heat depth g.one g.weather g.launch).weaken
    (by rw [Caps.tax_eq _ depth]; weave [g.one])

variable [KernelTheory] [ViscousTheory] {b : ℝ → Field} {ν : ℝ → ℝ}

omit depth in
theorem travels (h : Fit c S (env b ν) f)
    (j : Pace S.I 4 (pool c ^ 2) (wind (c).toRoom S (env b ν) f))
    (cast : EqOn (wind (c).toRoom S (env b ν) f) (complexify ∘ velocity c S b ν f) S.I)
    {r} (hr : S.a ≤ r) (time : (c).V ^ (-1e6 : ℝ) ≤ S.b - r)
    {z m} (hw : WellField (c).L (complexify z))
    (hj : JetBoundOn 4 1 1 z univ (x.high 952)) (hm : 0 ≤ m) (hb : ∀ y, ‖z y‖ ≤ m) :
    @PhysicalCascade.Well.Travels x.calendar x.p x.tick r S.b ν (velocity c S b ν f) z m
      (reVF ∘ Transport.move (c).L (env b ν).ν (wind (c).toRoom S (env b ν) f)
        r (complexify z)) := by
  have bound : SupLe (complexify z) m := fun x => complexify_le (hb x)
  have sub : Icc r S.b ⊆ S.I := Icc_subset_Icc hr le_rfl
  have route := h.scene.prefix.course.mono hr
    (sub_nonneg.mp (le_trans (by weave) time)) le_rfl
  have ride := route.ride hw
  have real := Flux.real .passive route.pos route.le route.visc route.meas ride.flux
    (fun _ => rfl) (fun _ ht => by rw [cast (sub ht)]; exact real_complexify _)
    (by rw [ride.start]; exact real_complexify _)
  have z4 : Jets 4 (pool c) (complexify z) :=
    jet_complexify (hj.weaken ceiling)
  have u4 (t) (ht : t ∈ Icc r S.b) := jet_reVF (h.passenger heat j hr time ride z4 t ht)
  let := x.calendar
  let := x.p
  refine
    { init := ?_
      pde := vorts_reVF real (cast.mono sub) ride.pde
      sup := fun t ht y => (reVF_le _ y).trans
        ((h.bound hr ride bound t ht y).trans
          (mul_le_mul_of_nonneg_right gain_ok hm))
      jet := fun t ht => (u4 t ht).weaken ((pow_le_pow_right₀
        (Real.one_le_exp (by weave)) (by decide)).trans price_ok)
      dot := ?_ }
  · rw [Function.comp_apply, ride.start, reVF_complexify]
  · intro t ht y
    have hi := Ico_subset_Icc_self ht
    have v4 := jet_reVF (j t (sub hi))
    rw [cast (sub hi), Function.comp_apply, reVF_complexify] at v4
    have hn : ‖ν t‖ ≤ 1 := (h.near.upper t (sub hi)).trans (by weave)
    exact (dt_price v4 (u4 t hi) hn y).trans price_ok

public theorem receipt (kit : Feedback.Kit c) (h : Fit c S (env b ν) f)
    (g : Fee x S (env b ν) f D) (hf : RealVF f) : Receipt x c S b ν f D := by
  have jd := driftPace depth h g
  have jw := trajPace depth heat h g
  have drift := h.grade.drift_reg h.solo.breeze.toRegular
  have real := (h.scene.real (fun _ => rfl) (fun t _ => real_complexify (b t)) hf).1
  have cast := induced_reVF real (fun t _ => congrFun (drift_eq (S := S) (b := b) (ν := ν)) t) (c).L
  have pos : 0 < (c).L := by weave
  have east : reVF ∘ S.drift (env b ν) = S.H + b := re_drift
  refine
    { viscosity := h.near.visc
      visc_mem := fun t ht =>
        ⟨le_trans (by weave) (h.near.lower t ht),
          (le_abs_self _).trans ((h.near.upper t ht).trans (by weave))⟩
      drift_reg := east ▸ reVF_rreg pos drift
      drift_sol := east ▸ fun t ht =>
        reVF_divg (drift.slice t ht).smooth ((MotionSchedule.drift_sol h.grade.reg h.grade.div
          h.solo.breeze.toRegular t ht).div)
      drift_bound := east ▸ fun t ht y => (reVF_le _ y).trans (h.drift_bound t ht y)
      reg := reVF_reg pos h.solo.plays.reg
      sol := fun t ht => reVF_divg (h.solo.plays.reg.slice t ht).smooth (h.solo.plays.sol t ht)
      pde := vorts_reVF real cast h.solo.plays.pde
      bound := fun t ht y =>
        (reVF_le _ y).trans (((h.solo.through t ht).size y).trans (by weave))
      real := real
      display := fun _ ht => congrFun (kit.inside h.cadence ht)
      off := fun _ ht => kit.off h.cadence ht
      drift_pace := east ▸ fun t ht => (jet_reVF (jd t ht)).sup_le univ_nonempty
      pace := fun t ht => (jet_reVF (jw t ht)).sup_le univ_nonempty
      filled := ?_ }
  intro guard guards r hr span z m hm feed
  obtain ⟨hz, hd, hj, hb⟩ := feed
  have hw : WellField x.L (complexify z) := well_complexify hz hd
  have paid : cost x D ≤ pool c := le_trans (by weave [g.upper, g.one]) ceiling
  have j := windPace (jd.weaken paid) (jw.weaken paid)
  refine ⟨_, travels heat h j cast hr ?_ hw hj hm.1 hb, ?_⟩
  · rcases span with rfl | time
    · exact le_trans (by weave) h.grade.length.1
    · exact le_trans (by weave) time
  · rintro rfl
    exact guards z hz hd (fun y => (hb y).trans hm.2)

end

end StableCascade.Duty

namespace StableCascade

open LocalizedVorticity Set
open scoped FastVector FastNormed Finance

variable {c : Caps} {S : MotionSchedule} {J K : ℝ → VF}

namespace Feedback

public theorem Kit.compatible [c.Funds] (h : Kit c) (hj : Cadence c S J) (hk : Cadence c S K)
    (hjk : ∀ t ∈ S.I, SupLe (J t - K t) (c.u 4900)⁻¹) :
    ‖send c S J - send c S K‖ ≤ (c.u 4800)⁻¹ :=
  SmTime.norm_le_iff.mpr fun _ =>
    (h.compare hj hk (by finance) fun ht => hjk _ (Ico_subset_Icc_self ht)).trans (by finance)

end Feedback
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastFrontEpochCold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIWet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Worthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIImage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaGlow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.PastFrontEpochShower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIBlind

/-!
# Reversal at the coarse bootstrap: leading wave and approximation

Part of ADS Y (setup of the scores, approximate wave, early returns).
Here we get up to the restoration of the equations: in particular,

* assemble the front,
* estimate the potential it uses,
* obtain bounds from the leading wave estimates,
* split into soft, dispersed, tail,
* see the gain for the critical error,
* compare the soft term with a model density.

These are estimates at a stage of the bootstrap, not improvements
of that bootstrap yet. The estimates can be combined both with an
already restored leakage score and (for a version allowing additional
error, `Epoch.Channel`) with an intermediate step.

Uses `Epoch.Shine` (dispersion input) starting at `hot_approx`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Keep shared context of infrastructure/estimates across internal lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped Ultra.Auction

/-!
## Front at the reversal

Build the field denoted by `ψ_A` (ADS Y, setup for reversal), from the
wave fronts driven by two bands of incoming force. In the Lean development
we use *output* waves (fronts projected back to wave bands), rather than
the raw waves, when setting up the scores.

Also prove continuity at this point — before getting into the estimates.
For each fixed long cylinder, the fronts are essentially finite dimensional;
we can obtain continuity using fixed weighted norms on the input to the
potential, without e.g. continuity of a bandwidth.
-/

section
open Ultra RM Years Micro Action Null
open scoped FastInstances FastInstances.Normed

section
variable {α I : Type} [TopologicalSpace α] (w : Wt I)

private theorem wcont_fin {f : α → Arr I} {s : Set α} {t : Finset I}
    (hz : ∀ x, ∀ i ∉ t, f x i = 0)
    (hc : ∀ i, ContinuousOn (fun x => f x i) s) :
    WContinuousOn w f s := by
  have he (i) : Fits w (Micro.unit i) := (FinSupp.unit i).fits _
  have eq : f = fun x => ∑ i ∈ t, f x i • Micro.unit i := by
    funext x
    rw [sum_unit, projOp_eq _ (hz x)]
  rw [eq]
  exact WContinuousOn.sum fun i _ =>
    (WContinuousOn.const (he i)).smul (hc i)
end

open Force

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet]
  [RawKit] [Stage] [Strip.Seed] [Tow] [Program] [Potentials] [Lamp]

def screenAt [Voyage] [UIdx] (w : Control) : Veil :=
  potentialAt (duration w) (incomingAt w) (pairXAt w)

def bandAt [Voyage] [UIdx] (w : Control) (heat : Bool) : Wave :=
  Lamp.output heat (screenAt w) (driveAt w heat)

@[instance_reducible]
def makeAurora : Aurora where
  frontAAt w := m • (bandAt w false + bandAt w true)

class Dawn [Aurora] : Prop where
  frontAt [Voyage] [UIdx] (w : Control) :
    frontAAt w = m • (bandAt w false + bandAt w true)

section
attribute [local instance] makeAurora

theorem makeDawn : Dawn := ⟨fun _ => rfl⟩
end

variable [Aurora] [Dawn]

section
variable [Press] [LampSimple] [Lit] [Ready] [PotentialWet]
  [Vessel] [TowWet] [BaseAPI]

theorem makeAuroraWet : AuroraWet where
  front := by
    intro
    filter_upwards [LampSimple.good, Lit.cont, Ready.cont, PotentialWet.cont,
      TowWet.x 1] with u good hl hr hp ht
    have hs : ∀ j k, Continuous (fun z : wet × ℝ => ((screenAt z.1).space z.2).get j k) := by
      exact hp _ _ _ _ (duration_cont.comp continuous_subtype_val)
        (hl.comp continuous_subtype_val.continuousOn (fun w _ => w.2.1))
        (ht.comp continuous_subtype_val.continuousOn (fun w _ => w.2))
    have hb (heat) : WContinuousOn (full 1) (fun w => bandAt w heat) wet := by
      apply wcont_fin (t := (finite_full_le (m⁻¹ ^ 2)).toFinset)
      · intro w i hi
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hi
        exact good.finite _ _ _ i hi
      intro i
      apply continuousOn_iff_continuous_domRestrict.mpr
      apply good.continuous _ _ _ hs
      intro j
      exact (hr heat j).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun p => ⟨p.1.2.1, Set.mem_univ _⟩)
    exact (((hb false).add (hb true)).rsmul continuousOn_const).congr
      (fun w _ => Dawn.frontAt w)
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Epoch.makeAurora
  SmoothBranching.ADS.Front.Epoch.makeDawn SmoothBranching.ADS.Front.Epoch.makeAuroraWet

/-! ### On a trajectory -/

variable [Voyage] [Shot] [Span]

/-- The medium and hard outputs, before multiplying by `m`. -/
def beam [UIdx] (heat : Bool) : Wave :=
  Lamp.output heat (potential incoming pairX) (drive heat)

variable [GoodShot]

theorem front_eq : Ev (frontA = m • (beam false + beam true)) := by
  filter_upwards [GoodShot.course] with u hu
  rw [frontA, Dawn.frontAt]
  unfold bandAt screenAt
  rw [← hu.2]
  rfl

/-- Exact switch-off in the short case. -/
theorem front_zero [Ready] [Press] [LampSimple]
    (short : Ev (tT ≠ fullT)) :
    Ev (frontA = 0) := by
  filter_upwards [short, GoodShot.course, Ready.zero, LampSimple.good, front_eq]
    with u hu course zero good eq
  have low : control.1 ≤ 1 / 2 :=
    le_of_not_ge fun h => hu (course.2.trans (duration_full h))
  rw [eq]
  simp only [beam, drive, zero control course.1 low, Pi.zero_apply, good.zero,
    add_zero, smul_zero]

end

/-!
## Localizing energy

Move spectral confinement of the output, given as an energy-tail bound by
the parametrix, to a fixed ceiling on a window.
-/

section
open Ultra RM Years Micro Action Null
open scoped FastInstances FastInstances.Normed
open scoped Years.TimePrice Rates

open MeasureTheory

variable [TimeAPI] {I : Type}

theorem shutter_atTime [Period] {f : ℝ → ℝ} {X : (I : Type) → COp I I}
    (h : Shutter f X) {x : CField I} (hx : Fits 1 x) (t : ℝ) :
    atTime (X I x) t = f t • atTime x t := by
  rw [h.eq_scalar, atTime_scalarOp_time (a := fun s => f s), Complex.coe_smul]
  · exact h.periodic.comp Complex.ofReal
  · exact Complex.ofRealCLM.differentiable.comp (h.smooth.differentiable (by simp))
  · exact sliceable_of_fits (w := 1) (by rwa [spread_one])

private theorem big_time [Period] [Countable I] {x : CField I} (h : Fits 1 x) :
    ∃ t, wnorm 1 x ^ 2 ≤ 2 * Period.len * wnorm 1 (atTime x t) ^ 2 := by
  have l := Period.len_pos
  have vol : timeVol.real Set.univ = Period.len := by simp [timeVol, Measure.real, l.le]
  by_contra! no
  have pos : 0 < wnorm 1 x ^ 2 := lt_of_le_of_lt (by positivity) (no 0)
  have le := integral_mono ((tl2_atTime_one h).integrable.const_mul (2 * Period.len))
    (integrable_const (wnorm 1 x ^ 2)) (fun t => (no t).le)
  rw [integral_const_mul, integral_const, vol, smul_eq_mul,
    ← wnorm_sq_eq_atTime_one h] at le
  linarith only [le, mul_pos l pos]

variable [Request] [Design] [Scene] [Sparse] {x : Hy (CField I)}

theorem moot_of_energy [Countable I] (h : Ev (Fits 1 x))
    (en : ∀ t : Hy ℝ, wnorm 1 (atTime x t) ≺[coarse] 1) : Moot x := by
  obtain ⟨t,ht⟩ := ev_exists.mp (h.mono fun g => big_time g)
  refine RBall.iff.mpr ⟨h, ?_⟩
  simp only [len_eq] at ht
  price [M_faint,Yperiod_bounds,ht,en t]

private def restrictC (q : ℝ) (x : CField I) : CField I :=
  fun j => if q < slam j.1.2 then x j else 0

private def restrictS (q : ℝ) (x : SField I) : SField I :=
  fun j => if q < slam j.1 then x j else 0

private theorem restrict_le {x : SField I} {r : ℝ} (hx : Ball 1 x r) (q : ℝ) :
    Ball 1 (restrictS q x) r := by
  apply hx.dom
  intro
  unfold restrictS
  split
  · exact le_rfl
  · simp

variable [GalaxyAPI]
private theorem sample [Moment] (i : Pane) (q : ℝ) {x : CField I}
    (hx : Fits 1 x) (t : ℝ) :
    atTime (restrictC q (Wide i x)) t =
      WideFn i t • restrictS q (atTime x t) := by
  rw [show WideFn i t • restrictS q (atTime x t) =
      restrictS q (WideFn i t • atTime x t) by
    funext j
    simp only [Pi.smul_apply, restrictS]
    split <;> simp, ← shutter_atTime (Wide_narrow i).toShutter hx]
  funext j
  simp only [restrictC, restrictS, atTime_apply, fiber_apply]
  by_cases h : q < slam j.1
  · rw [ite_eq_left h]
    simp [h]
  · rw [ite_eq_right h]
    simp only [ite_eq_right h]
    exact congrFun (map_zero ttoFn) t

variable [BrightSky] [Fintype I] {i : HPane}

private theorem localize (hx : Ev (Fits 1 x))
    (energy : ∀ t : Hy ℝ, OBall coarse 1 (atTime x t) 1)
    (q : Hy ℝ)
    (tiny : ∀ t : Hy ℝ, Ev (arc t (mark i) ≤ 2 * d⁻¹) →
      wnorm 1 (restrictS q (atTime x t)) ≺[coarse] 1) :
    Moot (restrictC q (Wide i x)) := by
  apply moot_of_energy
  · refine hx.mono fun h => ?_
    apply Ball.fits
    refine ((Wide_narrow i).toShutter.mbd.ap (ball_iff.mpr ⟨h, le_rfl⟩)).dom fun j => ?_
    unfold restrictC
    split
    · exact le_rfl
    · simp
  intro t
  have ha : Ev (Fits 1 (restrictS q (atTime x t)) ∧
      wnorm 1 (restrictS q (atTime x t)) ≤ wnorm 1 (atTime x t)) :=
    (energy t).fits.mono fun h => ball_iff.mp (restrict_le (ball_iff.mpr ⟨h, le_rfl⟩) q)
  have hh : Ev (0 ≤ wnorm 1 (restrictS q (atTime x t)) ∧
      0 ≤ wnorm 1 (atTime (restrictC q (Wide i x)) t) ∧
      wnorm 1 (atTime (restrictC q (Wide i x)) t) ≤
      |WideFn i t| * wnorm 1 (restrictS q (atTime x t))) := by
    filter_upwards [hx, ha] with u h hg
    refine ⟨wnorm_nonneg .., wnorm_nonneg .., ?_⟩
    rw [sample _ _ h]
    exact (ball_iff.mp ((ball_iff.mpr ⟨hg.1, le_rfl⟩).rsmul _)).2
  by_cases near : Ev (arc t (mark i) ≤ 2 * d⁻¹)
  · have hb : Ev (|WideFn i t| ≤ 1) := .of_forall ((Wide_narrow i).bound t)
    aprice [hb, tiny t near, hh]
  · have hn : Ev (2 * d⁻¹ ≤ arc t (mark i)) :=
      (ev_not.mpr near).mono fun h => le_of_not_ge h
    have ww := WideFn_tail 0 hn
    simp only [iteratedDeriv_zero] at ww
    aprice [(energy t).norm, ha.mono (fun h => h.2), hh, ww]

theorem moot_wide (hx : Ev (Fits 1 x))
    (energy : ∀ t : Hy ℝ, OBall coarse 1 (atTime x t) 1)
    (tiny : ∀ t : Hy ℝ, Ev (arc t (mark i) ≤ 2 * d⁻¹) →
      wnorm 1 (atTime x t) ≺[coarse] 1) :
    Moot (Wide i x) := by
  have hh := localize (i := i) hx energy 0
  have hc (y : CField I) : restrictC 0 y = y := by funext; simp [restrictC, slam_pos]
  have hs (y : SField I) : restrictS 0 y = y := by funext; simp [restrictS, slam_pos]
  simp only [hs,hc] at hh
  exact hh tiny

variable [Pace] [Timing] [Span] [GoodSpan] [JointAPI]

/-- Time-frequency ceiling on a window, from the spatial energy tail. -/
theorem confined_wide {x : Hy Wave} (hx : Ev (Fits 1 x))
    (energy : ∀ t : Hy ℝ, OBall coarse 1 (atTime x t) 1)
    (high : ∀ t : Hy ℝ, wnorm 1 (Lamp.tail t (atTime x t)) ≺[coarse] 1)
    (cone : Ev (InCone 0.03 (Wide i x))) :
    Confined lam (P (mark i) * N ^ (-0.75 * b)) (Wide i x) := by
  let q : Hy ℝ := P (mark i) * N ^ (-0.76 * b)
  have tiny (t : Hy ℝ) (ht : Ev (arc t (mark i) ≤ 2 * d⁻¹)) :
      wnorm 1 (restrictS q (atTime x t)) ≺[coarse] 1 := by
    have dr := Timing.drift t (mark i) (show Ev (arc t (mark i) ≤ _) by price [ht])
    have lo : Ev (Lamp.ceiling t ≤ q) := by
      unfold Lamp.ceiling q
      price [dr.mono (fun h => h.1)]
    have bd : Ev (0 ≤ wnorm 1 (restrictS q (atTime x t)) ∧
        wnorm 1 (restrictS q (atTime x t)) ≤ wnorm 1 (Lamp.tail t (atTime x t))) := by
      filter_upwards [lo, (energy t).fits] with u l f
      have tf : Fits 1 (Lamp.tail t (atTime x t)) :=
        (restrict_le (ball_iff.mpr ⟨f, le_rfl⟩) _).fits
      apply And.intro (wnorm_nonneg ..)
      suffices h : Ball 1 (restrictS q (atTime x t)) (wnorm 1 (Lamp.tail t (atTime x t))) from
        (ball_iff.mp h).2
      apply (ball_iff.mpr ⟨tf, le_rfl⟩).dom
      intro j
      unfold restrictS Lamp.tail
      split
      · rw [ite_eq_left (l.trans_lt ‹_›)]
      · simp
    aprice [bd, high t]
  have hy : Confined (fun j => slam j.2) q (Wide i x) := localize hx energy q tiny
  have lo : Ev (7 * q ≤ P (mark i) * N ^ (-0.75 * b)) := by unfold q; price []
  apply hy.dom
  filter_upwards [lo, cone] with u l c j hj ne
  exact ⟨by linarith only [l, hj, (c.support_lam (by norm_num) ne).2], le_rfl⟩

end

/-!
## Leading wave at the coarse bootstrap

Produce the approximation and give the basic estimates used for
both splitting and restoration. This uses only the `Loaded`
assumption. Compare ADS `yearly`;
here we first collect the consequences other than dispersion/density,
including for medium waves.

Recall that `frontA` here already includes a taper and projection. Also
our normalization separates a factor `m` (when we speak of a beam).
The wave can become large compared with the *soft* waves, in particular
because the path control constants depend on the price of the potential.
But where we need the critical estimates, they are still small compared
with the inverse gain.
-/

section
open Ultra RM Years Micro Action Null
open scoped FastInstances FastInstances.Normed
open scoped Years.TimePrice Rates

open Force

section

variable [Request] [Design]

theorem loop_zero [Moment] : Lamp.loop 0 = 0 := map_zero byTime

variable [Scene] [BaseAPI] {I : Type} [Fintype I] {x : Hy (CField I)} {R : Hy ℝ}

theorem fin_supp (fin : Ev (∀ j, R < lam j.1 → x j = 0)) : Ev (FinSupp x) :=
  fin.mono fun h => (finite_full_le R).subset (fun j hj => le_of_not_gt (fun lt => hj (h j lt)))

theorem motif_fin [ConAPI] [RoughAPI] (fin : Ev (∀ j, R < lam j.1 → x j = 0))
    (hR : R ≲[coarse] 1) (hx : OBall coarse 1 x 1) (n : ℕ) : Motif n x := by
  have hf : Full x := fun _ => (fin_supp fin).mono fun h => h.fits _
  refine .of_full hf.conorm ?_
  refine hx.dom fun j => ?_
  simp only [full_apply,Wt.one_apply]
  have pos : Ev (0 < lam j.1) := .of_forall (lam_pos _)
  by_cases le : Ev (lam j.1 ≤ R)
  · aprice [le,hR,pos]
  · have ne : Ev (‖x j‖ = 0) :=
      (fin.and (ev_not.mpr le)).mono fun h => norm_eq_zero.mpr (h.1 j (not_le.mp h.2))
    aprice [ne]

end

variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing] [Dial] [Fleet]
  [JointAPI] [BaseAPI] [TimeAPI] [GalaxyAPI] [RoughAPI] [ConAPI] [SplitAPI]
  [BrightSky]
  [Vessel] [Bench] [Cargo] [Tow] [Kit] [GraphAPI]
  [RawKit] [Stage] [Strip.Seed] [Tie] [RakeData]
  [Press] [Potentials] [Lamp] [Cups] [Soft.Aux] [Program] [Aurora] [WGeo.Yard]
  [Worthy] [Lit] [Ready] [ProgramOK] [PotentialOK]
  [FloorAPI] [FlameAPI] [LampSimple] [Dawn]

variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded]

theorem pair_geometry : Ev (Aligned 0.01 pairX) :=
  FloorAPI.manifest.aligned

theorem pair_motif : Motif 8 pairX :=
  FloorAPI.manifest.motifX.lower (by price [])

theorem pair_acceptable : Acceptable pairX :=
  acceptable pair_motif (pair_geometry.mono fun h => h.cone.mono (by norm_num))
    (pair_geometry.mono fun h => h.tt)

theorem pair_cap (i : HPane) :
    Sized i (Wide i pairX) (amp (mark i) * N ^ Years.eta) :=
  sized_wide i (by norm_num) pair_motif
    (pair_geometry.mono fun h => h.cone) (pair_geometry.mono fun h => h.tt)
    (FloorAPI.manifest.cap i)

theorem pair_wide (i : HPane) :
    Sized i (Wide i pairX) (allowance (mark i)) :=
  (pair_cap i).mono (by price [])

private theorem native_pair (i : HPane) :
    Native i (Wide i pairX) (N ^ (2 * Years.eta) / P (mark i)) := by
  exact ((pair_cap i).mono (by price [Timing.daylight (mark i)])).native
    (by price []) (by price [P_coarse (mark i)])

/-- The potential used to build the leading wave. -/
def phase [UIdx] : Veil := potential incoming pairX

theorem pilot :
    Veil.Basic phase ∧ Veil.Placed phase ∧
    Veil.LightOn phase (WGeo.Ray.flow WGeo.Yard.dome) (N ^ (10 * Years.eta)) := by
  obtain ⟨h,p,l⟩ := PotentialOK.pilot Worthy.good pair_acceptable (by price []) native_pair
  refine ⟨h,p,?_⟩
  intro u hu s t q hq f hf hs
  apply (l u hu s t q hq f hf hs).trans
  change _ ≲[faint] _
  price []

theorem phase_scalar : Veil.Scalar phase :=
  PotentialOK.scalar Worthy.good.motif Lit.holds.real pair_acceptable
    (pair_geometry.mono fun h => h.real)

theorem phase_mirror : Ev (reflectWave .wall ⊚ phase.op = phase.op ⊚ reflectWave .wall) :=
  PotentialOK.mirror.mono fun h => h incoming pairX

theorem drive_zero (short : Ev (tT ≠ fullT)) (k) : Ev (drive k = 0) := by
  filter_upwards [short, GoodShot.course, Ready.zero] with u hu course zero
  have low : control.1 ≤ 1 / 2 :=
    le_of_not_ge fun h => hu (course.2.trans (duration_full h))
  simp only [drive, zero control course.1 low, Pi.zero_apply]

theorem beam_zero (short : Ev (tT ≠ fullT)) (k) : Ev (beam k = 0) :=
  ((drive_zero short k).and LampSimple.good).mono fun h => by rw [beam,h.1,h.2.zero]

/-! ## Beam estimates -/

private theorem small_zero (k : Bool) {x : Hy Wave} (hx : Ev (x = 0)) :
    Lamp.SmallDual k x := by
  have he : Ev (0 ≤ Lamp.error k) := by unfold Lamp.error; price []
  filter_upwards [hx, he] with u hu err
  rw [hu,Xdual,XdualR_zero]
  exact ⟨.zero,err⟩

private theorem flame_zero {q : Hy ℝ} (short : Ev (tT ≠ fullT)) (k) :
    Lamp.Flame k phase (drive k) q := by
  have e : Ev (Lamp.output k phase (drive k) = 0) := beam_zero short k
  have en (t : Hy ℝ) : Ev (wnorm 1 (atTime (Lamp.output k phase (drive k)) t) = 0) :=
    e.mono fun h => by simp [h]
  refine ⟨?_, fun t => by aprice [en t], ?_, fun t _ => by aprice [en t], ?_, ?_, ?_⟩
  · refine e.mono fun h => ?_
    rw [h]
    exact ⟨.zero, by simp, by simp, .zero, by simp⟩
  · have h : Ev (X opPath (Lamp.output k phase (drive k)) = 0) :=
      e.mono fun h => by rw [h,X,Xr_zero]
    aprice [h]
  · intro t
    have h : Ev (wnorm 1 (Lamp.tail t (atTime (Lamp.output k phase (drive k)) t)) = 0) := by
      refine e.mono fun h => ?_
      rw [h,map_zero,Pi.zero_apply, show Lamp.tail t 0 = 0 by funext; simp [Lamp.tail]]
      simp
    aprice [h]
  · refine ⟨0, .of_forall ⟨fun _ => continuous_const, by simp, by simp⟩, ?_, small_zero k ?_⟩
    · simp [Lamp.timeSize]
      exact .zero
    · exact (e.and (drive_zero short k)).mono fun h => by rw [h.1,h.2]; simp [loop_zero]
  · refine ⟨0, .of_forall Fits.zero, ?_, small_zero k (e.mono fun h => by simp [h])⟩
    simp only [wnorm_zero]
    exact .zero

theorem fire {q : Hy ℝ} (full : Ev (tT = fullT))
    (range : Ev (1 ≤ q ∧ q ≤ N ^ (10000 * Years.eta)))
    (light : Veil.LightOn phase (WGeo.Ray.flow WGeo.Yard.dome) q) (k) :
    Lamp.Fire k phase (drive k) q :=
  ⟨full,ProgramOK.fuel k,range,pilot.1,phase_scalar,pilot.2.1,light,phase_mirror⟩

theorem flame_at {q : Hy ℝ}
    (range : Ev (1 ≤ q ∧ q ≤ N ^ (10000 * Years.eta)))
    (light : Veil.LightOn phase (WGeo.Ray.flow WGeo.Yard.dome) q) (k) :
    Lamp.Flame k phase (drive k) q := by
  by_cases full : Ev (tT = fullT)
  · exact FlameAPI.flame (fire full range light k)
  · exact flame_zero (ev_not.mpr full) k

theorem flame (k) : Lamp.Flame k phase (drive k) (N ^ (10 * Years.eta)) :=
  flame_at (by price []) pilot.2.2 k

theorem beam_cond (k) : Ev (Lamp.Condition k (beam k)) :=
  (flame k).condition

theorem beam_finite (k) : Ev (∀ j, m⁻¹ ^ 2 < lam j.1 → beam k j = 0) :=
  LampSimple.good.mono fun h => h.finite _ _ _

theorem beam_medium : X opPath (beam false) ≲[faint] 1 := by
  exact (flame false).path

theorem beam_path (k) : X opPath (beam k) ≲[faint] N ^ (40 * Years.eta) := by
  apply (flame k).path.trans
  change _ ≲[faint] _
  cases k <;> simp <;> price []

theorem beam_fin (k) : Ev (FinSupp (beam k)) :=
  fin_supp (beam_finite k)

theorem beam_motif (k) : Motif 8 (beam k) := by
  apply motif_fin (beam_finite k) (by price [])
  have h : Ev (Ball 1 (beam k) (X opPath (beam k))) :=
    (beam_fin k).mono fun f => ball_iff.mpr ⟨f.fits _,wnorm_le_Xr _ _ (f.fits _)⟩
  exact (RBall.of_ball h).trans (by price [beam_path k])

theorem beam_energy (k) (t : Hy ℝ) :
    OBall coarse 1 (atTime (beam k) t) 1 := by
  have en : wnorm 1 (atTime (beam k) t) ≲[faint] 1 := (flame k).energy t
  exact RBall.iff.mpr ⟨(beam_fin k).mono fun f => fits_atTime_one (f.fits _) t, by price [en]⟩

theorem beam_confined (k) (i : HPane) :
    Confined lam (P (mark i) * N ^ (-0.75 * b)) (Wide i (beam k)) :=
  confined_wide ((beam_motif k).ball.fits) (beam_energy k) (flame k).high
    ((beam_cond k).mono fun h => (h.cone.map_Wide _).mono (by norm_num))

variable [SplitDeepAPI] [AlignedAPI]

theorem beam_geom (k) : Ev (Aligned 0.02 (waveIn (beam k))) :=
  (beam_cond k).mono fun h => aligned_waveIn h.cone h.tt h.mirror h.real

theorem beam_wide_bound (i : HPane) (k) {r : Hy ℝ}
    (h : X opPath (beam k) ≲[faint] r) :
    Sized i (waveIn (Wide i (beam k))) r := by
  have ha := acceptable (waveIn_pass.motif (beam_motif k))
    ((beam_geom k).mono fun g => g.cone.mono (by norm_num))
    ((beam_geom k).mono fun g => g.tt)
  simp only [← Wide_waveIn]
  apply sized_wide i (by norm_num) ha.motif ((beam_geom k).mono fun g => g.cone) ha.tt
  have bnd := DNorm_Wide ha.drawable i
  simp only [DNorm_waveIn] at bnd
  aprice [h,bnd]

theorem beam_wide (i : HPane) (k) :
    Sized i (waveIn (Wide i (beam k))) (N ^ (40 * Years.eta)) :=
  beam_wide_bound i k (beam_path k)

theorem front_motif : Motif 8 frontA := by
  have := ((beam_motif false).add (beam_motif true)).rsmul (show m ≲[coarse] 1 by price [])
  simpa only [mul_one] using this.congr (front_eq.mono fun h => h.symm)

theorem front_geom : Ev (Aligned 0.02 (waveIn frontA)) := by
  filter_upwards [front_eq, beam_geom false, beam_geom true] with u e x y
  rw [e, LinearMap.map_smul_of_tower, map_add]
  exact (x.add y).smul _

/-- The dispersed candidate in a window. -/
def spark [UIdx] (i : Pane) : RunField :=
  waveIn (Wide i frontA)

theorem spark_eq (i : HPane) :
    Ev (spark i = m • (waveIn (Wide i (beam false)) + waveIn (Wide i (beam true)))) := by
  refine front_eq.mono fun e => ?_
  simp only [spark,e,LinearMap.map_smul_of_tower,map_add]

theorem spark_size (i : HPane) :
    Sized i (spark i) (m * N ^ (40 * Years.eta)) :=
  (((beam_wide i false).add (beam_wide i true)).rsmul (by price [])).congr
    ((spark_eq i).mono fun e => e.symm)

theorem spark_wide (i : HPane) : Sized i (spark i) (allowance (mark i)) :=
  (spark_size i).mono (by price [amp_low (mark i)])

theorem spark_confined (i : HPane) :
    Confined lam (P (mark i) * N ^ (-0.75 * b)) (spark i) :=
  (((beam_confined false i).left.add (beam_confined true i).left).rsmul (by price [])).congr
    ((spark_eq i).mono fun e => e.symm)

theorem spark_thin (i : HPane) : Thin i (spark i) :=
  .of_freq (by price []) (by price []) (spark_confined i)

/-! ## Properties of the residual -/

theorem y_geom : Ev (Aligned 0.02 pairY) :=
  (pair_geometry.and front_geom).mono fun h => (h.1.mono (by norm_num)).sub h.2

theorem y_motif : Motif 8 pairY :=
  pair_motif.sub (waveIn_pass.motif front_motif)

theorem y_acceptable : Acceptable pairY :=
  acceptable y_motif (y_geom.mono fun h => h.cone.mono (by norm_num))
    (y_geom.mono fun h => h.tt)

theorem wide_y [UIdx] (i : Pane) :
    Wide i pairY = Wide i pairX - spark i := by
  rw [pairY_def, map_sub, Wide_waveIn, spark]

theorem y_size (i : HPane) :
    Sized i (Wide i pairY) (allowance (mark i)) := by
  simp only [wide_y]
  exact (pair_wide i).sub (spark_wide i)

/-! ## Outside the active region -/

theorem noon_room : Ev (4 * Lamp.noon ≤ fullT) := by
  have h : Ev (N ^ (4 * chi) ≤ m ^ (gam - 1)) := by price []
  have s : Ev (0 < sigma) := by price [Timing.rates]
  filter_upwards [h,s] with u le pos
  have e := Real.log_le_log (Real.rpow_pos_of_pos N_pos _) le
  rw [Real.log_rpow N_pos, Real.log_rpow m_pos] at e
  rw [Lamp.noon, fullT, ← mul_div_assoc, div_le_div_iff_of_pos_right pos]
  linarith only [e]

private theorem backward [UIdx] {t : ℝ} {i : Pane}
    (room : Room) (full : tT = fullT) (short : 4 * Lamp.noon ≤ fullT)
    (one : 1 ≤ L)
    (ht : fold t ∈ Set.Icc (-0.1) (2.1 * Lamp.noon))
    (near : arc t (mark i) ≤ L) :
    mark i ∈ Set.Icc (-1.5 * L) (tT + 2.5 * L) := by
  rw [arc_comm,arc] at near
  let s := fold t + fold (mark i - t)
  have hs : s ∈ Set.Icc (-1.5 * L) (tT + 2.5 * L) :=
    ⟨by unfold s; linarith only [one,ht.1,(abs_le.mp near).1],
      by unfold s; linarith only [one,ht.2,(abs_le.mp near).2,room.1,full,short]⟩
  have eq : fold s = mark i := by
    unfold s
    rw [fold_add_fold, fold_fold_add, add_sub_cancel, fold_mark]
  have fix : fold s = s :=
    room.fold_eq ⟨by linarith only [one,hs.1], by linarith only [one,hs.2]⟩
  rwa [← eq, fix]

theorem beam_inactive {i : HPane}
    (out : Ev (mark i ∉ Set.Icc (-1.5 * L) (tT + 2.5 * L))) (k) :
    Moot (Wide i (beam k)) := by
  by_cases full : Ev (tT = fullT)
  · apply moot_wide (beam_motif k).ball.fits (beam_energy k)
    intro t near
    apply (flame k).early
    have h : Ev (arc t (mark i) ≤ L ∧ 1 ≤ L) := by unfold L; price [near]
    filter_upwards [Timing.room, noon_room, out, h, full] with u r n no h f
    exact fun ht => no (backward r f n h.2 ht h.1)
  · exact RBall.zero.congr
      ((beam_zero (ev_not.mpr full) k).mono fun e => by rw [e,map_zero])

theorem y_inactive {i : HPane}
    (out : Ev (mark i ∉ Set.Icc (-1.5 * L) (tT + 2.5 * L))) :
    Moot (Wide i pairY) := by
  have h (k) : Moot (waveIn (Wide i (beam k))) := by
    simpa only [mul_one] using waveIn_pass.omb.ap_right (beam_inactive out k)
  have hs : Moot (spark i) := by
    simpa only [mul_one] using (((h false).add (h true)).rsmul
      (show m ≲[coarse] 1 by price [])).congr ((spark_eq i).mono fun e => e.symm)
  simp only [wide_y]
  exact (FloorAPI.manifest.inactive i out).sub hs

end

/-!
## Splitting the field into soft, dispersed and tail

This is used in two ways. At windows where we have the bootstrapped
bandwidth (and start with the coarse bootstrap), we can always make
a trivial splitting of the local field, see `Candidate.simple`.
At hot windows, with the bootstrap on the quality of the
approximation, we exploit the leading wave to make the tail small.
This also works with less accurate approximations to the local field,
as requested in `Epoch.Channel` (during the leakage argument).
-/

section
open Ultra RM Years Micro Action Null
open scoped FastInstances FastInstances.Normed
open scoped Years.TimePrice Rates

open Force

attribute [scoped price_def] hard medium

section
variable [Request] [Design] [Scene] [Pace]

/-- Admission conditions for the local splittings. -/
structure Candidate [Kit] [Span] (i : HPane) (z : Hy RunField) : Prop
    extends Sized i z (allowance (mark i)) where
  mirror : Reflected z
  bw : ∃ p : Hy ℝ, Ev (0 < p) ∧ (p ≺[faint] P (mark i)) ∧ Leak.Bw (N ^ 20) p z

variable [Sparse] [Timing] [Span] [GoodSpan] [Kit] [RoughAPI] [GalaxyAPI] [Leak.BandAPI]
  {i : HPane} {z : Hy RunField}

theorem Candidate.thin (h : Candidate i z) : Thin i z := by
  obtain ⟨p,p1,p2,p3⟩ := h.bw
  exact .of_bw p3 p1 p2

theorem mod_unit {L₁ : Hy ℝ}
    (h : Sized i z L₁) (poly : 1 ≲[coarse] L₁) (ht : Thin i z) :
    Tested i (L₁⁻¹ • z) :=
  (h.unit poly).tested (ht.rsmul (by aprice [poly]))

theorem Candidate.tested (h : Candidate i z) :
    Tested i ((allowance (mark i))⁻¹ • z) :=
  mod_unit h.toSized (by price [allowance_coarse (mark i)]) h.thin

theorem Candidate.reflected (h : Candidate i z) :
    Reflected ((allowance (mark i))⁻¹ • z) :=
  h.mirror.mono fun h => by rw [LinearMap.map_smul_of_tower,h]

theorem Candidate.width (h : Candidate i z) :
    ∃ p : Hy ℝ, Ev (0 < p) ∧ (p ≺[faint] P (mark i)) ∧
      Leak.Bw (N ^ 20) p ((allowance (mark i))⁻¹ • z) := by
  obtain ⟨p,hp,lo,bw⟩ := h.bw
  refine ⟨p,hp,lo,?_⟩
  have hh : ‖(((allowance (mark i))⁻¹ : ℝ) : ℂ)‖ ≲[coarse] 1 := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    price [allowance_coarse (mark i)]
  simpa only [Complex.coe_smul] using bw.smul hh

variable [RakeData]

theorem Candidate.simple (h : Candidate i z) :
    Stellar i ((allowance (mark i))⁻¹ • z) 1 :=
  .of_tested h.tested h.reflected h.width

theorem Candidate.stellar (h : Candidate i z)
    {β : Hy ℝ} (bp : Ev (0 < β)) (blo : 1 ≲[coarse] β) (bhi : β ≲[faint] 1)
    {sf dp : Hy RunField}
    (soft : Sized i sf (allowance (mark i)))
    (disp : Sized i dp (allowance (mark i)))
    (fuel : Dispersed i (wavePart ((allowance (mark i))⁻¹ • dp)))
    (zero : Ev (ellPart dp = 0))
    (low : Confined lam (N ^ (2 * zed)) sf)
    (freq : Thin i dp)
    (tail : Sized i (z - sf - dp) (β * allowance (mark i))) :
    Stellar i ((allowance (mark i))⁻¹ • z) β where
  toTested := h.tested
  mirror := h.reflected
  width := h.width
  beta_nonneg := bp.mono fun h => h.le
  beta_le := bhi
  split := by
    have al := allowance_coarse (mark i)
    have f1 : Thin i sf :=
      .of_freq (by price []) (by price [Timing.P_lower (mark i)]) low
    exact ⟨_,_,_,
      mod_unit soft (by aprice [al]) f1,
      mod_unit disp (by aprice [al]) freq,
      mod_unit tail (by aprice [blo,al]) ((h.thin.sub f1).sub freq),
      low.rsmul (by aprice [al]), fuel,
      zero.mono (fun h => by rw [LinearMap.map_smul_of_tower,h,smul_zero]),
      bp.mono fun b => by
        rw [smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ b.ne', one_mul,
            smul_sub, smul_sub]
        abel⟩

end

variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing] [Dial] [Fleet]
  [JointAPI] [BaseAPI] [TimeAPI] [GalaxyAPI] [RoughAPI] [ConAPI] [SplitAPI]
  [BrightSky]
  [Vessel] [Bench] [Cargo] [Tow] [Kit] [GraphAPI]
  [RawKit] [Stage] [Strip.Seed] [Tie] [RakeData]
  [Press] [Potentials] [Lamp] [Cups] [Soft.Aux] [Program] [Aurora] [WGeo.Yard]
  [Worthy] [Lit] [Ready] [ProgramOK] [PotentialOK]
  [FloorAPI] [FlameAPI] [LampSimple] [Dawn]

variable [AlignedAPI] [SplitDeepAPI] [BenchOK] [Leak.BandAPI] [SpectralAPI] [FlashGate]

/-- Dispersion of the normalized spark, at hot windows. -/
class Shine : Prop where
  disp [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] {i : HPane} (hi : Hot i) :
    Dispersed i (wavePart ((allowance (mark i))⁻¹ • spark i))

section

variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] {i : HPane}

theorem medium_small (hi : Hot i) :
    Sized i (hicut medium (Wide i pairY)) (N ^ (-eps) * amp (mark i)) := by
  apply ((y_size i).high (by price [])).refine
  have h : Ev (W (mark i) * DNorm (hicut medium (Wide i pairY)) ≤ N ^ (-eps)) :=
    BenchOK.boundMedium.mono fun h => h i
  price [h,hi.main]

variable [Shine]

/-- Hot approximation, with only a norm estimate for the error. -/
theorem hot_approx (hi : Hot i)
    {β : Hy ℝ} (bp : Ev (0 ≤ β)) (blo : N ^ (-eps) ≲[faint] β) (bhi : β ≲[faint] 1)
    {z : Hy RunField} (h : Candidate i z)
    (err : W (mark i) * DNorm (z - Wide i pairX) ≲[faint] β) :
    Stellar i ((allowance (mark i))⁻¹ • z) β := by
  have sf := (y_size i).sub ((y_size i).high (show Ev (1 ≤ medium) by price []))
  apply h.stellar (by price [bp,blo]) (by price [bp,blo]) bhi sf (spark_wide i)
    (Shine.disp hi) (.of_forall (ell_waveIn _)) _ (spark_thin i)
  · have s : Sized i (z - Wide i pairX) (β * allowance (mark i)) :=
      (h.toSized.sub (pair_wide i)).refine (by price [err,hi.main])
    apply (s.add ((medium_small hi).mono (by price [blo]))).congr
    exact .of_forall (by intro; rw [wide_y]; abel)
  · exact (low_band (by price []) _).mono (by price [])

end

theorem makeChannel [Shine] : Channel where
  star := by
    intro _ _ _ _ _ _ i hi β bp blo bhi z around bw mirror cone tt err
    apply hot_approx hi bp blo bhi _ err
    have hz : Acceptable z := by
      obtain ⟨p,_,_,hw⟩ := bw
      exact acceptable (hw.motif 8) cone tt
    have pair := pair_wide i
    have h : Sized i (z - Wide i pairX) (allowance (mark i)) :=
      ⟨acceptable_sub hz pair.toAcceptable, around.sub pair.around,
        by price [err,hi.main,bhi]⟩
    exact ⟨(h.add pair).congr (.of_forall (sub_add_cancel ..)),mirror,bw⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Epoch.makeChannel

/-! ## Local representatives and critical error -/

section
variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot]

/-- The bootstrap assumption on the quality of the approximation
is only used at hot windows. This lets us handle the starting edge
simultaneously (where there is no such assumption). -/
class Morning : Prop where
  warm {i : HPane} : Hot i → Sharp

theorem morning_sharp [Sharp] : Morning := ⟨fun _ => inferInstance⟩

theorem morning_start [AtStart] : Morning where
  warm {i} h := by
    have short : Ev (tT = 10 * L) := by
      filter_upwards [GoodShot.course, AtStart.ev] with u g e
      rw [g.2, ← Prod.eta control, e, duration_start]
    have lo : Ev (P (mark i) ≤ 2 * N ^ b * m ^ (-gam)) :=
      (Timing.short.and short).mono fun g => (g.1 g.2 _).2.2
    exact False.elim (by price [lo,h.high])

variable [Loaded] [Morning] {i : HPane} {z : Hy RunField}

theorem candidate (h : Representative i z) : Candidate i z where
  toAcceptable :=
    acceptable (h.bw.motif 8) (h.aligned.mono fun h => h.cone.mono (by norm_num))
      (h.aligned.mono fun h => h.tt)
  around := h.around
  bound := by price [h.cap]
  mirror := h.aligned.mono fun h => h.mirror
  bw := by
    refine ⟨Leak.bootP (mark i), .of_forall (Leak.bootP_pos _), ?_, ?_⟩
    · unfold Leak.bootP
      price []
    apply h.bw.widen ⟨by price [], by price [], h.bw.axes.p_lo,h.bw.axes.p_hi⟩ _ .rfl
    have u := Timing.mu_upper (mark i)
    unfold mu at u
    unfold Leak.bootL
    price [u,Timing.rates]

private theorem star_hot [Channel] (h : Representative i z) (hi : Hot i) :
    Stellar i ((allowance (mark i))⁻¹ • z) (N ^ (-eps)) := by
  have := Morning.warm hi
  have can := candidate h
  apply Channel.star hi (by price []) .rfl (by price [])
    can.around can.bw can.mirror can.cone can.tt
  price [W_high (mark i),h.err]

variable [Channel] [Critical]

private theorem target {β : Hy ℝ} (hz : Stellar i ((allowance (mark i))⁻¹ • z) β) :
    Target i incoming z (allowance (mark i)) β :=
  ⟨Worthy.good, .of_forall (allowance_pos _), allowance_coarse _,
    by price [amp_low (mark i)], hz⟩

/-- Using the action error on the representative saves almost two
powers of the accuracy scale, **including for the hot windows**.
Cold windows can be handled without using dispersion.
-/
theorem residual_small {t : Hy RunField} (h : Representative i z) (ht : Tested i t) :
    W (mark i) * ‖residual incoming z t‖ ≲[faint] N ^ (-1.95 * eps) := by
  have can := candidate h
  have w := Timing.W_amp (mark i)
  let C : Hy ℝ := Null.price (P (mark i)) (allowance (mark i))
  by_cases hi : Hot i
  · have bnd := Critical.basic (target (star_hot h hi)) ht
    have cp : C ≲[faint] N ^ (1000 * Years.eta) := by
      unfold C Null.price
      price [Timing.daylight (mark i)]
    change _ ≲[faint] _ * C * _ at bnd
    unfold nullGain at bnd
    price [bnd,w,cp]
  · have bnd := Critical.basic (target can.simple) ht
    have cp : C ≲[faint] N ^ (-9 * eps) := by
      unfold C Null.price
      price [cool hi]
    change _ ≲[faint] _ * C * _ at bnd
    unfold nullGain at bnd
    price [bnd,w,cp]

end

theorem makeLight [Channel] : Light where
  simple hz := by
    have := morning_sharp
    exact (candidate hz).simple
  hot hz := by
    have := morning_sharp
    exact star_hot hz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Epoch.makeLight

end

/-!
## Soft-term comparison

In the critical action estimate there is besides the phase one main
nonlinear term (with soft testing slot). Here we see that to sufficient
accuracy it's controlled by the leading wave. Thus under a ray density
model we can use that model instead.

This is also where we use the **hard** part of the bootstrapped
approximation to improve the **medium** part: the soft test gets to
see a smaller tail than the one in the critical action estimate.

Part of ADS Y early wave approximation.
-/

open Ultra RM Years Micro Action Null
open scoped FastInstances FastInstances.Normed
open scoped Years.TimePrice Rates

/-! ## Scalar errors -/

section Errors

variable [Request] [Design] [Scene] [Pace] [Span]

/-- Charge an error in one window. The cost scale is typically a
negative power of `N`. -/
def Paid (i : HPane) (x : Hy ℂ) (r : Hy ℝ) : Prop :=
  W (mark i) * ‖x‖ ≲[faint] r

namespace Paid

variable {i : HPane} {x y z : Hy ℂ} {a b : Hy ℝ}

theorem bound (h : Paid i x a) : W (mark i) * ‖x‖ ≲[faint] a := h

theorem zero : Paid i 0 a := by
  unfold Paid
  simp only [norm_zero, mul_zero]
  exact .zero

theorem mono (h : Paid i x a) (le : a ≲[faint] b) : Paid i x b :=
  h.bound.trans le

theorem congr (h : Paid i x a) (e : Ev (x = y)) : Paid i y a := by
  unfold Paid
  have g : Ev (‖x‖ = ‖y‖) := e.mono fun p => congrArg _ p
  aprice [g,h.bound]

theorem add (hx : Paid i x a) (hy : Paid i y a) : Paid i (x + y) a := by
  unfold Paid
  have g : Ev (‖x+y‖ ≤ ‖x‖ + ‖y‖) := .of_forall (norm_add_le ..)
  aprice [g,hx.bound,hy.bound]

theorem neg (hx : Paid i x a) : Paid i (-x) a := by
  unfold Paid; simp only [norm_neg]; exact hx.bound

theorem sub (hx : Paid i x a) (hy : Paid i y a) : Paid i (x - y) a :=
  (hx.add hy.neg).congr (.of_forall (sub_eq_add_neg ..).symm)

theorem symm (h : Paid i (x - y) a) : Paid i (y - x) a :=
  h.neg.congr (.of_forall (neg_sub ..))

theorem trans (h : Paid i (x - y) a) (g : Paid i (y - z) a) : Paid i (x - z) a :=
  (h.add g).congr (.of_forall (sub_add_sub_cancel ..))

end Paid
end Errors

/-! ## Soft term -/

section Algebra

variable [Request] [Design] [Scene] [Pace] [Kit] [Potentials] [Press]
  [PotentialAlgebra] [Span] [GoodSpan]

variable {x y t sf rest : Hy RunField} {i : HPane} {A B : Hy ℝ}

theorem soft_split (e : Ev (x = y + sf + rest)) (t : Hy RunField) :
    Ev (softTerm x x t - softTerm y y t =
      softTerm sf (x+y) t + softTerm rest (x+y) t) := by
  filter_upwards [PotentialAlgebra.laws,e] with u l eq
  have h : PotentialLaws := l
  rw [← (h.soft_left (x+y) t).map_add sf rest,
    show sf + rest = x - y by rw [eq]; abel,
    (h.soft_left (x+y) t).map_sub x y,
    (h.soft_right x t).map_add x y,
    (h.soft_right y t).map_add x y, h.soft_symm x y t]
  abel

theorem soft_norm_scale (x y t : Hy RunField) (a b : Hy ℝ) :
    Ev (‖softTerm (a • x) (b • y) t‖ = |a| * (|b| * ‖softTerm x y t‖)) := by
  filter_upwards [PotentialAlgebra.laws] with u l
  have h : PotentialLaws := l
  rw [← Complex.coe_smul, (h.soft_left (b • y) t).map_smul (a : ℂ) x,
      ← Complex.coe_smul b y, (h.soft_right x t).map_smul (b : ℂ) y]
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]

variable [PrincipalBounds]

theorem soft_native (hx : Native i x A) (hy : Native i y B) (ht : Player i t) :
    ‖softTerm x y t‖ ≲[faint] P (mark i) * A * B := by
  aprice [PrincipalBounds.soft hx.player hy.player ht, soft_norm_scale x y t A⁻¹ B⁻¹,
    hx.pos, hy.pos]

theorem soft_hidden (hx : Native i x A) (hy : Native i y B) (ht : Player i t)
    (low : Confined lam (P (mark i) * N ^ (-0.1 : ℝ)) (wavePart x)) :
    ‖softTerm x y t‖ ≺[coarse] 1 := by
  have h := PrincipalBounds.confined hx.player hy.player ht (by
    simp only [LinearMap.map_smul_of_tower]
    exact low.rsmul (by aprice [hx.poly]))
  aprice [h, soft_norm_scale x y t A⁻¹ B⁻¹, hx.poly, hy.poly]

theorem soft_blind [BlindAPI] (hx : Native i x A) (hy : Native i y B) (ht : Player i t)
    (blind : NarrowBlind i t) :
    ‖softTerm x y t‖ ≺[coarse] 1 := by
  aprice [BlindAPI.blind hx.player hy.player ht blind,
    soft_norm_scale x y t A⁻¹ B⁻¹, hx.poly, hy.poly]

end Algebra

section

open Force

variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing] [Dial] [Fleet]
  [JointAPI] [BaseAPI] [TimeAPI] [GalaxyAPI] [RoughAPI] [ConAPI] [SplitAPI]
  [BrightSky]
  [Vessel] [Bench] [Cargo] [Tow] [Kit] [GraphAPI]
  [RawKit] [Stage] [Strip.Seed] [Tie] [RakeData]
  [Press] [Potentials] [Lamp] [Cups] [Soft.Aux] [Program] [Aurora] [WGeo.Yard]
  [Worthy] [Lit] [Ready] [ProgramOK] [PotentialOK]
  [FloorAPI] [FlameAPI] [LampSimple] [Dawn]

variable [AlignedAPI] [SplitDeepAPI] [BenchOK] [Leak.BandAPI] [SpectralAPI] [FlashGate]

variable [Shine] [PotentialAlgebra] [PrincipalBounds]
variable [TieSym] [Mosaic] [ImageOK]

variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] [Morning]

variable {i : HPane} {z t : Hy RunField}

theorem Sized.native_allowance (hz : Sized i z (allowance (mark i))) :
    Native i z (allowance (mark i)) :=
  hz.native (by price []) (allowance_coarse _)

def glint [UIdx] (i : Pane) : RunField :=
  waveIn (wavePart (hicut hard (Wide i pairY)))

theorem glint_hot (hi : Hot i) :
    Sized i (glint i) (N ^ (-1.5 * eps) * allowance (mark i)) := by
  have := Morning.warm hi
  have h : Ev (W (mark i) * DNorm (glint i) ≤ N ^ (-1.5 * eps)) :=
    BenchOK.boundHard.mono fun h => by rw [glint, DNorm_waveIn]; exact h i
  apply ((y_size i).high (by price [])).only_wave.refine
  change DNorm (glint i) ≲[faint] _
  price [h,hi.main]

theorem softer_low (hi : Hot i) :
    Confined lam (P (mark i) * N ^ (-0.1 : ℝ)) (wavePart (Wide i pairY - glint i)) := by
  simp only [map_sub, glint, wave_waveIn, sumLeft_hicut]
  exact (low_band (by price []) _).mono (by price [hi.high])

/-- At hot windows, a stronger splitting using the hard part of the
approximation score. The soft wave is only assigned an upper frequency
threshold relative to the critical slots. -/
theorem finer_split (hi : Hot i)
    (hz : Sized i z (allowance (mark i))) (err : DNorm (z - Wide i pairX) ≺[coarse] 1) :
    ∃ sf rest : Hy RunField,
      Ev (z = spark i + sf + rest) ∧
      Sized i sf (allowance (mark i)) ∧
      Sized i rest (N ^ (-1.5 * eps) * allowance (mark i)) ∧
      Confined lam (P (mark i) * N ^ (-0.1 : ℝ)) (wavePart sf) := by
  have g := glint_hot hi
  have a := allowance_coarse (mark i)
  exact ⟨Wide i pairY - glint i, glint i + (z - Wide i pairX),
    .of_forall (by intro; dsimp only; rw [wide_y]; abel),
    (y_size i).sub (g.mono (by price [])),
    g.add ((hz.sub (pair_wide i)).refine (by price [err,a])),
    softer_low hi⟩

theorem soft_hot (hi : Hot i) (hz : Representative i z) (ht : Player i t) :
    Paid i (softTerm z z t - softTerm (spark i) (spark i) t) (N ^ (-1.4 * eps)) := by
  have sz := (candidate hz).toSized
  obtain ⟨sf,rest,e,s,r,low⟩ := finer_split hi sz hz.err
  have both := (sz.add (spark_wide i)).native_allowance
  have p : Paid i (softTerm sf (z + spark i) t) (N ^ (-1.4 * eps)) := by
    unfold Paid
    price [soft_hidden s.native_allowance both ht low, W_high (mark i)]
  apply (p.add _).congr ((soft_split e t).mono fun h => h.symm)
  have bnd := soft_native (r.native (by price []) (by price [allowance_coarse (mark i)])) both ht
  unfold Paid
  price [bnd,Timing.daylight (mark i),Timing.W_amp (mark i)]

/-- A model density for all windows. -/
structure Climate (era : Hy Era) : Prop where
  cheap : Cheap era (WGeo.Ray.flow WGeo.Yard.dome)
  frozen : Ev (tT = fullT) → Plate.Frozen era
  law (i : HPane) : EraLaw i (wavePart (spark i)) era
  short : Ev (tT ≠ fullT) → Ev (era = ([] : Era))

/-- Soft force of a model tested on `t`. -/
def echo [UIdx] (e : Era) (t : RunField) : ℂ :=
  m • Era.integral e (lowKern t)

variable {era : Hy Era}

theorem Climate.soft (he : Climate era) (hz : Representative i z)
    (ht : Player i t) (hn : RM.Near t i) :
    Paid i (softTerm z z t - echo era t) (N ^ (-1.4 * eps)) := by
  have w := Timing.W_amp (mark i)
  by_cases hi : Hot i
  · apply (soft_hot hi hz ht).trans
    have bnd := ImageOK.soft (spark_wide i).native_allowance
      (Shine.disp hi) (he.law i) he.cheap ht hn
    unfold Paid echo
    unfold nullGain at bnd
    price [bnd,w,amp_low (mark i),Timing.daylight (mark i)]
  · have c := cool hi
    apply Paid.sub
    · have sz := (candidate hz).toSized.native_allowance
      unfold Paid
      price [soft_native sz sz ht,c,w]
    · by_cases full : Ev (tT = fullT)
      · unfold Paid echo
        simp only [norm_smul, Real.norm_eq_abs]
        price [Timing.cool_full _ full c, ImageOK.low_era ht he.cheap, he.cheap.cost]
      · exact Paid.zero.congr ((he.short (ev_not.mpr full)).mono fun h => by
          simp [h,echo,Era.integral])

theorem Climate.echo_bound (he : Climate era) (ht : Player i t) :
    Paid i (echo era t) (N ^ (100 * b)) := by
  unfold Paid echo
  simp only [norm_smul, Real.norm_eq_abs]
  price [ImageOK.low_era ht he.cheap, he.cheap.cost, Timing.W_amp (mark i), amp_low (mark i)]

theorem Climate.echo_high (he : Climate era) (ht : Player i t)
    (high : HighBand (N ^ (zed / 50)) t) {r : Hy ℝ} (lo : N ^ (-10 * eps) ≲[faint] r) :
    Paid i (echo era t) r := by
  have sup : Ev (∀ y a, ‖lowKern t y a‖ ≤ N ^ (-zed / 600)) :=
    ev_forall.mpr fun y => ev_forall.mpr fun a => by price [ImageOK.low_medium ht high y a]
  have bnd : Ev (‖Era.integral era (lowKern t)‖ ≤
      Era.cost era * Real.sqrt Yperiod * N ^ (-zed / 600)) :=
    (he.cheap.good.and sup).mono fun h =>
      Era.integral_bound _ h.1 (Real.rpow_nonneg N_pos.le _) h.2
  unfold Paid echo
  simp only [norm_smul, Real.norm_eq_abs]
  price [lo,bnd,Yperiod_bounds,M_faint,he.cheap.cost,Timing.W_amp (mark i),amp_low (mark i)]

theorem traces_low (ht : Player i t) : Ev (Flash.Traces (lowKern t)) :=
  (ImageOK.low_lip ht).mono fun h =>
    Flash.traces_lip _ (Real.rpow_nonneg N_pos.le _) (fun y z a b => (h y z a b).2)

variable [WGeo.YardOptics] [WGeo.Ray.FlowTheory]

theorem Climate.echo_add (he : Climate era) (ht : Player i t) (hz : Player i z) :
    Ev (echo era (t + z) = echo era t + echo era z) := by
  filter_upwards [he.cheap.good,traces_low ht,traces_low hz,WGeo.YardOptics.circ.close.good,
    ImageOK.low_base] with u cheap t1 t2 g l
  unfold echo
  rw [l.2.map_add, Era.integral_add, smul_add]
  · exact fun f hf => (cheap f hf).integrable ((cheap f hf).ray.path_cont g) t1
  · exact fun f hf => (cheap f hf).integrable ((cheap f hf).ray.path_cont g) t2
end

/-! ## Obtaining the density -/

section

variable [Request] [Design] [Scene] [Pace] [Span] [Stage] [RakeData]

private theorem law_zero (i : HPane) : EraLaw i 0 [] := by
  intro s hs G hG small t ht A ha
  simp [Null.density,densityPair,Era.model,Era.measure]
  exact .zero

theorem law_congr {i : HPane} {x y : Hy Wave} {e : Hy Era}
    (h : EraLaw i x e) (eq : Ev (x = y)) :
    EraLaw i y e := by
  intro s hs G hG small t ht A ha
  have same : Ev (‖Null.density s G y y t A - Era.model e i t A‖ =
      ‖Null.density s G x x t A - Era.model e i t A‖) :=
    eq.mono fun e' => by rw [e']
  aprice [same,h s hs G hG small t ht A ha]

end

open Force

variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing] [Dial] [Fleet]
  [JointAPI] [BaseAPI] [TimeAPI] [GalaxyAPI] [RoughAPI] [ConAPI] [SplitAPI]
  [BrightSky]
  [Vessel] [Bench] [Cargo] [Tow] [Kit] [GraphAPI]
  [RawKit] [Stage] [Strip.Seed] [Tie] [RakeData]
  [Press] [Potentials] [Lamp] [Cups] [Soft.Aux] [Program] [Aurora] [WGeo.Yard]
  [Worthy] [Lit] [Ready] [ProgramOK] [PotentialOK]
  [FloorAPI] [FlameAPI] [LampSimple] [Dawn]

variable [AlignedAPI] [SplitDeepAPI] [BenchOK] [Leak.BandAPI] [SpectralAPI] [FlashGate]

variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded]

theorem glow_eq : Ev (frontA = Lamp.glow phase drive) :=
  front_eq.mono fun e => by rw [e,add_comm]; rfl

theorem blaze (full : Ev (tT = fullT)) : Lamp.Blaze phase drive :=
  fun k => fire full (by price []) pilot.2.2 k

theorem spark_zero (short : Ev (tT ≠ fullT)) (i : HPane) :
    Ev (spark i = 0) :=
  (front_zero short).mono fun e => by simp [spark,e]

theorem climate [GlowAPI] : ∃ era : Hy Era, Climate era := by
  by_cases full : Ev (tT = fullT)
  · obtain ⟨e,cheap,frozen,law⟩ := GlowAPI.pattern (blaze full)
      (ProgramOK.pieces.stops.mono fun h => h true)
    exact ⟨e,cheap,fun _ => frozen,
      fun i => law_congr (law i) (glow_eq.mono fun g => by rw [spark,wave_waveIn,g]),
      fun short => (ev_not.mp short full).elim⟩
  · have c : Cheap [] (WGeo.Ray.flow WGeo.Yard.dome) := by
      refine ⟨.of_forall (by simp),?_⟩
      simp only [Era.cost,List.map_nil,List.sum_nil]
      exact .zero
    exact ⟨[],c,fun eq => (full eq).elim,
      fun i => law_congr (law_zero i)
        ((spark_zero (ev_not.mpr full) i).mono fun e => by rw [e,map_zero]),
      fun _ => .of_forall rfl⟩

/-- Pass dispersion of the combined parametrix into the local
approximation, with the normalization in `Shine`. -/
theorem shine_transfer (i : HPane)
    (h : Lamp.Blaze phase drive →
      ∀ c : Hy ℝ, c*m ≲[faint] N ^ (10^6 * Years.eta) →
      Dispersed i (c • Wide i (Lamp.glow phase drive))) :
    Dispersed i (wavePart ((allowance (mark i))⁻¹ • spark i)) := by
  by_cases full : Ev (tT = fullT)
  · have hd := h (blaze full) ((allowance (mark i))⁻¹) (by price [amp_low (mark i)])
    refine hd.congr (glow_eq.mono fun g => ?_)
    rw [LinearMap.map_smul_of_tower,spark,wave_waveIn,g]
  · exact Dispersed.zero.congr
      ((spark_zero (ev_not.mpr full) i).mono fun e => by rw [e,smul_zero,map_zero])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch

module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Tails
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Detector
import OAI.MathematicalPhysics.NewtonianGravity.Four.Law
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Four.Randomness
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open MeasureTheory Filter Set Asymptotics
open scoped Topology

open Detector (Radii Approximates)

/-! ## Statement -/

@[expose] public section

namespace Extremes

variable {N d : ℕ}

section Observables

variable (m : Mass (Fin N))

/-- Diameter. -/
def diam (x : Phase (Fin N) d) : ℝ := diameter x.1

/-- Centered mass radius. -/
def radius (x : Phase (Fin N) d) : ℝ := m.radius (m.central x.1)

/-- Largest speed. -/
def speed (x : Phase (Fin N) d) : ℝ := ‖x.2‖

/-- Largest absolute Cartesian component. -/
def strongest (x : Phase (Fin N) d) : ℝ := ⨆ a, |Coordinate.read a x|

/-- Smallest absolute Cartesian component. -/
def weakest (x : Phase (Fin N) d) : ℝ := ⨅ a, |Coordinate.read a x|

/-- Minimum of the four terminal observables. -/
def joint (x : Phase (Fin N) d) : ℝ :=
  min (min (diam x) (radius m x)) (min (speed x) (strongest x))

def IsStatistic (f : Phase (Fin N) d → ℝ) : Prop :=
  f = diam ∨ f = radius m ∨ f = speed ∨ f = strongest ∨ f = joint m

variable (t : ℝ)

/-- One of the extreme observables: terminal value or running maximum. -/
def IsExtreme (Y : Phase (Fin N) d → ℝ) : Prop :=
  ∃ f, IsStatistic m f ∧
    (Y = terminal m t f ∨ ∃ s ∈ Icc 0 t, Y = record m s t f)

/-- We may additionally restrict survival to complete or to normal ends. -/
def Restricted (C : Set (Phase (Fin N) d)) : Prop :=
  C = (m.vf d).source t ∨ C = completeEnds m ∨ C = normalEnds m

end Observables

section Events

variable {X : Type}

/-- Extreme event on `C`. -/
def high (C : Set X) (Y : X → ℝ) (h : ℝ) : Set X := C ∩ {z | h < Y z}

variable [MeasurableSpace X]

/-- Conditional laws approach each other in total variation: probabilities differ
by o(1) uniformly over measurable sets. -/
def TVClose (μ : Measure X) (A B : ℕ → Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ S, MeasurableSet S →
    |μ.real (A j ∩ S) / μ.real (A j) - μ.real (B j ∩ S) / μ.real (B j)| < ε

end Events

/-- Common extreme events: conclusions for an experiment and time. The
`conditional` field is highlighted in “How large is a large reading?”; e.g.
take threshold `2^(2^j)`. -/
structure Conclusion (m : Mass (Fin N)) (μ : Measure (Phase (Fin N) d))
    (t : ℝ) (o : Oracle) : Prop where
  approximation :
    ∃ a : ℕ → ℚ, Comp o a ∧ Approximates o (μ.real ((m.vf d).source t)) (fun j => a j)
  asymptotic {Y : Phase (Fin N) d → ℝ} {r a : ℕ → ℝ}
      (hy : IsExtreme m t Y) (hr : Radii o r)
      (ha : Approximates o (μ.real ((m.vf d).source t)) a) :
    (fun j => μ.real (high ((m.vf d).source t) Y (r j))) ~[atTop]
      (fun j => μ.real ((m.vf d).source t) - a j)
  comparable {C : Set (Phase (Fin N) d)} {Y : Phase (Fin N) d → ℝ}
      (hc : Restricted m t C)
      (hy : IsExtreme m t Y ∨ Y = terminal m t weakest) :
    (∀ h, MeasurableSet (high C Y h) ∧ 0 < μ.real (high C Y h)) ∧
    ∀ {r a : ℕ → ℝ}, Radii o r → Approximates o (μ.real ((m.vf d).source t)) a →
      (fun j => μ.real (high C Y (r j))) =Θ[atTop]
        (fun j => μ.real ((m.vf d).source t) - a j)
  distance {C : Set (Phase (Fin N) d)} (hc : Restricted m t C)
      {Y Z : Phase (Fin N) d → ℝ} (hy : IsExtreme m t Y) (hz : IsExtreme m t Z)
      {r s : ℕ → ℝ} (hr : Radii o r) (hs : Radii o s) :
    TVClose μ (fun j => high C Y (r j)) (fun j => high C Z (s j))
  conditional {r : ℕ → ℝ} (hc : Comp o r) (hm : Monotone r) :
    let A := (m.vf d).source t
    let D := high A (terminal m t diam)
    let W := high A (terminal m t speed)
    Tendsto (fun j : ℕ => μ.real (D j ∩ (D (r j) ∩ W (r j))) / μ.real (D j)) atTop (𝓝 1)

end Extremes

/-- “Common extreme events”; includes in particular the lab experiment and the
conclusions highlighted in the introduction. -/
def CommonExtremeEvents : Prop :=
  ∀ {N d : ℕ} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)} {t : ℝ},
  LevelExperiment m l μ → 6 ≤ N → 0 < t → Comp (volumeOracle m l) t →
    Extremes.Conclusion m μ t (volumeOracle m l)

end

/-! ## Proof -/

namespace Extremes

variable {o : Oracle}

/-! ### Truncated mass -/

section Truncate

variable {X : Type}

section

variable [MeasurableSpace X] {μ : Measure X}
variable [TopologicalSpace X] [OpensMeasurableSpace X] [Rep X] [TopRep X] [Based X]
  {s : Set X} {f : X → ℕ → ℝ}

/-- Compute the distribution of the whole sequence at once, since there is a single
conull set. Then we just need to integrate coordinates. -/
lemma lower_integrals (hc : Comp o μ) (hs : ∀ᵐ x ∂μ, x ∈ s) (hf : CompOn o f s)
    (hi : ∀ n, Integrable (fun x => f x n) μ) (hb : ∀ x n, 0 ≤ f x n) :
    Comp o (fun n => lower (∫ x, f x n ∂μ)) := by
  have hc' := hc.measure_map_of_ae hf hs
  have hl : Comp o (fun n => lower (∫⁻ y, ENNReal.ofReal (y n) ∂μ.map f)) :=
    Comp.lower_lintegral hc'.const (by effective)
  have hf' := Comp.aemeasurable_of_compOn hf hs
  have h (n) : ∫⁻ y, ENNReal.ofReal (y n) ∂μ.map f =
      ENNReal.ofReal (∫ x, f x n ∂μ) :=
    (lintegral_map' (measurable_pi_apply n).ennreal_ofReal.aemeasurable hf').trans
      (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun x => hb x n)).symm
  simp only [h] at hl
  exact (EffENNReal.lower_toReal hl (fun _ => ENNReal.ofReal_ne_top)).congr fun n =>
    congrArg lower (ENNReal.toReal_ofReal (integral_nonneg (fun x => hb x n)))

lemma comp_integrals [IsProbabilityMeasure μ]
    (hc : Comp o μ) (hs : ∀ᵐ x ∂μ, x ∈ s) (hf : CompOn o f s)
    (hi : ∀ n, Integrable (fun x => f x n) μ) (hb : ∀ x n, f x n ∈ Set.Icc 0 1) :
    Comp o (fun n => ∫ x, f x n ∂μ) := by
  have hg : CompOn o (fun x n => 1 - f x n) s := by effective
  have hu := lower_integrals hc hs hg (fun n => (integrable_const _).sub (hi n))
    (fun x n => sub_nonneg.mpr (hb x n).2)
  refine Comp.of_cuts (lower_integrals hc hs hf hi (fun x n => (hb x n).1))
    ((EffReal.upper_sub (f := fun _ => 1) (by effective) hu).congr fun n => ?_)
  rw [integral_sub (integrable_const _) (hi n), integral_const, probReal_univ, one_smul,
    sub_sub_cancel]

end

variable {s : Set X} {Y : X → ℝ} {r : ℝ}

/-- Truncated survival indicator: one if surviving with reading at most the threshold;
zero if not surviving or one whole unit above the threshold; linear interpolation. -/
def ramp (s : Set X) (Y : X → ℝ) (r : ℝ) :=
  s.indicator fun x => min 1 (max 0 (r + 1 - Y x))

lemma ramp_bounds (s : Set X) (Y : X → ℝ) (r : ℝ) (x) :
    ramp s Y r x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ramp
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left ..⟩
  rw [Set.indicator_of_notMem hx]
  exact ⟨le_rfl, zero_le_one⟩

lemma norm_ramp (s : Set X) (Y : X → ℝ) (r : ℝ) (x) : ‖ramp s Y r x‖ ≤ 1 := by
  have h := ramp_bounds s Y r x
  exact (Real.norm_of_nonneg h.1).le.trans h.2

lemma ramp_one {x} (hx : x ∈ s) (lo : Y x ≤ r) : ramp s Y r x = 1 := by
  rw [ramp, Set.indicator_of_mem hx]
  exact min_eq_left (le_max_of_le_right (le_sub_iff_add_le'.mpr (add_le_add_left lo _)))

lemma ramp_zero {x} (hi : x ∈ s → r + 1 ≤ Y x) : ramp s Y r x = 0 := by
  unfold ramp
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, max_eq_left (sub_nonpos.mpr (hi hx)),
      min_eq_right zero_le_one]
  exact Set.indicator_of_notMem hx _

variable [MeasurableSpace X] {μ : Measure X}

/-- Continuously cut-off mass. -/
def mass (μ : Measure X) (s : Set X) (Y : X → ℝ) (r : ℝ) :=
  ∫ x, ramp s Y r x ∂μ

variable [Rep X]

/-- Observable `Y` used only on survival `s`. We can also semidecide a predicate certifying
that the point doesn't contribute to the ramp; this must work at a.e. nonsurvivor. -/
structure Observable (o : Oracle) (μ : Measure X) (s : Set X) (Y : X → ℝ) : Prop where
  survives : Comp o s
  reading : CompOn o Y s
  escape : ∃ p : X → ℝ → Prop, Comp o p ∧ ∀ᵐ x ∂μ, ∀ r,
    (x ∈ s ∨ p x r) ∧ (p x r → x ∈ s → r + 1 ≤ Y x)

namespace Observable

variable (h : Observable o μ s Y)
include h

variable [TopologicalSpace X] [OpensMeasurableSpace X] [TopRep X] [Based X]

variable [IsProbabilityMeasure μ]

lemma integrable (r : ℝ) : Integrable (ramp s Y r) μ := by
  classical
  have c : ContinuousOn Y s := continuousOn_iff_continuous_domRestrict.mpr
    (Comp.continuous h.reading)
  exact (integrable_const 1).mono'
    ((continuousOn_const.inf (continuousOn_const.sup (continuousOn_const.sub c)))
      |>.measurable_piecewise continuousOn_const
        h.survives.isOpen.measurableSet).aestronglyMeasurable
    (.of_forall (norm_ramp s Y r))

lemma mono : Monotone (mass μ s Y) := by
  intro r t le
  apply integral_mono (h.integrable _) (h.integrable _)
  exact Set.indicator_mono fun _ => min_le_min le_rfl (max_le_max le_rfl
    (sub_le_sub (add_le_add le le_rfl) le_rfl))

lemma tends {r : ℕ → ℝ} (rt : Tendsto r atTop atTop) :
    Tendsto (fun n => mass μ s Y (r n)) atTop (𝓝 (μ.real s)) := by
  rw [← integral_indicator_one h.survives.isOpen.measurableSet]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun _ => (h.integrable _).1) (integrable_const _)
    (fun n => .of_forall (norm_ramp s Y (r n)))
  refine .of_forall fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [rt.eventually (eventually_ge_atTop (Y x))] with n hn
  by_cases hx : x ∈ s
  · rw [ramp_one hx hn, Set.indicator_of_mem hx]
    rfl
  rw [Set.indicator_of_notMem hx, ramp, Set.indicator_of_notMem hx]

/-- Run the survival and escape semidecisions in parallel. In the escape case
we need not decide survival at all, since either way we know the ramp is zero. -/
lemma comp (hc : Comp o μ) {r : ℕ → ℝ} (hr : Comp o r) :
    Comp o (fun n => mass μ s Y (r n)) := by
  obtain ⟨p, hp, ok⟩ := h.escape
  let g := {x | ∀ t, (x ∈ s ∨ p x t) ∧ (p x t → x ∈ s → t + 1 ≤ Y x)}
  refine comp_integrals (f := fun x n => ramp s Y (r n) x) (s := g) hc ok ?_
    (fun _ => h.integrable _) (fun _ _ => ramp_bounds ..)
  have hs := h.survives
  apply Comp.curry
  change Comp o (fun i : g × ℕ => ramp s Y (r i.2) i.1)
  refine Comp.glue_pair (s := {i | i.1.val ∈ s}) (t := {i | p i.1 (r i.2)})
    (by effective) (by effective) (fun i => (i.1.property (r i.2)).1) ?_ ?_
  · unfold ramp
    refine Comp.congr ?_ fun i =>
      (Set.indicator_of_mem (show i.1.1.val ∈ s from i.property) _).symm
    have : Comp o (fun i : {i : g × ℕ // i.1.val ∈ s} => Y i.1.1.val) :=
      h.reading.comp (by effective) (fun i => i.property)
    change Comp o (fun i : {i : g × ℕ // i.1.val ∈ s} =>
      min 1 (max 0 (r i.1.2 + 1 - Y i.1.1.val)))
    effective
  · refine Comp.congr (f := fun _ => 0) (by effective) fun i =>
      (ramp_zero ((i.1.1.property _).2 i.property)).symm

/-- Squeeze via ramps at thresholds r and r−1. Use that values ≤ r on survival give
full contribution at threshold r; larger values already give zero at r−1. -/
lemma bounds {Z} (k : Observable o μ s Z) {F}
    (lo : ∀ x ∈ s, Y x ≤ F x) (hi : ∀ x ∈ s, F x ≤ Z x)
    {r} (me : MeasurableSet (high s F r)) :
    μ.real s - mass μ s Y r ≤ μ.real (high s F r) ∧
      μ.real (high s F r) ≤ μ.real s - mass μ s Z (r - 1) := by
  have m := h.survives.isOpen.measurableSet.diff me
  have i := (integrable_const (μ := μ) (1 : ℝ)).indicator m
  rw [sub_le_comm, le_sub_comm, ← measureReal_sdiff (s₂ := high s F r) inter_subset_left me,
    ← integral_indicator_one m]
  constructor
  · refine integral_mono i (h.integrable _) ?_
    intro x
    by_cases hx : x ∈ s \ high s F r
    · rw [Set.indicator_of_mem hx]
      exact (ramp_one hx.1 ((lo x hx.1).trans (not_lt.mp fun h => hx.2 ⟨hx.1, h⟩))).ge
    rw [Set.indicator_of_notMem hx]
    exact (ramp_bounds ..).1
  · refine integral_mono (k.integrable _) i ?_
    intro x
    by_cases hx : x ∈ s \ high s F r
    · rw [Set.indicator_of_mem hx]
      exact (ramp_bounds ..).2
    rw [Set.indicator_of_notMem hx]
    refine (ramp_zero ?_).le
    intro xs
    have hhi : x ∈ high s F r := of_not_not fun n => hx ⟨xs, n⟩
    exact (sub_add_cancel _ _).le.trans (hhi.2.le.trans (hi _ xs))

variable (hc : Comp o μ) (hp : MLRandom o volume (μ.real s))
include hc hp

lemma ratio {r a} (hr : Radii o r) (ha : Approximates o (μ.real s) a) :
    Tendsto (fun n => (μ.real s - mass μ s Y (r n)) / (μ.real s - a n)) atTop (𝓝 1) :=
  (isEquivalent_iff_tendsto_one (.of_forall fun n => (ha.strict hp n).ne')).mp <|
    Approximates.ratio
      ⟨⟨h.mono.comp hr.mono, h.tends hr.tends⟩, h.comp hc hr.comp⟩ ha hp

/-- Tail asymptotics by squeezing with errors of the two approximations. -/
lemma asymptotic {Z} (k : Observable o μ s Z)
    {F} (lo : ∀ x ∈ s, Y x ≤ F x) (hi : ∀ x ∈ s, F x ≤ Z x)
    (me : ∀ r, MeasurableSet (high s F r))
    {r a} (hr : Radii o r) (ha : Approximates o (μ.real s) a) :
    (fun n => μ.real (high s F (r n))) ~[atTop] (fun n => μ.real s - a n) := by
  have pos := ha.strict hp
  have cr := hr.comp
  have sub : Radii o (fun n => r n - 1) :=
    ⟨by effective, fun _ _ le => sub_le_sub (hr.mono le) le_rfl,
      tendsto_atTop_add_const_right _ _ hr.tends⟩
  have bd n := h.bounds k lo hi (me (r n))
  exact (isEquivalent_iff_tendsto_one (.of_forall fun n => (pos n).ne')).mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le (h.ratio hc hp hr ha) (k.ratio hc hp sub ha)
      (fun n => div_le_div_of_nonneg_right (bd n).1 (pos n).le)
      (fun n => div_le_div_of_nonneg_right (bd n).2 (pos n).le)

end Observable

end Truncate

/-! ### Terminal minimum and full running maxima -/

variable {N d : ℕ} {m : Mass (Fin N)}

lemma IsStatistic.comp {f : Phase (Fin N) d → ℝ} (hf : IsStatistic m f)
    (setup : Setup m d) (cm : Comp o m) : Comp o f := by
  have := setup.nontrivial
  have : Nonempty (Fin d) := ⟨⟨0, setup.dim_pos⟩⟩
  have D : Comp o (diam : Phase (Fin N) d → ℝ) := by unfold diam; effective
  have W : Comp o (speed : Phase (Fin N) d → ℝ) := by unfold speed; effective
  have R : Comp o (radius m : Phase (Fin N) d → ℝ) := by
    unfold radius
    effective
    exact fun _ => setup.total.symm ▸ one_ne_zero
  have F : Comp o (strongest : Phase (Fin N) d → ℝ) := by
    apply Comp.of_cuts
    · refine Comp.of_iff₂ (q := fun x q => ∃ a, (q : ℝ) < |Coordinate.read a x|) (fun x q =>
        real_lower.trans (lt_ciSup_iff (finite_range _).bddAbove)) ?_
      unfold Coordinate.read
      effective
    · refine Comp.of_iff₂ (q := fun x q => ∀ a, |Coordinate.read a x| < (q : ℝ)) ?_ ?_
      · intro x q
        obtain ⟨a, big⟩ := Finite.exists_max fun a => |Coordinate.read a x|
        exact real_upper.trans ⟨fun h b => (le_ciSup (finite_range _).bddAbove b).trans_lt h,
          fun h => (ciSup_le big).trans_lt (h a)⟩
      unfold Coordinate.read
      effective
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact D
  · exact R
  · exact W
  · exact F
  unfold joint
  effective

lemma joint_stat : IsStatistic m (joint m : Phase (Fin N) d → ℝ) := .inr (.inr (.inr (.inr rfl)))

lemma joint_le {f : Phase (Fin N) d → ℝ} (hf : IsStatistic m f) (x) : joint m x ≤ f x := by
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact min_le_of_left_le (min_le_left ..)
  · exact min_le_of_left_le (min_le_right ..)
  · exact min_le_of_right_le (min_le_left ..)
  · exact min_le_of_right_le (min_le_right ..)
  · exact le_rfl

/-- Given center of mass `c` at the terminal time and threshold `r`, we
can compute a bound such that exceeding it in both position and velocity
norm forces the joint minimum to reach `r`. -/
lemma joint_lower (setup : Setup m d) :
    ∃ b : V d → ℝ → ℝ, Comp o b ∧ ∀ (x : Phase (Fin N) d) c r, m.cm x.1 = c →
      b c r < ‖x.1‖ → b c r < ‖x.2‖ → r ≤ joint m x := by
  have := setup.nontrivial
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / √m.minMass)
  let box (r : ℝ) :=
    ‖(rectConst r : Config (Fin N) d) - rectConst (-r)‖ + ‖(rectConst (-r) : Config (Fin N) d)‖
  refine ⟨fun c r => max (‖c‖ + max r (K * r)) (box r), ?_, ?_⟩
  · unfold box rectConst
    effective
  rintro x _ r rfl qp vp
  obtain ⟨dl, kl⟩ := max_lt_iff.mp (lt_of_add_lt_add_left
    ((max_lt_iff.mp qp).1.trans_le (setup.pos.norm_le_cm_add_diameter x.1)))
  refine le_min (le_min dl.le ?_) (le_min ?_ ?_)
  · by_contra! low
    apply kl.not_ge
    rw [← m.diameter_central]
    exact (setup.pos.diameter_le_radius _).trans
      (mul_le_mul hK.le low.le (m.radius_nonneg _) (Nat.cast_nonneg _))
  · exact (le_max_left ..).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (max_lt_iff.mp vp).1.le)
  · by_contra! low
    have cube : x.2 ∈ closedCube r := (mem_closedCube r).mpr fun i k =>
      (show |Coordinate.read (true, i, k) x| ≤ strongest x from
        le_ciSup (finite_range (fun a => |Coordinate.read a x|)).bddAbove _).trans low.le
    exact (max_lt_iff.mp vp).2.not_ge (norm_le_of_mem_closedRect cube)

variable {l : Level d} {μ : Measure (Phase (Fin N) d)} {t : ℝ}

local notation "A" => VF.source (Mass.vf m d) t
local notation "B" => volumeOracle m l
local notation "J" => terminal (d := d) m t (joint m)

lemma joint_observable
    (exp : LevelExperiment m l μ) (hn : 6 ≤ N) (ct : Comp B t) : Observable B μ A J := by
  have := exp.nontrivial
  have cm := Comp.volumeOracle_masses m l
  have cj : Comp B (joint m : Phase (Fin N) d → ℝ) := joint_stat.comp exp.toSetup cm
  have hl := m.admissible_of_three_le l (by rw [Fintype.card_fin]; exact le_trans (by decide) hn)
  have ce := (Detection.comp_escape (d := d)).app cm
  have ok := Detection.ae_safe exp.toSetup hl
  obtain ⟨b, cb, big⟩ := joint_lower (o := B) exp.toSetup
  let center (z : Phase (Fin N) d) := m.cm z.1 + t • m.cm z.2
  have cc : Comp B (⇑(m.cm (d := d))) := by
    effective
    exact fun _ => exp.total.symm ▸ one_ne_zero
  refine ⟨by effective, ?_,
    fun (z : Phase (Fin N) d) r => Detection.escape m z t (b (center z) (r + 1)), ?_, ?_⟩
  · unfold terminal
    effective
    exact fun x => x.property
  · unfold center
    effective
  filter_upwards [ok.filter_mono exp.density.ac.ae_le] with z safe r
  have hz := Detection.safe_escape safe
  refine ⟨or_iff_not_imp_left.mpr (hz _ _).1, fun e surv => ?_⟩
  obtain ⟨pos, vel⟩ := (hz _ _).2 e surv
  exact big _ _ _ (m.cm_flow_fst surv) pos vel

lemma between (setup : Setup m d) (cm : Comp o m)
    (pos : 0 < t) (ct : Comp o t)
    {Y : Phase (Fin N) d → ℝ} (hy : IsExtreme m t Y) :
    ContinuousOn Y A ∧ (∀ z ∈ A, J z ≤ Y z) ∧ ∃ Z, CompOn o Z A ∧ (∀ z ∈ A, Y z ≤ Z z) := by
  obtain ⟨f, hf, how⟩ := hy
  have cf := hf.comp setup cm
  rcases how with rfl | ⟨s, hs, rfl⟩
  · have term : CompOn o (terminal m t f) A := by
      unfold terminal
      effective
      exact fun x => x.property
    exact ⟨continuousOn_iff_continuous_domRestrict.mpr (Comp.continuous term),
      fun _ _ => joint_le hf _, _, term, fun _ _ => le_rfl⟩
  have sub : Icc s t ⊆ Icc 0 t := Icc_subset_Icc hs.1 le_rfl
  have full z (hz : z ∈ A) : Icc 0 t ⊆ (m.vf d).times z :=
    Icc_subset_uIcc.trans ((m.vf d).uIcc_subset_times hz)
  have short z hz := sub.trans (full z hz)
  have spec z hz := record_spec cf.continuous hs.2 (short z hz)
  refine ⟨?_, fun z hz => (joint_le hf _).trans ((spec z hz).2 t (right_mem_Icc.mpr hs.2)),
    _, comp_record cm cf (by effective) ct pos.le full, fun z hz => ?_⟩
  · -- The shorter record uses previous data plus an oracle for s
    obtain ⟨o', cs⟩ := Comp.exists_oracle s
    have left : Comp (ojoin o o') o := Comp.ojoin_left
    exact continuousOn_iff_continuous_domRestrict.mpr (Comp.continuous
      (comp_record (cm.mono left) (cf.mono left) (cs.mono Comp.ojoin_right)
        (ct.mono left) hs.2 short))
  · obtain ⟨u, hu, e⟩ := (spec z hz).1
    exact e.le.trans ((record_spec cf.continuous pos.le (full z hz)).2 u (sub hu))

/-! ### The asymptotic, before additional restrictions -/

def curve {X : Type} [MeasurableSpace X] (ν : Measure X) (s : Set X)
    (Y : X → ℝ) (r : ℕ → ℝ) (n : ℕ) := ν.real (high s Y (r n))

section
variable (o m μ t)

/-- Full survival-event estimates for a given extreme observable.
Also record that `J`, the terminal joint minimum, can serve as a common lower bound. -/
structure Estimates (Y : Phase (Fin N) d → ℝ) : Prop where
  meas (h : ℝ) : MeasurableSet (high A Y h)
  joint_le : ∀ z ∈ A, J z ≤ Y z
  tail {r a} (hr : Radii o r) (ha : Approximates o (μ.real A) a) :
    curve μ A Y r ~[atTop] (fun n => μ.real A - a n)

end

lemma estimates
    (exp : LevelExperiment m l μ) (hn : 6 ≤ N) (pos : 0 < t) (ct : Comp B t)
    (hp : MLRandom B volume (μ.real A)) {Y : Phase (Fin N) d → ℝ} (hy : IsExtreme m t Y) :
    Estimates B m μ t Y := by
  have := exp.prob
  obtain ⟨cont, lo, Z, comp, hi⟩ :=
    between exp.toSetup (Comp.volumeOracle_masses m l) pos ct hy
  have me h : MeasurableSet (high A Y h) :=
    (cont.isOpen_inter_preimage ((m.vf d).isOpen_source t) isOpen_Ioi).measurableSet
  have j := joint_observable exp hn ct
  have k : Observable B μ A Z := by
    obtain ⟨p, cp, ok⟩ := j.escape
    refine ⟨j.survives, comp, p, cp, ?_⟩
    filter_upwards [ok] with z hz r
    exact ⟨(hz r).1, fun e surv => ((hz r).2 e surv).trans ((lo z surv).trans (hi z surv))⟩
  exact ⟨me, lo, fun hr ha => j.asymptotic exp.comp hp k lo hi me hr ha⟩

/-! ### The Cartesian list

"Common large readings" applies even after either additional restriction,
so the weakest component has tail comparable to that of the strongest,
even with this restriction on the former.
-/

section
variable (m μ t)

structure Cartesian : Prop where
  meas : Measurable (terminal (d := d) m t weakest)
  range (z : Phase (Fin N) d) : terminal m t weakest z ≤ terminal m t strongest z
  tail {C} (hc : Restricted m t C) (r) :
    curve μ A (terminal m t strongest) r =O[atTop] curve μ C (terminal m t weakest) r

end

lemma readings_le {n : ℕ} (r : Readings N d n) (pos : 0 < n) (z : Phase (Fin N) d) :
    r.minimum m z ≤ r.maximum m z := by
  have fin := finite_range (fun k => |r.value m k z|)
  unfold Readings.minimum Readings.maximum
  exact (ciInf_le fin.bddBelow ⟨0, pos⟩).trans (le_ciSup fin.bddAbove _)

lemma cartesian (readings : CommonReadings)
    (exp : LevelExperiment m l μ) (hn : 6 ≤ N) (pos : 0 < t) (ct : Comp B t) :
    Cartesian m μ t := by
  have := exp.nontrivial
  have : Nonempty (Fin d) := ⟨⟨0, exp.dim_pos⟩⟩
  let n := Fintype.card (Coordinate N d)
  have np : 0 < n := Fintype.card_pos
  let e : Fin n ≃ Coordinate N d := (Fintype.equivFin _).symm
  let all := Readings.tuple t e
  have lo : all.minimum m = terminal m t weakest := by
    funext z
    simp only [Readings.minimum, all, Readings.tuple_value]
    exact e.iInf_comp (g := fun a => |reading m t a z|)
  have hi : all.maximum m = terminal m t strongest := by
    funext z
    simp only [Readings.maximum, all, Readings.tuple_value]
    exact e.iSup_comp (g := fun a => |reading m t a z|)
  have eff := Readings.effective_tuple e ct
  have all_tails {C} (hc : Restricted m t C) : all.Tails m μ B C := by
    refine readings exp np (.inl fun _ => pos) ?_
    rcases hc with rfl | rfl | rfl
    · exact .inr (.inr ⟨(Readings.tuple_source ..).symm, eff.lo, eff.hi⟩)
    · exact .inl rfl
    · exact .inr (.inl rfl)
  have a := all_tails (.inl rfl)
  refine ⟨lo ▸ a.meas_minimum, fun z => ?_, fun {C} hc r => ?_⟩
  · rw [← lo, ← hi]
    exact readings_le all np z
  obtain ⟨U, univ, _⟩ := Codes.universal
  obtain ⟨k, pk, tail₁⟩ := (a.large hn).upper (univ B)
  obtain ⟨c, pc, tail₂⟩ := ((all_tails hc).large hn).lower (U B)
  rw [← lo, ← hi]
  refine isBigO_of_le' (c := k / c) _ fun j => ?_
  unfold curve high
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  est [tail₁ (r j), tail₂ (r j), pk, pc]

/-! ### Elementary event comparison -/

section

variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  {s t' : Set X}

lemma curve_le {f g : X → ℝ} {r : ℕ → ℝ}
    (sub : s ⊆ t') (le : ∀ x ∈ s, f x ≤ g x) :
    curve ν s f r =O[atTop] curve ν t' g r := by
  refine isBigO_of_le _ fun _ => ?_
  unfold curve
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono fun _ hx => ⟨sub hx.1, hx.2.trans_le (le _ hx.1)⟩

lemma gap_restrict (sub : s ⊆ t') (ms : MeasurableSet s)
    {S} (me : MeasurableSet S) :
    ν.real (t' ∩ S) - ν.real (s ∩ S) ≤ ν.real t' - ν.real s := by
  rw [← measureReal_sdiff sub ms,
    ← measureReal_sdiff (inter_subset_inter_left _ sub) (ms.inter me)]
  exact measureReal_mono (fun _ hx => ⟨hx.1.1, fun h => hx.2 ⟨h, hx.1.2⟩⟩)

variable {α β γ : ℕ → Set X}

/-- Nested events whose probabilities are asymptotic select asymptotically
the same law: on any measurable set, the difference in conditional
probabilities is controlled by the relative gap. -/
lemma tv_nested (ms : ∀ j, MeasurableSet (α j)) (sub : ∀ j, α j ⊆ β j)
    (pos : ∀ j, 0 < ν.real (α j))
    (asym : (fun j => ν.real (α j)) ~[atTop] (fun j => ν.real (β j))) :
    TVClose ν α β := by
  intro ε pe
  have pb j : 0 < ν.real (β j) := (pos j).trans_le (measureReal_mono (sub j))
  have lim := (isEquivalent_iff_tendsto_one (.of_forall fun j => (pb j).ne')).mp asym
  filter_upwards [lim.eventually (lt_mem_nhds (sub_lt_self _ pe))] with j narrow S me
  have ratio : 1 - ε < ν.real (α j) / ν.real (β j) := narrow
  have le : ν.real (α j ∩ S) ≤ ν.real (β j ∩ S) :=
    measureReal_mono (inter_subset_inter_left _ (sub j))
  have le' : ν.real (α j ∩ S) ≤ ν.real (α j) := measureReal_mono inter_subset_left
  refine lt_of_le_of_lt ?_ (sub_lt_comm.mp ratio)
  est [le, le', gap_restrict (ν := ν) (sub j) (ms j) me, pos j, pb j,
    (measureReal_nonneg : 0 ≤ ν.real (α j ∩ S))]

omit [IsFiniteMeasure ν] in
lemma tv_via (h₁ : TVClose ν γ α) (h₂ : TVClose ν γ β) : TVClose ν α β := by
  intro ε pe
  filter_upwards [h₁ _ (half_pos pe), h₂ _ (half_pos pe)] with j a b S me
  exact (abs_sub_le _ _ _).trans_lt (lt_of_lt_of_eq
    (add_lt_add ((abs_sub_comm ..).trans_lt (a S me)) (b S me)) (add_halves ε))

end

/-! ### Comparing the selected launches -/

variable {C : Set (Phase (Fin N) d)} {Y : Phase (Fin N) d → ℝ}

lemma Restricted.sub (hc : Restricted m t C) : C ⊆ A := by
  rcases hc with rfl | rfl | rfl
  · exact Subset.rfl
  · exact completeEnds_subset_source _
  · exact normalEnds_subset_completeEnds.trans (completeEnds_subset_source _)

lemma Restricted.meas (hc : Restricted m t C) : MeasurableSet C := by
  rcases hc with rfl | rfl | rfl
  · exact ((m.vf d).isOpen_source t).measurableSet
  · exact measurableSet_completeEnds
  · exact measurableSet_normalEnds

lemma high_eq (hc : Restricted m t C) (Y : Phase (Fin N) d → ℝ) (h : ℝ) :
    high C Y h = high A Y h ∩ C :=
  ext fun _ => ⟨fun hx => ⟨⟨hc.sub hx.1, hx.2⟩, hx.1⟩,
    fun hx => ⟨hx.2, hx.1.2⟩⟩

lemma Estimates.sub (y : Estimates o m μ t Y) {D} (hd : D ⊆ A) {r s : ℝ} (le : r ≤ s) :
    high D J s ⊆ high D Y r :=
  fun z hz => ⟨hz.1, (le.trans_lt hz.2).trans_le (y.joint_le z (hd hz.1))⟩

variable [IsProbabilityMeasure μ] {a r s : ℕ → ℝ}

/-- On the restricted event, the tail of the joint minimum (with bigger threshold)
is still asymptotically equivalent to Y's tail, provided Y's restricted tail is big
enough. Indeed, the missing mass is at most the missing mass with no restriction,
which is negligible.

First applied with Y the strongest Cartesian component (so enough tail even
under the restriction). This gives us enough restricted tail even for the
minimum. Hence enough restricted tail for all, so we may apply it in general.
-/
lemma nested (j : Estimates o m μ t J) (y : Estimates o m μ t Y)
    (hc : Restricted m t C)
    (hr : Radii o r) (hs : Radii o s) (le : r ≤ s)
    (ha : Approximates o (μ.real A) a)
    (enough : curve μ A Y r =O[atTop] curve μ C Y r) :
    curve μ C J s ~[atTop] curve μ C Y r := by
  have small := ((j.tail hs ha).trans (y.tail hr ha).symm).isLittleO
  refine IsBigO.trans_isLittleO (isBigO_of_le _ (fun n => ?_)) (small.trans_isBigO enough)
  have sub := y.sub Subset.rfl (le n)
  have sub' := y.sub hc.sub (le n)
  have gap := gap_restrict (ν := μ) sub (j.meas _) hc.meas
  rw [← high_eq hc, ← high_eq hc] at gap
  rw [Pi.sub_apply, Pi.sub_apply]
  unfold curve
  rw [norm_sub_rev, Real.norm_of_nonneg (sub_nonneg.mpr (measureReal_mono sub'))]
  exact gap.trans ((le_abs_self _).trans_eq (abs_sub_comm ..))

lemma terminal_extreme (f : Phase (Fin N) d → ℝ) (hf : IsStatistic m f) :
    IsExtreme m t (terminal m t f) := ⟨f, hf, .inl rfl⟩

lemma comparable
    (full : ∀ {Y}, IsExtreme m t Y → Estimates o m μ t Y)
    (cart : Cartesian m μ t)
    (hc : Restricted m t C) (hy : IsExtreme m t Y ∨ Y = terminal m t weakest)
    (hr : Radii o r) (ha : Approximates o (μ.real A) a) :
    curve μ C Y r =Θ[atTop] (fun n => μ.real A - a n) := by
  let L := terminal (d := d) m t weakest
  let F := terminal (d := d) m t strongest
  have f : Estimates o m μ t F := full (terminal_extreme _ (.inr (.inr (.inr (.inl rfl)))))
  have j := full (terminal_extreme _ joint_stat)
  -- Weakest and strongest are comparable even with restrictions
  have w := cart.tail hc r
  have nxt : curve μ C L r =O[atTop] curve μ C F r :=
    curve_le Subset.rfl fun z _ => cart.range z
  have up : curve μ C F r =O[atTop] curve μ A F r := curve_le hc.sub fun _ _ => le_rfl
  -- Use F's tail without restrictions as the common scale
  refine IsTheta.trans ?_ (f.tail hr ha).isTheta
  rcases hy with ext | rfl
  · -- Hence enough mass even for the joint minimum
    have near := nested j f hc hr hr le_rfl ha (w.trans nxt)
    have y := full ext
    -- Upper bound: include into larger event without restriction
    -- Lower bound: includes joint-minimum event with restriction
    exact ⟨(curve_le hc.sub fun _ _ => le_rfl).trans
        ((y.tail hr ha).trans (f.tail hr ha).symm).isBigO,
      (((w.trans nxt).trans near.symm.isBigO).trans
        (curve_le Subset.rfl fun z hz => y.joint_le z (hc.sub hz)))⟩
  · exact ⟨nxt.trans up, w⟩

lemma natural : Radii o (fun n => (n : ℝ)) :=
  ⟨by effective, Nat.mono_cast, tendsto_natCast_atTop_atTop⟩

lemma maximum (hr : Radii o r) (cs : Comp o s) (ms : Monotone s) :
    Radii o (fun n => max (r n) (s n)) :=
  have cr := hr.comp
  ⟨by effective, fun _ _ le => max_le_max (hr.mono le) (ms le),
    tendsto_atTop_mono (fun _ => le_max_left ..) hr.tends⟩

lemma finish (hp : IsOmega o (μ.real A))
    (full : ∀ {Y}, IsExtreme m t Y → Estimates o m μ t Y)
    (cart : Cartesian m μ t) :
    Conclusion m μ t o := by
  -- Fix one approximation
  obtain ⟨a, comp, mono, -, tends⟩ := Comp.approx_lower' hp.comp_lower
  have ha : Approximates o (μ.real A) (fun n => a n) :=
    ⟨⟨fun _ _ le => Rat.cast_le.mpr (mono le), tends⟩, by effective⟩
  -- Each tail is comparable to the (positive) error; this ensures positive
  -- probabilities even for the restricted events
  let L := terminal (d := d) m t weakest
  have positive {C Y} (hc : Restricted m t C) (hy : IsExtreme m t Y ∨ Y = L) (h : ℝ) :
      0 < μ.real (high C Y h) := by
    have nz := (comparable full cart hc hy natural ha).2.eq_zero_imp
    obtain ⟨n, big, imp⟩ := ((natural (o := o)).tends.eventually
      (eventually_ge_atTop h) |>.and nz).exists
    have ne := mt imp (ha.strict hp.random n).ne'
    exact (measureReal_nonneg.lt_of_ne (Ne.symm ne)).trans_le
      (measureReal_mono fun _ hx => ⟨hx.1, big.trans_lt hx.2⟩)
  have me {C Y} (hc : Restricted m t C) (hy : IsExtreme m t Y ∨ Y = L) (h : ℝ) :
      MeasurableSet (high C Y h) := by
    rcases hy with ext | rfl
    · rw [high_eq hc]
      exact ((full ext).meas h).inter hc.meas
    exact hc.meas.inter (cart.meas measurableSet_Ioi)
  have je : IsExtreme m t J := terminal_extreme _ joint_stat
  have j := full je
  refine ⟨⟨_, comp, ha⟩, fun hy => (full hy).tail,
    fun hc hy => ⟨fun h => ⟨me hc hy h, positive hc hy h⟩,
      comparable full cart hc hy⟩, ?_, ?_⟩
  · intro C hc
    -- Each law is close in total variation to the one selected
    -- by the common sub-event (joint minimum above both thresholds)
    have near {Y r s} (hy : IsExtreme m t Y)
        (hr : Radii o r) (hs : Radii o s) (le : r ≤ s) :
        TVClose μ (fun n => high C J (s n)) (fun n => high C Y (r n)) := by
      have y := full hy
      have enough := (y.tail hr ha).isBigO.trans (comparable full cart hc (.inl hy) hr ha).2
      exact tv_nested (fun _ => me hc (.inl je) _) (fun n => y.sub hc.sub (le n))
        (fun _ => positive hc (.inl je) _) (nested j y hc hr hs le ha enough)
    intro Y Z hy hz r s hr hs
    have both := maximum hr hs.comp hs.mono
    exact tv_via (near hy hr both fun _ => le_max_left ..)
      (near hz hs both fun _ => le_max_right ..)
  · intro r cr mr
    have de : IsExtreme m t (terminal m t (diam (d := d))) := terminal_extreme _ (.inl rfl)
    have du := full de
    have wu := full (terminal_extreme _ (.inr (.inr (.inl rfl))))
    have p := positive (.inl rfl) (.inl de)
    -- Given diameter large, bound both quantities by way of the minimum
    have lim := (isEquivalent_iff_tendsto_one (.of_forall fun n : ℕ => (p n).ne')).mp
      ((j.tail (maximum natural cr mr) ha).trans (du.tail natural ha).symm)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
      (fun n => div_le_div_of_nonneg_right (measureReal_mono ?_) (p n).le)
      (fun n => (div_le_one (p n)).mpr (measureReal_mono inter_subset_left))
    exact subset_inter (du.sub Subset.rfl (le_max_left ..)) (subset_inter
      (du.sub Subset.rfl (le_max_right ..)) (wu.sub Subset.rfl (le_max_right ..)))

end Extremes

public theorem commonExtremeEvents (surv : AllSurvivalOmega)
    (readings : CommonReadings) : CommonExtremeEvents := by
  intro N d m l μ t exp hn pos ct
  have := exp.prob
  have hp := surv exp hn pos.ne' ct
  exact Extremes.finish hp (Extremes.estimates exp hn pos ct hp.random)
    (Extremes.cartesian readings exp hn pos ct)

end OAI.MathematicalPhysics.NewtonianGravity.Four

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalAtlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowAPI

/-!
# Integrating against a model density

For the low kernels on the era model of front density (ADS Y):
elementary facts about cost estimates and well-defined integrals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open RM Years WGeo MeasureTheory Front
open scoped FastInstances FastInstances.Normed

theorem Flash.Ray.path_cont [Ray.FlowTheory] {g : Ray.Metric}
    {f : Flash} (h : f.Ray (Ray.flow g)) (hg : Ray.Good g) :
    Continuous f.path := by
  let p : Ray.Point := ((f.path 0).1, (f.path 0).2.val)
  let q (t) := Ray.flow g .pos 0 t p
  rw [show f.path = fun t => ((q t).1, sph.toSph (q t).2) from funext (h 0)]
  have pne : p.2 ≠ 0 := sph.incl_ne_zero _
  have qc : Continuous (fun t => Ray.pack (q t)) :=
    continuous_iff_continuousAt.mpr fun t => (hg.flow_deriv _ _ t pne).continuousAt
  refine Continuous.prodMk ?_ (continuous_iff_continuousAt.mpr fun t => ?_)
  · apply continuous_induced_rng.mpr
    exact qc.fst
  · apply ContinuousAt.comp (g := sph.toSph) (f := fun t => (q t).2)
    · exact sph.continuousAt_toSph (hg.flow_ne _ _ _ pne)
    · exact qc.snd.continuousAt

open scoped Real

private theorem l2 {f : ℝ → ℝ} (h : MemLp f 2 volume) :
    (∫ t, ‖f t‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = (eLpNorm f 2 volume).toReal := by
  rw [h.eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
      ENNReal.toReal_ofReal (by positivity), one_div, ENNReal.toReal_ofNat]

theorem integral_le_lp {f : ℝ → ℝ} (h : MemLp f 2 volume)
    {L : ℝ} (hL : 0 ≤ L) (s : ∀ t, f t ≠ 0 → |t| ≤ L / 2) :
    ∫ t, ‖f t‖ ≤ lpNorm f 2 volume * √L := by
  let g := (Set.Icc (-(L/2)) (L/2)).indicator (fun _ => (1 : ℝ))
  have e (t) : ‖f t‖ * ‖g t‖ = ‖f t‖ := by
    by_cases p : f t = 0
    · simp [p]
    have : g t = 1 := Set.indicator_of_mem
      (show t ∈ Set.Icc _ _ from abs_le.mp (s t p)) (fun _ => 1)
    simp [this]
  have hg : MemLp g 2 volume := memLp_indicator_const 2 measurableSet_Icc _ (.inr (by simp))
  have i := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (f := f) (g := g)
    (by simpa using h) (by simpa using hg)
  simp only [e, l2 h, l2 hg] at i
  unfold g at i
  rw [eLpNorm_indicator_const₀ measurableSet_Icc.nullMeasurableSet (by simp) (by simp), enorm_one, one_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, Real.volume_Icc,
    show L/2 - - (L/2) = L by ring, ENNReal.toReal_ofReal hL] at i
  rwa [lpNorm, Real.sqrt_eq_rpow]

namespace Flash

/-- Integrand in `Era.integral`. -/
def integrand (f : Flash) (K : ESU → S2 → ℂ) (t : ℝ) : ℂ :=
  f.energy t • K (t,(f.path t).1) (f.path t).2

variable {f : Flash} {K : ESU → S2 → ℂ}

/-- Continuity on paths suffices. -/
def Traces (K : ESU → S2 → ℂ) : Prop :=
  ∀ p : ℝ → Directions, Continuous p → Continuous (fun t => K (t,(p t).1) (p t).2)

theorem traces_lip [Period] (K : ESU → S2 → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (lip : ∀ y y' a a', ‖K y a - K y' a'‖ ≤ C * (cdist y y' + dist a a')) :
    Flash.Traces K := by
  have hk : LipschitzWith ⟨2*C,by positivity⟩ (Function.uncurry K) := by
    apply LipschitzWith.of_dist_le_mul
    rintro ⟨y,a⟩ ⟨y',a'⟩
    rw [dist_eq_norm, Prod.dist_eq]
    refine (lip y y' a a').trans ?_
    have le : cdist y y' ≤ dist y y' := by
      rw [Prod.dist_eq]
      exact max_le_max (by rw [Real.dist_eq]; exact arc_le ..) le_rfl
    change _ ≤ 2 * C * max (dist y y') (dist a a')
    rw [mul_comm 2, mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (le.trans (le_max_left ..)) (le_max_right ..)) hC
  intro p hp
  exact hk.continuous.comp ((continuous_id.prodMk hp.fst).prodMk hp.snd)

theorem cost_nonneg (f : Flash) : 0 ≤ f.cost :=
  add_nonneg lpNorm_nonneg lpNorm_nonneg

variable [Request] [Design] [Moment] {flow : VFlow}

theorem Good.compact (h : f.Good flow) : HasCompactSupport f.energy :=
  .of_support_subset_isCompact isCompact_Icc (fun t ht => abs_le.mp (h.supp t ht))

theorem Good.integrable (h : f.Good flow) (hp : Continuous f.path) (hk : Traces K) :
    Integrable (f.integrand K) := by
  unfold integrand
  exact (h.smooth.continuous.smul (hk _ hp)).integrable_of_hasCompactSupport
    h.compact.smul_right

theorem Good.bill (h : f.Good flow) :
    ∫ t, ‖f.energy t‖ ≤ f.cost * √Yperiod := by
  refine (integral_le_lp (h.smooth.continuous.memLp_of_hasCompactSupport h.compact)
    Yperiod_pos.le (fun t ht => ?_)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right lpNorm_nonneg) (Real.sqrt_nonneg _))
  linarith only [h.supp t ht,Yperiod_pos]

theorem Good.bound (h : f.Good flow) {B : ℝ} (hB : 0 ≤ B)
    (hk : ∀ y a, ‖K y a‖ ≤ B) :
    ‖∫ t, f.integrand K t‖ ≤ f.cost * √Yperiod * B := by
  refine (norm_integral_le_of_norm_le
    (((h.smooth.continuous.integrable_of_hasCompactSupport h.compact).norm).mul_const B)
    (Filter.Eventually.of_forall fun t => ?_)).trans ?_
  · rw [integrand,norm_smul]
    exact mul_le_mul_of_nonneg_left (hk ..) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right h.bill hB

end Flash

namespace Era

variable {K L : ESU → S2 → ℂ}

theorem cost_nonneg (e : Era) : 0 ≤ e.cost := by
  induction e with
  | nil => simp [cost]
  | cons f e ih => exact add_nonneg f.cost_nonneg ih

theorem integral_add (e : Era)
    (hk : ∀ f ∈ e, Integrable (f.integrand K))
    (hl : ∀ f ∈ e, Integrable (f.integrand L)) :
    e.integral (K+L) = e.integral K + e.integral L := by
  induction e with
  | nil => simp [integral]
  | cons f e ih =>
    simp only [List.forall_mem_cons] at hk hl
    have eq : f.integrand (K+L) = fun t => f.integrand K t + f.integrand L t := by
      funext t; exact smul_add ..
    change (∫ t, f.integrand (K+L) t) + Era.integral e (K+L) =
      ((∫ t, f.integrand K t) + Era.integral e K) +
      ((∫ t, f.integrand L t) + Era.integral e L)
    rw [eq, MeasureTheory.integral_add hk.1 hl.1, ih hk.2 hl.2]
    abel

variable [Request] [Design] [Moment] {flow : VFlow}

theorem integral_bound (e : Era) (h : ∀ f ∈ e, f.Good flow)
    {B : ℝ} (hB : 0 ≤ B) (hk : ∀ y a, ‖K y a‖ ≤ B) :
    ‖e.integral K‖ ≤ e.cost * √Yperiod * B := by
  induction e with
  | nil => simp [integral,cost]
  | cons f e ih =>
    simp only [List.forall_mem_cons] at h
    change ‖(∫ t, f.integrand K t) + Era.integral e K‖ ≤ (f.cost + Era.cost e) * _ * _
    rw [add_mul,add_mul]
    exact (norm_add_le ..).trans (add_le_add (h.1.bound hB hk) (ih h.2))

end Era

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

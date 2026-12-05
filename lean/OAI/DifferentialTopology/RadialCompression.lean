module

public import OAI.DifferentialTopology.IncreasingExtensions
public import OAI.DifferentialTopology.UnitSphere
public import OAI.DifferentialTopology.InducedOrientations
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth radial rescaling with fixed values outside a ball. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {E : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Blow
omit [FiniteDimensional ℝ E]

/-- Perform the radial operation f. Always fix the origin. -/
def radialMap (f : ℝ → ℝ) (x : E) := (f ‖x‖/‖x‖) • x

variable {f : ℝ → ℝ} {x : E}
lemma radialMap_same {s : ℝ}
    (e : f ‖x‖= s*‖x‖) : radialMap f x = s • x := by
 by_cases h : x = 0
 · simp[h, radialMap]
 rw [radialMap, e]; field_simp

lemma norm_radialMap (e : f 0 = 0)
    (u : 0 ≤ f ‖x‖) :‖radialMap f x‖= f ‖x‖ := by
 by_cases n : x = 0
 · simp [n, radialMap, e]
 rw [radialMap, norm_smul, Real.norm_of_nonneg (by positivity)]
 field_simp

lemma radialMap_fromPolar {x : unitSphere E} {t : ℝ} (e : f 0 = 0) (p : 0 ≤ t) :
    radialMap f (fromPolar (x, t)) = fromPolar (x, f t) := by
 rw [radialMap, norm_fromPolar p]
 change (f t/t) • (t • x.val) = f t • x.val
 rw[smul_smul]
 rcases p.eq_or_lt with r|r
 · simp [←r, e]
 rw[div_mul_cancel₀ _ r.ne']

@[simp] lemma radialMap_zero (f : ℝ → ℝ) : radialMap f (0 : E) = 0 := by simp[radialMap]

lemma radialMap_inj (a : StrictMonoOn f (Ici 0)) (e : f 0 = 0) : Injective (radialMap f : E → E) := by
 intro x y s
 have m (v : E) : 0 ≤ f ‖v‖ := e.ge.trans (a.monotoneOn ((mem_Ici.mpr le_rfl)) (norm_nonneg v) (norm_nonneg v))
 have h :‖x‖=‖y‖ := a.injOn (norm_nonneg x) (norm_nonneg y)
   (by rw [←norm_radialMap e (m x), s, norm_radialMap e (m y)])
 by_cases n : y = 0
 · simpa [n] using h
 have p := norm_pos_iff.mpr n
 have : 0<f ‖y‖ := by
    rw [←e]
    exact a (mem_Ici.mpr le_rfl) p.le p
 rw [radialMap, h, radialMap] at s
 exact smul_right_injective _ (by positivity) s

end Blow

structure RadialProfile (f : ℝ → ℝ) (s : ℝ) : Prop where
 positiveSlope : 0<s
 linearNearZero:f=ᶠ[𝓝 0](fun t=>s*t)
 increasingAt :∀ r ≥ 0, IncreasingAt f r

namespace RadialProfile
variable {f : ℝ → ℝ} {s : ℝ} (a : RadialProfile f s)

include a
lemma zero : f 0 = 0 := by rw[a.linearNearZero.eq_of_nhds, mul_zero]

lemma mono : StrictMonoOn f (Ici 0) := IncreasingAt.along (convex_Ici _) a.increasingAt

lemma localDiffeoAt (x : E) :
    LocalDiffeoAt (radialMap f) x := by
 by_cases n : x = 0
 · have i := iso_smul (iso_one E) a.positiveSlope.ne'
   apply (LocalDiffeoAt.of_iso (SmoothAt.lin (s • (1:E→L[ℝ] E)) x) (by rw[differential_lin];exact i)).congrNear
   rw[n]; have q : Tendsto (norm : E → ℝ) (𝓝 (0 : E)) (𝓝 0) := by simpa [ContinuousAt] using continuous_norm.continuousAt (x := (0 : E))
   filter_upwards [q.eventually a.linearNearZero] with v p
   exact radialMap_same p
 have : Nonempty (unitSphere E) := ⟨normalize n⟩
 have w : 0<‖x‖ := by positivity
 have r : 0<f ‖x‖ := a.zero.ge.trans_lt (a.mono (mem_Ici.mpr le_rfl) w.le w)
 have c := (((localDiffeoAt_toPolar n).join ((LocalDiffeoAt.id (radialDirection x)).prodMap (a.increasingAt _ w.le).localDiffeoAt)).join
    (localDiffeoAt_fromPolar (q := (radialDirection x, f ‖x‖)) r))
 apply c.congrNear
 filter_upwards with u
 exact ((congrArg (radialMap f) (fromPolar_lift u).symm).trans (radialMap_fromPolar a.zero (norm_nonneg _)))

lemma diffeoOn : DiffeoOn (radialMap f : E → E) univ :=
    ⟨fun _ _ => a.localDiffeoAt _, (radialMap_inj a.mono a.zero).injOn⟩

lemma diffeo (h :∀ r ≥ 0, ∃ t ≥ 0, f t ≥ r) : IsDiffeomorphism (radialMap f : E → E) := by
 refine ⟨a.localDiffeoAt, radialMap_inj a.mono a.zero,?_⟩
 intro x
 by_cases n : x = 0
 · exact ⟨0, (radialMap_zero _).trans n.symm⟩
 obtain ⟨t, w, e⟩ := h ‖x‖ (norm_nonneg x)
 obtain ⟨r, l, m⟩ := intermediate_value_Icc w (f := f)
      (fun _ j => (a.increasingAt _ j.1).smoothAt.continuousAt.continuousWithinAt)
      ⟨by rw [a.zero]; exact norm_nonneg _, e⟩
 have : Nonempty (unitSphere E) := ⟨normalize n⟩
 exact ⟨fromPolar (radialDirection x, r), (radialMap_fromPolar a.zero l.1).trans (by rw[m]; exact scale_radialDirection x)⟩

lemma diffeo_of_eventually_eq_id {r : ℝ} (v :∀ u>r, f u = u) :
    IsDiffeomorphism (radialMap f : E → E) :=
 a.diffeo <| by
    intro q h
    obtain ⟨u, y⟩ := exists_gt (max q r)
    obtain ⟨b, i⟩ := max_lt_iff.mp y
    exact ⟨u, le_of_lt (h.trans_lt b), by rw[v _ i]; exact b.le⟩

end RadialProfile

@[fun_prop] lemma smoothAt_ramp (t : ℝ) : SmoothAt Real.smoothTransition t :=.of_contDiff Real.smoothTransition.contDiff

lemma smoothTransition_mem (t : ℝ) : Real.smoothTransition t ∈ timeInterval :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Linear interpolation in t. -/
def interpolateProfile (f : ℝ → ℝ) (t : ℝ) (r : ℝ) := (1-t)*r+t*f r
lemma lerp_pos {x t : ℝ} (p : 0<x) (q : t ∈ timeInterval) :
    0<(1-t)+t*x := by rcases q.1.eq_or_lt with h|h <;> nlinarith [q.2]

namespace RadialProfile
variable {f : ℝ → ℝ} {s : ℝ} (a : RadialProfile f s)

include a
lemma radialProfile_interpolateProfile {t : ℝ} (q : t ∈ timeInterval) :
    RadialProfile (interpolateProfile f t) ((1-t)+t*s) where
 positiveSlope := lerp_pos a.positiveSlope q
 linearNearZero := a.linearNearZero.mono (by intros x e; rw[interpolateProfile, e]; ring)
 increasingAt := by
    intro r p
    have h := (a.increasingAt _ p).smoothAt
    unfold interpolateProfile
    refine ⟨by fun_prop,?_⟩
    simpa [differentialProc, tangentProjection_eq_id] using lerp_pos (a.increasingAt _ p).positiveDerivative q

lemma smoothAt_interpolateProfile (p : ℝ×E) :
    SmoothAt (fun z : ℝ×E => radialMap (interpolateProfile f z.1) z.2) p := by
 -- The radial map respects interpolation.
 have i :∀ (x : E) (t : ℝ), radialMap (interpolateProfile f t) x = (1-t) • x+t • radialMap f x := by
    intro x t
    by_cases n : x = 0
    · simp [n]
    rw[radialMap, interpolateProfile, add_div, mul_div_cancel_right₀ _ (by positivity),
       add_smul, radialMap, mul_div_assoc, mul_smul]
 simp_rw [i]
 have := (a.localDiffeoAt p.2).smoothAt
 fun_prop

lemma ambientIsotopy {R : ℝ} (v :∀ r>R, f r = r) :
    IsAmbientIsotopyEnd (IsDiffeomorphism.toHomeomorph (a.diffeo_of_eventually_eq_id (E := E) v)) (closedBall (0 : E) R) := by
 let h (z : ℝ×E) := radialMap (interpolateProfile f (Real.smoothTransition z.1)) z.2
 refine ⟨h,?_,?_,?_, closedBall _ R, isCompact_closedBall .., Subset.rfl,?_⟩
 · refine IsDiffeomorphism.track (h := h) (fun t =>
      (a.radialProfile_interpolateProfile (smoothTransition_mem t)).diffeo_of_eventually_eq_id (r := R) ?_) ?_
   · intro r p; rw [interpolateProfile, v _ p]; ring
   intro p
   exact (show SmoothAt (fun z : ℝ×E => (Real.smoothTransition z.1, z.2)) p from by fun_prop).thenComp (a.smoothAt_interpolateProfile _)
 · intro x; exact (radialMap_same
     (by simp[Real.smoothTransition.zero, interpolateProfile] : interpolateProfile f (Real.smoothTransition 0) ‖x‖= 1*‖x‖)).trans (one_smul _ _)
 · intro x
   change _ = radialMap f x
   simp[h, Real.smoothTransition.one, radialMap, interpolateProfile]
 · intro t x m
   rw [mem_closedBall_zero_iff, not_le] at m
   exact (radialMap_same (by rw [interpolateProfile, v _ m]; ring
      : interpolateProfile f (Real.smoothTransition t) ‖x‖= 1*‖x‖)).trans (one_smul _ _)
end RadialProfile

/-- Uniform radial shrinking. -/
lemma shrink_family {d R s : ℝ} (p : 0 ≤ d) (b : d<R) (u : 0<s) (v : s*d<R) :
    ∃f, RadialProfile f s ∧ EqOn f id (Ioi R) ∧ f=ᶠ[𝓝ˢ (Icc 0 d)](fun r=>s*r) :=by
 have c : (fun r => s*r) '' Icc 0 d ⊆ Iio R := by
    rintro _ ⟨x, h, rfl⟩
    exact (mul_le_mul_of_nonneg_left h.2 u.le).trans_lt v
 obtain ⟨_, hi, w⟩ := increasingAt_extend isCompact_Icc (convex_Icc (0 : ℝ) d) isOpen_Iio (convex_Iio R)
   (fun _ h => h.2.trans_lt b) (fun x _ => IncreasingAt.scale u x) (mapsTo_iff_image_subset.mpr c)
 exact ⟨_, ⟨u, w.filter_mono (nhds_le_nhdsSet (show 0 ∈ Icc (0 : ℝ) _ from left_mem_Icc.mpr p)), fun r _ => hi.increasingAt r⟩,
    fun x h => hi.fixed_outside x (show ¬x<R from not_lt.mpr (le_of_lt h)), w⟩

end DifferentialTopology

end

end

end OAI

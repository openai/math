module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.Read
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxShell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Defs

/-!
# Simultaneous steering: launch stencils and the radial pedestal

For low-mode steering of the two horizons, we will probe with brightness
supported in an unlit launch band, writing it as (fixed pedestal)² ×
(signed stencil). By also exciting the pure pedestal, we can arrange
positivity of the stencil. The shape is adapted to convex mixing along
a shelf where we need actual square roots of brightness.
Final contract `API` proved in `Solve`.
SB independent; cf. PRS I.E.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter
open scoped Topology _root_.ContDiff FastInstances

open Render Render.Gas

/-- A bounded smooth stationary multiplier for launch brightness or its square root. -/
structure Stencil (b : Launch) : Prop where
  css : IsCSS b
  profile (x p) : chi (rad p) ≠ 0 → b x p = b x (dir p)
  cd {x p} : x ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry b) (x, p)
  bounded : ∃ M, ∀ x p, |b x p| ≤ M

variable {a b : Launch}

namespace Stencil

protected theorem const (c : ℝ) : Stencil (fun _ _ => c) where
  css _ _ := rfl
  profile _ _ _ := rfl
  cd _ := contDiffAt_const
  bounded := ⟨_, fun _ _ => le_rfl⟩

protected theorem add (ha : Stencil a) (hb : Stencil b) : Stencil (a + b) where
  css := ha.css.add hb.css
  profile x p h := congrArg₂ (· + ·) (ha.profile x p h) (hb.profile x p h)
  cd h := (ha.cd h).add (hb.cd h)
  bounded := by
    obtain ⟨M, hM⟩ := ha.bounded
    obtain ⟨N, hN⟩ := hb.bounded
    exact ⟨_, fun x p => (abs_add_le ..).trans (add_le_add (hM x p) (hN x p))⟩

protected theorem smul (hb : Stencil b) (r : ℝ) : Stencil (r • b) where
  css := hb.css.smul r
  profile x p h := congrArg (r * ·) (hb.profile x p h)
  cd h := (hb.cd h).const_smul r
  bounded := by
    obtain ⟨M, hM⟩ := hb.bounded
    refine ⟨|r| * M, fun x p => ?_⟩
    change |r * b x p| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM x p) (abs_nonneg _)

/-- Multiplying a masked launch by a stencil. -/
theorem phase_mul {k : ℕ} (hb : Stencil b) (ha : IsPhase k ∞ a) (hk : k ≠ 0) :
    IsPhase k ∞ (a * b) where
  at_zero := by rw [Pi.mul_apply, ha.at_zero, zero_mul]
  contDiffAt h := (ha.contDiffAt h).mul (hb.cd h)
  profile x p := by
    change a x p * b x p = _ * (_ * _)
    rw [ha.profile x p, mul_assoc]
    by_cases h : chi (rad p) = 0
    · rw [h, zero_pow hk, zero_mul, zero_mul]
    · rw [hb.profile x p h]

end Stencil

theorem css_mul (ha : IsCSS a) (hb : IsCSS b) : IsCSS (a * b) :=
  fun r hr => congrArg₂ (· * ·) (ha r hr) (hb r hr)

/-! ## Extension by a taper -/

/-- A function of position and momentum directions, extended with a
radial momentum taper. -/
def extend (f : V 3 × V 3 → ℝ) (taper : ℝ → ℝ) : Launch :=
  by classical exact fun x p => if x = 0 then 0 else taper (rad p) * f (dir x, dir p)

section
variable {f : V 3 × V 3 → ℝ} {tp : ℝ → ℝ}

theorem css_extend : IsCSS (extend f tp) := by
  intro r hr
  funext x p
  rw [dilate_apply, extend, extend, dir_smul hr]
  simp [hr.ne']

theorem extend_eq {x p} (hx : x ≠ 0) :
    extend f tp x p = tp (rad p) * f (dir x, dir p) := by
  rw [extend, ite_eq_right hx]

theorem extend_zero : extend f tp 0 = 0 := by
  funext p
  rw [extend, ite_eq_left rfl]; rfl

theorem cd_extend
    (df : ∀ n w, rad n = 1 → rad w = 1 → ContDiffAt ℝ ∞ f (n, w))
    (dtp : ContDiff ℝ ∞ tp) (h0 : tp =ᶠ[𝓝 0] 0)
    {x p} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (extend f tp)) (x, p) := by
  have hx' : ∀ᶠ z in 𝓝 (x, p), z.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually_ne hx
  by_cases hp : p = 0
  · subst p
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have v : Tendsto (fun z => rad z.2) (𝓝 (x, (0 : V 3))) (𝓝 0) :=
      rad_zero ▸ (continuous_rad.comp continuous_snd).continuousAt
    filter_upwards [hx', v.eventually h0] with z hz hz0
    rw [Function.uncurry_apply_pair, extend_eq hz, hz0, Pi.zero_apply, zero_mul]
  · have d : ContDiffAt ℝ ∞ (fun z => tp (rad z.2) * f (dir z.1, dir z.2)) (x, p) :=
      (dtp.contDiffAt.comp (x, p) ((contDiffAt_rad hp).comp (g := rad) _ contDiffAt_snd)).mul
        ((df _ _ (rad_dir hx) (rad_dir hp)).comp (g := f) (x, p)
          (((contDiffAt_dir hx).comp (g := dir) _ contDiffAt_fst).prodMk
            ((contDiffAt_dir hp).comp (g := dir) _ contDiffAt_snd)))
    exact d.congr_of_eventuallyEq (hx'.mono fun _ hz => extend_eq hz)

theorem phase_extend
    (df : ∀ n w, rad n = 1 → rad w = 1 → ContDiffAt ℝ ∞ f (n, w)) :
    IsPhase 1 ∞ (extend f chi) where
  at_zero := extend_zero
  contDiffAt hx := by
    refine cd_extend df contDiff_chi ?_ hx
    filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 4)] with r hr
    exact not_ne_iff.mp fun h => hr.asymm (chi_support h).1
  profile x p := by
    by_cases hx : x = 0
    · rw [hx, extend_zero]; simp
    rw [extend_eq hx, extend_eq hx, pow_one]
    by_cases hp : p = 0
    · simp [hp]
    rw [rad_dir hp, dir_dir, chi_one, one_mul]

theorem stencil_extend
    (df : ∀ n w, rad n = 1 → rad w = 1 → ContDiffAt ℝ ∞ f (n, w)) :
    Stencil (extend f mask) where
  css := css_extend
  cd hx := by
    refine cd_extend df contDiff_mask ?_ hx
    filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    exact not_ne_iff.mp fun h => hr.asymm (mask_support h).1
  profile x p h := by
    by_cases hx : x = 0
    · rw [hx, extend_zero]; rfl
    by_cases hp : p = 0
    · rw [hp, dir_zero]
    rw [extend_eq hx, extend_eq hx, mask_one_of_chi h, rad_dir hp, dir_dir, mask_one]
  bounded := by
    obtain ⟨M, hM⟩ := ((isCompact_rad_eq 1).prod
      (isCompact_rad_eq 1)).exists_bound_of_continuousOn (f := f)
        (fun z hz => (df _ _ hz.1 hz.2).continuousAt.continuousWithinAt)
    refine ⟨max M 0, fun x p => ?_⟩
    by_cases hx : x = 0
    · simp [hx, extend_zero]
    rw [extend_eq hx]
    by_cases hp : p = 0
    · simp [hp]
    rw [abs_mul, abs_of_nonneg (mask_nonneg _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (mask_le_one _)).trans
    exact (hM (dir x, dir p) ⟨rad_dir hx, rad_dir hp⟩).trans (le_max_left ..)

end

/-! ## Fixed pedestal -/

def fringe : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem fringe_support {x} (h : fringe x ≠ 0) : |x| < 1 / 2 := by
  change x ∈ Function.support ⇑fringe at h
  rwa [fringe.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h

theorem fringe_one {x : ℝ} (h : |x| ≤ 1 / 4) : fringe x = 1 := by
  apply fringe.one_of_mem_closedBall
  rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]

/-- Fixed launch pedestal, spherically symmetric, cut off by `fringe` in the
radial component of momentum direction. -/
def pedestal : Launch := extend (fun z => fringe (z.1 ⬝ᵥ z.2)) chi

theorem css_pedestal : IsCSS pedestal := css_extend

theorem phase_pedestal : IsPhase 1 ∞ pedestal := phase_extend
  (fun _ _ _ _ => fringe.contDiff.contDiffAt.comp _ (contDiffAt_fst.dotProduct contDiffAt_snd))

theorem Stencil.css_pedestal_sq_mul (hb : Stencil b) : IsCSS (pedestal ^ 2 * b) := by
  rw [sq]
  exact css_mul (css_mul css_pedestal css_pedestal) hb.css

theorem Stencil.phase_pedestal_sq_mul (hb : Stencil b) : IsPhase 2 ∞ (pedestal ^ 2 * b) := by
  rw [sq]
  exact hb.phase_mul (phase_pedestal.mul phase_pedestal) (by decide)

/-! ## Steering interface -/

open Spec Bichar Cyl
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-- Covariant stress from rendering pedestal² × b. -/
def beam (g : Fabric) (b : Launch) : Met := fun x =>
  Gas.tensor (met g x) (phys (light g (pedestal ^ 2 * b)) x)

/-- Simultaneous linear steering at a single strong model.

Under gentleness and spectral hypotheses, we may take **positive**
stencil, forcing by the corresponding beam in the stationary
linearized equation, so as to obtain a solution giving a good wind
reading (on both sides). It's component zero of the real pair that
we use. `h'` represents the same metric perturbation in the
`Fabric` format.

Also, pedestal is on a dark launch band. -/
class API : Prop where
  dark (B : Box) : B.High 100 → pedestal * B.launch = 0
  steer {n} (hn : 100 ≤ n) {B : Box} {test} :
    Spec.Sound test → B.High (n + 200) → Damping.Gentle (n + 150) B.g →
    |B.p.b false - B.p.b true| < 0.001 →
    (∃ i, B.p.AxisPass test i ∧ ∀ k : ℕ, 2 * B.p.b i ≠ k) →
    ∃ (b : Launch) (T : Fin 2 → Met) (h : Fin 2 → Motion),
      Stencil b ∧ (∀ x p, 1 ≤ b x p) ∧
      T 0 = beam B.g b ∧
      WaveSolution n 0 (background B) T h ∧
      ∀ h' : Fabric, (∀ x ∈ X, ContDiffAt ℝ 3 h' x) →
        (∀ x ∈ X, met h' x = (h 0).g x) → Eye.GoodRead B.g h'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer

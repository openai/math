module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Floe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Amplitude model

Shared by `RecipeRaw` (construct explicit amplitude) and `Ripple`
(abstract estimates). At a positive-radius output point, `RangeOK`
ensures the value at zero of input fields is immaterial.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge

set_option autoImplicit false
open scoped Accelerate

open scoped Est Price
open Filter Topology MeasureTheory Metric

/-- Velocity domain. -/
abbrev wide : Set (X 4) := closedBall 0 100000

/-- Point to read from. -/
def foot (y : X 4) (t : ℝ) (v : X 4) : X 4 := y - t • (len y • v)

/-- Operator from amplitude. -/
def act {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : X 4 → ℝ → X 4 → F) (f : X 4 → ℝ) (y : X 4) : F :=
  ∫ t in unitInterval, ∫ v in wide, f (foot y t v) • A y t v

/-- Dimensionless left symbol. -/
def mark (A : X 4 → ℝ → X 4 → ℝ) (z : X 4 × X 4) : ℂ :=
  ∫ t in unitInterval, ∫ v in wide, Torus.wave (-(t • z.2)) v * A z.1 t v

/-- Allowed reach: we require this on the support at positive radius. -/
structure RangeOK (y : X 4) (t : ℝ) (v : X 4) : Prop where
  vel : v ∈ wide
  lower : len y ≤ 5 * len (foot y t v)
  upper : len (foot y t v) ≤ 2000 * len y

variable {r : ℝ} {y : X 4} {n : ℕ∞}

theorem wide_cpt : IsCompact wide := isCompact_closedBall _ _

theorem foot_scale (hr : 0 < r) (y t v) :
    foot (r • y) t v = r • foot y t v := by
  unfold foot
  rw [smul_sub, len_smul, abs_of_pos hr, mul_smul, smul_comm t r]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Plug the hole at the origin at a specified scale, without changing what
an observer near `y` reads at landing points. Done for families with limits as
well as single inputs. -/
theorem floe_plug {f : ❄ (X 4 → F)} (hf : ∀ x, x ≠ 0 → Floe n f x)
    (hy : y ≠ 0) :
    ∃ g : ❄ (X 4 → F), (∀ x, Floe n g x) ∧
      ∀ᶠ z in 𝓝 y, ∀ x, len z ≤ 5 * len x → ∀ [Flake], f x = g x := by
  have hc : len (0 : X 4) < len y / 10 := by rw [len_zero]; positivity
  obtain ⟨d, hd, hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (continuous_len.continuousAt.eventually (gt_mem_nhds hc))
  let b : ContDiffBump (0 : X 4) := ⟨d/2, d, half_pos hd, half_lt_self hd⟩
  refine ⟨fun x => (1 - b x) • f x, fun x => ?_, ?_⟩
  · by_cases hx : x = 0
    · subst x
      have hz : ∀ᶠ z in 𝓝 (0 : X 4), ∀ᶠ w in 𝓝 z, b w = 1 :=
        eventually_eventually_nhds.mpr b.eventuallyEq_one
      refine (Floe.fixed (f := fun _ => 0) (by est)).congr
        (b.eventuallyEq_one.mono fun y hy => by simp [hy]) ?_
      intro z hcz
      evt [hcz.ev hz] with hz
      exact hz.mono fun y hy => by simp [hy]
    · exact (Floe.fixed (contDiffAt_const.sub b.contDiffAt)).smul (hf x hx)
  · filter_upwards [continuous_len.continuousAt.eventually
      (le_mem_nhds (half_lt_self (len_pos.mpr hy)))] with z hz x hx
    change len y / 2 ≤ len z at hz
    have lower : len y / 10 ≤ len x := by price only [hz, hx]
    have ho : b.rOut ≤ dist x 0 := le_of_not_ge (fun h => (hb h).not_ge lower)
    simp [b.zero_of_le_dist ho]

theorem plug {f : X 4 → F} (hf : ∀ x, x ≠ 0 → CAt n f x)
    (hy : y ≠ 0) :
    ∃ g : X 4 → F, (∀ x, CAt n g x) ∧
      ∀ᶠ z in 𝓝 y, ∀ x, len z ≤ 5 * len x → f x = g x := by
  obtain ⟨g, hg, he⟩ := floe_plug (fun x hx => Floe.fixed (hf x hx)) hy
  exact ⟨@g noon, fun x => (hg x).reg, he.mono fun _ h x hx => @h x hx noon⟩

theorem act_local {A : X 4 → ℝ → X 4 → F} {f g : X 4 → ℝ}
    (h : ∀ t ∈ unitInterval, ∀ v, A y t v ≠ 0 → f (foot y t v) = g (foot y t v)) :
    act A f y = act A g y := by
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => integral_congr_ae
    (.of_forall fun v => ?_)
  dsimp only
  by_cases ha : A y t v = 0
  · simp [ha]
  · rw [h t ht v ha]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge

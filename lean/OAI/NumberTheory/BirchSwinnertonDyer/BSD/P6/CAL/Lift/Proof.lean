module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Tilt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Stabilizer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Song
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Unfolding

/-!
# Results on the theta integral and integration

By `lift_diagonal`, the truncated integrals of `h * diag` converge to
four times the value of the Green function at `cm`.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

/-- Invariant harmonic function bounded below at the cusps. -/
theorem constant (r : ℍ → ℝ)
    (hr : ∀ γ ∈ grp, ∀ z, r (γ • z) = r z)
    (hh : ∀ z : ℍ, InnerProductSpace.HarmonicAt (r ∘ ofComplex) z)
    (hc : ∀ γ : SL(2,ℤ), ∃ C, ∀ᶠ z : ℍ in atImInfty, C ≤ r (γ • z))
    (x y : ℍ) :
    r x = r y := by
  exact Engine.constant r hr hh hc x y

/-! ## Integral tools -/

variable {F G g f h : ℍ → ℂ} {c : ℂ}

theorem trunc_add (hF : Continuous F) (hG : Continuous G) (T : ℝ) :
    trunc T (fun z => F z + G z) = trunc T F + trunc T G := by
  exact Engine.trunc_add hF hG T

theorem trunc_const_mul (T : ℝ) (a : ℂ) (F : ℍ → ℂ) :
    trunc T (fun z => a * F z) = a * trunc T F :=
  integral_const_mul ..

theorem trunc_anti (hF : Continuous F) (hi : Invariant grp 0 F)
    (hd : ∀ z, F (deck • z) = - F z) (T : ℝ) :
    trunc T F = 0 := by
  exact Engine.trunc_anti hF hi hd T

theorem integrableOn_stripe (hg : Continuous g)
    (hb : ∃ C, ∀ z : ℍ, ‖g z‖ ≤ C * min (z.im^2) 1) :
    IntegrableOn g stripe := by
  exact Engine.integrableOn_stripe hg hb

theorem unfolding (hF : Continuous F)
    (hg : Continuous g) (hp : Period 1 g) (hi : IntegrableOn g stripe)
    (hs : ∀ z : ℍ, HasSum (fun r : Row => g (stair r • z)) (2 * F z)) :
    Tendsto (fun T => trunc T F) atTop
      (𝓝 (∫ t : ℝ in Ioi 0, band t g / (t : ℂ)^2)) := by
  exact Engine.unfolding hF hg hp hi hs

theorem reg_tendsto (hs : Shadow c f h) (hF : Safe (fun _ : Unit => F)) :
    Tendsto (fun T => trunc T (fun z => h z * F z)) atTop
      (𝓝 (reg (fun z => h z * F z))) := by
  exact Engine.reg_tendsto hs hF

theorem reg_analytic (hs : Shadow c f h) {s : Set ℂ} (ho : IsOpen s)
    (P : ℂ → ℍ → ℂ)
    (hp : Safe (fun w : s => P w))
    (ha : ∀ z, AnalyticOnNhd ℂ (fun w => P w z) s) :
    AnalyticOnNhd ℂ (fun w => reg (fun z => h z * P w z)) s := by
  exact Engine.reg_analytic hs ho P hp ha

/-- Adjointness; identifies limits up to a factor if they exist. -/
theorem shadow_stokes (hs : Shadow c f h)
    (hf : Continuous f)
    (hd : Draws F (fun z => G z / (z.im : ℂ)^2))
    (hi : Invariant grp 2 F)
    (hF : Safe (fun _ : Unit => F)) :
    Tendsto (fun T => trunc T (fun z => h z * G z) +
      c * trunc T (fun z => (z.im : ℂ)^2 * F z * conj (f z))) atTop (𝓝 0) := by
  exact Engine.shadow_stokes hs hf hd hi hF

/-! ## Theta -/

theorem theta_qseries : QSeries 1 theta normCount := by
  exact Engine.theta_qseries

theorem normCount_growth : PolyGrowth normCount := by
  exact Engine.normCount_growth

theorem theta_controlled : Controlled theta :=
  theta_qseries.controlled zero_lt_one normCount_growth

theorem theta_inversion {z w : ℍ}
    (hw : (w : ℂ) = -1 / (7 * (z : ℂ))) :
    theta w = -ii * Real.sqrt 7 * (z : ℂ) * theta z := by
  exact Engine.theta_inversion hw

/-- Green value as a theta integral. -/
theorem lift_diagonal (hs : Shadow c f h) (hf : IsCuspForm grp 2 f)
    {G : ℍ → ℝ} (hg : Peals G) :
    Tendsto (fun T => trunc T (fun z => h z * diag z)) atTop
      (𝓝 (4 * (G cm : ℂ))) := by
  exact Engine.lift_diagonal hs hf hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift

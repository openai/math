module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Device
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Detector.SecondDetector
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Device pulses (V K6.3–4)

To make a detector, design incident profiles: coefficients for two
fixed polarization inputs. Their effect on tests will be specified
as a smooth time-dependent bilinear form. This file: requirements;
construction in Quartic.Gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
@[expose] public section
noncomputable section

open ER Set Filter Topology

abbrev Profile := X 4 → Fin 2 → ℂ
abbrev Columns := X 4 → Fin 2 → Ten ℝ

/-- Incoming amplitude in aligned coordinates. -/
def incident (v : Columns) (u : Profile) (t : ℝ) (d : X 3) : Ten ℂ :=
  ∑ i, (u (X.cons t d) i) • fun j => Complex.ofReal (v (X.cons t d) i j)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Forms (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ → E →L[ℝ] E →L[ℝ] ℝ

/-- A pulse localized near `(t₀, s.d)`, and the bilinear form it realizes.
Testing uses `ev d` as evaluation functional in direction `d`. -/
structure Pulse (g : ℝ → Ten ℝ) (t₀ : ℝ) (s : Detector) (v : Columns)
    (ev : X 3 → E →L[ℝ] ℝ) (δ : ℝ) (u : Profile) (L : Forms E) : Prop where
  profile : COn ⊤ u univ
  loc : ∀ x, u x ≠ 0 → |x 0 - t₀| ≤ δ ∧ len (X.tail x - s.d) ≤ δ
  circular : ∀ t, ∀ d ∈ shell 3, Circular (g t) d (incident v u t d)
  smooth : COn ⊤ L univ
  duration : ∀ t, δ < |t - t₀| → L t = 0
  tested : ∀ t x y, L t x y =
    device (g t) (incident v u t) (ev · x) (ev · y)

open MeasureTheory

def dutyBase (t : ℝ) := Real.smoothTransition (1 - t ^ 2)

theorem dutyBase_smooth : ContDiff ℝ (⊤ : ℕ∞) dutyBase :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem dutyBase_zero (t : ℝ) (h : 1 < |t|) : dutyBase t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, ← sq_abs, ← one_pow 2]
    exact pow_le_pow_left₀ zero_le_one h.le _)

def dutyMass : ℝ := ∫ t, dutyBase t ^ 4

theorem dutyMass_pos : 0 < dutyMass := by
  have hc := (dutyBase_smooth.pow 4).continuous
  refine integral_pos_of_integrable_nonneg_nonzero hc ?_ ?_ (x := 0) (by simp [dutyBase])
  · apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Icc (-1) 1) isCompact_Icc
    intro t ht
    exact abs_le.mp (le_of_not_gt fun h => ht (by simp [dutyBase_zero t h]))
  · intro t
    change 0 ≤ dutyBase t ^ 4
    positivity

/-- Fixed smooth duty weight of mass one, supported in [-1,1]. -/
def duty (t : ℝ) : ℝ := dutyBase t ^ 4 / dutyMass

theorem duty_smooth : ContDiff ℝ (⊤ : ℕ∞) duty :=
  (dutyBase_smooth.pow 4).div_const _

theorem duty_nonneg (t : ℝ) : 0 ≤ duty t :=
  div_nonneg (by positivity) dutyMass_pos.le

theorem duty_zero (t : ℝ) (h : 1 < |t|) : duty t = 0 := by
  simp [duty, dutyBase_zero t h]

theorem integral_duty : (∫ t, duty t) = 1 :=
  (integral_div _ _).trans (div_self dutyMass_pos.ne')

/-- Pulses of short duty approaching a signed detector gain. More precisely
`δ • L` approaches `-a` times rescaled duty shape times the rank-one detector form,
uniformly in time in operator norm. Also: subpower bounds through every
fixed derivative order for the profiles and forms, and subpower shortening. -/
structure Tuned (K : Scale) (g : ℝ → Ten ℝ) (t₀ : ℝ) (s : Detector) (v : Columns)
    (ev : X 3 → E →L[ℝ] ℝ) (a : ℝ) (δ : ℋ ℝ) (u : ℋ Profile) (L : ℋ (Forms E)) : Prop where
  pulse : Ev (Pulse g t₀ s v ev δ u L)
  positive : Ev (0 < δ)
  short : ∀ ε : ℝ, 0 < ε → Ev (δ < ε)
  slow : K.Mag 0 δ
  profile : ∀ x : ℋ (X 4), K.g.Sym ⊤ u x 1 1
  forms : ∀ t : ℋ ℝ, K.g.Sym ⊤ L t 1 1
  close : ∀ ε : ℝ, 0 < ε → Ev (∀ t : ℝ,
    ‖δ • L t + (a * duty ((t - t₀) / δ)) •
      (s.test ev).smulRight (s.test ev)‖ < ε)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

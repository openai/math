module

public import OAI.NumberTheory.HeckeWeil.AR.Call
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Set
open scoped ENNReal unitInterval

/-- Scalar transform with strike s. -/
def strike (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ t, max (t - s) 0 ∂μ

/-- Calls encode a distribution, via secant slopes testing tail probabilities.
For fixed mass and first moment, call dominance implies second moment increase
(strict for distinct distributions). -/
class StrikeAPI : Prop where
  strike_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : Integrable (fun t => t) μ) (hν : Integrable (fun t => t) ν)
      (h : ∀ s, strike μ s = strike ν s) :
    μ = ν
  strike_secant {μ : Measure ℝ} [IsFiniteMeasure μ]
      (hμ : Integrable (fun t => t) μ) {s t : ℝ} (h : s < t) :
    (strike μ s - strike μ t) / (t - s) ∈ Icc (μ.real (Ici t)) (μ.real (Ioi s))
  strike_dominance {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : Integrable (fun t => t ^ 2) μ) (hν : Integrable (fun t => t ^ 2) ν)
      (h₀ : μ.real univ = ν.real univ) (h₁ : (∫ t, t ∂μ) = ∫ t, t ∂ν)
      (h : ∀ s, strike μ s ≤ strike ν s) :
    μ = ν ∨ (∫ t, t ^ 2 ∂μ) < ∫ t, t ^ 2 ∂ν

export StrikeAPI (strike_ext strike_secant strike_dominance)

section
variable {X : Type*} [WBT X]

/-- Displacement distribution (from `x` to `y`), specified by its calls. -/
def displ (x y : X) : Measure ℝ :=
  Classical.epsilon fun μ => IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
    ∀ s, call x y s = strike μ s

/-- Twice the total area of calls in both directions on positive strikes. -/
def area (x y : X) : ℝ :=
  2 * ∫ s in Ioi 0, call x y s + call y x s

end

/-- Displacement laws, including second moment defect criterion for tightness. -/
class LawTheory (X : Type*) [WBT X] : Prop where
  displ_finite (x y : X) : IsFiniteMeasure (displ x y)
  displ_mass (x y : X) : (displ x y).real univ = rate X
  displ_int (x y : X) : Integrable (fun t => t) (displ x y)
  displ_sq (x y : X) : Integrable (fun t => t ^ 2) (displ x y)
  displ_call (x y : X) (s : ℝ) : strike (displ x y) s = call x y s
  displ_mean (x y : X) : (∫ t, t ∂displ x y) = len y - len x
  displ_abs (x y : X) : (∫ t, |t| ∂displ x y) = d1 x y
  displ_area (x y : X) : (∫ t, t ^ 2 ∂displ x y) = area x y
  integrableOn_call (x y : X) (s : ℝ) : IntegrableOn (call x y) (Ioi s) volume
  area_le (x y : X) : area x y ≤ dist x y ^ 2
  area_eq_iff {x y : X} (hx : Tight x) : area x y = dist x y ^ 2 ↔ Tight y
  displ_self (x : X) : displ x x = ENNReal.ofReal (rate X) • Measure.dirac 0
  displ_rev (x y : X) : (displ x y).map (fun t => -t) = displ y x
  displ_shift_right (x y : X) (s : ℝ) : displ x (shift y s) = (displ x y).map (· + s)
  displ_chord (x y : X) (t : I) : displ x (chord x y t) = (displ x y).map ((t : ℝ) * ·)
  displ_le {x y : X} {s : ℝ} (h : y ≤ shift x s) : ∀ᵐ t ∂displ x y, t ≤ s
  displ_inf (x y : X) (s : ℝ) : displ x (y ⊓ shift x s) = (displ x y).map (min s)
  displ_sup (x y : X) (s : ℝ) : displ x (y ⊔ shift x s) = (displ x y).map (max s)

export LawTheory (displ_mass displ_int displ_sq displ_call displ_mean displ_abs displ_area
  integrableOn_call area_le area_eq_iff displ_self displ_rev displ_shift_right
  displ_chord displ_le displ_inf displ_sup)

attribute [instance] LawTheory.displ_finite

universe u

/-- Displacement law theory on every WBT space. -/
class DisplAPI : Prop where
  laws (X : Type u) [WBT X] : LawTheory X

attribute [instance] DisplAPI.laws

variable {X : Type*} [WBT X] [LawTheory X] {x y : X}

lemma area_eq (hx : Tight x) (hy : Tight y) : area x y = dist x y ^ 2 :=
  (area_eq_iff hx).mpr hy

lemma area_bt {B : Type*} [BT B] [LawTheory B] (x y : B) : area x y = dist x y ^ 2 :=
  area_eq (bt_tight _) (bt_tight _)

lemma displ_second (hx : Tight x) (hy : Tight y) :
    (∫ t, t ^ 2 ∂displ x y) = dist x y ^ 2 :=
  (displ_area ..).trans (area_eq hx hy)

lemma displ_unique [StrikeAPI] {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun t => t) μ) (h : ∀ s, call x y s = strike μ s) :
    displ x y = μ :=
  strike_ext (displ_int ..) hμ (fun s => (displ_call ..).trans (h s))

lemma tight_iff_second :
    Tight x ↔ (∫ t, t ^ 2 ∂displ 0 x) = size x ^ 2 := by
  rw [displ_area, ← dist_origin_left, area_eq_iff tight_zero]

end OAI.NumberTheory.HeckeWeil.AR

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APILow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APICritical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Core

/-!
# Sharpened phase estimates and soft force approximation

Compare ADS Xray, Y Early.

* `PotentialOK`: global estimates for the phase seen by hard pairs of
  waves. A sharpening improves the budget if we know more about the
  field in each time window. It suffices to control low frequencies
  and to provide a cheap ray model for the hard dyad density.
* `ImageOK`: when forming the soft force from a dispersed slot, we may
  use such a model and `lowKern` instead.
  Estimates on this low kernel including along rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Action Front MeasureTheory WGeo
open scoped Real

variable [Request] [Design] [Scene]

/-- No appreciable spectrum below the given frequency. -/
def HighBand {I : Type} (p : Hy ℝ) (x : Hy (CField I)) : Prop :=
  Confined (fun j => -(lam j)) (-p) x

variable [Pace] [Kit] [Stage] [RakeData] [Potentials] [Yard]

/-- Extra information on a field in one window, to sharpen
the budget. Two splittings:

* Improved size except for a hard wave
* Leading field modeled on rays, plus a soft field, plus a tail

Note the different frequency thresholds.
-/

structure Sharpen [Span] (i : HPane) (x : Hy RunField) : Prop where
  low : ∃ z : Hy RunField,
    Native i z (N ^ ((10 : ℝ) ^ 30 * b) / P (mark i)) ∧
    HighBand (P (mark i) * N ^ (-0.7 : ℝ)) (wavePart (x - z)) ∧ Moot (ellPart (x - z))
  model : ∃ (y sf tail : Hy RunField) (era : Hy Era),
    Ev (x = y + sf + tail) ∧
    Native i y (N ^ (1000 * Years.eta) / P (mark i)) ∧
    Native i sf (N ^ (1000 * Years.eta) / P (mark i)) ∧
    Native i tail (N ^ (-0.1 * eps) / P (mark i)) ∧
    Confined lam (P (mark i) * N ^ (-0.1 : ℝ)) (wavePart sf) ∧
    EraLaw i (wavePart y) era ∧ Cheap era (Ray.flow Yard.dome)

class PotentialOK [Press] : Prop where
  mirror : Ev (∀ [Horizon] (F : RawField) (x : RunField),
    reflectWave .wall ⊚ (potential F x).op = (potential F x).op ⊚ reflectWave .wall)
  scalar [Span] [GoodSpan] {F : Hy RawField} {x : Hy RunField}
      (hF : Motif 8 F) (rF : Ev (cbar F = F)) (hx : Acceptable x) (rx : Ev (cbar x = x)) :
    Veil.Scalar (potential F x)
  pilot [Span] [GoodSpan] {F : Hy RawField} {x : Hy RunField} {u : Hy ℝ}
      (hF : GoodForce F) (hx : Acceptable x)
      (hu : Ev (1 ≤ u ∧ u ≤ N ^ (0.000001 : ℝ)))
      (wide : ∀ i : HPane, Native i (Wide i x) (u / P (mark i))) :
    Veil.Basic (potential F x) ∧ Veil.Placed (potential F x) ∧
    Veil.LightOn (potential F x) (Ray.flow Yard.dome) ((u + N ^ b) ^ 2)
  sharp [Span] [GoodSpan] {F : Hy RawField} {x : Hy RunField}
      (hF : GoodForce F) (hx : Acceptable x)
      (wide : ∀ i : HPane, Native i (Wide i x) (N ^ (1000 * Years.eta) / P (mark i)))
      (extra : ∀ i : HPane,
        Native i (Wide i x) (N ^ ((10 : ℝ) ^ 30 * b) / P (mark i)) ∨ Sharpen i (Wide i x)) :
    Veil.LightOn (potential F x) (Ray.flow Yard.dome) (N ^ ((10 : ℝ) ^ 40 * b))

class ImageOK [Mosaic] [TieSym] [RawKit] : Prop where
  /-- Soft force via the ray model. -/
  soft [Span] [GoodSpan] {i : HPane} {y x : Hy RunField} {l : Hy ℝ} {era : Hy Era}
      (hy : Native i y l) (hd : Dispersed i (wavePart (l⁻¹ • y)))
      (hm : EraLaw i (wavePart y) era) (hc : Cheap era (Ray.flow Yard.dome))
      (hx : Player i x) (hn : RM.Near x i) :
    ‖softTerm y y x - m • Era.integral era (lowKern x)‖ ≲[faint]
      (m + P (mark i) * l ^ 2) * N ^ (-nullGain)

  low_base : Ev (∀ [Horizon],
    (∀ x : RunField, Per (lowKern x)) ∧ IsLinearMap ℂ lowKern)

  /-- Low kernel on a ray. `w` is a test weight (the flash's own energy
  does not matter). -/
  low_ray [Span] [GoodSpan] {i : HPane} {x : Hy RunField} {f : Hy Flash}
      (hx : Player i x) (hf : Ev (f.Ray (Ray.flow Yard.dome)))
      (w : Hy (ℝ → ℂ)) (hw : Ev (ContDiff ℝ 1 w))
      (h : Ev (∃ t₀ : ℝ, Function.support w ⊆ Set.Icc t₀ (t₀ + 0.01))) :
    ‖∫ t, w t * lowKern x (t, (f.path t).1) (f.path t).2‖ ≲[faint]
      √(lpNorm w 2 volume * lpNorm (deriv w) 2 volume)

  low_era [Span] [GoodSpan] {i : HPane} {x : Hy RunField} {era : Hy Era}
      (hx : Player i x) (hc : Cheap era (Ray.flow Yard.dome)) :
    ‖Era.integral era (lowKern x)‖ ≲[faint] Era.cost era

  low_lip [Span] [GoodSpan] {i : HPane} {x : Hy RunField} (hx : Player i x) :
    Ev (∀ y y' a a',
      ‖lowKern x y a‖ ≤ N ^ (1 / (c 5.6 : ℝ)) ∧
      ‖lowKern x y a - lowKern x y' a'‖ ≤
        N ^ (1 / (c 5.6 : ℝ)) * (cdist y y' + dist a a'))

  low_far [Span] [GoodSpan] {i : HPane} {x : Hy RunField} {y : Hy ESU}
      (hx : Player i x) (a : Hy S2)
      (h : ¬(arc (mark i) y.1 ≲ d ^ (-2 : ℝ)) ∨
        (RM.Near x i ∧ ¬(arc (mark i) y.1 ≲ d ^ (-0.5 : ℝ)))) :
    coarse.Little ‖lowKern x y a‖ 1

  low_medium [Span] [GoodSpan] {i : HPane} {x : Hy RunField}
      (hx : Player i x) (hm : HighBand (N ^ (zed / 50)) x)
      (y : Hy ESU) (a : Hy S2) :
    ‖lowKern x y a‖ ≲[faint] N ^ (-zed / 500)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

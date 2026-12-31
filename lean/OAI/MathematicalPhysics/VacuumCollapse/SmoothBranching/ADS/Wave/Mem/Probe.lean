module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Chant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemToneWhisk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAngle

/-!
# Probe responses in primary and ordinary cells

Reflecting proof. For probes characterized by their behavior along the
rulings, we specify properties of the exact KT response. These are used to
solve at fixed detuning by controlling both detuning shifts and gradient
column coefficients.

* `ProbePrimary`: the rank estimates in the primary cell.
* `ProbeTone`: rank in the ordinary cells; also more detailed estimates at
  excursion endpoints without satellites. We include density properties in
  the same framework as for angular synthesis, and estimates on variation
  of angular momentum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

open Ultra Pr Pack Screen Angle Piper WGeo

def Tune.Probe : Tune → Prop
  | .tap .. | .odd .. => True
  | _ => False

def Dye.deltaEar (x : Dye) : K :=
  (2 * x.beta * x.stem.can.impact 1)⁻¹

/-- Additional responses needed in making angular donors. -/
def Tune.Allowed (x : Dye) (p : Port) : Tune → Prop
  | .shove δ =>
    p.ell = mon 1 ∧ p.vert = 1 ∧ p.c ∈ Set.Icc 0.59 0.65 ∧ δ = x.deltaEar
  | _ => True

variable [Through] [Tide] [Chime]

/-- The two-block rank criterion. -/
structure Stem.Voice (s : Stem) (primary : Bool) (r : ℝ) (ell : K) (table : Word)
    (R : Reed) : Prop where
  spaced : R.Spaced s.can table
  sound {t : Tune} {χ} :
    t.Probe → t.Play s.can r ell χ →
    R.sound s.can ell t (s.reply primary t χ)

namespace Dye

/-- Variation of body radiation density. -/
def note (x : Dye) (t : Tune) (χ : Signal) : KS2 → K :=
  x.stem.bodyRead (x.stem.dρ (x.stem.reply false t χ).y)

/-- Uncorrected donor density. -/
def roundRead (x : Dye) (σ : K) : KS2 → K :=
  σ⁻¹ • (x.stem.bodyRead x.stem.ρ - x.note .sky 0)

/-- Additional criteria for making angular donors. -/
structure Encore (x : Dye) (p : Port) (σ : K) (r : ℝ) (B : KS2 → K)
    (R : Reed) : Prop where
  active : x.stem.Active 1 ∧ x.stem.Active 2
  sound {t : Tune} {χ} :
    t.Allowed x p → t.Play x.stem.can r p.ell χ →
    R.sound x.stem.can p.ell t (x.stem.reply false t χ)
  momentum {t : Tune} {χ} :
    t.Allowed x p → t.Play x.stem.can r p.ell χ →
    High 0 (x.beta • x.stem.dΩ (x.stem.reply false t χ).y -
      match t with
      | .shove _ => x.stem.body 2
      | _ => 0)
  clean : Clean false p.ell p.vert B (x.roundRead σ)
  add_tap {i t χ a} :
    (Tune.tap i t).Play x.stem.can r p.ell χ → a * K.sqrt K.logSize ≲ₖ[haze] 1 →
    Clean false p.ell p.vert B (x.roundRead σ + a • x.note (.tap i t) χ)
  probe {t : Tune} {χ a} :
    t.Probe → t.Play x.stem.can r p.ell χ → High 0 (a : K) →
    Lint p.ell (a • x.note t χ)
  hush {χ} :
    Tune.hush.Play x.stem.can r p.ell χ → Lint p.ell (x.note .hush χ)
  shove {δ} :
    (Tune.shove δ).Allowed x p → Lint p.ell (x.note (.shove δ) 0)

end Dye

section
variable [Book] [Prime]

class ProbePrimary : Prop where
  get : ∃ table R, Prime.stem.Voice true (1-a₀) plume table R

end

open Palette

variable [Palette] [PaletteAngle]

class ProbeTone where
  table : Word
  static : table 6 = 0
  get {p : Port} {t σ r} :
    p.Admits → t ∈ road → σ ∈ pond → ExactPrice r p.ell → ∀ α,
    let x := go p t σ α
    x.stem.Active 6 ∧
    ∃ R, x.stem.Voice false r p.ell table R ∧
      (p.ts = 0 → t = 1 → α = 0 →
        x.Encore p σ r (PaletteAngle.broad p.ell p.ts) R)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

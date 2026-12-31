module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.Plot

/-!
# Low ingredients and track profiles (Beam)

All traces use **literal tensor displacement in cylinder coordinates** at a
reference section. The label parametrization can change between ends of a
track. Profile arguments are in width units; `K.Rapid d c` uses the actual
**label cap** (`d` typically field cap minus a; as elsewhere,
negative caps count as zero); `c` is cost, i.e. *minus*
size exponent in K, not size exponent in H.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Fifth

/-- Low fields: increments (metric at `g0`, two settings relative to `gStar`;
see `Fifth.LF` module). -/
abbrev LF := X 4 → ER.Ten ℝ × ER.Aux ℝ × ER.Ten ℝ

/-- Single harmonic profile. -/
abbrev Profile := X 3 → ER.Ten ℂ

/-- Trace, both signs. Zero harmonic conventionally negligible. -/
abbrev HTrace := ℤ → Profile

/-- Opposite trace via charge and complex conjugation. -/
def HTrace.flip (t : HTrace) : HTrace := fun n => star (t (-n))

/-- Internal monochromatic trace. -/
def pulse (n : ℤ) (v : Profile) : HTrace := fun m => if m = n then v else 0

end Fifth

namespace Scale
open scoped Est

open Fifth

variable (K : Scale) {E F ι : Type} [NormedAddCommGroup F]

/-- Sup cost (at least). -/
@[estimate f]
def Pays (c : ℝ) (f : ℋ (E → F)) : Prop := ∀ x : ℋ E, K.Bd (-c) (f x)

/-- Sup negligible, no derivative requirements. -/
@[estimate f]
def Vanish (f : ℋ (E → F)) : Prop := ∀ x : ℋ E, K.Negl (f x)

def Similar (f g : ℋ (E → F)) : Prop := K.Vanish (f - g)

variable [NormedSpace ℝ F]

/-- Pointwise plot on univ. -/
@[estimate f]
def Plots (m : PlotKind) (f : ℋ (ℝ → E → F)) : Prop :=
  ∀ x : ℋ E, K.Plot m (fun t => f t x)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]

def decayView (K : Scale) (E : Type) [Norm E] (n : ℕ) : View K E :=
  ⟨fun _ => True, fun x => ((1 + ‖x‖)^n)⁻¹⟩

/-- Rapid profile bounds. Cap and cost as in file documentation.
`decay` gives the band bound strengthened with every fixed polynomial
decay weight; this suffices (`Rapid.of_decay`); the other fields are
recorded also, for use without importing the profile estimates. -/
@[estimate f]
structure Rapid (d c : ℝ) (f : ℋ (E → F)) : Prop where
  band : (View.all K E).Band 0 d (-c) f
  support (x : ℋ E) (_ : ¬ K.Bd 0 x) : K.Negl (f x)
  decay (n : ℕ) : (K.decayView E n).Band 0 d (-c) f

/-! Tests on harmonic traces: all (internal) harmonics. -/

@[estimate f]
def TrPays (c : ℝ) (f : ℋ HTrace) : Prop := ∀ n : ℋ ℤ, K.Pays c (f n)

@[estimate f]
def TrVanish (f : ℋ HTrace) : Prop := ∀ n : ℋ ℤ, K.Vanish (f n)

def TrSimilar (f g : ℋ HTrace) : Prop := K.TrVanish (f - g)

@[estimate f]
def TrPlots (m : PlotKind) (f : ℋ (ℝ → HTrace)) : Prop :=
  ∀ n : ℋ ℤ, K.Plots m (fun t => f t n)

@[estimate f]
def TrReal (f : ℋ HTrace) : Prop := K.TrSimilar f f.flip

end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

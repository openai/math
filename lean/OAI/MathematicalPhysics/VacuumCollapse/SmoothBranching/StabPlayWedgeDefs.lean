module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.FrameRates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Local wedge regularity classes

See Hh and [V] H. For this development it's enough to work with
symbol estimates and leading data, without the polyhomogeneous expansions.

Everything here is *local* on an open sector, in the aligned chart (I time).
Use uniform derivative bounds through the sector, no shrinking. The red
ray itself isn't included; generally one's fields also have a separate low
regularity extension to the ray.

* `WSmooth` means ordinary smoothness with bounds.
* `WBand` means symbol estimates on the band (bounded ratio v/ρ).
* `WPure` means those estimates plus vanishing below the band.
* `WField` means sum of `WSmooth` and `WPure`.

These are external (`Hy`) estimates through every **standard** derivative,
with losses allowed by a budget `B`. The amplitude multiplier `A` is time
dependent, e.g. to track the growth due to an echo twist.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open Ultra
open scoped FastInstances FastInstances.Normed

namespace Frame.Rates

variable (r : Rates)

def scale (d : ℝ) : V 3 := fun i => d ^ r.weight i

def scale4 (d : ℝ) : V 4 := tx 1 (r.scale d)

def rhoEq (θ : V 2) (d : ℝ) : Prop :=
  ∑ i, (θ i / d ^ r.α i) ^ 2 = 1

/-- Anisotropic angular radius. -/
def rho (θ : V 2) : ℝ :=
  open Classical in
  if θ = 0 then 0 else epsilon fun d => 0 < d ∧ r.rhoEq θ d

end Frame.Rates

namespace Wedge

structure Sector where
  r : Frame.Rates
  /-- Angular radius cutoff. -/
  R : ℝ
  /-- Longitudinal bottom cutoff (negative). -/
  bot : ℝ
  /-- Lower-barrier constant (negative). -/
  lo : ℝ
  /-- Upper-barrier constant. -/
  hi : ℝ
  /-- Correction exponent. -/
  δ : ℝ
  /-- Open; past-complete in some applications. -/
  time : Set ℝ

namespace Sector

variable (S : Sector)

structure Valid : Prop where
  κ : 0 < S.r.κ
  α (i) : S.r.α i ∈ Set.Ioo 0 0.5
  R : S.R ∈ Set.Ioo 0 1
  lo : S.lo < -1
  hi : 1 < S.hi
  δ : S.δ ∈ Set.Ioo 0 1
  bot : S.bot < S.R * S.lo
  /-- Small box: convenient for applying torus extension in this chart. -/
  bot_small : -0.25 < S.bot
  hi_small : S.R * S.hi < 0.25
  side_small (i) : S.R ^ S.r.α i < 0.25
  time : IsOpen S.time

def ρ (x : V 3) : ℝ := S.r.rho (sp x)

/-- Space domain, below the upper barrier. -/
def space : Set (V 3) :=
  {x | S.ρ x < S.R ∧ S.bot < x 0 ∧ x 0 < S.ρ x * (S.hi - S.ρ x ^ S.δ)}

/-- Its sub-domain below the lower barrier. -/
def lowerSpace : Set (V 3) :=
  {x | S.ρ x < S.R ∧ S.bot < x 0 ∧ x 0 < S.ρ x * S.lo}

def domain : Set (V 4) := {x | x 0 ∈ S.time ∧ sp x ∈ S.space}

def lower : Set (V 4) := {x | x 0 ∈ S.time ∧ sp x ∈ S.lowerSpace}

/-- Band *including* the lower barrier inside the domain. -/
def band : Set (V 4) := S.domain \ S.lower

def zoom (x y : V 4) : V 4 := x + S.r.scale4 (S.ρ (sp x)) * y

end Sector

/-- Uniform admissibility of sectors. -/
structure WValid (S : Hy Sector) : Prop where
  valid : Ev S.Valid
  near : ∃ S₀ : Sector, S₀.Valid ∧ ‖S.r - S₀.r‖ ≺ 1 ∧ S.R - S₀.R ≺ 1 ∧
    S.bot - S₀.bot ≺ 1 ∧ S.lo - S₀.lo ≺ 1 ∧ S.hi - S₀.hi ≺ 1 ∧ S.δ - S₀.δ ≺ 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def WSmooth (B : Budget) (D : Hy (Set (V 4))) (A : Hy (ℝ → ℝ))
    (f : Hy (V 4 → E)) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ D) → AllJetAt B (A (x 0)) f x

def WBand (B : Budget) (S : Hy Sector) (A : Hy (ℝ → ℝ)) (b : Hy ℝ)
    (f : Hy (V 4 → E)) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ S.band) →
    AllJetAt B (A (x 0) * S.ρ (sp x) ^ b) (f ∘ S.zoom x) 0

structure WPure (B : Budget) (S : Hy Sector) (A : Hy (ℝ → ℝ)) (b : Hy ℝ)
    (f : Hy (V 4 → E)) : Prop where
  band : WBand B S A b f
  lower : Ev (Set.EqOn f 0 S.lower)

def WField (B : Budget) (S : Hy Sector) (A : Hy (ℝ → ℝ)) (b : Hy ℝ)
    (f : Hy (V 4 → E)) : Prop :=
  ∃ g : Hy (V 4 → E), WSmooth B S.domain A g ∧ WPure B S A b (f - g)

/-! ### Ordinary versions -/

def WSmooth.Std (D : Set (V 4)) (A : ℝ → ℝ) (f : V 4 → E) : Prop :=
  WSmooth .base D A f

def WBand.Std (S : Sector) (A : ℝ → ℝ) (b : ℝ) (f : V 4 → E) : Prop :=
  WBand .base S A b f

def WPure.Std (S : Sector) (A : ℝ → ℝ) (b : ℝ) (f : V 4 → E) : Prop :=
  WPure .base S A b f

def WField.Std (S : Sector) (A : ℝ → ℝ) (b : ℝ) (f : V 4 → E) : Prop :=
  WField .base S A b f

end Wedge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

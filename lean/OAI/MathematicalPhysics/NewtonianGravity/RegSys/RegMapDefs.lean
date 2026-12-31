module

public import OAI.MathematicalPhysics.NewtonianGravity.RegMoreDefs

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.RegSys

variable {ι κ Z W : Type} {d e : ℕ}
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (R : RegSys ι d Z) (S : RegSys κ e W)

/-- Compatibility of a phase space map with the designated Kepler pairs.

Each possible contact label in the source goes to one in the target, via `ρ`.
On each such mode, positions scale by `a`, momenta by `b`, with a linear isometric
embedding (possibly different on each mode); changing just this mode changes
just the corresponding mode in the target.

No condition here on extra labels in the target, on domains, or on dynamics. -/
structure ModeMap (ρ : ι → κ) (a b : ℝ) (f : Z → W) : Prop where
  source : R.Valid
  target : S.Valid
  inj : Function.Injective ρ
  pos : 0 < a
  ne : b ≠ 0
  put : ∀ i, ∃ u : V d →L[ℝ] V e, (∀ v, ‖u v‖ = ‖v‖) ∧
    ∀ z q p, f (R.put i z (q, p)) = S.put (ρ i) (f z) (a • u q, b • u p)
  k : ∀ i, S.k (ρ i) = a * b ^ 2 * R.k i

/-- Additional clearance condition in the target. -/
def ClearFor (ρ : ι → κ) (w : W) : Prop :=
  w ∈ S.dom ∧ ∀ j, j ∉ Set.range ρ → S.q j w ≠ 0

/-- Correction to apply before mapping inverted-chart coordinates: as a result,
the inverted pair maps by scaling with `a b², b⁻¹` instead of `a, b`. -/
def adjust (b : ℝ) : Option ι → Z → Z
  | none => id
  | some i => fun z => R.put i z (b ^ 2 • R.q i z, (b ^ 2)⁻¹ • R.p i z)

variable [Fintype κ]

open Classical in
/-- Induced map of regularized points. -/
def push (ρ : ι → κ) (b : ℝ) (f : Z → W) (x : RegPoint ι Z) : RegPoint κ W :=
  if h : ∃ i, x.Contact i then
    S.write (some (ρ h.choose)) (f (R.adjust b (some h.choose) (x.read (some h.choose))))
  else S.ofOrd (f (x.read none))

variable [Fintype ι]

/-- A linear map respecting modes, domains, energy and vector field. -/
structure Morphism (ρ : ι → κ) (a b : ℝ) (f : Z →L[ℝ] W) : Prop
    extends R.ModeMap S ρ a b f where
  clear : ∀ z ∈ R.dom, S.ClearFor ρ (f z)
  energy : ∀ z ∈ R.ordinary, S.H (f z) = b ^ 2 * R.H z
  vec : ∀ z ∈ R.ordinary, f (R.vec z) = (a / b) • S.vec (f z)

/-- Scale factor for weights (if no extra labels). -/
def weightFactor (a b : ℝ) : Option ι → ℝ
  | none => a ^ Fintype.card ι
  | some _ => a * b ^ 2 * (a ^ (Fintype.card ι - 1)) ^ 5

end OAI.MathematicalPhysics.NewtonianGravity.RegSys

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Jets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Sharp

/-!
# Short plane tests of the bilinear normal form

Between the angular construction and the coherent mass correction in V.D6.
Here `B` will denote the local-vertex primitive used for the high outputs
in the quadratic correction (so the latter contains **minus** this
`B` applied to the leading wave twice). The `Face` records the principal
response of this operator to two plane waves. The angular omission can
be made in this symbol itself; we don't require a homological identity
for the symbol. We want:

* `Smooth`: sharp bounds through joint deformations, allowing losses
  including an inverse-square when the output frequency tends to zero;
* `Approximates`: quantitative accuracy on waves modeled by short trains
  of plane waves. The trains here are deterministic. This will suffice,
  by using them on certain linear combinations of noise columns.

Frequencies are in the physical Cartesian coordinates, but scaled by
`r / N` where `r = rad x` at the point. We consider Taylor data and
jets only through order two where testing short waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Micro EAlg Render
open scoped Matrix Matrix.Norms.Elementwise

/-- Plane-wave data. -/
structure Tone where
  k : V 4
  amp : Ten ℂ

/-- The jet corresponding to a tone, with `+i` Fourier convention. -/
def Tone.jet (t : Tone) : Jets ℂ :=
  Jets.plane (Complex.I • injectVec ℂ t.k) t.amp

/-- The jet at a shifted point. -/
def Tone.atShift (b : V 4) (t : Tone) : Jets ℂ :=
  cis (t.k ⬝ᵥ b) • t.jet

/-- Scaled physical jet; `r/N` per formal derivative. -/
def jetS (N : ℝ) (f : Tensor) (x : V 4) : Jets ℝ :=
  Jets.scale N⁻¹ (jPhys f x)

/-- Shift by `b` in scaled coordinates at `x`. -/
def shift (N : ℝ) (x b : V 4) : V 4 :=
  x + (rad x / N) • b

/-- Plane wave approximants will use finite sums; no restriction on
the number. -/
structure Train where
  ι : Type
  inhabitedIndex : Nonempty ι
  s : Finset ι
  tone : ι → Tone

def Train.sum {E : Type*} [AddCommMonoid E] (u : Train) (f : Tone → E) : E :=
  ∑ i ∈ u.s, f (u.tone i)

/-- Coefficients for two plane amplitudes (inputs indexed first).
The three `V 4` arguments are position, then first, second frequency. -/
abbrev Face := V 4 → V 4 → V 4 → SymIx → SymIx → Ten ℝ

/-- How two tones combine. -/
def Face.run (p : Face) (x : V 4) (u v : Tone) : Tone where
  k := u.k + v.k
  amp := ∑ i, ∑ j, (u.amp i * v.amp j) • injectVec ℂ (p x u.k v.k i j)

variable [Freq]

local notation "N" => Freq.N

/-- Effective length of short observations, in scaled coordinates. -/
def Short (b : Hy (V 4)) : Prop := Ev (‖b‖ ≤ N ^ (0.001 : ℝ))

structure Train.Hard (u : Hy Train) : Prop where
  size : u.sum (fun t => ‖t.amp‖) ≲ₛ 1
  freq (i : Family u.ι) : Ev (i ∈ u.s) → ‖(u.tone i).k‖ ≐ₛ 1

/-- Short-displacement accuracy of a plane model. Field is at scale `1/N`. -/
def Train.Models (u : Hy Train) (x : Hy (V 4)) (f : Hy Tensor) (E : Hy ℝ) : Prop :=
  ∀ b : Hy (V 4), Short b →
    ‖injectVec ℂ (N • jetS N f (shift N x b)) - u.sum (Tone.atShift b)‖ ≲ₛ E

/-- Deterministic size and localization of an input field for the
plane model comparison. -/
structure Input (f : Hy Tensor) : Prop where
  bundle : CBundle True N f
  slice : CSlice subpow f (N ^ (-2.5 : ℝ))

namespace Face

/-- Accuracy on waves via short modeling. `B` is the real bilinear
operator (evaluating it on the two waves), here without bundling
linearity. The `N` power for the stand-alone error is `-theta/4`. -/
def Approximates (p : Hy Face) (B : Hy (Tensor → Tensor → Tensor)) : Prop :=
  ∀ ⦃x : Hy (V 4)⦄, Ev (x ≠ 0) →
  ∀ ⦃f g : Hy Tensor⦄, Input f → Input g →
  ∀ ⦃u v : Hy Train⦄, Train.Hard u → Train.Hard v →
  ∀ ⦃E : Hy ℝ⦄, Ev (0 ≤ E) → Train.Models u x f E → Train.Models v x g E →
    ‖injectVec ℂ (N^2 • jetS N (B f g) x) -
      u.sum (fun s => v.sum (fun t => (p.run x s t).jet))‖ ≲ₛ
      N ^ (-0.000001 / 4 : ℝ) + N ^ (0.002 : ℝ) * E

/-- Allowed size for the sharp estimate away from sum frequency zero.
For unit-size frequencies the inverse square here is still locally
integrable in dimension three. -/
def loss (k l : V 4) : ℝ :=
  max ‖k‖ ‖l‖ ^ 2 / (‖k + l‖ * min ‖k‖ (min ‖l‖ ‖k + l‖))

/-- Parameter domain for deformations. -/
abbrev Params := V 4 × V 3

/-- A deformation of both input frequencies, acting linearly
on the spatial parts and respecting three sizes through jets. -/
structure Joint (b : Budget) (k l : Hy (Params → V 4)) : Prop where
  jet_left : AllJetAt b ‖k 0‖ k 0
  jet_right : AllJetAt b ‖l 0‖ l 0
  jet_sum : AllJetAt b ‖k 0 + l 0‖ (fun z => k z + l z) 0
  spatial : ∃ S : Hy (Params → Mat 3 3),
    AllJetAt b 1 S 0 ∧ Ev (S 0 = 1) ∧
    Ev (∀ z, sp (k z) = S z *ᵥ sp (k 0)) ∧
    Ev (∀ z, sp (l z) = S z *ᵥ sp (l 0))

structure Smooth (p : Hy Face) : Prop where
  even : Ev (∀ x k l, p x (-k) (-l) = p x k l)
  reg {x k l : Hy (V 4)} : Ev (x ≠ 0) → ‖k‖ ≐ₛ 1 → ‖l‖ ≐ₛ 1 →
    ∀ n : ℕ, Ev (ContDiffAt ℝ n (fun z : V 4 × V 4 × V 4 => p z.1 z.2.1 z.2.2) (x, k, l))
  crude {x k l : Hy (V 4)} : Ev (x ≠ 0) → ‖k‖ ≐ₛ 1 → ‖l‖ ≐ₛ 1 →
    ‖p x k l‖ ≲ₛ N ^ (0.001 : ℝ)
  sharp_jet {b : Budget} {x k l : Hy (Params → V 4)} :
    sharp ≤ b → b ≤ subpow → Ev (x 0 ≠ 0) →
    ‖k 0‖ ≐ₛ 1 → ‖l 0‖ ≐ₛ 1 → Ev (k 0 + l 0 ≠ 0) →
    AllJetAt b (rad (x 0)) x 0 → Joint b k l →
    AllJetAt b (loss (k 0) (l 0)) (fun z => p (x z) (k z) (l z)) 0

/-- Negligible difference under negligible changes. -/
def Near (p p' : Hy Face) : Prop :=
  ∀ ⦃x k l k' l' : Hy (V 4)⦄, Ev (x ≠ 0) → ‖k‖ ≐ₛ 1 → ‖l‖ ≐ₛ 1 →
    Tiny ‖k - k'‖ → Tiny ‖l - l'‖ → Tiny ‖p x k l - p' x k' l'‖

end Face

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass

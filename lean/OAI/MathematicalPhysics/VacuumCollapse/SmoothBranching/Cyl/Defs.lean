module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalEcho
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Spaces on the dilation cylinder

The cylinder and its cover are represented in one punctured Cartesian chart.
Fields are raw functions `V n → E`, with value zero at the puncture.
Dilation weights (when needed) are to be included when preparing a field;
`recenter` on these functions doesn't adjust tensor components.

* `IsCd`, `cdGauge`: regularity and uniformly local control of jets.
* `rpd`: radial-weighted partial derivative, invariant under dilation.
* `look` and `patch`: localize with a mask, as a function on a fixed-size
  torus; and insert from the torus. `spot` and `putSpot` specialize to a
  pair using a quadratic partition and incorporating the volume factors.
* `loc`: uniformly local Sobolev gauge (general frequency weights).
* `cInt`, `pInt`: integrate using dilation-invariant volume.
* `Twists`: twisted periodicity with two real components, as for
  the linearized density tests.

We use uniformly local estimates on both long periods and nonperiodic
links. The spaces here concern classical fields; one can use negative
Sobolev gauges on these fields too, without completing. See the manuscript
Zb for the C-method, in particular localizations on the cylinder; also Ma2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false
@[expose] public section
noncomputable section

open Micro MeasureTheory
open scoped ContDiff

variable {n : ℕ} {E : Type*}

/-- Set the value at 0 to zero. -/
def puncture [Zero E] (f : V n → E) : V n → E :=
  ({0}ᶜ : Set (V n)).indicator f

def recenter [AddCommMonoid E] [Module ℝ E] (j : ℤ) :
    (V n → E) →ₗ[ℝ] (V n → E) where
  toFun f x := f (dy j x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem recenter_apply [AddCommMonoid E] [Module ℝ E] (j : ℤ) (f : V n → E) (x : V n) :
    recenter j f x = f (dy j x) := rfl

/-! ## Jets -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure IsCd (k : ℕ∞ω) (f : V n → E) : Prop where
  at_zero : f 0 = 0
  contDiffAt {x : V n} : x ≠ 0 → ContDiffAt ℝ k f x

/-- Pointwise jet norm, measured in coordinates at the unit scale. -/
def cnorm (k : ℕ) (f : V n → E) (x : V n) : ℝ :=
  jnorm k (fun y => f (rad x • y)) (dir x)

structure CdBall (k : ℕ) (f : V n → E) (r : ℝ) : Prop where
  isCd : IsCd k f
  nonneg : 0 ≤ r
  bound {x : V n} : x ≠ 0 → cnorm k f x ≤ r

def cdGauge (k : ℕ) : Gauge (V n → E) := ⟨CdBall k⟩

def rpd (i : Fin n) (f : V n → E) (x : V n) : E :=
  rad x • pd i f x

end

/-! ## Localization -/

/-- Support in a compact subset of the punctured space. -/
def Annular [Zero E] (f : V n → E) : Prop :=
  ∃ K : Set (V n), IsCompact K ∧ (0 : V n) ∉ K ∧ Function.support f ⊆ K

/-- Support in the quarter cube. -/
def Short [Zero E] (f : V n → E) : Prop :=
  ∀ ⦃x : V n⦄, f x ≠ 0 → ‖x‖ ≤ 1 / 4

/-- A smooth annular mask compactly supported inside the quarter cube. -/
structure Mask (η : V n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  compact : ∃ K : Set (V n), IsCompact K ∧
    K ⊆ {x | x ≠ 0 ∧ ‖x‖ < 1 / 4} ∧ Function.support η ⊆ K

def wrap (y : V n) : V n :=
  y - grid fun i => ⌊y i + 1 / 2⌋

/-- Extend from the centered fundamental domain periodically. Used on short functions. -/
def wrapFun (f : V n → E) (y : V n) : E := f (wrap y)

/-- Indices meeting `x` when patching (finite for annular `η`). -/
def patchAt (η : V n → ℝ) (x : V n) : Finset ℤ := by
  classical
  let s : Set ℤ := {j | η (dy (-j) x) ≠ 0}
  exact if h : s.Finite then h.toFinset else ∅

section

variable [AddCommMonoid E] [Module ℝ E]

/-- From cylinder to torus at scale `j`. -/
def look (j : ℤ) (η : V n → ℝ) :
    (V n → E) →ₗ[ℝ] (V n → E) where
  toFun f := wrapFun (fun y => η y • f (dy j y))
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

/-- From torus to cylinder at scale `j`. -/
def patch (j : ℤ) (η : V n → ℝ) :
    (V n → E) →ₗ[ℝ] (V n → E) where
  toFun v x := η (dy (-j) x) • v (dy (-j) x)
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

/-- Sum patches across all scales. Used with annular `η`. -/
def patchSum (η : V n → ℝ) :
    (ℤ → V n → E) →ₗ[ℝ] (V n → E) where
  toFun v x := ∑ j ∈ patchAt η x, patch j η (v j) x
  map_add' v w := by
    funext x
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext x
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem look_def (j : ℤ) (η : V n → ℝ) (f : V n → E) :
    look j η f = wrapFun (fun y => η y • f (dy j y)) := rfl

theorem patch_apply (j : ℤ) (η : V n → ℝ) (v : V n → E) (x : V n) :
    patch j η v x = η (dy (-j) x) • v (dy (-j) x) := rfl

theorem patchSum_apply (η : V n → ℝ) (v : ℤ → V n → E) (x : V n) :
    patchSum η v x = ∑ j ∈ patchAt η x, patch j η (v j) x := rfl

attribute [irreducible] look patch patchSum

end

/-! ## Spot frame

`spotMask` forms a quadratic partition (`∑ χ(2^{-j}x)^2 = 1`).
Pair the corresponding analysis mask `spotIn` with the synthesis
mask `spotOut`, adjusting by opposite half powers of cylinder volume.
-/

/-- Annular cutoff with plateau on [1/32,1/16] in radius,
support in [1/64,1/8]. -/
def spotSeed (x : V n) : ℝ :=
  Real.smoothTransition (64 * rad x - 1) *
  Real.smoothTransition (2 - 16 * rad x)

def spotMask (x : V n) : ℝ :=
  spotSeed x / √(patchSum (fun y => spotSeed y ^ 2) (fun _ _ => (1 : ℝ)) x)

theorem spotMask_def (x : V n) :
    spotMask x =
      spotSeed x / √(patchSum (fun y => spotSeed y ^ 2) (fun _ _ => (1 : ℝ)) x) := rfl

attribute [irreducible] spotMask

/-- Cylinder volume factor for positive radii. -/
def cylDens (x : V n) : ℝ := (rad x ^ n)⁻¹

def spotIn (x : V n) : ℝ := spotMask x * √(cylDens x)
def spotOut (x : V n) : ℝ := spotMask x * (√(cylDens x))⁻¹

section

variable [AddCommMonoid E] [Module ℝ E]

def spot (j : ℤ) : (V n → E) →ₗ[ℝ] (V n → E) :=
  look j spotIn

def putSpot (j : ℤ) : (V n → E) →ₗ[ℝ] (V n → E) :=
  patch j spotOut

def putSpots : (ℤ → V n → E) →ₗ[ℝ] (V n → E) :=
  patchSum spotOut

end

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure LocBall (w : Wt (Λ n)) (f : V n → E) (r : ℝ) : Prop where
  at_zero : f 0 = 0
  bound (j : ℤ) : TorBall w (spot j f) r

def loc (w : Wt (Λ n)) : Gauge (V n → E) := ⟨LocBall w⟩

/-- Full cylinder integral (used on compactly supported integrands). -/
def cInt (f : V n → E) : E :=
  ∫ x, cylDens x • f x

/-- Period integral using the first `p` spot masks squared. -/
def pInt (p : ℕ) (f : V n → E) : E :=
  ∑ j ∈ Finset.Ico (0 : ℤ) p, cInt (fun x => (spotMask (dy (-j) x)) ^ 2 • f x)

end

/-! ## Twists -/

def cscaleMat (a : ℂ) : Fin 2 → Fin 2 → ℝ :=
  ![![a.re, -a.im], ![a.im, a.re]]

section

variable [AddCommMonoid E] [Module ℝ E]

/-- Complex scaling of a pair of real vectors. -/
def cscale (a : ℂ) : (Fin 2 → E) →ₗ[ℝ] (Fin 2 → E) where
  toFun u i := ∑ j, cscaleMat a i j • u j
  map_add' _ _ := by
    funext i
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' b _ := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ b _

theorem cscale_apply (a : ℂ) (u : Fin 2 → E) (i : Fin 2) :
    cscale a u i = ∑ j, cscaleMat a i j • u j := rfl

attribute [irreducible] cscale

/-- Twist relation under a transformation of real fields. -/
def Twisted (A : E → E) (z : Circle) (u : Fin 2 → E) : Prop :=
  ∀ i, A (u i) = cscale z u i

def Twists (p : ℕ) (z : Circle) (u : Fin 2 → V n → E) : Prop :=
  Twisted (recenter p) z u

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

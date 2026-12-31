module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseFrequencies

/-!
# Path norms

For ADS Xflat §§1–2, Xray §6.
We need half a derivative measured along a signed evolution,
on the long periodic cylinder. This file defines our X norm.

* As in ADS, X comes from interpolating L² and the graph norm
  of the principal evolution operator D.
* We take a slightly stronger (atomic, ℓ¹-summed) version of X.
  This lets us work directly with the generator, with no
  interpolation machinery and no global propagator.
  The familiar logarithmic loss on fields of bounded frequency can
  still show up (in our case e.g. in recovery from the dual).
* Domain H¹. For atom decompositions, use only finite sums.
* Likewise for the auxiliary 1-dimensional path norm T for compactly
  supported packet coefficients, based on ordinary time derivative.

Here we give definitions. Estimates and basic lemmas are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro RM

/--
A gauge given by finite atomic decompositions. In applications the domain
given by `p` is a vector subspace, and `c` is homogeneous and nonnegative.
-/
def atomicGauge {E : Type} [AddCommMonoid E] (p : E → Prop) (c : E → ℝ) : Gauge E :=
  ⟨fun x r => ∀ s > r, ∃ (ι : Type) (_ : Fintype ι) (y : ι → E),
    (∀ i, p (y i)) ∧ x = ∑ i, y i ∧ ∑ i, c (y i) ≤ s⟩

/-- Mass scale in path norms with radius parameter `R`. -/
def pathMass (R : ℝ) : ℝ := max 1 (R⁻¹)

section

variable {I : Type} (D : MatOp (CIdx × I) (CIdx × I)) (R : ℝ)

/-- Graph norm. Here D should map H¹ into L². -/
def Xgraph (x : CField I) : ℝ := pathMass R * wnorm 1 x + wnorm 1 (D x)

/-- Cost as a single atom. -/
def Xatom (x : CField I) : ℝ := Real.sqrt (wnorm 1 x * Xgraph D R x)

variable [Period]

/-- X gauge at scale R. -/
def Xg : Gauge (CField I) := atomicGauge (Fits (full 1)) (Xatom D R)

/-- Path norm at scale R. Domain H¹. -/
def Xr : CField I → ℝ := (Xg D R).norm

/-- Our path norm. -/
abbrev X (x : CField I) : ℝ := Xr D 1 x

/-- Dual gauge (used for L² sources). -/
def XdualG : Gauge (CField I) :=
  ⟨fun f c => 0 ≤ c ∧
    ∀ x, Fits (full 1) x → ‖pair x f‖ ≤ Xr D R x * c⟩

/-- Dual norm at scale R. -/
def XdualR : CField I → ℝ := (XdualG D R).norm

/-- Dual norm. -/
abbrev Xdual (f : CField I) : ℝ := XdualR D 1 f

end

section

open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Domain of T. -/
structure Tpath (a : ℝ → E) : Prop where
  diff : ContDiff ℝ 1 a
  supp : HasCompactSupport a

variable (R : ℝ)

/-- Ordinary time-derivative graph norm. -/
def Tgraph (a : ℝ → E) : ℝ :=
  pathMass R * lpNorm a 2 volume + lpNorm (deriv a) 2 volume

def Tatom (a : ℝ → E) : ℝ := Real.sqrt (lpNorm a 2 volume * Tgraph R a)

def Tg : Gauge (ℝ → E) := atomicGauge Tpath (Tatom R)

/-- Path norm based on ordinary time derivative. -/
def T : (ℝ → E) → ℝ := (Tg R).norm

end

attribute [irreducible] atomicGauge Xr XdualR T

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale

/-!
# Quantizing the high-wave scalar phase

In the reversed half-wave evolution, the critical current produces a
real scalar phase. We put its symbol on short ray segments. It has
a ray budget and is relatively smooth; we only charge one derivative.
Our path norm estimates use one quantization with tight control on wave
packets. We need the quantization both in the wave equation and in its
spatial parametrix around the focal events, including a gain for its
commutator with observables measuring distance to the returned fronts.

This is the high-pair phase of ADS (xray and yearly).
Here are data types and the basic symbol norms. Symbols are complex
for multilinear estimates; for the actual phase we impose reality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra RM Years
open scoped ComplexConjugate

/-! ## Data -/

/-- Dimensionless symbol as a function of signed cone, time, spatial
point and scaled spatial frequency in the ESU frame. -/
abbrev VSym := Sense → ℝ → S3 → V 3 → ℂ

/-- One piece of phase, at spatial frequency `p`, patch radius `R` and
center time `tc`. Physical potential symbol = `R⁻¹ * sym(..., ξ/p)`. -/
structure PartVeil where
  p : ℝ
  R : ℝ
  tc : ℝ
  sym : VSym
  deriving Inhabited

/-- The potential as a list of pieces. -/
abbrev Veil := List PartVeil

namespace PartVeil

/-- Physical scalar potential symbol at spatial frequency `ξ`. -/
def val (v : PartVeil) (s : Sense) (t : ℝ) (x : S3) (ξ : V 3) : ℂ :=
  v.R⁻¹ • v.sym s t x (v.p⁻¹ • ξ)

/-- Replace just the symbol. Useful for rescaling estimates. -/
def withSym (v : PartVeil) (a : VSym) : PartVeil := { v with sym := a }

end PartVeil

/-! ## Quantization on cylinder and on slices -/

/--
Quantization data. Arguments to each map are:
frequency scale, patch radius and dimensionless symbol.
The outputs are the same potential in two forms, as operators
on spatial slices (`space`) and on the whole cylinder (`op`).
They include the inverse radius factor.

The quantization will look at a finite number of values of the symbol.
It is defined for all symbols, without smoothness assumptions.
-/
class Press where
  space [UIdx] (p R : ℝ) : VSym →ₗ[ℂ] ℝ → SOp WaveIx WaveIx
  op [UIdx] (p R : ℝ) : VSym →ₗ[ℂ] COp WaveIx WaveIx

section Op

variable [Press] [UIdx]

namespace PartVeil

def space (v : PartVeil) : ℝ → SOp WaveIx WaveIx :=
  Press.space v.p v.R v.sym

def op (v : PartVeil) : COp WaveIx WaveIx :=
  Press.op v.p v.R v.sym

theorem space_withSym (v : PartVeil) (a : VSym) :
    (v.withSym a).space = Press.space v.p v.R a := rfl

theorem op_withSym (v : PartVeil) (a : VSym) :
    (v.withSym a).op = Press.op v.p v.R a := rfl

end PartVeil

namespace Veil

def space (v : Veil) : ℝ → SOp WaveIx WaveIx :=
  (v.map PartVeil.space).sum

def op (v : Veil) : COp WaveIx WaveIx :=
  (v.map PartVeil.op).sum

theorem space_nil : space [] = 0 := rfl

theorem op_nil : op [] = 0 := rfl

theorem space_cons (v : PartVeil) (w : Veil) :
    space (v :: w) = v.space + w.space := by
  simp only [space, List.map_cons, List.sum_cons]

theorem op_cons (v : PartVeil) (w : Veil) :
    op (v :: w) = v.op + w.op := by
  simp only [op, List.map_cons, List.sum_cons]

theorem space_append (v w : Veil) :
    space (v ++ w) = v.space + w.space := by
  simp only [space, List.map_append, List.sum_append]

theorem op_append (v w : Veil) :
    op (v ++ w) = v.op + w.op := by
  simp only [op, List.map_append, List.sum_append]

end Veil

end Op

/-! ## Symbol bounds -/

namespace PartVeil

/-- Real even symbol (both cone components). -/
structure Symmetric (v : PartVeil) : Prop where
  real (s t x ξ) : conj (v.sym s t x ξ) = v.sym s t x ξ
  even (s t x ξ) : v.sym (-s) t x (-ξ) = v.sym s t x ξ

/-- Reality condition. -/
def Scalar (v : Hy PartVeil) : Prop := Ev v.Symmetric

variable [Request] [Design] [Scene]

/-- Scale condition without any assumptions on the symbol. -/
structure Scale (v : Hy PartVeil) : Prop where
  p_pos : Ev (0 < v.p)
  R_pos : Ev (0 < v.R)
  R_le : Ev (v.R ≤ 1)
  high : Ev (N ^ (0.9 : ℝ) ≤ v.p * v.R)
  p_poly : v.p ≲[.poly 0 m⁻¹] 1

/-- Support condition. The norm in `band` is ℓ∞. -/
structure Support (v : Hy PartVeil) : Prop where
  periodic : Ev (∀ s, Function.Periodic (v.sym s) Yperiod)
  time : Ev (∀ s t x ξ, v.sym s t x ξ ≠ 0 → arc t v.tc ≤ v.R)
  band : Ev (∀ s t x ξ, v.sym s t x ξ ≠ 0 → ‖ξ‖ ∈ Set.Icc (1 / 8) 8)

/--
The basic symbol estimates. Very cheap compared to standard symbol
seminorms, to reduce the amount of smoothing needed in forming
the high-pair phase.
-/
structure Basic (v : Hy PartVeil) : Prop extends Scale v, Support v where
  bound : Ev (∀ s t x ξ, ‖v.sym s t x ξ‖ ≤ N ^ (0.0001 : ℝ))
  lip : Ev (∀ s t x ξ t' x' ξ', ‖v.sym s t x ξ - v.sym s t' x' ξ'‖ ≤
    N ^ (0.0001 : ℝ) * ((|t - t'| + dist x x') / v.R + ‖ξ - ξ'‖))

/--
Scaling relative to the focal shells. Small patches are required
to be near a focal event; it's enough that their *symbol support*
has this property.
-/
structure Placed [Pace] [Span] (v : Hy PartVeil) : Prop where
  p_low : Ev (P v.tc * N ^ (-0.06 : ℝ) ≤ v.p)
  p_high : Ev (v.p ≤ P v.tc * N ^ (0.001 : ℝ))
  R_low : N ≲[.subpow 0 m⁻¹] P v.tc * v.R
  mark (s : Hy Sense) (t : Hy ℝ) (x : Hy S3) (ξ : Hy (V 3))
    (h : Ev (v.sym s t x ξ ≠ 0)) :
    |Real.sin t| + ‖imQ x.val‖ ≲[.subpow 0 m⁻¹] v.R

end PartVeil

/-! ## Ray budget -/

/-- Flow of spatial phase points. Arguments: signed cone,
initial time, final time and initial spatial phase point.
Coordinates of momentum are in the ESU frame. -/
abbrev VFlow := Sense → ℝ → ℝ → S3 × V 3 → S3 × V 3

namespace PartVeil

/-- Potential restricted to a ray. -/
def ray (v : PartVeil) (flow : VFlow) (s : Sense) (t₀ : ℝ)
    (q : S3 × V 3) (t : ℝ) : ℂ :=
  v.val s t (flow s t₀ t q).1 (flow s t₀ t q).2

def ltwo (f : ℝ → ℂ) : ℝ := Real.sqrt (∫ t, ‖f t‖ ^ 2)

variable [Request] [Design] [Scene]

/--
The phase costs at most `b` on rays (up to subpower losses).
The test norm asks for half a derivative on the test; we only
need a geometric mean of its order-zero and order-one norms here.
-/
def LightOn (v : Hy PartVeil) (flow : Hy VFlow) (b : Hy ℝ) : Prop :=
  ∀ (s : Hy Sense) (t₀ : Hy ℝ) (q : Hy (S3 × V 3)) (_ : Ev (q.2 ≠ 0))
    (f : Hy (ℝ → ℂ)) (_ : Ev (ContDiff ℝ 1 f))
    (_ : Ev (Function.support f ⊆ Set.Icc t₀ (t₀ + 0.01))),
    ‖∫ t, v.ray flow s t₀ q t * f t‖ ≲[.subpow 0 m⁻¹]
      b * Real.sqrt (ltwo f * ltwo (deriv f))

end PartVeil

/-! ## Lists -/

namespace Veil

/-- Property of every piece (external). -/
def Every (v : Hy Veil) (P : Hy PartVeil → Prop) : Prop :=
  ∀ u : Hy PartVeil, Ev (u ∈ v) → P u

theorem Every.nil (P : Hy PartVeil → Prop) : Every [] P := by
  intro _ h
  obtain ⟨i, h⟩ := h.exists_point
  simp only [List.not_mem_nil] at h

theorem Every.append {P : Hy PartVeil → Prop} {v w : Hy Veil}
    (hv : Every v P) (hw : Every w P) : Every (v ++ w) P := by
  intro u h
  rcases ev_or.mp (show Ev (u ∈ v ∨ u ∈ w) from h.mono (fun h => List.mem_append.mp h))
    with h | h
  · exact hv u h
  · exact hw u h

def Scalar (v : Hy Veil) : Prop := Every v PartVeil.Scalar

variable [Request] [Design] [Scene]

/-- Basic symbol estimates for a list, including a bound on its length. -/
structure Basic (v : Hy Veil) : Prop where
  length : ↑v.length ≲[.subpow 0 m⁻¹] 1
  pieces : Every v PartVeil.Basic

def Placed [Pace] [Span] (v : Hy Veil) : Prop :=
  Every v PartVeil.Placed

def LightOn (v : Hy Veil) (flow : Hy VFlow) (b : Hy ℝ) : Prop :=
  Every v fun u => PartVeil.LightOn u flow b

end Veil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

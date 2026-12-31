module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.OrderedFiberEquations
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Vacuum columns

We store and manipulate vacuum germs throughout the reference collar in
the flight and the endgame of Paper II, e.g. A14.4. There is a common
reach (`exp(-0.19)`, **open** ball), which covers the graphs and lets us
reconstruct everywhere by Taylor.

A field on a collar, in some algebra `C`, can be evaluated at a small
height on the base (`B`), or even on the layer (`L`). We can also take
primitives in height up to such graphs. All of these are given by one
Taylor calculus: its data are a transverse derivative and a trace
at height zero.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField

/-- Vacuum data: potential and velocity in cylindrical components
(r, z, angle). -/
abbrev Air (A : Type) := A × Trip A

namespace Air

variable {A B : Type} (a : Air A)

abbrev φ := a.1
abbrev v := a.2

abbrev mk (φ : A) (v : Trip A) : Air A := (φ, v)

abbrev via (f : A → B) : Air B := (f a.φ, a.v.via f)

end Air

section

variable {A : Type}

/-- A predicate on all three components. -/
structure Trip.All (P : A → Prop) (v0 : Trip A) : Prop where
  r : P v0.r
  z : P v0.z
  a : P v0.a

/-- A predicate on all air components, both potential and velocity. -/
structure Air.All (P : A → Prop) (a0 : Air A) : Prop where
  φ : P a0.φ
  v : Trip.All P a0.v

/-- Componentwise relation of two vacuum data. -/
structure Air.Rel {B : Type} (p : A → B → Prop) (a : Air A) (b : Air B) : Prop where
  φ : p a.φ b.φ
  r : p a.v.r b.v.r
  z : p a.v.z b.v.z
  ang : p a.v.a b.v.a

variable {P Q : A → Prop}

theorem Trip.All.mono {v : Trip A} (h : v.All P) (i : ∀ x, P x → Q x) : v.All Q :=
  ⟨i _ h.r, i _ h.z, i _ h.a⟩

theorem Air.All.mono {a : Air A} (h : a.All P) (i : ∀ x, P x → Q x) : a.All Q :=
  ⟨i _ h.φ, h.v.mono i⟩

end

/-- Vacuum collar radius (strict). -/
abbrev Column.reach : ℝ := Real.exp (-0.19)

theorem Column.reach_pos : 0 < Column.reach := Real.exp_pos _

theorem Column.reach_lt_one : Column.reach < 1 :=
  Real.exp_lt_one_iff.mpr (by norm_num)

variable [Scale]

/-- Data for evaluation via Taylor in the height variable. -/
structure Tube (B C : Type) [NormedCommRing B] [NormedAlgebra 𝓒 B]
    [NormedCommRing C] [NormedAlgebra 𝓒 C] where
  tr : C →L[𝓒] B
  dh : C →L[𝓒] C

/-- A vacuum collar algebra. `X` indexes horizontal points;
`ev` is intended for evaluating at admissible such points and
real heights (typically with values not in the reals but in a
packet algebra or in the complex field, see `Sky`).

`H` is the height coordinate. The three horizontal derivatives are
taken with height held *fixed*. -/
structure Column (X B C E : Type) [NormedCommRing B] [NormedAlgebra 𝓒 B]
    [NormedCommRing C] [NormedAlgebra 𝓒 C] [NormedCommRing E] extends Tube B C where
  ev : X → 𝓡 → (C →+* E)
  lift : B →L[𝓒] C
  H : C
  dt : C →L[𝓒] C
  dx : C →L[𝓒] C
  da : C →L[𝓒] C

variable {X B L C E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing C] [NormedAlgebra 𝓒 C]
  [NormedCommRing E]

namespace Tube

variable (c : Tube B C)

/-- Taylor coefficient at zero. -/
def coeff (n : ℕ) : C →L[𝓒] B := (n.factorial : 𝓒)⁻¹ • (c.tr ∘L (c.dh ^ n))

def term (h : B) (n : ℕ) : C →L[𝓒] B :=
  ContinuousLinearMap.mul 𝓒 B (h ^ n) ∘L c.coeff n

def intTerm (h : B) (n : ℕ) : C →L[𝓒] B :=
  ((n + 1 : ℕ) : 𝓒)⁻¹ • (ContinuousLinearMap.mul 𝓒 B h ∘L c.term h n)

/-- Evaluation at height h. Requires `‖h‖ < Column.reach`. -/
def eval (h : B) : C →L[𝓒] B := ∑' n, c.term h n

/-- Integration from 0 to height h. Requires `‖h‖ < Column.reach`. -/
def prim (h : B) : C →L[𝓒] B := ∑' n, c.intTerm h n

end Tube

namespace Column

variable (c : Column X B C E) (p : Page X B L E)

/-- For evaluation over the layer. -/
def layer : Tube L C := ⟨p.lift ∘L c.tr, c.dh⟩

abbrev evalL := (c.layer p).eval

abbrev primL := (c.layer p).prim

/-- Agreement throughout a subcollar. -/
def Over (s : Set X) (f g : C) : Prop :=
  ∀ x ∈ s, ∀ h : 𝓡, ‖h‖ < reach → c.ev x h f = c.ev x h g

abbrev AirEq (s : Set X) (a b : Air C) := Air.Rel (c.Over s) a b

def wall (w : Wall B) : Wall C := w.via c.lift

def fluxX (w : Wall B) (v : Trip C) : C := (c.wall w).fluxX c.H v
def fluxA (w : Wall B) (v : Trip C) : C := (c.wall w).fluxA c.dx c.H v
def fluxH (w : Wall B) (v : Trip C) : C := (c.wall w).fluxH c.dx c.H v

/-- Vacuum collar equations: the velocity is a gradient
(height, meridian, angle) and is divergence-free. Formulas for
a round reference (meridian independent of angle). -/
structure Vacuum (s : Set X) (w : Wall B) (a : Air C) : Prop where
  gh : c.Over s (c.dh a.φ) ((c.wall w).normal a.v)
  gx : c.Over s (c.dx a.φ)
    ((c.wall w).er c.dx c.H * a.v.r + (c.wall w).ez c.dx c.H * a.v.z)
  ga : c.Over s (c.da a.φ) ((c.wall w).r c.H * a.v.a)
  div : c.Over s (c.dh (c.fluxH w a.v) + c.dx (c.fluxX w a.v) + c.da (c.fluxA w a.v)) 0

/-- Boundary conditions: the Bernoulli pressure from the vacuum
matches the rim pressure, and vacuum velocities satisfy the
kinematic condition, via traces at the graph. For `‖r.h‖ < reach`. -/
abbrev Traces (s : Set X) (w : Wall B) (r : Rim B) (a : Air C) : Prop :=
  p.Meets s w r (c.eval r.h a.φ) (a.v.via (c.eval r.h))

/-- Flux on the reference per unit coordinate area. -/
def N (w : Wall B) (v : Trip C) : B :=
  c.tr (c.fluxH w v)

end Column
end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes

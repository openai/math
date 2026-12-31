module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PaintDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Sharp

/-!
# The analytic system of Rf

Rf2: a first-order evolution with lower arguments, Taylor vertices of
specific slot orders, a symmetrizer, wave structure. This file records
the data and hypotheses (estimates, compatibility conditions and symbol
relations). Covariance tests and seeds are not included here.

States are spatial Fourier arrays, `FSeq 3 I`, real when invariant
under `vflipConj`. We use the total operator convention of `Micro`.
In particular, Taylor vertices are total multilinear maps on arrays;
the expansion of the nonlinear equation using them will only be used
on sufficiently smooth real states.

Formula for ∂ₜu = F(t,u), suppressing time, spatial point, and Fourier
transforms:
* b = L u (lower);
* v₀ = U₀ u, v₁ = U₁ u;
* F = d + V₁[c₀(b) v₀] + V₀[c₁(b) v₁ + c₂(b)(v₀,v₀)].

Coefficients are matrices (real-valued, acting on complex vectors).
Their Taylor expansions at b=0 generate the terms H (linear), Q
(quadratic), T (cubic), and a remainder with four slots.

Time is allowed to range over the whole real line; one can extend
data off a neighborhood of the slab by freezing with a smooth
time map. Likewise coefficients depending on lower arguments can be
modified away from a neighborhood of zero. We require smoothness
bounds through standard orders, relative to the sharp budget.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Multilinear utilities -/

section Linear

variable {E F E' F' : Type} [AddCommMonoid E] [AddCommMonoid F]
    [AddCommMonoid E'] [AddCommMonoid F']
    [Module ℂ E] [Module ℂ F] [Module ℂ E'] [Module ℂ F']

/-- Compose linear maps at input and output. -/
def ports (a : E' →ₗ[ℂ] E) (b : F →ₗ[ℂ] F') :
    (E →ₗ[ℂ] F) →ₗ[ℂ] (E' →ₗ[ℂ] F') :=
  LinearMap.compRight ℂ b ∘ₗ LinearMap.lcomp ℂ F a

theorem ports_apply (a : E' →ₗ[ℂ] E) (b : F →ₗ[ℂ] F') (f : E →ₗ[ℂ] F) (x) :
    ports a b f x = b (f (a x)) := rfl

variable (f : E →ₗ[ℂ] E →ₗ[ℂ] F) (g : E →ₗ[ℂ] E →ₗ[ℂ] E →ₗ[ℂ] F) (x y z : E)

def sym₂ (f : E →ₗ[ℂ] E →ₗ[ℂ] F) : E →ₗ[ℂ] E →ₗ[ℂ] F :=
  (2 : ℂ)⁻¹ • (f + f.flip)

theorem sym₂_apply : sym₂ f x y = (2 : ℂ)⁻¹ • (f x y + f y x) := rfl

theorem sym₂_comm : sym₂ f x y = sym₂ f y x := by
  rw [sym₂_apply, sym₂_apply, add_comm]

theorem sym₂_diag : sym₂ f x x = f x x := by
  rw [sym₂_apply]
  module

def sym₃ (g : E →ₗ[ℂ] E →ₗ[ℂ] E →ₗ[ℂ] F) : E →ₗ[ℂ] E →ₗ[ℂ] E →ₗ[ℂ] F :=
  let cyc (h : E →ₗ[ℂ] E →ₗ[ℂ] E →ₗ[ℂ] F) : E →ₗ[ℂ] E →ₗ[ℂ] E →ₗ[ℂ] F :=
    LinearMap.lflip.toLinearMap ∘ₗ h.flip
  let g' := g + g.flip
  (6 : ℂ)⁻¹ • (g' + cyc g' + cyc (cyc g'))

theorem sym₃_apply : sym₃ g x y z =
    (6 : ℂ)⁻¹ • (g x y z + g y x z + (g z x y + g x z y) + (g y z x + g z y x)) := rfl

theorem sym₃_swap₁₂ : sym₃ g x y z = sym₃ g y x z := by
  rw [sym₃_apply, sym₃_apply]
  ac_rfl

theorem sym₃_swap₂₃ : sym₃ g x y z = sym₃ g x z y := by
  rw [sym₃_apply, sym₃_apply]
  ac_rfl

theorem sym₃_diag : sym₃ g x x x = g x x x := by
  rw [sym₃_apply]
  module

end Linear

attribute [irreducible] ports sym₂ sym₃

section Equation

variable {I J K : Type}

/-- Pointwise product. -/
def fieldBox : (V 3 → Arr I) →ₗ[ℂ] (V 3 → Arr J) →ₗ[ℂ] (V 3 → Arr (I × J)) :=
  LinearMap.mk₂ ℂ (fun f g x => outer (f x) (g x))
    (fun f g h => funext fun x => DFunLike.congr_fun (map_add outer (f x) (g x)) (h x))
    (fun c f g => funext fun x => DFunLike.congr_fun (map_smul outer c (f x)) (g x))
    (fun f g h => funext fun x => map_add (outer (f x)) (g x) (h x))
    (fun c f g => funext fun x => map_smul (outer (f x)) c (g x))

def fieldBox₃ :
    (V 3 → Arr I) →ₗ[ℂ] (V 3 → Arr J) →ₗ[ℂ] (V 3 → Arr K) →ₗ[ℂ] (V 3 → Arr (I × J × K)) where
  toFun f := LinearMap.compr₂ fieldBox (fieldBox f)
  map_add' f g := LinearMap.ext fun _ => LinearMap.ext fun _ =>
    DFunLike.congr_fun (map_add fieldBox f g) _
  map_smul' c f := LinearMap.ext fun _ => LinearMap.ext fun _ =>
    DFunLike.congr_fun (map_smul fieldBox c f) _

/-- Pointwise multiplication by a matrix field. -/
def fieldMul [Fintype I] (a : V 3 → Matrix J I ℂ) :
    (V 3 → Arr I) →ₗ[ℂ] (V 3 → Arr J) :=
  LinearMap.pi fun x => (a x).mulVecLin ∘ₗ LinearMap.proj x

/-! ## Elementary vertices

Our Taylor coefficients are built from vertices of this form and
symmetrization. The port order is inputs, coefficient, output.
-/

section Atoms

variable {L M : Type} [Fintype J] [Fintype K]

def atom₂ (A : FOp 3 I J) (B : FOp 3 I K)
    (a : V 3 → Matrix M (J × K) ℂ) (Vout : FOp 3 M I) :
    FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I :=
  ports (vsynth ∘ₗ A) (ports (vsynth ∘ₗ B) (Vout ∘ₗ vanalyze ∘ₗ fieldMul a)) fieldBox

theorem atom₂_apply (A : FOp 3 I J) (B : FOp 3 I K)
    (a : V 3 → Matrix M (J × K) ℂ) (Vout : FOp 3 M I) (u v) :
    atom₂ A B a Vout u v =
      Vout (vanalyze (fun x => a x *ᵥ outer (vsynth (A u) x) (vsynth (B v) x))) := by
  rw [atom₂, ports_apply, ports_apply]
  rfl

variable [Fintype L]

def atom₃ (A : FOp 3 I J) (B : FOp 3 I K) (C : FOp 3 I L)
    (a : V 3 → Matrix M (J × K × L) ℂ) (Vout : FOp 3 M I) :
    FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I :=
  ports (vsynth ∘ₗ A) (ports (vsynth ∘ₗ B)
    (ports (vsynth ∘ₗ C) (Vout ∘ₗ vanalyze ∘ₗ fieldMul a))) fieldBox₃

theorem atom₃_apply (A : FOp 3 I J) (B : FOp 3 I K) (C : FOp 3 I L)
    (a : V 3 → Matrix M (J × K × L) ℂ) (Vout : FOp 3 M I) (u v w) :
    atom₃ A B C a Vout u v w =
      Vout (vanalyze (fun x => a x *ᵥ outer (vsynth (A u) x)
        (outer (vsynth (B v) x) (vsynth (C w) x)))) := by
  rw [atom₃, ports_apply, ports_apply, ports_apply]
  rfl

end Atoms

attribute [irreducible] atom₂ atom₃

/-! ## Coefficient division

This operation adds a slot of order −1 (the lower arguments).
It will be used for exact Taylor formulas.
-/

/-- Average derivative on a segment. -/
def hadamard {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a b : E) : E →L[ℝ] F :=
  ∫ t in Set.Ioc (0 : ℝ) 1, fderiv ℝ f (a + t • (b - a))

/-- Smoothly divide the coefficient-minus-constant-term by the lower arguments.
Reshape to a matrix so the new slot can be complexified like all the other slots. -/
def divide [Fintype I] [Fintype J] [Fintype K] (c : (K → ℝ) → Matrix J I ℂ)
    (b : K → ℝ) : Matrix J (K × I) ℂ := by
  classical
  exact Matrix.of fun j ki => hadamard c 0 b (Pi.single ki.1 1) j ki.2

attribute [irreducible] divide

/-! ## Data -/

/-- All auxiliary finite index types. Kept fixed in the estimates. -/
structure Indices where
  L : Type
  U₀ : Type
  U₁ : Type
  V₀ : Type
  V₁ : Type
  /-- Index type for the rows of the symmetrizer factor. -/
  Energy : Type
  /-- Index type for the rows of the dissipation factor. -/
  Diss : Type
  /-- Damped clusters. -/
  Damp : Type
  [finL : Fintype L]
  [finU₀ : Fintype U₀]
  [finU₁ : Fintype U₁]
  [finV₀ : Fintype V₀]
  [finV₁ : Fintype V₁]
  [finEnergy : Fintype Energy]
  [finDiss : Fintype Diss]
  [finDamp : Fintype Damp]

attribute [instance] Indices.finL Indices.finU₀ Indices.finU₁ Indices.finV₀ Indices.finV₁
  Indices.finEnergy Indices.finDiss Indices.finDamp

abbrev Indices.Low (X : Indices) := X.L → ℝ
abbrev Indices.Cluster (X : Indices) := Bool ⊕ X.Damp

/-- A slot (operator and homogeneous principal symbol). -/
structure Slot (I J : Type) where
  op : ℝ → FOp 3 I J
  top : ℝ → MSym 3 I J

/-- Read the value from a slot in physical space. -/
def Slot.read (S : Slot I J) (t : ℝ) (u : FSeq 3 I) : V 3 → Arr J :=
  vsynth (S.op t u)

/-- A coefficient field (depending on time, position, and lower arguments). -/
abbrev Coeff (X : Indices) (I J : Type) :=
  ℝ → V 3 → X.Low → Matrix J I ℂ

/-- Data for the analytic equation of Rf. `I` is the (finite) type indexing
components of the state. -/
structure Sys (I : Type) (X : Indices) where
  /-- Smooth forcing. -/
  d : ℝ → FSeq 3 I
  /-- Order −1 operator for the lower arguments. -/
  L : Slot I X.L
  /-- Input slots of orders 0, 1. -/
  U₀ : Slot I X.U₀
  U₁ : Slot I X.U₁
  /-- Output slots of orders 0, 1. -/
  V₀ : Slot X.V₀ I
  V₁ : Slot X.V₁ I
  c₀ : Coeff X X.U₀ X.V₁
  c₁ : Coeff X X.U₁ X.V₀
  c₂ : Coeff X (X.U₀ × X.U₀) X.V₀
  /-- Factor for the symmetrizer. -/
  R : ℝ → X.Low → MSym 3 I X.Energy
  /-- Left inverse. -/
  Rinv : ℝ → X.Low → MSym 3 X.Energy I
  /-- Factor for the dissipation. -/
  D : ℝ → X.Low → MSym 3 I X.Diss
  /-- Real wave phases. True = plus sign. -/
  phase : Bool → ℝ → X.Low → PS 3 → ℝ
  /-- Wave projector (perturbed: wave lift). -/
  wave : Bool → ℝ → X.Low → MSym 3 I I
  /-- Unperturbed damped cluster projector. -/
  damp : X.Damp → ℝ → MSym 3 I I
  /-- Damped decay rates; eigenvalue = −rate·length. -/
  rate : X.Damp → ℝ
  /-- Frequency function for damping; the default is the flat torus
  length. It can differ from the latter in the atlas construction. -/
  length : PS 3 → ℝ := fun z => eucl z.2

variable {X : Indices}

/-- Portion of the frozen quadratic vertex (both orderings, their
symmetric average). -/
inductive QuadSide where
  | sym
  | raw
  | flip

namespace Sys

variable (s : Sys I X)

/-- The lower arguments. Taking real part just allows application to any state. -/
def b (t : ℝ) (u : FSeq 3 I) (x : V 3) : X.Low :=
  fun i => (s.L.read t u x i).re

/-- Full RHS of the equation ∂ₜu = F(t,u). -/
def F (t : ℝ) (u : FSeq 3 I) : FSeq 3 I :=
  s.d t +
    s.V₁.op t (vanalyze (fun x =>
      s.c₀ t x (s.b t u x) *ᵥ s.U₀.read t u x)) +
    s.V₀.op t (vanalyze (fun x =>
      s.c₁ t x (s.b t u x) *ᵥ s.U₁.read t u x +
      s.c₂ t x (s.b t u x) *ᵥ outer (s.U₀.read t u x) (s.U₀.read t u x)))

/-- Linearization of the RHS in the state at zero (on smooth, real inputs). -/
def H (t : ℝ) : FOp 3 I I :=
  (s.V₁.op t ∘ₗ vmulOp (fun x => s.c₀ t x 0) ∘ₗ s.U₀.op t) +
  (s.V₀.op t ∘ₗ vmulOp (fun x => s.c₁ t x 0) ∘ₗ s.U₁.op t)

attribute [irreducible] F H

/-! ## Higher Taylor terms -/

def q₀ (t : ℝ) (x : V 3) : Matrix X.V₁ (X.L × X.U₀) ℂ :=
  divide (s.c₀ t x) 0

def q₁ (t : ℝ) (x : V 3) : Matrix X.V₀ (X.L × X.U₁) ℂ :=
  divide (s.c₁ t x) 0

def q₂ (t : ℝ) (x : V 3) : Matrix X.V₀ (X.U₀ × X.U₀) ℂ :=
  s.c₂ t x 0

def t₀ (t : ℝ) (x : V 3) : Matrix X.V₁ (X.L × X.L × X.U₀) ℂ :=
  divide (divide (s.c₀ t x)) 0

def t₁ (t : ℝ) (x : V 3) : Matrix X.V₀ (X.L × X.L × X.U₁) ℂ :=
  divide (divide (s.c₁ t x)) 0

def t₂ (t : ℝ) (x : V 3) : Matrix X.V₀ (X.L × X.U₀ × X.U₀) ℂ :=
  divide (s.c₂ t x) 0

def rem₀ : Coeff X (X.L × X.L × X.L × X.U₀) X.V₁ :=
  fun t x => divide (divide (divide (s.c₀ t x)))

def rem₁ : Coeff X (X.L × X.L × X.L × X.U₁) X.V₀ :=
  fun t x => divide (divide (divide (s.c₁ t x)))

def rem₂ : Coeff X (X.L × X.L × X.U₀ × X.U₀) X.V₀ :=
  fun t x => divide (divide (s.c₂ t x))

/-- Unsymmetrized quadratic term. -/
def rawQ (t : ℝ) : FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I :=
  atom₂ (s.L.op t) (s.U₀.op t) (s.q₀ t) (s.V₁.op t) +
  atom₂ (s.L.op t) (s.U₁.op t) (s.q₁ t) (s.V₀.op t) +
  atom₂ (s.U₀.op t) (s.U₀.op t) (s.q₂ t) (s.V₀.op t)

/-- Symmetrized quadratic term. -/
def Q (t : ℝ) : FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I :=
  sym₂ (s.rawQ t)

/-- Unsymmetrized cubic term. -/
def rawT (t : ℝ) : FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I :=
  atom₃ (s.L.op t) (s.L.op t) (s.U₀.op t) (s.t₀ t) (s.V₁.op t) +
  atom₃ (s.L.op t) (s.L.op t) (s.U₁.op t) (s.t₁ t) (s.V₀.op t) +
  atom₃ (s.L.op t) (s.U₀.op t) (s.U₀.op t) (s.t₂ t) (s.V₀.op t)

/-- Symmetrized cubic term. -/
def T (t : ℝ) : FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I :=
  sym₃ (s.rawT t)

theorem Q_comm (t u v) : s.Q t u v = s.Q t v u :=
  sym₂_comm ..

theorem T_swap₁₂ (t u v w) : s.T t u v w = s.T t v u w :=
  sym₃_swap₁₂ ..

theorem T_swap₂₃ (t u v w) : s.T t u v w = s.T t u w v :=
  sym₃_swap₂₃ ..

attribute [irreducible] Q T

/-! ## Frozen symbols -/

/-- Principal generator at fixed lower arguments. -/
def G (t : ℝ) (b : X.Low) : MSym 3 I I :=
  fun z =>
    s.V₁.top t z * s.c₀ t z.1 b * s.U₀.top t z +
    s.V₀.top t z * s.c₁ t z.1 b * s.U₁.top t z

/-- Unperturbed projector. -/
def proj (j : X.Cluster) (t : ℝ) : MSym 3 I I :=
  Sum.elim (fun σ => s.wave σ t 0) (fun d => s.damp d t) j

/-- Unperturbed eigenvalue. -/
def eig (j : X.Cluster) (t : ℝ) (z : PS 3) : ℂ :=
  Sum.elim (fun σ => Complex.I * s.phase σ t 0 z)
    (fun d => -(s.rate d : ℂ) * s.length z) j

section Frozen

variable [Fintype I]

/-- Unsymmetrized frozen quadratic vertex before applying order-1 output slot. -/
def frozen₁ (t : ℝ) (x ξ η : V 3) (u v : Arr I) : Arr X.V₁ :=
  s.q₀ t x *ᵥ outer (s.L.top t (x, ξ) *ᵥ u) (s.U₀.top t (x, η) *ᵥ v)

/-- Unsymmetrized frozen quadratic vertex before applying order-0 output slot.
In particular this is used for the mean cancellation test. -/
def frozen₀ (t : ℝ) (x ξ η : V 3) (u v : Arr I) : Arr X.V₀ :=
  s.q₁ t x *ᵥ outer (s.L.top t (x, ξ) *ᵥ u) (s.U₁.top t (x, η) *ᵥ v) +
  s.q₂ t x *ᵥ outer (s.U₀.top t (x, ξ) *ᵥ u) (s.U₀.top t (x, η) *ᵥ v)

def frozenRaw (t : ℝ) (x ξ η ζ : V 3) (u v : Arr I) : Arr I :=
  (s.V₁.top t (x, ζ) *ᵥ s.frozen₁ t x ξ η u v) +
  (s.V₀.top t (x, ζ) *ᵥ s.frozen₀ t x ξ η u v)

/-- Leading frozen quadratic vertex, at three independent covectors. -/
def frozen (side : QuadSide) (t : ℝ) (x ξ η ζ : V 3) (u v : Arr I) : Arr I :=
  match side with
  | .sym => (2 : ℂ)⁻¹ • (s.frozenRaw t x ξ η ζ u v + s.frozenRaw t x η ξ ζ v u)
  | .raw => s.frozenRaw t x ξ η ζ u v
  | .flip => s.frozenRaw t x η ξ ζ v u

/-- Frozen vertex projected on all three slots. -/
def modal (side : QuadSide) (i j k : X.Cluster) (t : ℝ) (x ξ η ζ : V 3) (u v : Arr I) : Arr I :=
  s.proj k t (x, ζ) *ᵥ s.frozen side t x ξ η ζ
    (s.proj i t (x, ξ) *ᵥ u) (s.proj j t (x, η) *ᵥ v)

attribute [irreducible] frozen modal

end Frozen

/-! ## Galerkin versions

Note the first argument is actual cutoff scale in `gal`, nominal large
frequency in `src`, `lin`, `q`, `c`.
-/

/-- Full equation, cutoff at K (cutoff acts by identity through K). -/
def gal (K t : ℝ) (u : FSeq 3 I) : FSeq 3 I :=
  lpLow K (s.F t (lpLow K u))

/-- Forcing term, cutoff at N². -/
def src (N t : ℝ) : FSeq 3 I := lpLow (N ^ 2) (s.d t)

/-- Linear part, cutoff at N² on all ports. -/
def lin (N t : ℝ) : FOp 3 I I :=
  lpLow (N ^ 2) ∘ₗ s.H t ∘ₗ lpLow (N ^ 2)

/-- Quadratic term, cutoff at N² on all ports. -/
def q (N t : ℝ) : FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I :=
  let A := lpLow (I := I) (N ^ 2)
  ports A (ports A A) (s.Q t)

/-- Cubic term, cutoff at N² on all ports. -/
def c (N t : ℝ) : FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I :=
  let A := lpLow (I := I) (N ^ 2)
  ports A (ports A (ports A A)) (s.T t)

theorem lin_apply (N t u) :
    s.lin N t u = lpLow (N ^ 2) (s.H t (lpLow (N ^ 2) u)) := rfl

theorem q_apply (N t u v) :
    s.q N t u v = lpLow (N ^ 2) (s.Q t (lpLow (N ^ 2) u) (lpLow (N ^ 2) v)) := by
  simp only [q, ports_apply]

theorem c_apply (N t u v w) :
    s.c N t u v w = lpLow (N ^ 2)
      (s.T t (lpLow (N ^ 2) u) (lpLow (N ^ 2) v) (lpLow (N ^ 2) w)) := by
  simp only [c, ports_apply]

attribute [irreducible] gal src lin q c

theorem q_comm (N t u v) : s.q N t u v = s.q N t v u := by
  rw [q_apply, q_apply, Q_comm]

theorem c_swap₁₂ (N t u v w) : s.c N t u v w = s.c N t v u w := by
  rw [c_apply, c_apply, T_swap₁₂]

theorem c_swap₂₃ (N t u v w) : s.c N t u v w = s.c N t u w v := by
  rw [c_apply, c_apply, T_swap₂₃]

end Sys
end Equation

/-! ## Finite chains

Helper for "through k derivatives"; `D x x'` means `x` has a derivative `x'`.
-/

section Chain

variable {α β γ : Type*}

def DChain (P : α → Prop) (D : α → α → Prop) : ℕ → α → Prop
  | 0, x => P x
  | k + 1, x => P x ∧ ∃ y, D x y ∧ DChain P D k y

namespace DChain

variable {P : α → Prop} {Q : β → Prop} {R : γ → Prop}
variable {D : α → α → Prop} {E : β → β → Prop} {F : γ → γ → Prop}
variable {k : ℕ} {x : α} {y : β}

theorem head (h : DChain P D k x) : P x := by
  cases k with
  | zero => simpa only [DChain] using h
  | succ _ => rw [DChain] at h; exact h.1

theorem next (h : DChain P D (k + 1) x) :
    ∃ y, D x y ∧ DChain P D k y := by
  rw [DChain] at h
  exact h.2

theorem succ (hx : P x) {x'} (hd : D x x') (h : DChain P D k x') :
    DChain P D (k + 1) x := by
  rw [DChain]
  exact ⟨hx, _, hd, h⟩

theorem base (h : P x) : DChain P D 0 x := by simpa only [DChain]

theorem lower (h : DChain P D (k + 1) x) : DChain P D k x := by
  induction k generalizing x with
  | zero => exact base h.head
  | succ k ih =>
    let ⟨_, hd, h'⟩ := h.next
    exact succ h.head hd (ih h')

theorem of_postfixed (S : α → Prop) (h : ∀ x, S x → P x ∧ ∃ x', D x x' ∧ S x')
    (hx : S x) : DChain P D k x := by
  induction k generalizing x with
  | zero => exact base (h _ hx).1
  | succ k ih =>
    let ⟨hp, _, hd, hx'⟩ := h _ hx
    exact succ hp hd (ih hx')

theorem map (hx : DChain P D k x) (f : α → β) (hf : ∀ x, P x → Q (f x))
    (df : ∀ x x', P x → P x' → D x x' → E (f x) (f x')) :
    DChain Q E k (f x) := by
  induction k generalizing x with
  | zero => exact base (hf _ hx.head)
  | succ k ih =>
    let ⟨_, dx, hx'⟩ := hx.next
    exact succ (hf _ hx.head) (df _ _ hx.head hx'.head dx) (ih hx')

theorem map₂ (hx : DChain P D k x) (hy : DChain Q E k y) (f : α → β → γ)
    (hf : ∀ x y, P x → Q y → R (f x y))
    (df : ∀ x y x' y', D x x' → E y y' → F (f x y) (f x' y')) :
    DChain R F k (f x y) := by
  induction k generalizing x y with
  | zero => exact base (hf _ _ hx.head hy.head)
  | succ k ih =>
    let ⟨_, dx, hx'⟩ := hx.next
    let ⟨_, dy, hy'⟩ := hy.next
    exact succ (hf _ _ hx.head hy.head) (df _ _ _ _ dx dy) (ih hx' hy')

theorem product (hx : DChain P D k x) (hy : DChain Q E k y) (f : α → β → γ) (add : γ → γ → γ)
    (hf : ∀ x y, P x → Q y → R (f x y))
    (df : ∀ x y x' y', P x → Q y → P x' → Q y' → D x x' → E y y' →
      F (f x y) (add (f x' y) (f x y')))
    (ha : ∀ m u v, DChain R F m u → DChain R F m v → DChain R F m (add u v)) :
    DChain R F k (f x y) := by
  induction k generalizing x y with
  | zero => exact base (hf _ _ hx.head hy.head)
  | succ k ih =>
    let ⟨_, dx, hx'⟩ := hx.next
    let ⟨_, dy, hy'⟩ := hy.next
    exact succ (hf _ _ hx.head hy.head)
      (df _ _ _ _ hx.head hy.head hx'.head hy'.head dx dy)
      (ha k _ _ (ih hx' hy.lower) (ih hx.lower hy'))

end DChain

attribute [irreducible] DChain

end Chain

/-! ## Smooth data -/

section Symbols

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth macroscopic field on spacetime. -/
structure Macro (f : Hy (ℝ → V 3 → E)) : Prop where
  per : Ev (∀ t, TPer (f t))
  jet (z : Hy (ℝ × V 3)) : AllJetAt sharp 1 (fun z => f z.1 z.2) z

/-- With additional parameters, bounds global. -/
structure MacroParam (f : Hy (ℝ → V 3 → P → E)) : Prop where
  per : Ev (∀ t, TPer (f t))
  jet (z : Hy ((ℝ × V 3) × P)) :
    AllJetAt sharp 1 (fun z => f z.1.1 z.1.2 z.2) z

/-- Smooth homogeneous symbol with parameters, controlled on the unit sphere. -/
structure HomGood (m : ℝ) (a : Hy (P → PS 3 → E)) : Prop where
  hom : Ev (∀ p x ξ, ξ ≠ 0 → ∀ r : ℝ, 0 < r → a p (x, r • ξ) = r ^ m • a p (x, ξ))
  per : Ev (∀ p ξ, ξ ≠ 0 → TPer fun x => a p (x, ξ))
  jet (z : Hy (P × PS 3)) (hz : Ev (eucl z.2.2 = 1)) :
    AllJetAt sharp 1 (fun z => a z.1 z.2) z

/-- With the first (time) parameter distinguished. -/
abbrev HomGood₂ (m : ℝ) (a : Hy (ℝ → P → PS 3 → E)) : Prop :=
  HomGood m (fun tb : ℝ × P => a tb.1 tb.2)

/-- Standard cutoff at the origin. -/
def homCut (a : PS 3 → E) (z : PS 3) : E :=
  (1 - lpLowSym 1 z.2) • a z

end Symbols

variable {I J : Type} {X : Indices}

def RealMatrix (a : Matrix J I ℂ) : Prop :=
  ∀ j i, conj (a j i) = a j i

def RealOp (A : FOp 3 I J) : Prop :=
  ∀ u, vflipConj (A u) = A (vflipConj u)

variable [Fintype I] [Fintype J]

structure CoeffGood (c : Hy (Coeff X I J)) : Prop extends MacroParam c where
  real : Ev (∀ t x b, RealMatrix (c t x b))

/-- Operator estimates through k time derivatives. -/
def OpSmooth (m : ℝ) (k : ℕ) (A : Hy (ℝ → FOp 3 I J))
    (a : Paint := .std) : Prop :=
  DChain (α := Hy (ℝ → FOp 3 I J))
    (fun B => ∀ t : Hy ℝ, InkOp a sharp m (B t))
    (fun B B' => Ev (EntryDerivOn Set.univ B B')) k A

structure SlotGood (m : ℝ) (S : Hy (Slot I J)) : Prop where
  smooth (k : ℕ) : OpSmooth m k S.op
  real : Ev (∀ t, RealOp (S.op t))
  top : HomGood m S.top
  leading (t : Hy ℝ) : Leading sharp m (S.op t) (homCut (S.top t))

/-- Like `SlotGood`, but allowing a larger operator class and only
requiring regularity (also of the symbol), not agreement to leading order. -/
structure SmoothSlot (a : Paint) (m : ℝ) (S : Hy (Slot I J)) : Prop where
  smooth (k : ℕ) : OpSmooth m k S.op a
  real : Ev (∀ t, RealOp (S.op t))
  top : HomGood m S.top

theorem SlotGood.weak {m : ℝ} {S : Hy (Slot I J)} (h : SlotGood m S) : SmoothSlot .std m S :=
  ⟨h.smooth, h.real, h.top⟩

/-- Smooth spatial array path to order k in time, with sharp bounds at all Sobolev orders. -/
def ArraySmooth (k : ℕ) (u : Hy (ℝ → FSeq 3 I)) : Prop :=
  DChain (α := Hy (ℝ → FSeq 3 I))
    (fun v => ∀ (t : Hy ℝ) (r : ℝ), OBall sharp (vsob r) (v t) 1)
    (fun v w => Ev (PathDerivOn Set.univ v w)) k u

structure SourceGood (d : Hy (ℝ → FSeq 3 I)) : Prop where
  smooth (k : ℕ) : ArraySmooth k d
  real : Ev (∀ t, vflipConj (d t) = d t)

/-- Basic coat of regularity. No spectral hypotheses. -/
structure Coat (a : Paint) (s : Hy (Sys I X)) : Prop where
  d : SourceGood s.d
  L : SmoothSlot a (-1) s.L
  U₀ : SmoothSlot a 0 s.U₀
  U₁ : SmoothSlot a 1 s.U₁
  V₀ : SmoothSlot a 0 s.V₀
  V₁ : SmoothSlot a 1 s.V₁
  c₀ : CoeffGood s.c₀
  c₁ : CoeffGood s.c₁
  c₂ : CoeffGood s.c₂

/-! ## Spectral structure -/

def Sys.symm (s : Sys I X) (t : ℝ) (b : X.Low) (z : PS 3) : Matrix I I ℂ :=
  (s.R t b z)ᴴ * s.R t b z

/-- Symbol identities at one point, for lower arguments in the working range. -/
structure Perturbed (s : Sys I X) (t : ℝ) (b : X.Low) (z : PS 3) : Prop where
  left_inv [DecidableEq I] : s.Rinv t b z * s.R t b z = 1
  dissip : s.symm t b z * s.G t b z + (s.G t b z)ᴴ * s.symm t b z =
    -(eucl z.2 • ((s.D t b z)ᴴ * s.D t b z))
  wave (i) : s.G t b z * s.wave i t b z =
    (Complex.I * s.phase i t b z) • s.wave i t b z

/-- Full set of algebraic projections at zero lower arguments. -/
structure Diagonal (s : Sys I X) (t : ℝ) (z : PS 3) : Prop where
  total [DecidableEq I] : ∑ i, s.proj i t z = 1
  idem (i) : s.proj i t z * s.proj i t z = s.proj i t z
  orth {i j} : i ≠ j → s.proj i t z * s.proj j t z = 0
  G_proj (i) : s.G t 0 z * s.proj i t z = s.eig i t z • s.proj i t z

theorem Diagonal.proj_G {s : Sys I X} {t : ℝ} {z : PS 3} (h : Diagonal s t z) (i) :
    s.proj i t z * s.G t 0 z = s.eig i t z • s.proj i t z := by
  classical
  rw [← mul_one (s.proj i t z * _), ← h.total, Finset.mul_sum]
  simp_rw [mul_assoc, h.G_proj, Matrix.mul_smul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), h.idem]
  intro j _ hji
  rw [h.orth hji.symm, smul_zero]

/-- Sign of a wave. -/
def phaseSign (i : Bool) : ℝ := if i then 1 else -1

/-- Oriented direction of a wave covector. -/
def oriented (i : Bool) (ξ : V 3) : V 3 := (phaseSign i / eucl ξ) • ξ

/-- Square-root dispersion relation at zero lower arguments. -/
structure Dispersion (s : Hy (Sys I X))
    (v : Hy (ℝ → V 3 → V 3))
    (g : Hy (ℝ → V 3 → Matrix (Fin 3) (Fin 3) ℝ)) : Prop where
  shift : Macro v
  form : Macro g
  symmetric : Ev (∀ t x, (g t x)ᵀ = g t x)
  elliptic (t : Hy ℝ) (x ξ : Hy (V 3)) :
    ‖ξ‖ ≲[sharp] Real.sqrt (ξ ⬝ᵥ (g t x *ᵥ ξ))
  phase : Ev (∀ i t x ξ, ξ ≠ 0 →
    s.phase i t 0 (x, ξ) = (v t x ⬝ᵥ ξ) + phaseSign i * Real.sqrt (ξ ⬝ᵥ (g t x *ᵥ ξ)))

/-- Elliptic scalar frequency function. -/
structure LengthGood (l : Hy (PS 3 → ℝ)) : Prop where
  hom : HomGood 1 (fun _ : ℝ => l)
  nonneg : Ev (∀ z, 0 ≤ l z)
  elliptic (z : Hy (PS 3)) : eucl z.2 ≲[sharp] l z

/-- Spectral hypotheses for a system (no analytic properties of its
operator slots). -/
structure Modes (s : Hy (Sys I X)) : Prop where
  phase (i : Bool) : HomGood₂ 1 (s.phase i)
  wave (i : Bool) : HomGood₂ 0 (s.wave i)
  damp (j : X.Damp) : HomGood 0 (s.damp j)
  rate (j : X.Damp) : Ev (0 < s.rate j) ∧ s.rate j ≐[sharp] 1
  diagonal : Ev (∀ t z, z.2 ≠ 0 → Diagonal s t z)
  dispersion : ∃ v g, Dispersion s v g
  length : LengthGood s.length

/-- Zero of angular order two: at alignment the wave-wave-wave
vertex vanishes, together with its frequency derivatives subject to
the sum constraint on the output. Directional formulation. -/
def NullQuadratic (s : Sys I X) (side : QuadSide) : Prop :=
  ∀ i j k t x u v,
    let f := fun ξ η => s.modal side (.inl i) (.inl j) (.inl k) t x ξ η (ξ + η) u v
    ∀ ξ η, ξ ≠ 0 → η ≠ 0 → ξ + η ≠ 0 →
      oriented i ξ = oriented k (ξ + η) →
      oriented j η = oriented k (ξ + η) →
      f ξ η = 0 ∧ ∀ ξ' η', deriv (fun r : ℝ => f (ξ + r • ξ') (η + r • η')) 0 = 0

/-! ## Hypotheses -/

/-- Hypotheses for the estimates on an Rf system, before the assumptions
on covariance and random seeds. See `Sys` for the data format. -/
structure TorusGood (s : Hy (Sys I X)) : Prop where
  d : SourceGood s.d
  L : SlotGood (-1) s.L
  U₀ : SlotGood 0 s.U₀
  U₁ : SlotGood 1 s.U₁
  V₀ : SlotGood 0 s.V₀
  V₁ : SlotGood 1 s.V₁
  c₀ : CoeffGood s.c₀
  c₁ : CoeffGood s.c₁
  c₂ : CoeffGood s.c₂
  R : HomGood₂ 0 s.R
  Rinv : HomGood₂ 0 s.Rinv
  D : HomGood₂ 0 s.D
  phase (i : Bool) : HomGood₂ 1 (s.phase i)
  wave (i : Bool) : HomGood₂ 0 (s.wave i)
  damp (j : X.Damp) : HomGood 0 (s.damp j)
  rate (j : X.Damp) : Ev (0 < s.rate j) ∧ s.rate j ≐[sharp] 1
  perturbed : ∃ r : Hy ℝ, Ev (0 < r) ∧ r ≐[sharp] 1 ∧
    Ev (∀ t b z, ‖b‖ ≤ r → z.2 ≠ 0 → Perturbed s t b z)
  diagonal : Ev (∀ t z, z.2 ≠ 0 → Diagonal s t z)
  dispersion : ∃ v g, Dispersion s v g
  null : Ev (NullQuadratic s .sym)
  length : Ev (∀ z, s.length z = eucl z.2)

/-- Indexing the upper-level proofs by their analytic backend.
This lets us run the same construction of histories, residual estimate,
and final Galerkin argument with a different set of system hypotheses,
given the same APIs for (e.g.) vertices, energy and stability.

`torusEngine` keeps the original meaning of `Good` in the default scope;
proofs general over backends take an arbitrary instance argument. -/
class Engine where
  good {I : Type} {X : Indices} [Fintype I] (s : Hy (Sys I X)) : Prop

@[reducible, instance low] def torusEngine : Engine := ⟨TorusGood⟩

abbrev Good [Engine] (s : Hy (Sys I X)) : Prop := Engine.good s

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance low] SmoothBranching.Stat.Rf.torusEngine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

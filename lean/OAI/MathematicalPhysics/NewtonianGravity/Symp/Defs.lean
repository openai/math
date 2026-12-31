module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# Symplectic geometry – basic definitions

API used throughout, particularly Papers I (flight transfer), II (encounter sections
and symplectic approximation), III (steering).

We work in charts over real normed spaces (typically finite-dimensional). No manifold
infrastructure required. Forms are unbundled: this allows also the presymplectic
(degenerate) forms that arise e.g. on energy shells before reducing by the flow; and the
forms may depend on the point (e.g. after reduction in curvilinear coordinates).

* `Bil E` is the type of continuous real bilinear forms, curried as CLMs.
* Predicate `IsSymp Ω`: `Ω : Bil E` is skew and nondegenerate. Use `Ω.inverse`
  to raise indices (in finite dimension).
* Constructors: `canon E` on two copies of an inner product space → positions first;
  `ofPairing` generalization; `cotangent`; `prodForm`, `piForm`, `pull`.
* `Preserves Ω σ A`: `A : E →L F` preserves forms, pulling back the target form σ to
  the source form Ω. Use `Preserves (c • Ω) σ A` for scaled preservation.
  No nondegeneracy or invertibility implied.
* To say a differentiable map `f : E → F` preserves (constant) forms Ω, σ at a
  point `x`, write `Preserves Ω σ (fderiv ℝ f x)`. Require regularity, injectivity
  etc. separately.
* Variable forms `E → Bil E`: `pull2`, `d1`, `IsClosedAt`, `ham`, `poisson`.
* Linear algebra: `orth`, `IsLagrangian`, `spAdj`, `spAlg`.

## Sign conventions

As in the papers:

* Canonical form Ω = ∑ dq∧dp, the **negative** exterior derivative of p dq.
* Hamiltonian vector field `ham Ω H` satisfies Ω(X_H, v) = dH(v).
* Poisson bracket {H,K} = dH(X_K) = Ω(X_H,X_K); hence X_{ {H,K} } = [X_K,X_H]
  with Mathlib's vector field Lie bracket [X,Y] = DY X − DX Y.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous real bilinear forms. -/
abbrev Bil (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

/-- Skew-symmetry of a form. -/
def IsSkew (Ω : Bil E) : Prop := ∀ x y, Ω x y = - Ω y x

/-- A skew-symmetric, nondegenerate bilinear form. Note this provides an isomorphism
with the dual when E is finite-dimensional; the definition doesn't include that assumption. -/
structure IsSymp (Ω : Bil E) : Prop where
  skew : IsSkew Ω
  injective : Function.Injective Ω

/-- `Preserves Ω σ A` says A pulls back σ to Ω.
`Preserves (c • Ω) σ A` says preservation up to scale c.
Does not assert that Ω or σ is symplectic, nor that A is an isomorphism. -/
def Preserves (Ω : Bil E) (σ : Bil F) (A : E →L[ℝ] F) : Prop :=
  ∀ x y, σ (A x) (A y) = Ω x y

/-- Linear pullback. -/
def pull (σ : Bil F) (A : E →L[ℝ] F) : Bil E := σ.bilinearComp A A

@[simp]
theorem pull_apply (σ : Bil F) (A : E →L[ℝ] F) (x y : E) :
    pull σ A x y = σ (A x) (A y) :=
  bilinearComp_apply ..

theorem preserves_iff {Ω : Bil E} {σ : Bil F} {A : E →L[ℝ] F} :
    Preserves Ω σ A ↔ pull σ A = Ω := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact (pull_apply ..).trans (h x y)
  · rintro rfl x y
    exact (pull_apply ..).symm

theorem Preserves.pull_eq {Ω : Bil E} {σ : Bil F} {A : E →L[ℝ] F}
    (h : Preserves Ω σ A) : pull σ A = Ω :=
  preserves_iff.mp h

/-! ### Constructors -/

/-- Direct sum of forms. -/
def prodForm (Ω : Bil E) (σ : Bil F) : Bil (E × F) :=
  pull Ω (fst ℝ E F) + pull σ (snd ℝ E F)

theorem prodForm_apply (Ω : Bil E) (σ : Bil F) (x y : E × F) :
    prodForm Ω σ x y = Ω x.1 y.1 + σ x.2 y.2 := by
  simp only [prodForm, add_apply, pull_apply, coe_fst', coe_snd']

section
variable {ι : Type*} [Fintype ι]
variable {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]

/-- Finite direct sum. -/
def piForm (Ω : ∀ i, Bil (G i)) : Bil (∀ i, G i) :=
  ∑ i, pull (Ω i) (proj i)

theorem piForm_apply (Ω : ∀ i, Bil (G i)) (x y : ∀ i, G i) :
    piForm Ω x y = ∑ i, Ω i (x i) (y i) := by
  simp only [piForm, sum_apply, pull_apply, proj_apply]
end

/-- Antisymmetrization (without dividing by 2). -/
def antisymmetrize2 (B : Bil E) : Bil E := B - B.flip

theorem antisymmetrize2_apply (B : Bil E) (x y : E) : antisymmetrize2 B x y = B x y - B y x := rfl

/-- Exterior product of two covectors. -/
def wedge1 (a b : E →L[ℝ] ℝ) : Bil E := antisymmetrize2 (a.smulRight b)

theorem wedge1_apply (a b : E →L[ℝ] ℝ) (x y : E) :
    wedge1 a b x y = a x * b y - a y * b x := by
  simp only [wedge1, antisymmetrize2_apply, smulRight_apply, smul_apply, smul_eq_mul]

/-- Canonical form for an arbitrary pairing of positions in E and momenta in F. -/
def ofPairing (B : E →L[ℝ] F →L[ℝ] ℝ) : Bil (E × F) :=
  antisymmetrize2 (B.bilinearComp (fst ℝ E F) (snd ℝ E F))

theorem ofPairing_apply (B : E →L[ℝ] F →L[ℝ] ℝ) (x y : E × F) :
    ofPairing B x y = B x.1 y.2 - B y.1 x.2 := by
  simp only [ofPairing, antisymmetrize2_apply, bilinearComp_apply, coe_fst', coe_snd']

section
variable (Q : Type*) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Canonical form induced by inner product (`dq ∧ dp`, positions first). -/
def canon : Bil (Q × Q) := ofPairing (innerSL ℝ)

theorem canon_apply (x y : Q × Q) :
    canon Q x y = ⟪x.1, y.2⟫ - ⟪y.1, x.2⟫ :=
  ofPairing_apply (innerSL ℝ) x y
end

/-- Cotangent bundle canonical form (positions first). -/
def cotangent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Bil (E × StrongDual ℝ E) :=
  ofPairing (apply ℝ ℝ)

theorem cotangent_apply (x y : E × StrongDual ℝ E) :
    cotangent E x y = y.2 x.1 - x.2 y.1 :=
  ofPairing_apply _ x y

/-! ### Differential forms -/

/-- Exterior derivative of a one-form (use where differentiable). -/
def d1 (α : E → E →L[ℝ] ℝ) (x : E) : Bil E :=
  antisymmetrize2 (fderiv ℝ α x)

theorem d1_apply (α : E → E →L[ℝ] ℝ) (x u v : E) :
    d1 α x u v = fderiv ℝ α x u v - fderiv ℝ α x v u :=
  antisymmetrize2_apply ..

/-- Pullback of a one-form (use where `f` differentiable). -/
def pull1 (α : F → F →L[ℝ] ℝ) (f : E → F) (x : E) : E →L[ℝ] ℝ :=
  (α (f x)).comp (fderiv ℝ f x)

@[simp] theorem pull1_apply (α : F → F →L[ℝ] ℝ) (f : E → F) (x u : E) :
    pull1 α f x u = α (f x) (fderiv ℝ f x u) := rfl

/-- Pullback of a two-form (use where `f` differentiable). -/
def pull2 (Ω : F → Bil F) (f : E → F) (x : E) : Bil E :=
  pull (Ω (f x)) (fderiv ℝ f x)

@[simp] theorem pull2_apply (Ω : F → Bil F) (f : E → F) (x u v : E) :
    pull2 Ω f x u v = Ω (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) :=
  pull_apply ..

/-- A two-form is closed at a point: differentiable there, skew near there and exterior
derivative zero there. -/
structure IsClosedAt (Ω : E → Bil E) (x : E) : Prop where
  diff : DifferentiableAt ℝ Ω x
  eventually_skew : ∀ᶠ y in 𝓝 x, IsSkew (Ω y)
  cyclic (u v w : E) : fderiv ℝ Ω x u v w + fderiv ℝ Ω x v w u + fderiv ℝ Ω x w u v = 0

/-- Hamiltonian vector field for a (possibly nonconstant) symplectic form.
Use where `H` differentiable and `Ω x` invertible. -/
def ham (Ω : E → Bil E) (H : E → ℝ) (x : E) : E :=
  (Ω x).inverse (fderiv ℝ H x)

/-- Poisson bracket. -/
def poisson (Ω : E → Bil E) (H K : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ H x (ham Ω K x)

/-! ### Linear algebra -/

/-- Symplectic adjoint of A (use when Ω invertible).
Satisfies `Ω (spAdj Ω σ A y) x = σ y (A x)`. -/
def spAdj (Ω : Bil E) (σ : Bil F) (A : E →L[ℝ] F) : F →L[ℝ] E :=
  Ω.inverse.comp ((σ.flip.comp A).flip)

/-- Linear symplectic group, as set of CLMs. -/
def sympSet (Ω : Bil E) : Set (E →L[ℝ] E) :=
  {A | Preserves Ω Ω A}

/-- Symplectic Lie algebra as a subspace. -/
def spAlg (Ω : Bil E) : Submodule ℝ (E →L[ℝ] E) where
  carrier := {X | ∀ x y, Ω (X x) y = -Ω x (X y)}
  add_mem' {X Y} hX hY x y := by
    simp only [add_apply, map_add, hX x y, hY x y, neg_add]
  zero_mem' x y := by simp only [zero_apply, map_zero, neg_zero]
  smul_mem' t X hX x y := by
    simp only [smul_apply, map_smul, hX x y, smul_neg]

theorem mem_spAlg {Ω : Bil E} {X : E →L[ℝ] E} :
    X ∈ spAlg Ω ↔ ∀ x y, Ω (X x) y = -Ω x (X y) := Iff.rfl

/-- Symplectic orthogonal. -/
def orth (Ω : Bil E) (W : Submodule ℝ E) : Submodule ℝ E where
  carrier := {y | ∀ x ∈ W, Ω x y = 0}
  add_mem' h₁ h₂ x hx := by rw [map_add, h₁ x hx, h₂ x hx, add_zero]
  zero_mem' x _ := map_zero _
  smul_mem' t y hy x hx := by rw [map_smul, hy x hx, smul_zero]

theorem mem_orth {Ω : Bil E} {W : Submodule ℝ E} {y : E} :
    y ∈ orth Ω W ↔ ∀ x ∈ W, Ω x y = 0 := Iff.rfl

/-- Lagrangian subspace. -/
def IsLagrangian (Ω : Bil E) (W : Submodule ℝ E) : Prop := orth Ω W = W

end OAI.MathematicalPhysics.NewtonianGravity.Symp

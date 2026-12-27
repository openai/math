module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Basic operations on representations

Here and elsewhere we use Mathlib's `Representation R G V`
(a monoid homomorphism to endomorphisms; actions are on the left).
For equivariant linear maps/equivalences, `open scoped OAI.NumberTheory.BirchSwinnertonDyer.RepNotation`
provides `ρ →ᵣ σ`, `ρ ≃ᵣ σ`.

The new operations here are: `pull` (restriction, inflation etc.),
`pi` (possibly infinite product), `baseChange` (extend scalars),
`restrictScalars`, and `twist` by a linear character.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace RepNotation

/-- An equivariant linear map (`Representation.IntertwiningMap`). -/
scoped infixr:25 " →ᵣ " => Representation.IntertwiningMap

/-- An equivariant linear equivalence (`Representation.Equiv`). -/
scoped infixl:25 " ≃ᵣ " => Representation.Equiv

end RepNotation

namespace Representation
open _root_.Representation

variable {G H : Type*} [Monoid G] [Monoid H]

section Semiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Pull back along a homomorphism (precompose; e.g. restrict or inflate).
Keeps the `Representation` abbrev unlike `MonoidHom.comp`. -/
abbrev pull (φ : H →* G) (ρ : Representation R G V) : Representation R H V :=
  ρ.comp φ

@[simp] lemma pull_apply (φ : H →* G) (ρ : Representation R G V) (h : H) :
    ρ.pull φ h = ρ (φ h) := rfl


section Pi

variable {ι : Type*} {X : ι → Type*} [∀ i, AddCommMonoid (X i)] [∀ i, Module R (X i)]
  (ρ : ∀ i, Representation R G (X i))

/-- Product representation. -/
def pi : Representation R G (∀ i, X i) where
  toFun g := LinearMap.piMap (fun i => ρ i g)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp] lemma pi_apply_apply (g : G) (x : ∀ i, X i) (i : ι) :
    pi ρ g x i = ρ i g (x i) := rfl

end Pi

section Restrict

variable (S : Type*) [Semiring S] [SMul S R] [Module S V] [IsScalarTower S R V]

/-- Restriction of scalars. -/
def restrictScalars (ρ : Representation R G V) : Representation S G V where
  toFun g := (ρ g).restrictScalars S
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

@[simp] lemma restrictScalars_apply (ρ : Representation R G V) (g : G) (v : V) :
    ρ.restrictScalars S g v = ρ g v := rfl

end Restrict

end Semiring

section CommSemiring

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

section BaseChange

open scoped _root_.TensorProduct

variable (S : Type*) [Semiring S] [Algebra R S]

/-- Extension of scalars. -/
def baseChange (ρ : Representation R G V) : Representation S G (S ⊗[R] V) where
  toFun g := (ρ g).baseChange S
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' _ _ := by rw [map_mul, LinearMap.baseChange_mul]

lemma baseChange_apply (ρ : Representation R G V) (g : G) :
    ρ.baseChange S g = (ρ g).baseChange S := rfl

@[simp] lemma baseChange_tmul (ρ : Representation R G V) (g : G) (s : S) (v : V) :
    ρ.baseChange S g (s ⊗ₜ v) = s ⊗ₜ ρ g v := rfl

end BaseChange

/-- Twist by a linear character. -/
def twist (χ : G →* R) (ρ : Representation R G V) : Representation R G V where
  toFun g := χ g • (ρ g)
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, map_mul, smul_mul_smul_comm]

@[simp] lemma twist_apply (χ : G →* R) (ρ : Representation R G V) (g : G) :
    ρ.twist χ g = χ g • (ρ g) := rfl

/-- Linear character as a rank one representation. -/
def line (χ : G →* R) : Representation R G R :=
  twist χ (trivial R G R)

@[simp] lemma line_apply (χ : G →* R) (g : G) (r : R) :
    line χ g r = χ g * r := rfl

end CommSemiring

section Maps

open scoped RepNotation

variable {R V W : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] {ρ : Representation R G V} {σ : Representation R G W}

/-- Construct an intertwining map with a pointwise witness. -/
def IntertwiningMap.ofLinearMap (f : V →ₗ[R] W)
    (h : ∀ g v, f (ρ g v) = σ g (f v)) : ρ →ᵣ σ :=
  ⟨f, fun g => LinearMap.ext (h g)⟩

@[simp] lemma IntertwiningMap.ofLinearMap_apply (f : V →ₗ[R] W)
    (h : ∀ g v, f (ρ g v) = σ g (f v)) (v : V) :
    IntertwiningMap.ofLinearMap f h v = f v := rfl

/-- Construct an equivariant linear equivalence with a pointwise witness. -/
def Equiv.ofLinearEquiv (e : V ≃ₗ[R] W)
    (h : ∀ g v, e (ρ g v) = σ g (e v)) : ρ ≃ᵣ σ :=
  .mk e fun g => LinearMap.ext (h g)

@[simp] lemma Equiv.ofLinearEquiv_apply (e : V ≃ₗ[R] W)
    (h : ∀ g v, e (ρ g v) = σ g (e v)) (v : V) :
    Equiv.ofLinearEquiv e h v = e v := rfl

lemma IntertwiningMap.comm (f : ρ →ᵣ σ) (g : G) (v : V) :
    f (ρ g v) = σ g (f v) := f.isIntertwining _ _ _ _

lemma Equiv.comm (e : ρ ≃ᵣ σ) (g : G) (v : V) :
    e (ρ g v) = σ g (e v) := e.toIntertwiningMap.comm _ _

@[simp] lemma Equiv.coe_toLinearEquiv (e : ρ ≃ᵣ σ) :
    ⇑e.toLinearEquiv = e := rfl

end Maps

/-- Permutation representation on left cosets. -/
abbrev perm (R : Type*) [Semiring R] {G : Type*} [Group G] (H : Subgroup G) :
    Representation R G (MonoidAlgebra R (G ⧸ H)) :=
  ofMulAction R G (G ⧸ H)

end Representation

end OAI.NumberTheory.BirchSwinnertonDyer

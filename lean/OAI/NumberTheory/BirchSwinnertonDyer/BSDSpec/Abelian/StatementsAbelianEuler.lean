module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Analytic.Order

/-!
# Specification: abelian varieties and their L-functions

We present schemes via their functors of points (on affines).
* `Points.IsAV`: an abelian variety.
* `H1`: ℓ-adic H¹, taken by definition to be the dual of the Tate module,
  extended to ℂ.
* `IsEuler`: the system of inverse local factors (polynomials).

Also an analytic property relating Euler products and continuation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

set_option autoImplicit false

/-! ### Abelian varieties -/

/-- Points of a commutative group scheme over a ring (as yet, just data). -/
structure Points (R : Type) [CommRing R] where
  pt {S : Type} [CommRing S] : (R →+* S) → Type
  [group {S : Type} [CommRing S] (f : R →+* S) : AddCommGroup (pt f)]
  map {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T} :
    (i : S →+* T) → i.comp f = g → pt f →+ pt g

attribute [instance] Points.group

variable {R S : Type} [CommRing R] [CommRing S] {K : Type} [Field K]

namespace Points

abbrev pts (A : Points R) (S : Type) [CommRing S] [Algebra R S] := A.pt (algebraMap R S)

open AlgebraicGeometry CategoryTheory

abbrev affine (f : R →+* S) : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom f))

/-- Representation by a scheme. In particular ensures functoriality.
Schemes here and algebras of points are in universe 0. -/
structure Model (A : Points R) where
  obj : Over (Spec (.of R))
  equiv {S : Type} [CommRing S] (f : R →+* S) : A.pt f ≃ (affine f ⟶ obj)
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (h : i.comp f = g) (x : A.pt f) :
    (equiv g (A.map i h x)).left = Spec.map (CommRingCat.ofHom i) ≫ (equiv f x).left

/-- An abelian variety: a proper smooth geometrically integral
commutative group scheme over a field. -/
def IsAV (A : Points K) : Prop :=
  ∃ m : A.Model, IsProper m.obj.hom ∧ Smooth m.obj.hom ∧ GeometricallyIntegral m.obj.hom

structure Hom (A B : Points R) where
  app {S : Type} [CommRing S] (f : R →+* S) : A.pt f →+ B.pt f
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (h : i.comp f = g) (x : A.pt f) :
    app g (A.map i h x) = B.map i h (app f x)

@[instance_reducible]
def bc (A : Points R) (f : R →+* S) : Points S where
  pt g := A.pt (g.comp f)
  map i h := A.map i (by rw [← h]; rfl)

end Points

abbrev Galois (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

abbrev Points.geom (A : Points K) := A.pts (AlgebraicClosure K)

def Points.act (A : Points K) (σ : Galois K) : A.geom →+ A.geom :=
  A.map σ.toAlgHom.toRingHom (RingHom.ext σ.commutes)

/-! ### Inverse local factors -/

open NumberField

abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)
abbrev EulerProduct (K : Type) [Field K] [NumberField K] := FinitePrime K → Polynomial ℂ

section
variable [NumberField K]

def q (v : FinitePrime K) : ℕ := v.asIdeal.absNorm

/-- A place of the algebraic closure above v, via its normalized absolute value. -/
structure Prolong (v : FinitePrime K) where
  abs : AbsoluteValue (AlgebraicClosure K) ℝ
  nonarch : IsNonarchimedean abs
  above (x : K) : abs (algebraMap _ _ x) ≤ 1 ↔ (v.valuation K) x ≤ 1
  normalization : ∀ p : Nat.Primes, p.val ∣ q v → abs p.val = (p.val : ℝ)⁻¹

namespace Prolong
variable {v : FinitePrime K} (w : Prolong v)

def Decomposition (σ : Galois K) : Prop := ∀ x, w.abs (σ x) = w.abs x

def Inertia (σ : Galois K) : Prop :=
  w.Decomposition σ ∧ ∀ x, w.abs x ≤ 1 → w.abs (σ x - x) < 1

/-- A lift of arithmetic Frobenius. -/
def Arithmetic (σ : Galois K) : Prop :=
  w.Decomposition σ ∧ ∀ x, w.abs x ≤ 1 → w.abs (σ x - x ^ q v) < 1

end Prolong

/-- D = det(1 - X · Fr_geom | V^{inertia}) for any choices. -/
def IsFactor (v : FinitePrime K)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Galois K → Module.End ℂ V) (D : Polynomial ℂ) : Prop :=
  ∃ _ : FiniteDimensional ℂ V,
  ∀ (w : Prolong v) (φ : Galois K), w.Arithmetic φ →
    ∃ (W : Submodule ℂ V) (f : Module.End ℂ W),
      (∀ x, x ∈ W ↔ ∀ σ, w.Inertia σ → ρ σ x = x) ∧
      (∀ x : W, (f x : V) = ρ (φ⁻¹) x) ∧
      D = f.charpoly.reverse

namespace EulerProduct
variable (D : EulerProduct K)

def factor (v : FinitePrime K) (s : ℂ) : ℂ := ((D v).eval ((q v : ℂ) ^ (-s)))⁻¹

/-- Uncompleted L-function. Use only in Re s > 3/2. -/
def L (s : ℂ) : ℂ := ∏' v, D.factor v s

def Converges : Prop :=
  ∀ s : ℂ, 3/2 < s.re → (∀ v, D.factor v s ≠ 0) ∧
    (Summable fun v => ‖D.factor v s - 1‖) ∧ HasProd (fun v => D.factor v s) (D.L s)

/-- Continuation of L with no zeros in Re s > 1,
order r and leading Taylor coefficient c at 1.
Thus (s-1)⁻ʳ L(s) continues analytically without zeros
to Re s > 1 union a disk at 1. -/
def HasLeading (r : ℕ) (c : ℂ) : Prop :=
  ∃ f : ℂ → ℂ,
    AnalyticOnNhd ℂ f {s | 1 < s.re ∨ s = 1} ∧
    (∀ s : ℂ, 3/2 < s.re → f s = D.L s) ∧
    (∀ s : ℂ, 1 < s.re → f s ≠ 0) ∧
    analyticOrderAt f 1 = r ∧
    iteratedDeriv r f 1 / r.factorial = c

end EulerProduct
end

/-! ### H¹ -/

def tate (A : Points K) (ℓ : Nat.Primes) : AddSubgroup (ℕ → A.geom) where
  carrier := {x | x 0 = 0 ∧ ∀ n, ℓ.val • x (n+1) = x n}
  zero_mem' := ⟨rfl, fun _ => smul_zero _⟩
  add_mem' := by
    rintro x y ⟨h,h'⟩ ⟨g,g'⟩
    exact ⟨by simp [h,g], fun n => by simp [smul_add, h', g']⟩
  neg_mem' := by
    rintro x ⟨h,h'⟩
    exact ⟨by simp [h], fun n => by simp [h']⟩

variable {A : Points K} {ℓ : Nat.Primes}

def onTate (u : A.geom →+ A.geom) (x : tate A ℓ) : tate A ℓ :=
  ⟨fun n => u (x.val n), by
    obtain ⟨x, h, h'⟩ := x
    exact ⟨by simp [h], fun n => by rw [← map_nsmul]; simp [h']⟩⟩

scoped instance (ℓ : Nat.Primes) : Fact ℓ.val.Prime := ⟨ℓ.prop⟩

/-- ℤℓ-linearity condition, using the explicit scalar action on sequences. -/
def IsLinear [Algebra ℚ_[ℓ] ℂ] (f : tate A ℓ →+ ℂ) : Prop :=
  ∀ (a : ℤ_[ℓ]) (x y : tate A ℓ),
    (∀ n, y.val n = (a.toZModPow n).val • x.val n) →
      f y = algebraMap ℚ_[ℓ] ℂ a * f x

/-- Model of H¹(A) = Hom_{ℤℓ}(Tℓ(A), ℂ), with Galois action and endomorphism pullbacks. -/
structure H1 (A : Points K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] where
  V : Type
  [add : AddCommGroup V]
  [moduleC : Module ℂ V]
  [fin : FiniteDimensional ℂ V]
  ρ : Representation ℂ (Galois K) V
  pull : A.Hom A → Module.End ℂ V
  pair : V →ₗ[ℂ] (tate A ℓ →+ ℂ)
  linear (v : V) : IsLinear (pair v)
  perfect (f) : IsLinear f → ∃! v, pair v = f
  galois (σ v x) : pair (ρ σ v) x = pair v (onTate (A.act σ⁻¹) x)
  natural (u v x) : pair (pull u v) x = pair v (onTate (u.app _) x)

attribute [instance] H1.add H1.moduleC H1.fin

variable [NumberField K]

def IsEuler (A : Points K) (D : EulerProduct K) : Prop :=
  ∀ (v : FinitePrime K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    ¬ ℓ.val ∣ q v → ∀ H : H1 A ℓ, IsFactor v H.ρ (D v)

/-- Basic existence/results ensuring well-definedness. -/
structure EulerOk (A : Points K) : Prop where
  prolong (v : FinitePrime K) : Nonempty (Prolong v)
  arithmetic (v : FinitePrime K) (w : Prolong v) : ∃ φ, w.Arithmetic φ
  prime (v : FinitePrime K) : ∃ ℓ : Nat.Primes, ¬ ℓ.val ∣ q v
  algebra (ℓ : Nat.Primes) : Nonempty (Algebra ℚ_[ℓ] ℂ)
  h1 (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : Nonempty (H1 A ℓ)
  euler : ∃! D, IsEuler A D
  converges (D) : IsEuler A D → D.Converges

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

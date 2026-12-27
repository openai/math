module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import Mathlib.FieldTheory.AlgebraicClosure


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff

open AlgebraicGeometry CategoryTheory Limits Abelian Trace
open scoped NumberField

abbrev base (K : Type) [Field K] := Spec (.of (𝓞 K))

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

/-! ## Point counts -/

abbrev residue (v : FinitePrime K) := 𝓞 K ⧸ v.asIdeal
abbrev special (v : FinitePrime K) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk v.asIdeal))

abbrev samples (f : X ⟶ base K) (v : FinitePrime K) :=
  { p : Spec (.of (residue v)) ⟶ X // p ≫ f = special v }

def density (d : ℕ) (f : X ⟶ base K) (v : FinitePrime K) : ℝ :=
  Nat.card (samples f v) / (q v : ℝ) ^ d

/-! ## Component charge -/

abbrev generic (K : Type) [Field K] :=
  Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))

def Horizontal (f : X ⟶ base K) (x : X) : Prop :=
  ∃ i : K →+* X.residueField x,
    X.fromSpecResidueField x ≫ f =
      Spec.map (CommRingCat.ofHom i) ≫ generic K

/-- Embeddings of the field of constants at x, fixed by σ. -/
abbrev fixed {f : X ⟶ base K} {x : X} (h : Horizontal f x) (σ : Galois K) :=
  letI := h.choose.toAlgebra
  { ι : algebraicClosure K (X.residueField x) →ₐ[K] AlgebraicClosure K //
    ∀ a, σ (ι a) = ι a }

variable (d : ℕ) (f : X ⟶ base K)

/-- Horizontals in s have closure dimension ≤ d. -/
def Thin (s : Set X) : Prop :=
  ∀ x ∈ s, Horizontal f x → Order.height x ≤ d

abbrev crown : Set X := { x | Horizontal f x ∧ Order.height x = d }

abbrev cells (σ : Galois K) := Σ x : crown d f, fixed x.property.1 σ

abbrev slots (s : Set X) (σ : Galois K) :=
  { z : cells d f σ // z.1.val ∈ s }

/-- Artin representation whose character counts fixed slots. -/
def Charge (s : Set X) (C : Rho (Galois K)) : Prop :=
  C.Artin ∧ ∀ σ, C.char σ = Nat.card (slots d f s σ)

def Ready (s : Set X) : Prop :=
  (∀ v, Finite (samples f v)) ∧ (∀ σ, Finite (slots d f s σ)) ∧ ∃ C, Charge d f s C

/-! ## Smooth compact model -/

/-- A smooth proper model over an open of the base. -/
structure Complete (K : Type) [Field K] (d : ℕ) where
  B : Scheme.{0}
  i : B ⟶ base K
  op : IsOpenImmersion i
  η : Spec (.of K) ⟶ B
  comm : η ≫ i = generic K
  Z : Scheme.{0}
  z : Z ⟶ B
  smooth : SmoothOfRelativeDimension d z
  proper : IsProper z
  geom : GeometricallyIntegral (pullback.snd z η)

variable {d}

abbrev Complete.model (Z : Complete K d) := Z.z ≫ Z.i
abbrev Complete.variety (Z : Complete K d) := pullback.snd Z.z Z.η

/-- Lean witness for A being an abelian variety. -/
def AVModel {A : Points K} (a : A.Model) : Prop :=
  IsProper a.obj.hom ∧ Smooth a.obj.hom ∧ GeometricallyIntegral a.obj.hom

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff

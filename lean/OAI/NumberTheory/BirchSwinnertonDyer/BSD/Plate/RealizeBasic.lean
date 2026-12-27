module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ExtQ.ExtQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CyclTwo

/-!
# Realizations in Betti spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped Topology

def AlgAut.ring (σ : AlgAut) : ℂ →+* ℂ := σ.toAlgHom.toRingHom

@[simp] theorem AlgAut.ring_apply (σ : AlgAut) (x) : σ.ring x = σ x := rfl

section

variable {M : Type} [AddCommGroup M] [Module ℂ M]

/-- A form over the algebraic numbers. We use a descent criterion. -/
structure IsAlgForm (D : Submodule alg M) : Prop where
  span : Submodule.span ℂ (D : Set M) = ⊤
  descends (σ : AlgAut) : ∃ f : M →ₛₗ[σ.ring] M, ∀ x ∈ D, f x = x

/-- The semilinear action fixing a form pointwise. -/
def IsAlgForm.act {D : Submodule alg M} (h : IsAlgForm D) (σ : AlgAut) :
    M →ₛₗ[σ.ring] M :=
  (h.descends σ).choose

/-- A subspace is defined over a form. -/
def DefinedOver (D : Submodule alg M) (p : Submodule ℂ M) : Prop :=
  Submodule.span ℂ {x | x ∈ D ∧ x ∈ p} = p

end

/--
Our category for period systems. Rational Betti space with

* a form over the algebraic numbers inside its complexification;
* a (complex) mixed Hodge structure on its complexification;
* a continuous Galois action at least on an open subgroup,
  in the Betti basis after extension to the dyadics.

We don't impose compatibility conditions between these three.
-/
@[ext]
structure Rzn (V : Type) [AddCommGroup V] [Module ℚ V] where
  D : Submodule alg (ℂ ⊗[ℚ] V)
  H : Hodge (ℂ ⊗[ℚ] V)
  ρ : GalAbs ℚ → Module.End ℚ_[2] (ℚ_[2] ⊗[ℚ] V)
  finite : Module.Finite ℚ V
  form : IsAlgForm D
  good : H.Good
  one : ρ 1 = 1
  mul : ∀ᶠ z : GalAbs ℚ × GalAbs ℚ in 𝓝 (1,1), ρ (z.1 * z.2) = ρ z.1 * ρ z.2
  cont (x) (e : Module.Dual ℚ_[2] (ℚ_[2] ⊗[ℚ] V)) : ContinuousAt (fun g => e (ρ g x)) 1

namespace Rzn

/-- A realization with its space. -/
structure Obj where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℚ V]
  X : Rzn V

attribute [instance] Obj.add Obj.mod

instance (B : Obj) : Module.Finite ℚ B.V := B.X.finite

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]
  {T : Type} [AddCommGroup T] [Module ℚ T]
variable (X : Rzn V) (Y : Rzn W) (Z : Rzn T)

abbrev pack : Obj := ⟨_, X⟩

abbrev F := X.H.F

/-- The representation on an actual subgroup. -/
def Acts (G : Subgroup (GalAbs ℚ)) : Prop :=
  ∀ ⦃g h⦄, g ∈ G → h ∈ G → X.ρ (g*h) = X.ρ g * X.ρ h

/--
Morphisms, i.e. rational maps respecting all the structures.
Optional filter argument: where Galois compatibility is required (default: locally).
-/
structure Hom (f : V →ₗ[ℚ] W) (l : Filter (GalAbs ℚ) := 𝓝 1) : Prop where
  d : ∀ ⦃x⦄, x ∈ X.D → f.baseChange ℂ x ∈ Y.D
  mh : X.H.Filtered Y.H (f.baseChange ℂ)
  gal : ∀ᶠ g in l, ∀ x, f.baseChange ℚ_[2] (X.ρ g x) = Y.ρ g (f.baseChange ℚ_[2] x)

/-- Pairings of realizations. As in `Hom`, Galois compatibility defaults to locally. -/
structure Pair (f : V →ₗ[ℚ] W →ₗ[ℚ] T) (l : Filter (GalAbs ℚ) := 𝓝 1) : Prop where
  d : ∀ ⦃x y⦄, x ∈ X.D → y ∈ Y.D → ext₂ ℂ f x y ∈ Z.D
  mh : X.H.Product Y.H Z.H (ext₂ ℂ f)
  gal : ∀ᶠ g in l, ∀ x y, ext₂ ℚ_[2] f (X.ρ g x) (Y.ρ g y) = Z.ρ g (ext₂ ℚ_[2] f x y)

/-- A subspace stable under all the structures. -/
structure Stable (p : Submodule ℚ V) (l : Filter (GalAbs ℚ) := 𝓝 1) : Prop where
  d : DefinedOver X.D (p.baseChange ℂ)
  mh : X.H.Stable (p.baseChange ℂ)
  gal : ∀ᶠ g in l, ∀ ⦃x⦄, x ∈ p.baseChange ℚ_[2] → X.ρ g x ∈ p.baseChange ℚ_[2]

/-- X is a subquotient of Y: some auxiliary object maps injectively into Y,
surjectively onto X. -/
def Piece : Prop :=
  ∃ (A : Obj) (i : A.V →ₗ[ℚ] W) (p : A.V →ₗ[ℚ] V),
    A.X.Hom Y i ∧ A.X.Hom X p ∧ Injective i ∧ Surjective p

/-- A period entry. -/
def Period (z : ℂ) : Prop :=
  ∃ (e : V →ₗ[ℚ] ℚ), ∃ v ∈ X.D, BC.row e v = z

/-- Rationality of the Hodge filtration for the de Rham form.
This is optional here. -/
def RationalF : Prop := ∀ i, DefinedOver X.D (X.F i)

/-- Rational operator lifting the action of complex conjugation,
compatible with the Hodge filtration. Usually used when action global. -/
structure IsRealOp (c : V →ₗ[ℚ] V) : Prop where
  gal : c.baseChange ℚ_[2] = X.ρ qbarConj
  filtration : ∀ i, ∀ ⦃x⦄, x ∈ X.F i →
    c.baseChange ℂ (changeV (starRingEnd ℂ) x) ∈ X.F i

def RealGood : Prop := ∃ c, X.IsRealOp c

/-- Action after abstract embedding into ℂ. -/
def rhoC (g : GalAbs ℚ) : Module.End ℂ (ℂ ⊗[ℚ] V) :=
  changeL dy (X.ρ g)

/-! ## Period orbit statements -/

/-- Rationality of local orbit spans of rows; propagation of linear period relations. -/
def OrbitRule : Prop :=
  ∀ e : V →ₗ[ℚ] ℚ, ∃ K : Submodule ℚ V,
    (∀ x : ℚ_[2] ⊗[ℚ] V,
      x ∈ K.baseChange ℚ_[2] ↔ ∀ᶠ g in 𝓝 1, BC.row e (X.ρ g x) = 0) ∧
    ∀ v ∈ X.D, BC.row e v = 0 → v ∈ K.baseChange ℂ

/-- Filtration and Galois character on dyadically stable rational lines. -/
def LineRule : Prop :=
  ∀ x : V, (∀ᶠ g in 𝓝 1, X.ρ g (emb ℚ_[2] x) ∈ ℚ_[2] ∙ emb ℚ_[2] x) →
    ∃ i : ℤ, emb ℂ x ∈ X.F i ∧
      ∀ᶠ g in 𝓝 1, X.ρ g (emb ℚ_[2] x) = cycl₂ g ^ (-i) • emb ℚ_[2] x

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import OAI.NumberTheory.Langlands.AG.Lyn.Pole
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Retired sketch API

We do not use this interface (alternative method used by the consumer).
No claim of a proof of this interface.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

/-- Decomposition data for a finite scheme over a field. -/
structure FiberData (K : Type) [Field K] where
  ι : Type
  [fintype : Fintype ι]
  A : ι → Type
  [ring (i : ι) : CommRing (A i)]
  [algebra (i : ι) : Algebra K (A i)]
  [isLocal (i : ι) : IsLocalRing (A i)]
  [finite (i : ι) : Module.Finite K (A i)]
  res (i : ι) : A i →ₐ[K] K

namespace FiberData

attribute [instance] fintype ring algebra isLocal finite

variable {K : Type} [Field K] (D : FiberData K)

abbrev R : Type := ∀ i, D.A i

def aug (i : D.ι) : D.R →ₐ[K] K := (D.res i).comp (Pi.evalAlgHom _ _ i)

lemma aug_apply (i : D.ι) (x : D.R) : D.aug i x = D.res i (x i) := rfl

end FiberData

variable {Ω : Type} [Field Ω]
variable {C Y : Space ℤ}

/-- Over a point of the projective line: fiber represents `[y]` modulo `p`. -/
structure Represents (p : ℕ) (f : C ⟶ Lyn (spec Ω)) (x : spec Ω ⟶ Lyn (spec Ω))
    (h : C ⟶ Y) (y : spec Ω ⟶ Y) where
  D : FiberData Ω
  v : spec D.R ⟶ C
  sq : IsPullback v (sp (algebraMap Ω D.R)) f x
  i : D.ι
  image : sp (D.aug i).toRingHom ≫ v ≫ h = y
  one : Module.finrank Ω (D.A i) ≡ 1 [MOD p]
  rest (j : D.ι) : j ≠ i → p ∣ Module.finrank Ω (D.A j)

variable {K : Type} [Field K] [Algebra K Ω]

structure PencilWitness (p : ℕ) (s : Y ⟶ spec K) (y : spec Ω ⟶ Y) where
  z : spec K ⟶ Y
  over : z ≫ s = 𝟙 _
  C : Space ℤ
  f : C ⟶ Lyn (spec Ω)
  finite : FiniteMap f
  flat : Flat f
  smooth : Smooth (f ≫ Lyn.π _)
  reduced : Reduced C
  irreducible : IrreducibleSpace C.Pt
  h : C ⟶ Y
  comm : h ≫ s = (f ≫ Lyn.π _) ≫ sp (algebraMap K Ω)
  zero : Represents p f (Lyn.pole (spec Ω) 0) h y
  top : Represents p f (Lyn.pole (spec Ω) 1) h (sp (algebraMap K Ω) ≫ z)

class PencilAPI : Prop where
  pencil {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed K] [IsAlgClosed Ω]
    [CharZero K] (h : Algebra.trdeg K Ω ≤ 1)
    {p : ℕ} (hp : p.Prime)
    {Y : Space ℤ} {s : Y ⟶ spec K} (hs : Proper s)
    {y : spec Ω ⟶ Y} (hy : y ≫ s = sp (algebraMap K Ω)) :
    Nonempty (PencilWitness p s y)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

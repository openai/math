module

public import OAI.NumberTheory.Langlands.ArchGL.DiscreteDefs
public import OAI.NumberTheory.Langlands.Blocks.ArchIndLower
public import OAI.NumberTheory.Langlands.LocalChar.ArchBase
public import OAI.NumberTheory.Langlands.HilbRepCore
public import OAI.NumberTheory.Langlands.MGL
public import OAI.NumberTheory.Langlands.HilbRepTensor
public import OAI.NumberTheory.Langlands.ArchBlock

/-!
# Archimedean LLC for bounded parameters: definitions

Use the standard prescription, normalized parabolic induction of characters and
(real field) discrete series. The correspondence `ArchGL.Of` is only defined here
for bounded parameters (every block unitary). For this we define
`HilbRep.ArchTempered` to mean arising this way. We use it as the definition of
temperedness for P6. Matrix coefficient estimates separately.

The parabolic is lower and we act on Hilbert space.
This file gives definitions; well-definedness (independence of order, irreducibility)
and recognition results are proved separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

namespace ArchGL

/-- Equivalence from a real local field to the reals. -/
def toReal (h : absDegree K = 1) : K ≃+* ℝ :=
  (RingEquiv.ofBijective (realHom K) ⟨(realHom K).injective, surjective_realHom h⟩).symm

@[simp] lemma toReal_symm (h : absDegree K = 1) (x : ℝ) :
    (toReal h).symm x = realHom K x := rfl

lemma isometry_toReal (h : absDegree K = 1) : Isometry (toReal h) := by
  have h' : Isometry (toReal h).symm := isometry_realHom K
  intro x y
  rw [← h'.edist_eq, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

/-- Weight-`m` discrete series on a real local field. -/
def realDiscrete (h : absDegree K = 1) (m : ℕ) : HilbRep (MGL 2 K) :=
  (discrete m).comp (MGL.map (toReal h).toRingHom)
    (Continuous.generalLinearGroup_map (isometry_toReal h).continuous)

/-- Character representation of GL₁. -/
abbrev line (χ : LocalChar K) : HilbRep (MGL 1 K) :=
  (HilbRep.trivial _).detTwist χ

end ArchGL

open ArchGL

variable (K)

/-- Irreducible building block of the correspondence; use when `b.degree = absDegree K`.
For a plane block of parameter k (angular weight), the discrete series has weight k+1. -/
def ArchBlock.rep : (b : ArchBlock) → HilbRep (MGL b.dim K)
  | .real e s => line (LocalChar.arch K e.val s)
  | .complex m s => line (LocalChar.arch K m s)
  | .plane k s =>
    if h : absDegree K = 1 then
      (realDiscrete h (k.val + 1)).detTwist (LocalChar.normPow K s)
    else HilbRep.trivial _

namespace ArchGL

/-- A bounded n-dimensional parameter. -/
structure Valid (n : ℕ) (A : Multiset ArchBlock) : Prop where
  degree : ∀ b ∈ A, b.degree = absDegree K
  unitary : ∀ b ∈ A, b.Unitary
  dim : (A.map ArchBlock.dim).sum = n

variable {ι : Type} [Fintype ι] [LinearOrder ι] (b : ι → ArchBlock)

/-- Block-induction shape. -/
abbrev shape (h : ∑ i, (b i).dim = n) : Blocks n ι :=
  ⟨fun i => (b i).dim, h⟩

/-- Standard induced representation for the ordered block family `b`. -/
def induce (h : ∑ i, (b i).dim = n) : HilbRep (MGL n K) :=
  (shape b h).lowerInd (HilbRep.tensor fun i => (b i).rep K)

variable {K}

/-- The representation corresponds to the given parameter.
Only defined for bounded parameters. -/
structure Of (π : HilbRep (MGL n K)) (A : Multiset ArchBlock) : Prop where
  valid : Valid K n A
  iso_induce : ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι) (b : ι → ArchBlock)
      (h : ∑ i, (b i).dim = n),
    Finset.univ.val.map b = A ∧ π.IsIso (induce K b h)

variable (K)

open Classical in
/-- A model representation corresponding to A if `Valid K n A`. -/
def model (n : ℕ) (A : Multiset ArchBlock) : HilbRep (MGL n K) :=
  letI : Nonempty (HilbRep (MGL n K)) := ⟨HilbRep.trivial _⟩
  Classical.epsilon (Of · A)

end ArchGL

variable {K}

/-- Temperedness (by induction). We will show this implies unitary irreducibility
and the requisite tempered coefficient estimates. -/
def HilbRep.ArchTempered (π : HilbRep (MGL n K)) : Prop := ∃ A, Of π A

namespace HilbDual

variable (π : HilbDual (MGL n K))

/-- Temperedness (by induction). -/
def ArchTempered : Prop := π.rep.ArchTempered

/-- The parameter for a tempered representation. -/
def archBlocks : Multiset ArchBlock := Classical.epsilon (Of π.rep)

/-- Weight-three discrete series. -/
def WeightThree (τ : HilbDual (MGL 2 K)) : Prop := Of τ.rep {.plane 2 0}

end HilbDual

end OAI.NumberTheory.Langlands

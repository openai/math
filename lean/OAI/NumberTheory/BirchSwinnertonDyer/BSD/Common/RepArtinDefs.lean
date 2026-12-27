module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-- A finite-dimensional complex representation of the absolute Galois group
with open kernel. -/
structure ArtinRep (K : Type) [Field K] extends FiniteRep ℂ (GalAbs K) where
  openKer : IsOpen (ρ.ker : Set (GalAbs K))

namespace ArtinRep

variable {K : Type} [Field K]

instance : CoeSort (ArtinRep K) Type := ⟨fun V => V.toFiniteRep⟩

/-- The trivial line representation. -/
def triv (K : Type) [Field K] : ArtinRep K where
  carrier := ℂ
  ρ := Representation.trivial _ _ _
  openKer := by
    convert isOpen_univ
    ext
    simp [Representation.trivial]

@[simp] theorem dim_triv : (triv K).dim = 1 := Module.finrank_self _

@[simp] theorem character_triv (g : GalAbs K) :
    (triv K).character g = 1 := by
  change LinearMap.trace ℂ ℂ 1 = _
  simp [LinearMap.trace_one]

variable (A : ArtinRep K)

/-- The finite image as a quotient of the absolute Galois group. -/
abbrev Image := GalAbs K ⧸ A.ρ.ker

-- Use a lemma rather than an instance (on the abbrev).
theorem finite_image [CharZero K] : Finite A.Image :=
  A.ρ.ker.quotient_finite_of_isOpen A.openKer

/-- The representation on the image. -/
def faithful : Representation ℂ A.Image A :=
  QuotientGroup.lift _ A.ρ le_rfl

@[simp] theorem faithful_mk (g : GalAbs K) : A.faithful (g : A.Image) = A.ρ g := rfl

open scoped ComplexConjugate

theorem character_inv [CharZero K] (g : GalAbs K) :
    A.character g⁻¹ = conj (A.character g) :=
  letI := A.finite_image
  A.faithful.character_inv (g : A.Image)

/-- Dual representation. Its character is the conjugate character. -/
def dual : ArtinRep K where
  toFiniteRep := A.toFiniteRep.dual
  openKer := by
    apply Subgroup.isOpen_mono _ A.openKer
    intro g hg
    have h : A.ρ g⁻¹ = 1 := A.ρ.ker.inv_mem hg
    change A.ρ.dual g = 1
    rw [Representation.dual_apply, h]
    rfl

@[simp] theorem character_dual [CharZero K] (g : GalAbs K) :
    A.dual.character g = conj (A.character g) := by
  rw [← character_inv]
  exact Representation.char_dual _ _

theorem finite_range [CharZero K] : (Set.range A.ρ).Finite := by
  let := A.finite_image
  apply (Set.finite_range A.faithful).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨g, rfl⟩

theorem continuous [TopologicalSpace (Module.End ℂ A)] : Continuous A.ρ := by
  rw [continuous_def]
  intro s _
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun h => g⁻¹ * h) ⁻¹' A.ρ.ker, ?_,
    A.openKer.preimage (continuous_const.mul continuous_id'), by simp⟩
  intro h hh
  have : A.ρ (g⁻¹ * h) = 1 := hh
  have he : A.ρ h = A.ρ g := by
    simpa using (A.ρ.map_mul g (g⁻¹ * h)).trans (by rw [this, mul_one])
  simpa [Set.mem_preimage, he] using hg

/-- For finite-image representations continuous in an ordinary Hausdorff
matrix topology (indeed any T₁ topology on endomorphisms), the kernel is open.
Thus requiring open kernel instead of continuity and finite image loses no generality. -/
theorem openKer_of_finite_continuous {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GalAbs K) V)
    [TopologicalSpace (Module.End ℂ V)] [T1Space (Module.End ℂ V)]
    (hf : (Set.range ρ).Finite) (hc : Continuous ρ) :
    IsOpen (ρ.ker : Set (GalAbs K)) := by
  convert (hf.sdiff (t := {1})).isClosed.isOpen_compl.preimage hc
  ext g
  simp

end ArtinRep

/-- Artin representation with varying base number field, bundled
for use in Brauer decompositions. -/
structure ArtinTerm where
  K : Type
  [field : Field K]
  [number : NumberField K]
  [places : Places K]
  A : ArtinRep K

attribute [instance] ArtinTerm.field ArtinTerm.number ArtinTerm.places

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

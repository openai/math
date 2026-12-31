module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Trunc
public import OAI.NumberTheory.Langlands.ED.K0

/-!
# Scalar algebra on the truncation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED

variable {R : Type} [CommRing R] [Algebra K0 R]

namespace Spectrum

variable (A : Spectrum R)

instance : Algebra K0 A.Trunc :=
  (A.truncate.comp (algebraMap K0 R)).toAlgebra

def truncateAlg : R →ₐ[K0] A.Trunc :=
  { A.truncate with commutes' := fun _ => rfl }

lemma truncateAlg_apply (x : R) : A.truncateAlg x = A.truncate x := rfl

@[simp] lemma truncate_scalar (x : K0) :
    A.truncate (algebraMap K0 R x) = algebraMap K0 A.Trunc x := rfl

end Spectrum

namespace Budget

variable {U : Type} [AddCommGroup U] [Lattice U]
variable (B : Budget R U)

/-- Scalars from `K0` are static and fit the zero budget. -/
class Scalar : Prop where
  scalar_static (x : K0) : B.Static (algebraMap K0 R x)
  scalar_mem (x : K0) : algebraMap K0 R x ∈ B.box 0

variable [B.Scalar]

export Scalar (scalar_static scalar_mem)

lemma val_scalar (x : K0) :
    (algebraMap K0 B.Trunc x).val = algebraMap K0 R x :=
  (B.scalar_static x).below zero_lt_one

lemma scalar_static_trunc (x : K0) :
    B.onTrunc.Static (algebraMap K0 B.Trunc x) :=
  (B.scalar_static x).truncate

end Budget
end OAI.NumberTheory.Langlands.BlochKato.TP

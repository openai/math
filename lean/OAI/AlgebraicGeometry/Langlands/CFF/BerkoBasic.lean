module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Curve function fields over an algebraically closed field -/

@[expose] public section

noncomputable section
open IntermediateField Set

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- Hypothesis: `F` is a function field of dimension 1 over `k`. -/
class Curve : Prop where
  exists_gen : ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F

/-- Place of a function field. -/
@[ext]
structure Place where
  ring : Subalgebra k F
  proper : ring ≠ ⊤
  valuation (x : F) : x ∈ ring ∨ x⁻¹ ∈ ring

variable {k F}

namespace Place

variable (w : Place k F)

def valuationSubring : ValuationSubring F where
  toSubring := w.ring.toSubring
  mem_or_inv_mem' := w.valuation

instance : ValuationRing w.ring :=
  inferInstanceAs (ValuationRing w.valuationSubring)

instance : IsFractionRing w.ring F :=
  inferInstanceAs (IsFractionRing w.valuationSubring F)

end Place

/-- Ring of functions regular outside `S`. -/
def affine (S : Set (Place k F)) : Subalgebra k F := ⨅ w ∉ S, w.ring

theorem mem_affine {S : Set (Place k F)} {x : F} :
    x ∈ affine S ↔ ∀ w ∉ S, x ∈ w.ring := by
  simp [affine, Algebra.mem_iInf]

theorem affine_mono : Monotone (@affine k F _ _ _) :=
  fun _ _ h _ hx ↦ mem_affine.mpr fun w hw ↦ mem_affine.mp hx w (fun he ↦ hw (h he))

end OAI.AlgebraicGeometry.Langlands.CFF

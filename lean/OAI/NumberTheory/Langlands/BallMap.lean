module

public import OAI.NumberTheory.Langlands.UnitBall
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Functoriality of unit ball
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.unitBall

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
variable {S : Type*} [NormedCommRing S] [IsUltrametricDist S] [NormOneClass S]

/-- Restricting a bounded map to unit balls. -/
def map (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) : unitBall R →+* unitBall S :=
  (f.comp (unitBall R).subtype).codRestrict _ (fun x => (hf _).trans x.2)

@[simp] lemma coe_map (f : R →+* S) (hf) (x : unitBall R) :
    (map f hf x : S) = f x := rfl

instance {p : ℕ} [CharP R p] : CharP (unitBall R) p :=
  ⟨fun n => by rw [← (Subtype.val_injective).eq_iff]; exact CharP.cast_eq_zero_iff R p _⟩

instance : NormOneClass (unitBall R) where norm_one := norm_one (α := R)
instance : Nontrivial (unitBall R) := NormOneClass.nontrivial

instance {p : ℕ} [Fact p.Prime] [PerfectRing R p] [NormPowClass R] :
    PerfectRing (unitBall R) p where
  bijective_frobenius := by
    constructor
    · intro x y h
      exact Subtype.ext <| (powMulEquiv R p).injective (congrArg Subtype.val h)
    · intro x
      obtain ⟨y, hy⟩ := (powMulEquiv R p).surjective (x : R)
      change y^p = _ at hy
      have : y ∈ unitBall R := by
        rw [mem_unitBall, ← pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one
          (Fact.out : p.Prime).ne_zero, ← norm_pow_eq, hy, one_pow]
        exact x.2
      exact ⟨⟨y, this⟩, Subtype.ext hy⟩

variable [Algebra R S] [IsBoundedSMul R S]

instance (priority := low) : Algebra (unitBall R) (unitBall S) where
  smul x y := ⟨(x : R) • (y : S),
    (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) x.2).trans y.2)⟩
  algebraMap := map (algebraMap R S) (fun x => by
    rw [Algebra.algebraMap_eq_smul_one]; simpa using norm_smul_le x (1 : S))
  commutes' _ _ := mul_comm _ _
  smul_def' x y := Subtype.ext (Algebra.smul_def (x : R) (y : S))

@[simp] lemma coe_algebraMap (x : unitBall R) :
    (algebraMap _ (unitBall S) x : S) = algebraMap R S x := rfl
@[simp] lemma coe_smul (x : unitBall R) (y : unitBall S) :
    ((x • y : unitBall S) : S) = (x : R) • (y : S) := rfl

end OAI.NumberTheory.Langlands.unitBall

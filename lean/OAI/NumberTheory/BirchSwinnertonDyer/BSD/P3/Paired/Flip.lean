module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Reversing parity in paired complexes

`X.flip` just swaps the two parities.  `X.flipNeg` is the variant with
signs appropriate to shifting the complex: negate differential and
also negate incoming coordinates to restore the pairing convention.
The two are isomorphic (almost tautological in the two-periodic case).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Paired

variable {C : Type*} [Category C] [Preadditive C]

theorem either2 (i : ZMod 2) : i = 0 ∨ i = 1 := by
  revert i; decide

namespace Pair

variable (X : Pair C (ZMod 2))

/-- Reverse parity. -/
@[instance_reducible, simps R blocks_a blocks_b blocks_c blocks_p]
def flip : Pair C (ZMod 2) where
  R i := X.R (i+1)
  blocks := {
    a := fun i => X.blocks.a (i+1)
    b := fun i => X.blocks.b (i+1)
    c := fun i => X.blocks.c (i+1)
    p := fun i => X.blocks.p (i+1)
  }
  isDiff := ⟨fun i => X.isDiff.aa (i+1), fun i => X.isDiff.ab (i+1),
    fun i => X.isDiff.pa (i+1), fun i => X.isDiff.pb (i+1)⟩


/-- Reverse parity, negate, then negate incoming coordinates. -/
@[instance_reducible, simps R blocks_a blocks_b blocks_c blocks_p]
def flipNeg : Pair C (ZMod 2) where
  R i := X.R (i+1)
  blocks := {
    a := fun i => -X.blocks.a (i+1)
    b := fun i => X.blocks.b (i+1)
    c := fun i => -X.blocks.c (i+1)
    p := fun i => X.blocks.p (i+1)
  }
  isDiff := by
    constructor <;> intro i <;>
      simp [← neg_add, X.isDiff.aa, X.isDiff.ab, X.isDiff.pa, X.isDiff.pb]

def flipSign (i : ZMod 2) : X.R (i+1) ≅ X.R (i+1) where
  hom := if i = 0 then 𝟙 _ else -𝟙 _
  inv := if i = 0 then 𝟙 _ else -𝟙 _
  hom_inv_id := by split <;> simp
  inv_hom_id := by split <;> simp

def flipNegIso : X.flipNeg ≅ X.flip :=
  isoOfComponents (fun i => X.flipSign i) (by
    constructor <;> intro i <;> rcases either2 i with rfl | rfl <;>
      simp [flipSign, show (1 : ZMod 2) + 1 = 0 from rfl])



theorem exactAt_succ_iff {I : Type*} [AddCommGroup I] [One I] (Y : Pair C I)
    (s : Sums Y.R) (i : I) :
    (Y.complex' s).ExactAt (i+1) ↔
      (ShortComplex.mk _ _ (Y.isDiff.d_sq s i)).Exact := by
  rw [(Y.complex' s).exactAt_iff' i _ (i+1+1)
    ((ComplexShape.up I).prev_eq' rfl) ((ComplexShape.up I).next_eq' rfl)]
  change (ShortComplex.mk _ _ ((Y.complex' s).d_comp_d ..)).Exact ↔ _
  simp

theorem acyclic_iff {I : Type*} [AddCommGroup I] [One I] (Y : Pair C I)
    (s : Sums Y.R) :
    (Y.complex' s).Acyclic ↔
      ∀ i, (ShortComplex.mk _ _ (Y.isDiff.d_sq s i)).Exact := by
  simp only [← exactAt_succ_iff]
  exact ⟨fun h i => h _, fun h i => by simpa using h (i-1)⟩

theorem acyclic_flip_iff [HasBinaryBiproducts C] :
    X.flip.complex.Acyclic ↔ X.complex.Acyclic := by
  simp only [complex, acyclic_iff]
  constructor <;> intro h i
  all_goals rcases either2 i with rfl | rfl
  · exact h 1
  · exact h 0
  · exact h 1
  · exact h 0

end BSD.P3.Paired.Pair

end OAI.NumberTheory.BirchSwinnertonDyer

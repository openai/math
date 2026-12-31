module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Retrace
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.TensorBasic

/-!
# Geometric cup

Take the path going out and retracing, parametrized by its first half,
with the standard chain orientation. If the input `A` is downward,
the outward path is therefore upward.

Includes the reduction of the realization formula to the unnormalized
localization formula.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open CategoryTheory

open AG LatticeModifications Step
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B C A' B' : Word n E}

variable [BM (Space k)] [Biv (Space k)]

section

variable (p k A) in
/-- Return along the reversed path. -/
def outward : Retrace p k (dual A) A where
  back := chain.rev .. ≫ chain.cast _ _ (by simp)
  src := by simp
  tgt := by simp

variable [ChainOrientation p k n E]

variable (p k A) in
def geoCup : Corr p k [] (dual A ++ A) :=
  (outward p k A).make

lemma geoCup_mid [ChainOrientationLaws p k n E] [PairProper p k n E] :
    IsMid (geoCup p k A) := by
  exact (outward p k A).make_mid (wordDim_dual _)

end

lemma basis_dual_mul {K : Type} [Field K] {z : E → Fin n → K}
    (hz : ∀ e, Function.Injective (z e)) (h : ∀ j, (A.get j).down) (a : Idxs A) :
    basisFactor z (Idxs.dual A a) * basisFactor z a = Fix.total z a := by
  rw [basisFactor, basisFactor, Idxs.prod_dual (basisAtom z),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_comm, basisAtom_pair _ hz, Fix.factor_down _ _ _ (h j)]

variable [ChainOrientation p k n E] [CorrMatrix p k n E]

theorem realizes_geoCup [ChainOrientationLaws p k n E] [PairProper p k n E]
    (h : ∀ j, (A.get j).down)
    (loc : (outward p k A).Localizes (Idxs.dual A).symm) :
    Realizes (geoCup p k A) (cup A) := by
  refine ⟨geoCup_mid, fun x i => ?_⟩
  obtain ⟨a, b, rfl⟩ := split x
  obtain ⟨a, rfl⟩ := (Idxs.dual A).surjective a
  rw [geoCup, loc, Equiv.symm_apply_apply, cup_apply, basis_nil, div_one]
  split
  · subst a
    rw [basis_join, basis_dual_mul (Fix.z_injective _) h, Rat.cast_one, one_mul]
  · simp

variable (p k n E) in
def CupReal : Prop :=
  ∀ A : Word n E, (∀ j, (A.get j).down) → Realizes (geoCup p k A) (cup A)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

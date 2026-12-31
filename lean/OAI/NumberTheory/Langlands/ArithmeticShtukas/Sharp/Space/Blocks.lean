module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Space

/-!
# The determinant block relation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

namespace Space

variable (S : Space n)

/-- Commutative algebra of the operators. -/
def ring : Subalgebra ℂ (Module.End ℂ S.V) :=
  Algebra.adjoin ℂ (Set.range S.step)

def F (k : Lag n) : S.ring :=
  ⟨S.step k, Algebra.subset_adjoin (Set.mem_range_self _)⟩

instance : IsMulCommutative S.ring :=
  Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact fun _ => S.commute a b)

open Polynomial
open scoped IsMulCommutative

/-- A determinant block: we ask only for the polynomial identity
(detec:blockPolynomial), with RHS given as product over the root list. -/
structure Block where
  legs : Finset (Fin n)
  root : Fin n → ℂ
  relation :
    ∏ i ∈ legs, (X - C (S.F (e i))) =
    ∏ i ∈ legs, (X - C (algebraMap ℂ S.ring (root i)))

variable {S : Space n}

open Classical

def Block.cost (b : S.Block) : ℕ :=
  ∑ z ∈ b.legs.image b.root, (b.legs.filter (b.root · = z)).card.choose 2

/-- Enough blocks to cover the legs (no need disjointness or equal block sizes). -/
structure Blocks (S : Space n) where
  family : Finset S.Block
  cover (i : Fin n) : ∃ b ∈ family, i ∈ b.legs

def Blocks.cost (c : S.Blocks) : ℕ :=
  ∑ b ∈ c.family, b.cost

/-- In particular, if the sum on the right counts N legs, each side (q/p)
contributes at most N (m−1)/2. -/
lemma Blocks.cost_le (c : S.Blocks) (m) (h : ∀ b ∈ c.family, b.legs.card ≤ m) :
    c.cost * 2 ≤ (∑ b ∈ c.family, b.legs.card) * (m-1) := by
  rw [Blocks.cost, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun b hb => ?_
  have into : Set.MapsTo b.root b.legs (b.legs.image b.root) :=
    fun _ h => Finset.mem_image_of_mem _ h
  rw [Block.cost, Finset.card_eq_sum_card_fiberwise into, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun _ _ => ?_
  rw [Nat.choose_two_right]
  exact (Nat.div_mul_le_self ..).trans <| Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    ((Finset.card_filter_le ..).trans (h b hb)) _)

end Space

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

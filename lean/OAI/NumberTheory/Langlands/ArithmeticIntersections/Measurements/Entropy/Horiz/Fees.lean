module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Arithmetic

/-!
# Availability of statistical budgets

A basic universal bound from the plain sensor fees at D=0,
just to record that some real fee is always available.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Horiz

open Filter _root_.NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

open PF PF.Wide Arith Meters
open scoped PrimeCentral

variable {N L : Type}

/-- The right hand side, independent of d, is a sufficient bound
for all weights, using plain (individual) fees
in a fixed cluster. Here `1` just substitutes all ones. -/
lemma plain_fee (r : Cluster N L) (active : r.I → Finset r.J)
    {d : r.Param} (h : r.Weights d) :
    r.plainCost d active 0 ≤ r.plainCost 1 active 0 := by
  unfold Cluster.plainCost
  refine Finset.sum_le_sum fun i _ => ?_
  have hd : favg ((0 : r.Logs) i) = 0 := by simp [favg]
  rw [hd, mul_zero, mul_zero]
  have hA : 0 ≤ 2 * r.m.A i := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  gcongr
  apply favg_mono
  intro σ
  unfold Cluster.tailRMS
  gcongr with x
  change _ ≤ 1
  rw [← h.sum]
  exact Finset.single_le_sum (fun y _ => h.nonneg y) (Finset.mem_univ x)

variable [VerticalSystem] [Nontrivial N]
  {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
  {X : Roster B N} {S : Station X} {a : Apt N}
  {I : Type} {r : I → Request}

theorem Input.exists_admits (d : Input S a r) (E : Finset Nat.Primes) :
    ∃ fee, d.Admits E fee := by
  refine ⟨∑ g, (d.b.r g).plainCost 1 (fun _ => Finset.univ) 0,
    _, Or.inl le_rfl, Batch.Budget.menu ?_⟩
  intro w hw _ ε hε
  refine ⟨fun g => (d.b.r g).plainCost (w g) (fun _ => Finset.univ) 0,
    fun g => .plain (by simp [Model.Live]) _, ?_⟩
  exact le_add_of_le_of_nonneg
    (Finset.sum_le_sum fun g _ => plain_fee _ _ (hw g)) hε.le

end Horiz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

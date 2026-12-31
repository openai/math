module

public import OAI.NumberTheory.Langlands.BlochKato.Air.AirAPI
import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OverlapAlg
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Scalar compensation as a function of a bundle of profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open ArithmeticIntersections Price _root_.MeasureTheory

open Filter _root_.Topology
open scoped NNReal

variable {F : GField} {E : Base} {p : Nat.Primes}

local notation "Recipe" => F.G → Profile F.G

section
variable (v : FinPlace F) (f : F.G → Profile F.G)

theorem cross_smul (c : ℝ≥0) :
    crossSum v (c • f) = (c : ℝ) ^ 2 * crossSum v f := by
  unfold crossSum
  simp only [Pi.smul_apply, ← Finset.smul_sum,
    overlap_smul_left, overlap_smul_right, ← Finset.mul_sum]
  ring

theorem cross_tendsto {g : ℕ → (F.G → Profile F.G)}
    (le : ∀ n, g n ≤ f) (hf : ∀ i, Tendsto (fun n => g n i) atTop (𝓝 (f i))) :
    Tendsto (fun n => crossSum v (g n)) atTop (𝓝 (crossSum v f)) := by
  have s := tendsto_finsetSum Finset.univ (fun i _ => hf i)
  exact ((overlap_tendsto v s s (.of_forall fun n =>
      Finset.sum_le_sum fun i _ => le n i)).sub
    (tendsto_finsetSum Finset.univ fun i _ =>
      overlap_tendsto v (hf i) (hf i) (.of_forall fun n => le n i))).div_const _

private theorem gram_sum {ι : Type} [Fintype ι] {a : ι → Profile F.G}
    (d : Pairwise fun i j => overlap v (a i) (a j) = 0) :
    overlap v (∑ i, a i) (∑ i, a i) = ∑ i, overlap v (a i) (a i) := by
  rw [overlap_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [overlap_sum_right]
  exact Fintype.sum_eq_single i fun _ h => d h.symm

theorem cross_sum {ι : Type} [Fintype ι] {a : ι → (Recipe)}
    (d : Pairwise fun i j => ∀ k l, overlap v (a i k) (a j l) = 0) :
    crossSum v (∑ i, a i) = ∑ i, crossSum v (a i) := by
  have s : Pairwise fun i j => overlap v (∑ k, a i k) (∑ l, a j l) = 0 := by
    intro i j h
    simp only [overlap_sum_left,overlap_sum_right,d h, Finset.sum_const_zero]
  simp only [crossSum,Finset.sum_apply]
  rw [Finset.sum_comm,gram_sum v s, ← Finset.sum_div,Finset.sum_sub_distrib]
  congr 2
  rw [Finset.sum_comm (f := fun i k => overlap v (a i k) (a i k))]
  exact Finset.sum_congr rfl fun k _ => gram_sum v fun _ _ h => d h k k

end

theorem smoke_smul (E : Base) (p : Nat.Primes) (f : Recipe) (c : ℝ≥0) :
    Air.cost E p (c • f) = (c : ℝ) ^ 2 * Air.cost E p f := by
  simp only [Air.cost, cross_smul, integral_const_mul]

variable [E.Regular] [E.R.GroupingKit]

theorem smoke_integrable (b : FinPlace F → ℝ) :
    Integrable (fun e => b (E.sector p e F)) (E.prime p).law :=
  ((E.isLocallyConstant_sector p F).comp b).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem smoke_tendsto {g : ℕ → (Recipe)} {f : Recipe}
    (le : ∀ n, g n ≤ f) (hf : ∀ i, Tendsto (fun n => g n i) atTop (𝓝 (f i))) :
    Tendsto (fun n => Air.cost E p (g n)) atTop (𝓝 (Air.cost E p f)) := by
  have h v := cross_tendsto v f le hf
  choose b hb using (fun v => (h v).norm.bddAbove_range)
  exact tendsto_integral_of_dominated_convergence _
    (fun n => (smoke_integrable (fun v => crossSum v (g n))).aestronglyMeasurable)
    (smoke_integrable b) (fun n => .of_forall fun e => hb _ ⟨n,rfl⟩)
    (.of_forall fun _ => h _)

theorem smoke_sum {ι : Type} [Fintype ι] {a : ι → (Recipe)}
    (d : Pairwise fun i j => ∀ (v : FinPlace F) k l, overlap v (a i k) (a j l) = 0) :
    Air.cost E p (∑ i, a i) = ∑ i, Air.cost E p (a i) := by
  unfold Air.cost
  rw [← integral_finsetSum]
  · exact integral_congr_ae (.of_forall fun _ => cross_sum _ (fun _ _ h => d h _))
  · exact fun i _ => smoke_integrable (fun v => crossSum v (a i))

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows

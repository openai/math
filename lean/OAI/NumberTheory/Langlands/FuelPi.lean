module

public import OAI.NumberTheory.Langlands.FuelProfit
public import OAI.Combinatorics.Langlands.Pi

/-!
Additivity on finite products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

open MeasureTheory Filter Topology
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, CompleteLattice (L i)]
variable {p : (i : ι) → L i → Prop} {d : (i : ι) → L i → ℝ}

theorem IsRaw.pi (h : ∀ i, IsRaw (p i) (d i)) :
    IsRaw (fun x : ∀ i, L i => ∀ i, p i (x i)) (fun x => ∑ i, d i (x i)) where
  bot i := (h i).bot
  top i := (h i).top
  zero := Finset.sum_eq_zero fun i _ => (h i).zero
  bounded := by
    choose c hc using fun i => (h i).bounded
    exact ⟨∑ i, c i, fun x hx => Finset.sum_le_sum fun i _ => hc i _ (hx i)⟩

theorem GoodRaw.pi (h : ∀ i, GoodRaw (p i) (d i)) :
    GoodRaw (fun x : ∀ i, L i => ∀ i, p i (x i)) (fun x => ∑ i, d i (x i)) where
  toIsRaw := IsRaw.pi (fun i => (h i).toIsRaw)
  sup hx hy i := (h i).sup (hx i) (hy i)
  inf hx hy i := (h i).inf (hx i) (hy i)
  supermod hx hy := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => (h i).supermod (hx i) (hy i))

variable [∀ i, Ranked (L i)] [∀ i, CutOK (L i)] (h : ∀ i, IsRaw (p i) (d i))

include h

theorem rawProfit_pi (t) :
    rawProfit (fun x : ∀ i, L i => ∀ i, p i (x i)) (fun x => ∑ i, d i (x i)) t =
      ∑ i, rawProfit (p i) (d i) t := by
  apply le_antisymm
  · refine (IsRaw.pi h).profit_le (fun x hx => ?_)
    rw [rk_pi, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i _ => (h i).net_le (hx i) t)
  have lim : Tendsto (fun ε : ℝ => ∑ i, (rawProfit (p i) (d i) t - ε))
      (𝓝[>] 0) (𝓝 (∑ i, rawProfit (p i) (d i) t)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa using (tendsto_const_nhds (x := rawProfit (p i) (d i) t)).sub
      (tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have ex (i) : ∃ x, p i x ∧ rawProfit (p i) (d i) t - ε ≤ d i x - t * rk x := by
    by_contra! he
    exact (sub_lt_self _ hε).not_ge ((h i).profit_le (fun x hx => (he x hx).le))
  choose x hx hx' using ex
  refine le_trans ?_ ((IsRaw.pi h).net_le hx _)
  rw [rk_pi, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun i _ => hx' i)

theorem rawPut_pi (t) :
    rawPut (fun x : ∀ i, L i => ∀ i, p i (x i)) (fun x => ∑ i, d i (x i)) t =
      ∑ i, rawPut (p i) (d i) t := by
  simp only [rawPut, rawProfit_pi h, rk_pi, Finset.sum_sub_distrib, Finset.mul_sum]
  rfl

theorem fuelKernel_pi (t) :
    fuelKernel (fun x : ∀ i, L i => ∀ i, p i (x i)) (fun x => ∑ i, d i (x i)) t =
      ∑ i, fuelKernel (p i) (d i) t := by
  rcases le_or_gt t 0 with ht|ht
  · simp only [IsRaw.kernel_neg ht, rawPut_pi h]
  · simp only [IsRaw.kernel_pos ht, rawProfit_pi h]

theorem fuel_pi :
    fuel (fun x : ∀ i, L i => ∀ i, p i (x i)) (fun x => ∑ i, d i (x i)) =
      ∑ i, fuel (p i) (d i) := by
  simp_rw [fuel, fuelKernel_pi h, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => (h i).kernel_nonneg _)]
  rw [lintegral_finsetSum _ (fun i _ => (h i).measurable_kernel.ennreal_ofReal),
    Finset.mul_sum]

end OAI.NumberTheory.Langlands

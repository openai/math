module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw
import OAI.NumberTheory.Langlands.PNT.Primes

/-!
# Finite prime windows
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

theorem deltaPrime_positive (p : Nat.Primes) : 0 < deltaPrime p :=
  div_pos (PNT.primes.L_pos p) (PNT.primes.pos p)

variable {K : Set ℝ}

private theorem finite_primes (n : ℝ) (hK : BddAbove K) :
    {p | logPrime p - n ∈ K}.Finite := by
  obtain ⟨b,hb⟩ := hK
  exact (PNT.primes.finite_window (bddAbove_Iic (a := b + n))).subset
    fun _ h => sub_le_iff_le_add.mp (hb h)

open Classical in
/-- Finite set of primes in a shifted time window (for windows bounded above). -/
def returnWindow (n : ℝ) (K : Set ℝ) : Finset Nat.Primes :=
  if hK : BddAbove K then (finite_primes n hK).toFinset else ∅

theorem mem_returnWindow (hK : BddAbove K) {n : ℝ} {p : Nat.Primes} :
    p ∈ returnWindow n K ↔ logPrime p - n ∈ K := by
  rw [returnWindow, dite_eq_left hK, Set.Finite.mem_toFinset]
  exact Iff.rfl

theorem eventually_returnWindow_disjoint (hK : BddBelow K)
    (s : Finset Nat.Primes) :
    ∀ᶠ n in atTop, Disjoint s (returnWindow n K) := by
  by_cases h : BddAbove K
  · obtain ⟨a, ha⟩ := hK
    obtain ⟨b, hb⟩ := (s.finite_toSet.image logPrime).bddAbove
    filter_upwards [eventually_gt_atTop (b-a)] with n hn
    rw [Finset.disjoint_left]
    intro p hp hp'
    have hl : a ≤ logPrime p - n := ha ((mem_returnWindow h).mp hp')
    have hu : logPrime p ≤ b := hb (Set.mem_image_of_mem _ hp)
    exact hn.not_ge (le_sub_comm.mp (hl.trans (sub_le_sub_right hu n)))
  · exact .of_forall fun _ => by simp [returnWindow, h]

theorem tendsto_sum_returnWindow (hK : BddBelow K)
    {f : Nat.Primes → ℝ} (hf : ∀ p, 0 ≤ f p)
    {C : ℝ} (hb : ∀ s : Finset Nat.Primes, ∑ p ∈ s, f p ≤ C) :
    Tendsto (fun n => ∑ p ∈ returnWindow n K, f p) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => .of_forall fun _ =>
    ha.trans_le (Finset.sum_nonneg fun _ _ => hf _), fun ε hε => ?_⟩
  let F (s : Finset Nat.Primes) := ∑ p ∈ s, f p
  have bdd : BddAbove (Set.range F) := ⟨C, by rintro _ ⟨s,rfl⟩; exact hb s⟩
  obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup (f := F) (sub_lt_self _ hε)
  filter_upwards [eventually_returnWindow_disjoint hK s] with n hn
  have hu := le_ciSup bdd (s ∪ returnWindow n K)
  apply lt_of_add_lt_add_left
  exact ((Finset.sum_union hn).symm.le.trans hu).trans_lt (sub_lt_iff_lt_add.mp hs)

end OAI.NumberTheory.Langlands.ArithmeticIntersections

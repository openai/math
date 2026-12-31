module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Ledger
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank

/-!
# Rescue at a tilted wall

The witness `Z` is already affordable. It is small outside the wall
`V`, and nearly covers our goal `R`. A second, tilted wall `A` absorbs `V`
in sufficiently many specializations, freeing money equal to the width-charge
of the projection of `Z` away from `A`. Projecting, we cover
the corresponding image `U` of `R` with that charge **included**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}
namespace Duet
variable {T : Forum G ι S} {j : ι} {p q : Pack}

def Receives (T : Forum G ι S) (j : ι) (V A : Cut S) (d : ℝ) : Prop :=
  ∃ (R : StripPack G) (i : ι), i < j ∧ d ≤ R.profile.mass ∧
    ∀ k, let W := T.horizon j i (R.strip k).cell (R.strip k).age
         W.cut V ≤ W.cut A

variable {V A Z R E U : Cut S} {d a c : ℝ}

theorem Receives.subsidy (h : Receives T j V A d) (hd : 0 ≤ d) (Z : Cut S) :
    Subsidy T j Z A (d * (Z.gap A - Z.gap V)) := by
  rcases le_total (Z.gap A - Z.gap V) 0 with np|nn
  · exact .inl (mul_nonpos_of_nonneg_of_nonpos hd np)
  obtain ⟨R, i, lt, le, ex⟩ := h
  refine .inr ⟨R, i, lt, (mul_le_mul_of_nonneg_right le nn).trans ?_⟩
  rw [StripPack.mass_profile, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  let W := T.horizon j i (R.strip k).cell (R.strip k).age
  change _ ≤ (W.cut Z ⊓ W.cut A).rk - (W.cut (Z ⊓ A)).rk
  have s : W.scale = (R.strip k).mass := by
    rw [Strip.mass_eq]
    exact T.scale lt _ (R.strip k).pos.le
  rw [Cut.gap_def, Cut.gap_def, sub_sub_sub_cancel_left, ← s, mul_sub,
    ← W.rk_cut, ← W.rk_cut]
  exact sub_le_sub (Cut.rk_mono (le_inf (W.cut_mono inf_le_left)
    ((W.cut_mono inf_le_right).trans (ex k)))) le_rfl

theorem Ledger.rescue (L : Ledger T j p q) (h : Receives T j V A d) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (pa : L.pay A 0) (pz : L.pay Z c)
    (pe : L.pay E 0) (dis : Disjoint E A) (le : U ≤ E) (cov : U ≤ R ⊔ A) :
    L.afford a d U (c + d * Z.gap V + a * R.gap Z) := by
  obtain ⟨b, _, x, y, eq⟩ := L.rebate pz pa (h.subsidy hd Z)
  refine ⟨_, b, L.inf x pe, add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ ha)⟩
  · have k := Cut.gap_mono (inf_le_left (a := Z ⊔ A) (b := E)) (le_refl A)
    rw [Cut.gap_def ((Z ⊔ A) ⊓ E), inf_assoc, dis.eq_bot, inf_bot_eq, Cut.rk_bot, sub_zero,
      Cut.gap_eq, sup_right_idem, ← Cut.gap_eq] at k
    linear_combination eq + L.nonneg y + d * k
  · have r := Cut.gap_sup R Z A A
    rw [Cut.gap_self, add_zero] at r
    nth_rw 1 [← inf_eq_left.mpr le]
    exact (Cut.gap_inf ..).trans (by
      rw [Cut.gap_self, add_zero]
      exact (Cut.gap_mono cov le_rfl).trans r)

end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

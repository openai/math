module

public import OAI.NumberTheory.Langlands.Digit.FiberAPI

/-!
# Fiber rank completeness by shift interleaving
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit


namespace Proof

open Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]

local notation "G" => fiber p M


theorem fiber_complete [(fiber p M).Laws]
    (move : ∀ {U V} {s : ℝ}, (G).valid U → (G).valid V →
      (G).gap U V < s → shift s U ≤ V) :
    (G).Complete := by
  intro a b hab u hu cau
  have vu (n) := (hu n).1
  let x := ⨆ n : ℕ, ⨅ m ≥ n, u m
  have sandwich (t : ℝ) (ht : 0 < t) : ∀ᶠ n in atTop,
      (G).delta t (u n) ≤ x ∧ x ≤ (G).delta (-t) (u n) := by
    obtain ⟨N,hN⟩ := cau (t/4) (by positivity)
    have su {n m} (hn : n ≥ N) (hm : m ≥ N) : shift (t/2) (u n) ≤ u m :=
      move (vu n) (vu m) (((G).gap_le_rank (vu n) (vu m)).trans_lt
        ((hN n hn m hm).trans_lt (by linarith)))
    filter_upwards [eventually_ge_atTop N] with n hn
    constructor
    · exact le_iSup_of_le N (le_iInf₂ fun _ hm =>
        le_trans (shift_anti (by linarith)) (su hn hm))
    refine iSup_le fun k => iInf₂_le_of_le (max k N) (le_max_left ..) ?_
    refine le_trans ?_ (shift_mono (s := -t) (su (le_max_right k N) hn))
    simpa only [shift_zero] using
      (le_shift_shift (U := u (max k N)) (show -t + t/2 < 0 by linarith))
  have vx : (G).valid x := by
    obtain ⟨n,lo,hi⟩ := (sandwich 1 one_pos).exists
    obtain ⟨_,t,bl⟩ := (G).valid_delta 1 (vu n)
    obtain ⟨s,_,bh⟩ := (G).valid_delta (-1) (vu n)
    exact ⟨s,t,bl.1.trans lo,hi.trans bh.2⟩
  refine ⟨_,(G).window_clip hab vx, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨t,ht,te⟩ : ∃ t > 0, t * (G).mass < ε/2 := by
    have : Continuous (fun t : ℝ => t * (G).mass) := by fun_prop
    change ∃ t ∈ Set.Ioi (0 : ℝ), _
    exact (eventually_mem_nhdsWithin.and
      (((this.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
       (gt_mem_nhds (by simpa only [zero_mul] using half_pos he)))).exists
  filter_upwards [sandwich t ht] with n hs
  have g₁ : (G).gap (u n) x < ε / 2 := by
    have vl := (G).valid_delta t (vu n)
    refine ((G).gap_le_right (vu n) vl vx ((G).gap_of_le vl vx hs.1)).trans_lt ?_
    have eq := (G).gap_delta_delta_same (vu n) 0 t
    rw [(G).delta_zero, sub_zero,max_eq_left ht.le] at eq
    rwa [eq]
  have g₂ : (G).gap x (u n) < ε / 2 := by
    have vh := (G).valid_delta (-t) (vu n)
    refine ((G).gap_le_left vx vh (vu n) ((G).gap_of_le vx vh hs.2)).trans_lt ?_
    have eq := (G).gap_delta_delta_same (vu n) (-t) 0
    rw [(G).delta_zero, zero_sub,neg_neg,max_eq_left ht.le] at eq
    rwa [eq]
  have vc := (G).valid_clip a b (vu n)
  have vd := (G).valid_clip a b vx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((G).rank_nonneg (vu n) vd)]
  refine ((G).rank_triangle (vu n) vc vd).trans_lt ?_
  rw [(G).rank_comm (u n), (hu n).rank_clip, zero_add]
  exact ((G).rank_clip_le (vu n) vx a b).trans_lt (by unfold Geometry.rank; linarith)

end Proof
end OAI.NumberTheory.Langlands.Digit

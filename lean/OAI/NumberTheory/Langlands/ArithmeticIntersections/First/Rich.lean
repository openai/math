module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Flashes
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
import OAI.NumberTheory.Langlands.PNT.Over
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows

/-! # Crossing supply from Chebotarev -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open PNT _root_.Filter Digit

theorem rich [Chebotarev] (T : PlaceTower) : Rich T := by
  classical
  intro F n h α β hab r hr
  rw [div_eq_mul_inv] at hr
  rw [eventually_all]
  intro g
  let S := overPrimes (T.K n)
  let l (v : FinPlace (T.K n)) := GField.res h (v.arFrob ℚ)
  have hl : OverLabels (GField.incl h) ∅ Set.univ l :=
    OverLabels.project _ _ (GField.incl_res h)
  let W t := Set.Icc (t + α) (t + β)
  have lim := (Chebotarev.standard.over hl g).mass_window α β W
    (fun t => .Icc (by gcongr))
  filter_upwards [lim.eventually (le_mem_nhds hr)] with t ht
  refine ⟨(S.window (W t)).filter (fun v => l v = g), ?_, ?_⟩
  · intro v hv
    obtain ⟨e,hv⟩ := Finset.mem_filter.mp hv
    have a : S.L v ∈ W t := (S.mem_window bddAbove_Icc).mp e
    exact ⟨a.1,a.2,hv⟩
  · refine (show r ≤ S.mass (pointWeight Set.univ l g) (W t) from ht).trans_eq ?_
    rw [Size.mass, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp only [pointWeight, Set.mem_univ, true_and, smul_eq_mul]
    by_cases e : l v = g
    · rw [ite_eq_left e, ite_eq_left e]; exact mul_comm ..
    · rw [ite_eq_right e, ite_eq_right e, mul_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

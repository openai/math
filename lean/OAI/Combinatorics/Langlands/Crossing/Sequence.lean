module

public import OAI.Combinatorics.Langlands.Crossing.TwoOrders
import OAI.Combinatorics.Langlands.Crossing.Transfer

/-!
# Two orders with prescribed shift (sequence formulation)
-/

namespace OAI.Combinatorics.Langlands.Crossing

open Filter Real Topology

universe u v

/-- `transfer:two` factorization at one index; label count ≤ `exp rate`. -/
@[expose] public def Fits (rate z K : ℝ) (M : ℕ) : Prop :=
  0 < M ∧ ∃ h k : ℕ, 0 < h ∧ 0 < k ∧
    h ≤ (M : ℝ) * exp (-z) * K ∧ k ≤ (M : ℝ) * exp z * K ∧
    ∀ (R : Type u) [CommRing R] (I : Type v) [DecidableEq I] [Fintype I],
      Fintype.card I ≤ exp rate → Nonempty (Factors R I M h k)

variable {b b' α T : ℝ} (hb : |α| ≤ b) (hb' : b < b') (hT : 0 < T) (hT' : T ≤ 1)
  {ι : Type*} {l : Filter ι} {L z : ι → ℝ}
  (hL : Tendsto L l atTop) (hz : Tendsto (fun i => z i / L i) l (𝓝 α))

include hb hb' hT hT' hL hz

private theorem eventual :
    ∃ M : ι → ℕ, Tendsto (fun i => log (M i) / L i ^ 2) l (𝓝 T) ∧
      ∀ᶠ i in l, Fits.{u,v} (b * L i) (z i) (exp 1 * exp ((b'^2 - α^2) / (2*T))) (M i) := by
  obtain ⟨m, hm, he⟩ := twoOrders.{u,v} _ _ _ _ hb hb' hT hT'
  refine ⟨_, hm.comp hL, ?_⟩
  filter_upwards [(hL.prodMk hz).eventually he, hL.eventually (eventually_gt_atTop 0)]
    with i e hi
  simp only [div_mul_cancel₀ _ hi.ne', sub_eq_add_neg] at e
  obtain ⟨hm, h, k, hp, kp, _, hh, hk, f⟩ := e
  have hm' : 0 < (m (L i) : ℝ) := by exact_mod_cast hm
  refine ⟨hm, h, k, hp, kp, ?_, ?_, f⟩
  · simpa [exp_add, exp_log hm', sub_eq_add_neg] using
      (log_le_iff_le_exp (by positivity)).mp hh.2
  · simpa [exp_add, exp_log hm', sub_eq_add_neg] using
      (log_le_iff_le_exp (by positivity)).mp hk.2

/-- Two orders with prescribed shift (transfer:two).
Along any sequence (or any filter) with `L → ∞` and `z/L → α`. Factorization at every index.
-/
public theorem twoOrders_sequence :
    ∃ M : ι → ℕ, Tendsto (fun i => log (M i) / L i ^ 2) l (𝓝 T) ∧
      ∀ i, Fits.{u,v} (b * L i) (z i) (exp 1 * exp ((b'^2 - α^2) / (2*T))) (M i) := by
  obtain ⟨m, hm, he⟩ := eventual.{u,v} hb hb' hT hT' hL hz
  let P := fun i => Fits.{u,v} (b * L i) (z i) (exp 1 * exp ((b'^2 - α^2) / (2*T)))
  suffices ∀ i, ∃ n, (P i (m i) → n = m i) ∧ P i n by
    choose M hM h using this
    refine ⟨M, hm.congr' ?_, h⟩
    filter_upwards [he] with i hi using by rw [hM i hi]
  intro i
  by_cases h : P i (m i)
  · exact ⟨_, fun _ => rfl, h⟩
  -- For exceptional indices apply the same eventual theorem with dummy parameters:
  -- same cost bound, shift fixed at z i.
  let c := √(b'^2 - α^2)
  have hp : 0 < b'^2 - α^2 :=
    sub_pos.mpr (sq_lt_sq.mpr (hb.trans_lt (hb'.trans_le (le_abs_self _))))
  have hc : 0 < c := sqrt_pos_of_pos hp
  have hz' : Tendsto (fun x => z i / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨m', _, he'⟩ := eventual.{u,v} (z := fun _ => z i)
    (by rw [abs_zero]; positivity) (half_lt_self hc) hT hT' tendsto_id hz'
  simp only [id_eq, zero_pow (by decide : 2 ≠ 0), sub_zero,
    show c^2 = _ from sq_sqrt hp.le] at he'
  obtain ⟨x, hx, hx'⟩ := (he'.and
    ((tendsto_id.const_mul_atTop (half_pos hc)).eventually (eventually_ge_atTop (b * L i)))).exists
  obtain ⟨p, j, k, pj, pk, hj, hk, f⟩ := hx
  refine ⟨m' x, fun hi => (h hi).elim, p, j, k, pj, pk, hj, hk, ?_⟩
  intro R _ I _ _ hI
  exact f R I (hI.trans (exp_le_exp.mpr hx'))

end OAI.Combinatorics.Langlands.Crossing

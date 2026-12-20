module

public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import OAI.NumberTheory.BSD.Prob.Degree.Nested
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter Metric
open scoped Topology

namespace OAI.NumberTheory.BSD.Degree

variable {L : Type*} [RankLat L] (D : Degree L)

/-- Distance to regular zero-degree cuts. -/
def zeroDist (x : L) : ℝ := infDist x {y | D.reg y ∧ D.d y = 0}

theorem zeroDist_le {y : L} (hy : D.reg y) (hy0 : D.d y = 0) (x : L) :
    D.zeroDist x ≤ dist x y :=
  infDist_le_dist_of_mem ⟨hy, hy0⟩

private theorem zeroDist_test (x : L) {r t : ℝ} (hr : D.zeroDist x ≤ r) (ht : 0 < t) :
    t * (len x - r) ≤ D.pressure t (Penalty.one (2 * t) x) := by
  rw [← le_div_iff₀' ht, sub_le_comm]
  refine le_trans ?_ hr
  refine (Metric.le_infDist (show {y | D.reg y ∧ D.d y = 0}.Nonempty from
    ⟨⊥, D.reg_bot, D.d_bot⟩)).mpr ?_
  rintro y ⟨hy, hy0⟩
  rw [sub_le_comm, le_div_iff₀' ht]
  refine le_trans ?_ (D.le_pressure hy t _)
  rw [Penalty.one_cost, max_eq_left (by positivity), hy0, dist_eq_d1, d1_eq]
  linear_combination -t * gap_sub_rev x y

variable {D}

/-- The nested pressure tests recover a feasible cut. -/
theorem Closed.zeroDist_exists_of_pressure
    (h : D.Closed) (h0 : ∀ y, D.d y ≤ 0) (x : L) {r : ℝ}
    (hr : ∀ t : ℝ, 0 < t → t * (len x - r) ≤ D.pressure t (Penalty.one (2 * t) x)) :
    ∃ y, D.reg y ∧ D.d y = 0 ∧ dist x y ≤ r := by
  obtain ⟨t, ht, htm, htend⟩ :
      ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Antitone t ∧ Tendsto t atTop (𝓝 0) :=
    ⟨_, fun _ => by positivity,
      fun n m hnm => one_div_le_one_div_of_le (by positivity) (by gcongr),
      tendsto_one_div_add_atTop_nhds_zero_nat⟩
  let D' := fun n => D.penalize (Penalty.one (2 * t n) x)
  let c := fun n => t n * (len x - r)
  have iff' (n) (y) (hy : D.reg y) :
      c n ≤ (D' n).d y - -t n * len y ↔ t n * (dist x y - r) ≤ D.d y := by
    dsimp [c, D']
    rw [D.d_penalize hy, Penalty.one_cost,
      max_eq_left (mul_nonneg (by norm_num) (ht n).le), dist_eq_d1, d1_eq]
    constructor <;> intro he
    · linear_combination he + t n * gap_sub_rev x y
    · linear_combination he - t n * gap_sub_rev x y
  have nonpos (n y) (hle : t n * (dist x y - r) ≤ D.d y) : dist x y - r ≤ 0 := by
    rw [← mul_le_mul_iff_right₀ (ht n), mul_zero]
    exact hle.trans (h0 y)
  have mono' {n m} (hnm : n ≤ m) (y) (hy : (D' m).reg y)
      (hc : c m ≤ (D' m).d y - -t m * len y) :
      (D' n).reg y ∧ c n ≤ (D' n).d y - -t n * len y :=
    have hm := (iff' m y hy).mp hc
    ⟨hy, (iff' n y hy).mpr <| .trans
      (mul_le_mul_of_nonpos_right (htm hnm) (nonpos m y hm)) hm⟩
  obtain ⟨y, _, hy⟩ := nested_compact_on_strike D' (fun _ => h.penalize _)
    ⊤ (fun n => -t n) c (fun e y _ => mono' e y) (fun n => hr _ (ht n))
  have hle (n) := (iff' n y (hy n).1).mp (hy n).2
  refine ⟨y, (hy 0).1, le_antisymm (h0 y) ?_, sub_nonpos.mp (nonpos 0 y (hle 0))⟩
  rw [← zero_mul (dist x y - r)]
  exact le_of_tendsto' (htend.mul_const _) hle

theorem Closed.exists_zeroDist
    (h : D.Closed) (h0 : ∀ y, D.d y ≤ 0) (x : L) :
    ∃ y, D.reg y ∧ D.d y = 0 ∧ dist x y = D.zeroDist x := by
  obtain ⟨y, hy, hy0, he⟩ := h.zeroDist_exists_of_pressure h0 x
    (fun _ ht => D.zeroDist_test x le_rfl ht)
  exact ⟨y, hy, hy0, he.antisymm (D.zeroDist_le hy hy0 x)⟩

theorem Closed.zeroDist_le_iff
    (h : D.Closed) (h0 : ∀ y, D.d y ≤ 0) (x : L) (r : ℝ) :
    D.zeroDist x ≤ r ↔
      ∀ t : ℝ, 0 < t → t * (len x - r) ≤ D.pressure t (Penalty.one (2 * t) x) := by
  refine ⟨fun hr _ ht => D.zeroDist_test x hr ht, fun hr => ?_⟩
  obtain ⟨y, hy, hy0, he⟩ := h.zeroDist_exists_of_pressure h0 x hr
  exact (D.zeroDist_le hy hy0 x).trans he

variable {M : Type*} [RankLat M] {E : Degree M}

/-- Scaling rule under matching pressure and rank. -/
theorem Closed.zeroDist_scale
    (h : D.Closed) (h' : E.Closed) (h0 : ∀ y, D.d y ≤ 0) (h0' : ∀ y, E.d y ≤ 0)
    (x : L) (y : M) {a : ℝ} (ha : 0 ≤ a) (hlen : len y = a * len x)
    (hp : ∀ t : ℝ, 0 < t →
      E.pressure t (Penalty.one (2 * t) y) = a * D.pressure t (Penalty.one (2 * t) x)) :
    E.zeroDist y = a * D.zeroDist x := by
  rcases ha.eq_or_lt with he | ha
  · subst a
    rw [zero_mul, len_eq_zero] at hlen
    subst y
    rw [zero_mul]
    exact infDist_zero_of_mem ⟨E.reg_bot, E.d_bot⟩
  refine eq_of_forall_ge_iff (fun r => ?_)
  rw [← le_div_iff₀' ha, h.zeroDist_le_iff h0, h'.zeroDist_le_iff h0']
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [hp t ht, hlen, show a * len x - r = a * (len x - r / a) by
    rw [mul_sub, mul_div_cancel₀ _ ha.ne'], mul_left_comm t]
  exact mul_le_mul_iff_right₀ ha

end OAI.NumberTheory.BSD.Degree

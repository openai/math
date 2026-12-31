module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Desk.Ready.Ident
import OAI.NumberTheory.Langlands.CompatDense
import OAI.NumberTheory.Langlands.BlochKato.S7.Wage
import OAI.NumberTheory.Langlands.FlagChain.FuelTangent

/-!
# Closedness of bounded raw grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set Filter Topology
open scoped ENNReal NNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Desk.Ready

variable {S : Desk L} (h : S.Ready)
variable [Degree.GridAPI.{0}]
include h

variable [Degree.EnergyAPI.{0}]

variable {m : ℕ}

theorem grid_limit {C : ℕ → FlagChain L m} (hc : ∀ n k, S.ok ((C n).cut k))
    {b : ℝ} (hb : 0 ≤ b)
    (energy : ∀ n, (C n).chainFuel S.ok (S.d none) ≤ ENNReal.ofReal (b^2))
    (B : FlagChain L m)
    (lim : ∀ k, Tendsto (fun n => rdist ((C n).cut k) (B.cut k)) atTop (𝓝 0)) :
    (∀ k, S.neat (B.cut k)) ∧ B.chainFuel S.ok (S.d none) ≤ ENNReal.ofReal (b^2) ∧
      ∀ i k, Tendsto (fun n => S.d i ((C n).cut k)) atTop (𝓝 (S.d i (B.cut k))) := by
  let := Ranked.metricSpace L
  have u : ∀ k, Tendsto (fun n => (C n).cut k) atTop (𝓝 (B.cut k)) :=
    fun k => tendsto_iff_dist_tendsto_zero.mpr (lim k)
  have ge n := (h.grid_eq _ (hc n) hb).mp (energy n)
  have sf := (S.D none).sf (h.l2 _)
  have main (s : Fin m → ℝ) (hs : Antitone s) :=
    h.limit (FlagChain.tendsto_point hs u)
      (fun n => sf.point_le _ hs hb (ge n))
  have r := FlagChain.strictAnti_ramp (n := m)
  have g := (sf.point_iff _ r hb).mp (main _ r.antitone).1
  have neat := (h.neat_grid _).mp (g.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨neat, (h.grid_eq _ (fun k => h.neat_ok (neat k)) hb).mpr g, fun i k => ?_⟩
  let s (j : Fin m) : ℝ := if j.succ ≤ k then 1 else 0
  have hs : Antitone s := by
    intro j l hj
    by_cases hl : l.succ ≤ k
    · simp [s,hl,(Fin.succ_le_succ_iff.mpr hj).trans hl]
    · rw [show s l = 0 from ite_eq_right hl]
      unfold s; split <;> norm_num
  have eq (A : FlagChain L m) (ha : ∀ k, S.neat (A.cut k)) :
      S.val i (A.point s) = S.d i (A.cut k) := by
    rw [← h.pixel i (test_point _ ha s), wage_point _ _ hs]
    have test (j) : 1 ≤ s j ↔ j.succ ≤ k := by unfold s; split <;> simp [*]
    simpa [FlagChain.readout,test,s,ite_mul,(h.raw i).zero] using A.sum_cross (S.d i) test
  have nc n := (h.neat_grid _).mp ((ge n).trans_lt ENNReal.ofReal_lt_top)
  simpa only [eq _ neat, eq _ (nc _)] using (main _ hs).2 i

end Desk.Ready

end OAI.NumberTheory.Langlands.BlochKato.S7

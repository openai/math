module

import Mathlib.Analysis.Complex.Circle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Trial.Pulse

/-!
# Nonvacuity of the return condition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

namespace Trial

variable (t : Trial n)

/-- An example of a returning principal net; see `morning_echo` also for
simultaneous return in any compact group. -/
def morning : Filter (Stop n) := map (ray slope) t.rhythm

instance : t.morning.NeBot := by unfold morning; infer_instance

theorem morning_echo {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (g : G) (i : Fin n) :
    Tendsto (fun s => g ^ (s.1 i)) t.morning (𝓝 1) ∧
    Tendsto (fun s => g ^ (s.2 i)) t.morning (𝓝 1) := by
  constructor
  · apply tendsto_map'
    simpa [Function.comp_def, ray, zpow_mul] using (t.echo_q g).zpow (slope i)
  · apply tendsto_map'
    simpa [Function.comp_def, ray, zpow_mul] using (t.echo_p g).zpow (slope i)

private lemma phases {z : ℂ} (hne : z ≠ 0) (i : Fin n) :
    Tendsto (fun s => phase z ^ (s.1 i)) t.morning (𝓝 1) ∧
    Tendsto (fun s => phase z ^ (s.2 i)) t.morning (𝓝 1) := by
  let g : Circle := ⟨phase z, by
    change phase z ∈ Metric.sphere (0 : ℂ) 1
    simp [phase, hne]⟩
  have c := (show Continuous ((↑) : Circle → ℂ) by fun_prop).tendsto 1
  obtain ⟨h, k⟩ := t.morning_echo g i
  constructor
  · simpa [Function.comp_def, g] using! c.comp h
  · simpa [Function.comp_def, g] using! c.comp k

set_option backward.isDefEq.respectTransparency.types false in
theorem morning_returns : t.Returns t.morning where
  close i := tendsto_map' (t.ray_close slope i)
  phase_l a i := (t.phases (a.ne i) i).1
  phase_k b i := (t.phases (b.ne i) i).2
  sep i := by
    apply tendsto_map'
    have d := (tendsto_natCast_atTop_atTop.comp t.beat.snd).atTop_mul_const t.P_pos
    refine d.congr fun p => ?_
    simp only [Function.comp_apply]
    calc
      _ = gap (fun j => (slope j : ℝ)) i * (p.2 * t.P) := by rw [slope_gap, one_mul]
      _ = _ := by simp [gap, prev, time, ray]; split <;> ring

end Trial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

module

public import OAI.NumberTheory.Langlands.CubeChart.Splice
import OAI.NumberTheory.Langlands.CubeChart.Splice.SplicePatch
import OAI.NumberTheory.Langlands.CubeChart.Splice.SpliceMerge
import OAI.NumberTheory.Langlands.CubeChart.Splice.SpliceBlur

/-!
# Mixed-frame nets
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.CubeChart.Splice

open Set _root_.MeasureTheory Topology Filter
open scoped Finset Classical Pointwise

variable {H : Type} {d : ℕ} {I : Type*} {l : Filter I}

private lemma lastBit (C : CubeChart H d) {b : I → ℝ} (a : I → ℝ)
    (hb : Tendsto b l (𝓝[>] 0)) :
    Tendsto (fun i => (if branches d (a i) (b i) = 1 then 0 else 1) * C.mass (b i)) l (𝓝 0) := by
  by_cases hd : d = 0
  · subst d
    simp [branches,tendsto_const_nhds]
  have t : Tendsto (fun i => C.mass (b i)) l (𝓝 0) := by
    simpa [mass,zero_pow hd] using ((small_zero hb).pow d).const_mul C.c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · filter_upwards [small_pos hb] with i hi
    exact mul_nonneg (by split <;> norm_num) (C.mass_pos hi).le
  · filter_upwards [small_pos hb] with i hi
    exact mul_le_of_le_one_left (C.mass_pos hi).le (by split <;> norm_num)

private lemma leftover (C : CubeChart H d) {a b x n : I → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0))
    (price : Tendsto (fun i =>
      (branches d (a i) (b i) : ℝ) * C.mass (a i) / C.mass (b i)) l (𝓝 1))
    (cost : Tendsto (fun i => n i * C.mass (a i)) l (𝓝 0))
    (bd : ∀ i, |x i| ≤ n i / branches d (a i) (b i) +
      (if branches d (a i) (b i) = 1 then 0 else 1)) :
    Tendsto (fun i => x i * C.mass (b i)) l (𝓝 0) := by
  let y i := n i * C.mass (a i) / ((branches d (a i) (b i) : ℝ) * C.mass (a i) / C.mass (b i))
    + (if branches d (a i) (b i) = 1 then 0 else 1) * C.mass (b i)
  have t : Tendsto y l (𝓝 0) := by
    simpa [y] using (cost.div price one_ne_zero).add (lastBit C a hb)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [small_pos ha,small_pos hb,t.eventually (gt_mem_nhds hε)] with i ai bi yi
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (C.mass_pos bi)]
  refine lt_of_le_of_lt ?_ yi
  refine (mul_le_mul_of_nonneg_right (bd i) (C.mass_pos bi).le).trans ?_
  unfold y
  rw [add_mul]
  apply le_of_eq
  congr 1
  have := C.mass_pos ai
  field_simp


variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [ν.IsHaarMeasure]

public theorem Plan.net
    [Plaque.Tiling] {T : Type} [Fintype T] {f : T}
    {C : T → CubeChart H d} {s : I → T → ℝ} {K : Set H}
    (h : Plan ν C f l s) (Ω : Jordan ν) (hk : K ∈ 𝓝 1) :
    ∃ N : ∀ i, Net H d (s i f) (s i),
      (∀ᶠ i in l, Wrapped Ω K C (N i)) ∧
      Tendsto (fun i => (N i).n * (C f).mass (s i f)) l (𝓝 (ν.real Ω)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t v,
        |(N i).count t v * (C t).mass (s i t) - ν.real Ω| ≤ ε := by
  choose p hp using h.patch Ω hk
  choose F little using h.link hp
  choose N size wrap assign using fun i => merge (fun t => p t i) (fun t => F t i) Ω K
  have cost : Tendsto (fun i => (N i).n * (C f).mass (s i f)) l (𝓝 (ν.real Ω)) := by
    simp_rw [size, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul]
    simpa using (hp f).cost.add (tendsto_finsetSum Finset.univ (fun t _ => little t))
  refine ⟨N, ?_, cost, ?_⟩
  · filter_upwards [eventually_all.mpr (fun t => (hp t).ready)] with i hi
    exact wrap i hi
  intro ε hε
  refine eventually_all.mpr fun t => ?_
  apply uniform_of_all (fun _ => ⟨⟨0,branches_pos ..⟩⟩) _ _ hε
  intro v
  have delta : Tendsto (fun i => ((N i).n - ((p t i).n : ℝ)) * (C t).mass (s i f)) l (𝓝 0) := by
    simpa [mass,h.c t,sub_mul] using cost.sub (hp t).cost
  simpa [sub_mul] using
    (leftover (x := fun i => (N i).count t (v i) - ((p t i).count (v i) : ℝ))
      _ (h.small f) (h.small t) (h.price t) delta (fun i => assign i t _)).add
      (point_of_uniform (hp t).costs v)

end OAI.NumberTheory.Langlands.CubeChart.Splice

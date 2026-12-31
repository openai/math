module

public import OAI.NumberTheory.Langlands.CubeChart.Splice
import OAI.NumberTheory.Langlands.CubeChart.Splice.SpliceBlur

/-!
# Nets with margin, one chosen resolution at a time
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.CubeChart.Splice

open Set MeasureTheory Topology Filter
open scoped Finset Classical Pointwise

variable {H : Type} {d : ℕ} {T : Type} {I : Type*} {l : Filter I}

private theorem res_cost (C : CubeChart H d)
    {q : I → ℝ} (hq : ∀ i, 0 < q i) (tq : Tendsto q l (𝓝 1))
    {z} (v b : I → ℝ) (t : Tendsto (fun i => v i * C.mass (q i * b i)) l (𝓝 z)) :
    Tendsto (fun i => v i * C.mass (b i)) l (𝓝 z) := by
  have s := t.div (tq.pow d) (by simp)
  rw [one_pow,div_one] at s
  refine s.congr (fun i => (div_eq_iff (pow_ne_zero d (hq i).ne')).mpr ?_)
  rw [mass,mass,mul_pow]
  ring

private def lower {a b a' : ℝ} {u : T → ℝ} (N : Net H d a' u) (t : T)
    (e : Fin (branches d a' (u t)) ≃ Fin (branches d a b)) :
    Patch H d a b :=
  ⟨N.toCloud,e ∘ N.branch t⟩

private lemma lower_count {a b a' : ℝ} {u : T → ℝ} (N : Net H d a' u) (t : T)
    (e : Fin (branches d a' (u t)) ≃ Fin (branches d a b)) (v) :
    (lower N t e).count v = N.count t (e.symm v) := by
  unfold Patch.count Net.count lower
  congr 1
  ext x
  simp [← Equiv.eq_symm_apply]


variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [ν.IsHaarMeasure]

variable [Plaque.Tiling] [Fintype T] {f : T} (Ω : Jordan ν)

private abbrev span (u : T → ℝ) := ∑ t, u t

private lemma provide {C : CubeChart H d} (ok : C.OK ν)
    (u : I → T → ℝ) (small : ∀ t, Tendsto (fun i => u i t) l (𝓝[>] 0))
    (ratio : ∀ t, t ≠ f → Tendsto (fun i => u i f / u i t) l (𝓝 0)) :
    Tendsto (fun i => span (u i)) l (𝓝[>] 0) ∧
    (∀ᶠ i in l, ∀ t, u i t ≤ span (u i)) ∧
    ∃ N : ∀ i, Net H d (u i f) (u i),
      (∀ᶠ i in l, C.Fits Ω (span (u i)) (N i)) ∧
      Tendsto (fun i => (N i).n * C.mass (u i f)) l (𝓝 (ν.real Ω)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t v,
        |(N i).count t v * C.mass (u i t) - ν.real Ω| ≤ ε := by
  have pos : ∀ᶠ i in l, ∀ t, 0 < u i t :=
    eventually_all.mpr fun t => small_pos (small t)
  have le : ∀ᶠ i in l, ∀ t, u i t ≤ span (u i) :=
    pos.mono fun i h t => Finset.single_le_sum (fun t _ => (h t).le) (Finset.mem_univ t)
  have ss : Tendsto (fun i => span (u i)) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, (pos.and le).mono fun _ h =>
      lt_of_lt_of_le (h.1 f) (h.2 f)⟩
    simpa using tendsto_finsetSum Finset.univ (fun t _ => small_zero (small t))
  obtain ⟨N,fit,cost,costs⟩ :=
    ok.nets Ω (Filter.map u l) f id span (tendsto_map'_iff.mpr ss)
      (fun t => eventually_map.mpr ((pos.and le).mono fun _ h => ⟨h.1 t,h.2 t⟩))
      (fun t ht => tendsto_map'_iff.mpr (ratio t ht))
  exact ⟨ss,le,fun i => N (u i),eventually_map.mp fit,tendsto_map'_iff.mp cost,
    fun _ h => eventually_map.mp (costs _ h)⟩

variable {K : Set H} {C : T → CubeChart H d} {s : I → T → ℝ}

public theorem Plan.patch
    (h : Plan ν C f l s) (hk : K ∈ 𝓝 1) (t : T) :
    ∃ p : ∀ i, Patch H d (s i f) (s i t), SetUp Ω K (t = f) (C f) (C t) l p := by
  have ok := h.ok t
  obtain ⟨q,hq,tq,blur⟩ :=
    margin ok.toLocal (h.fits t) (h.small f) (h.small t) (h.ratio t)
  let u i b := q i * s i b
  have eq i b c : u i b / u i c = s i b / s i c :=
    mul_div_mul_left _ _ (hq i).ne'
  obtain ⟨ss,le,N,fit,cost,costs⟩ :=
    provide (f := f) Ω ok u (fun b => small_mul one_pos tq (h.small b))
      (fun b hb => (h.ratio b hb).congr fun i => (eq i f b).symm)
  let e i : Fin (branches d (u i f) (u i t)) ≃ Fin (branches d (s i f) (s i t)) :=
    finCongr (by simp only [branches,stride,eq])
  refine ⟨fun i => lower (N i) t (e i), ?_, res_cost _ hq tq _ _ cost, ?_⟩
  · have near := small_mul (show (0:ℝ)<10 by norm_num) tendsto_const_nhds ss
    filter_upwards [fit,small_pos ss,le,blur,small_pos (h.small f),small_pos (h.small t),
      tq.eventually (lt_mem_nhds (show (1:ℝ)/4<1 by norm_num)),
      (small_zero near).eventually (ok.toLocal.near_cube (eventually_mem_set.mpr hk))]
      with i hn pos lt bl hf ht ql nk
    refine ⟨fun k => mul_subset_mul Subset.rfl (fun _ => nk _) (hn.mem k),?_,?_⟩
    · intro z hz
      obtain ⟨k,_,h⟩ := hn.cover f ⟨0,branches_pos ..⟩ z
        ⟨z,hz,1,ok.toLocal.one_mem (by positivity),mul_one z⟩
      exact ⟨k,(C t).cube_mono (mul_le_of_le_one_left hf.le bl.1) h⟩
    · have size : s i t ≤ 4 * span (u i) := by
        have w : (1/4) * s i t ≤ span (u i) :=
          (mul_le_mul_of_nonneg_right ql.le ht.le).trans (lt t)
        linarith
      intro v z hz
      obtain ⟨k,hk,h⟩ := hn.cover t ((e i).symm v) z
        (mul_subset_mul Subset.rfl ((C t).cube_mono size) hz)
      exact ⟨k,(e i).eq_symm_apply.mp hk, fun _ hb => bl.2 _ _ hb _ h⟩
  · apply uniform_of_all (fun _ => ⟨⟨0,branches_pos ..⟩⟩)
    intro v
    simp_rw [lower_count]
    apply res_cost _ hq tq
    apply point_of_uniform (w := fun i j => (N i).count t j * (C t).mass (u i t))
      _ (fun i => (e i).symm (v i))
    exact fun _ h => (costs _ h).mono fun _ hi => hi t

end OAI.NumberTheory.Langlands.CubeChart.Splice

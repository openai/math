module

public import OAI.NumberTheory.Langlands.CubeChart.Splice

/-!
# Margin to permit matching
-/

public section
namespace OAI.NumberTheory.Langlands.CubeChart.Splice

open Set Topology Filter
open scoped Pointwise

variable {I : Type*} {l : Filter I}

/-- Epsilon definition via all test points in finite fibers. -/
theorem uniform_of_all {A : I → Type} (hne : ∀ i, Nonempty (A i))
    {w : ∀ i, A i → ℝ} {z : ℝ}
    (h : ∀ x : ∀ i, A i, Tendsto (fun i => w i (x i)) l (𝓝 z))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, ∀ a, |w i a - z| ≤ ε := by
  classical
  let x i := Classical.epsilon (fun a => ¬|w i a - z| ≤ ε)
  filter_upwards [Metric.tendsto_nhds.mp (h x) ε hε] with i hi a
  by_contra hn
  have hw : ¬|w i (x i) - z| ≤ ε := Classical.epsilon_spec (show ∃ a, ¬|w i a - z| ≤ ε from ⟨a,hn⟩)
  exact hw hi.le

theorem point_of_uniform {A : I → Type}
    {w : ∀ i, A i → ℝ} {z : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ a, |w i a - z| ≤ ε)
    (x : ∀ i, A i) : Tendsto (fun i => w i (x i)) l (𝓝 z) :=
  Metric.tendsto_nhds.mpr fun _ hε =>
    (h _ (half_pos hε)).mono fun _ hi => lt_of_le_of_lt (hi _) (half_lt_self hε)

variable {a b : I → ℝ}

lemma small_zero (h : Tendsto a l (𝓝[>] 0)) : Tendsto a l (𝓝 0) :=
  (tendsto_nhdsWithin_iff.mp h).1

lemma small_pos (h : Tendsto a l (𝓝[>] 0)) : ∀ᶠ i in l, 0 < a i :=
  (tendsto_nhdsWithin_iff.mp h).2

lemma small_mul {d : ℝ} (hd : 0 < d) (ha : Tendsto a l (𝓝 d)) (hb : Tendsto b l (𝓝[>] 0)) :
    Tendsto (fun i => a i * b i) l (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using ha.mul (small_zero hb),
    (ha.eventually (lt_mem_nhds hd)).mp ((small_pos hb).mono fun _ hi hx => mul_pos hx hi)⟩

lemma small_add (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0)) :
    Tendsto (fun i => a i + b i) l (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using (small_zero ha).add (small_zero hb),
    ((small_pos ha).and (small_pos hb)).mono fun _ h => add_pos h.1 h.2⟩

variable {H : Type} {d : ℕ} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem margin {fixed : Prop} {C D : CubeChart H d}
    (ok : C.Local)
    (fits : ∃ B > 0, ∀ᶠ z in 𝓝[>] 0, D.cube z ⊆ C.cube (B * z))
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0))
    (ratio : ¬fixed → Tendsto (fun i => a i / b i) l (𝓝 0)) :
    ∃ q : I → ℝ, (∀ i, 0 < q i) ∧ Tendsto q l (𝓝 1) ∧
    ∀ᶠ i in l, q i ≤ 1 ∧ ∀ x y : H, Blurs fixed D C (a i) x y → ∀ z,
      x⁻¹ * z ∈ C.cube (q i * b i) → y⁻¹ * z ∈ C.cube (b i) := by
  by_cases f : fixed
  · refine ⟨fun _ => 1, fun _ => one_pos, tendsto_const_nhds, ?_⟩
    refine Eventually.of_forall fun _ => ⟨le_rfl, ?_⟩
    rintro x y (rfl|⟨nf,_⟩)
    · simp
    · contradiction
  obtain ⟨B,hB,fit⟩ := fits
  let r i := 1 - (2 + 2*B) * (a i / b i)
  let q i := max (1/2) (r i)
  have tr : Tendsto r l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ((ratio f).const_mul (2 + 2*B))
  have hq : q =ᶠ[l] r :=
    (tr.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))).mono fun _ h => max_eq_right h.le
  refine ⟨q, fun _ => lt_of_lt_of_le (half_pos one_pos) (le_max_left ..), tr.congr' hq.symm, ?_⟩
  have s := small_mul one_pos tr hb
  have s' := small_add s (small_mul two_pos tendsto_const_nhds ha)
  filter_upwards [hq, small_pos ha, small_pos hb, ha.eventually fit, ok.recenter s ha,
    ok.recenter s' (small_mul hB tendsto_const_nhds ha)] with i eq ai bi fi u v
  rw [eq]
  have ri : r i ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨ri, ?_⟩
  rintro x y (rfl|⟨_,w,hy,hx⟩) z hz
  · exact C.cube_mono (mul_le_of_le_one_left bi.le ri) hz
  have h := v.1 (mul_mem_mul (mem_union_left _ (fi hy))
    (u.1 (mul_mem_mul (mem_union_right _ (inv_mem_inv.mpr hx)) hz)))
  have exactSide : r i * b i + 2 * a i + 2 * (B * a i) = b i := by
    unfold r
    field_simp
    ring
  simpa [exactSide,mul_assoc] using h

end OAI.NumberTheory.Langlands.CubeChart.Splice

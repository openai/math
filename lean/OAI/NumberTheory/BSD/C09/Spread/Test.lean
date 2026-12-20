module
public import OAI.NumberTheory.BSD.C09.Quaternion.SchurInv
public import OAI.NumberTheory.BSD.C09.Spread.Transfer
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Exit tests: Schur elimination, scaling and positivity
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.QHerm

open Sum Function Filter

variable {ι κ η σ : Type*}

section Spike

theorem spike_neg (b : κ) (r : ℝ) : spike b (-r) = -spike b r := by
  classical
  ext : 2
  simp [spike_apply]
  split <;> simp

theorem submatrix_spike (b : η) (r : ℝ) {f : η → κ} (hf : Injective f) :
    (spike (f b) r).submatrix f = spike b r := by
  classical
  ext : 2
  simp [spike_apply, hf.eq_iff]

theorem schur_add_spike [Fintype η] (D : QHerm κ) (b : σ) (r : ℝ)
    {f : η → κ} {g : σ → κ} (h : Injective (Sum.elim f g)) :
    (D + spike (g b) r).schur f g = D.schur f g + spike b r := by
  classical
  have hne (i) : f i ≠ g b := h.ne (show inl i ≠ inr b by simp)
  rw [schur_add, submatrix_spike b r (show Injective g from h.comp inr_injective)]
  · ext : 2; simp [spike_apply, hne]
  · ext : 1; simp [spike_apply, hne]

end Spike

section Eliminate
variable (D : QHerm (ι ⊕ κ)) {f : η → κ} {g : σ → κ}

theorem submatrix_exitTest (b : κ) (r x : ℝ) (hf : ∀ i, f i ≠ b) :
    (D.exitTest b r x).submatrix (inr ∘ f) = D.submatrix (inr ∘ f) := by
  classical
  ext i j : 2
  simp [exitTest, dupWeight, dupIndex, spike_apply, hf]

private theorem elim_inj (h : Injective (Sum.elim f g)) :
    Injective (Sum.elim (inr ∘ f) (Sum.map (@id ι) g)) := by
  obtain ⟨hf, hg, hfg⟩ := Sum.elim_injective.mp h
  refine Sum.elim_injective.mpr ⟨inr_injective.comp hf, injective_id.sumMap hg, ?_⟩
  rintro i (j|j) <;> simp [hfg]

private theorem shift [Fintype η] (h : Injective (Sum.elim f g))
    (b : σ) (r : ℝ) :
    (D + spike (inr (g b)) r).schur (inr ∘ f) (Sum.map id g) =
      D.schur (inr ∘ f) (Sum.map id g) + spike (inr b) r :=
  schur_add_spike D (inr b) r (elim_inj h)

variable [Fintype ι] [Fintype η] [Fintype σ]

theorem schur_exitTest (h : Injective (Sum.elim f g))
    (b : σ) (r x : ℝ) :
    (D.exitTest (g b) r x).schur (inr ∘ f) (Sum.map id g) =
      (D.schur (inr ∘ f) (Sum.map id g)).exitTest b r x := by
  classical
  obtain ⟨_, hg, hfg⟩ := Sum.elim_injective.mp h
  let ret := Sum.map (@id (ι ⊕ Unit)) g
  have er : dupIndex (g b) ∘ ret = Sum.map id g ∘ dupIndex b := by
    ext ((i|i)|i) : 1 <;> rfl
  have ew (s t) : dupWeight (g b) s t ∘ ret = dupWeight b s t := by
    ext ((i|i)|i) : 1 <;> simp [ret, dupWeight, hg.eq_iff]
  unfold exitTest
  rw [shift _ h, schur_weight, schur_submatrix, er, ew,
    show dupIndex (ι := ι) (g b) ∘ (inr ∘ f) = inr ∘ f by rfl,
    ← submatrix_schur, sub_eq_add_neg D, ← spike_neg, shift _ h, spike_neg, ← sub_eq_add_neg]
  · simp [dupWeight, hfg]

end Eliminate

section Scale

theorem weight_spike (b : κ) (r : ℝ) (w : κ → ℝ) :
    (spike b r).weight w = spike b (w b ^ 2 * r) := by
  classical
  ext i j : 2
  by_cases hi : i = b <;> by_cases hj : j = b <;>
    simp [spike_apply, hi, hj, sq, Algebra.smul_def]

private theorem wsSub (D : QHerm κ) (b : κ) (r : ℝ) (w : κ → ℝ) :
    D.weight w - spike b (w b ^ 2 * r) = (D - spike b r).weight w := by
  rw [← weight_spike]; ext : 2; simp [smul_sub]

private theorem wsAdd (D : QHerm κ) (b : κ) (r : ℝ) (w : κ → ℝ) :
    (D + spike b r).weight w = D.weight w + spike b (w b ^ 2 * r) := by
  rw [← weight_spike]; ext : 2; simp [smul_add]

variable [DecidableEq κ]

theorem exitTest_weight (D : QHerm (ι ⊕ κ)) (b : κ) (r x : ℝ)
    (w : κ → ℝ) (hb : 0 < w b) :
    (D.weight (Sum.elim 1 w)).exitTest b (w b ^ 2 * r) x =
      (D.exitTest b r x).weight (Sum.elim 1 (update w b 1)) := by
  unfold exitTest
  rw [wsAdd, Sum.elim_inr, update_self, one_pow, mul_one]
  have hsub := wsSub D (inr b) r (Sum.elim 1 w)
  rw [Sum.elim_inr] at hsub
  rw [hsub, submatrix_weight, weight_weight, weight_weight,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]
  congr 2
  ext ((i|i)|i) : 1 <;> simp [dupIndex, dupWeight]
  · cash only [hb]
  · by_cases hi : i = b
    · simp [hi]; cash only [hb]
    · simp [hi]

end Scale

section PD
variable [Fintype ι] [Fintype κ]

/-- If the test matrix is PD, then so is the matrix from which
the exit parameter has been subtracted. This only uses a principal
restriction of the test, dropping the duplicate spread coordinate. -/
theorem pd_of_exitTest {D : QHerm (ι ⊕ κ)} {b : κ} {r x : ℝ}
    (hr : 0 < r) (h : (D.exitTest b r x).PD) :
    (D - spike (inr b) r).PD := by
  classical
  let f : ι ⊕ κ → (ι ⊕ Unit) ⊕ κ :=
    Sum.elim (inl ∘ inl) (fun i => if i = b then inl (inr ()) else inr i)
  have hne (i) : f i ≠ inr b := by
    cases i with
    | inl => simp [f]
    | inr j => by_cases hj : j = b <;> simp [f, hj]
  have hf : LeftInverse (dupIndex b) f := by
    rintro (i|i)
    · rfl
    · by_cases hi : i = b <;> simp [dupIndex, f, hi]
  have hz : (spike (inr b) 1).submatrix f = 0 := by
    ext : 2; simp [spike_apply, hne]
  have h' := h.submatrix hf.injective
  rw [exitTest, submatrix_add, hz, add_zero, submatrix_weight,
    submatrix_submatrix, hf.id, submatrix_id, weight_pd_iff] at h'
  · exact h'
  rintro (i|i)
  · simp [f, dupWeight]
  · by_cases hi : i = b <;> simp [f, hi, dupWeight, (Real.sqrt_pos.mpr hr).ne']

end PD

section Limits
variable [Fintype ι] [Fintype κ]
variable {α : Type*} {l : Filter α}

theorem continuous_spike (b : κ) : Continuous (spike b) := by
  classical
  simp_rw [funext (spike_eq b), diagonal_single]
  fun_prop

omit [Fintype ι] [Fintype κ] in
theorem tendsto_dupWeight (b : κ) {s t : α → ℝ} {s₀ t₀}
    (hs : Tendsto s l (𝓝 s₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun i => dupWeight (ι := ι) b (s i) (t i)) l (𝓝 (dupWeight b s₀ t₀)) := by
  classical
  rw [tendsto_pi_nhds]
  rintro ((i|i)|i)
  · exact tendsto_const_nhds
  · exact hs
  · by_cases h : i = b
    · simpa [dupWeight, h] using ht
    · simp [dupWeight, h]
      exact tendsto_const_nhds

theorem tendsto_exitTest (b : κ)
    {D : α → QHerm (ι ⊕ κ)} {D₀} {r x : α → ℝ} {r₀ x₀}
    (hD : Tendsto D l (𝓝 D₀)) (hr₀ : 0 < r₀)
    (hr : Tendsto r l (𝓝 r₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => (D i).exitTest b (r i) (x i)) l (𝓝 (D₀.exitTest b r₀ x₀)) := by
  unfold exitTest
  refine Tendsto.add ?_ tendsto_const_nhds
  have hne := (Real.sqrt_pos.mpr hr₀).ne'
  exact (continuous_weight.tendsto _).comp
    ((((continuous_submatrix (dupIndex b)).tendsto _).comp
      (hD.sub (((continuous_spike (inr b)).tendsto _).comp hr))).prodMk_nhds
      (tendsto_dupWeight b (hr.sqrt.inv₀ hne) (hx.sqrt.div hr.sqrt hne)))

end Limits

end OAI.NumberTheory.BSD.QHerm

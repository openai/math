module

public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Right-hand derivatives of lattice expressions

Subtract a specified value; no assumption on the given function at 0.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

def Rate (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  Tendsto (fun t => (f t - a) / t) (𝓝[>] 0) (𝓝 b)

def speed (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  Classical.epsilon (Rate f a)

namespace Rate

variable {f g : ℝ → ℝ} {a b u v : ℝ}

theorem speed_eq (h : Rate f a u) : speed f a = u := by
  have hs : Rate f a (speed f a) := Classical.epsilon_spec ⟨u, h⟩
  exact tendsto_nhds_unique hs h

theorem saved (h : Rate f a u) : Rate f a (speed f a) := by rw [h.speed_eq]; exact h

theorem tendsto (h : Rate f a u) : Tendsto f (𝓝[>] 0) (𝓝 a) := by
  unfold Rate at h
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have j := (h.mul hi).add_const a
  rw [mul_zero, zero_add] at j
  refine j.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [div_mul_cancel₀ _ ht.ne', sub_add_cancel]

theorem congr (h : Rate f a u) (e : f =ᶠ[𝓝[>] 0] g) : Rate g a u := by
  unfold Rate at *
  exact h.congr' (e.mono fun t ht => by simp only [ht])

theorem of_deriv (hd : HasDerivAt f u 0) (ha : f 0 = a) : Rate f a u := by
  subst a
  simpa [Rate, div_eq_inv_mul] using hd.tendsto_slope_zero_right

theorem gt (h : Rate f a u) (j : Rate g b v) (lt : b < a) :
    Rate (fun t => max (f t) (g t)) (max a b) u ∧
    Rate (fun t => min (f t) (g t)) (min a b) v := by
  have he := j.tendsto.eventually_lt h.tendsto lt
  rw [max_eq_left lt.le, min_eq_right lt.le]
  exact ⟨h.congr (he.mono fun t ht => (max_eq_left ht.le).symm),
    j.congr (he.mono fun t ht => (min_eq_right ht.le).symm)⟩

theorem lt (h : Rate f a u) (j : Rate g b v) (lt : a < b) :
    Rate (fun t => max (f t) (g t)) (max a b) v ∧
    Rate (fun t => min (f t) (g t)) (min a b) u := by
  simp only [max_comm (f _) (g _), min_comm (f _) (g _), max_comm a, min_comm a]
  exact j.gt h lt

theorem tie (h : Rate f a u) (j : Rate g b v) (e : a = b) :
    Rate (fun t => max (f t) (g t)) (max a b) (max u v) ∧
    Rate (fun t => min (f t) (g t)) (min a b) (min u v) := by
  subst b
  rw [max_self, min_self]
  have hm {t : ℝ} (ht : 0 < t) : Monotone (fun x => (x - a) / t) :=
    fun _ _ hx => div_le_div_of_nonneg_right (sub_le_sub hx le_rfl) ht.le

  unfold Rate at *
  constructor
  · refine (h.max j).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hm ht).map_max.symm
  · refine (h.min j).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hm ht).map_min.symm

/-- Sorting preserves the pair of (value, derivative)'s up to permutation. -/
theorem sort (h : Rate f a u) (j : Rate g b v) :
    let P := Rate (fun t => max (f t) (g t)) (max a b)
    let Q := Rate (fun t => min (f t) (g t)) (min a b)
    (b ≤ a ∧ P u ∧ Q v) ∨ (a ≤ b ∧ P v ∧ Q u) := by
  rcases lt_trichotomy b a with l|e|l
  · exact .inl ⟨l.le, h.gt j l⟩
  · have T := h.tie j e.symm
    rcases le_total u v with h' | h'
    · rw [max_eq_right h', min_eq_left h'] at T
      exact .inr ⟨e.ge, T⟩
    · rw [max_eq_left h', min_eq_right h'] at T
      exact .inl ⟨e.le, T⟩
  · exact .inr ⟨l.le, h.lt j l⟩

end Rate
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

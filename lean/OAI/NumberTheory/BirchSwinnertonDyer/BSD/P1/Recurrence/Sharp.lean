module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Recurrence.Recurrence


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Recurrence

open Filter MeasureTheory
open scoped Topology NNReal

variable {W : ℝ → ℝ} {Δ I : ℝ}
variable (hl : ∀ t ≥ 1, 1 ≤ W t) (hm : MonotoneOn W (Set.Ici 1))
  (hi : Tendsto (fun u : ℝ => ∫ t in (1:ℝ)..u, 1 / W t) atTop (𝓝 I))
  (hd : 0 < Δ)

include hl

private lemma weight_pos {t : ℝ} (ht : 1 ≤ t) : 0 < W t :=
  zero_lt_one.trans_le (hl t ht)

private lemma int_nonneg {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ ∫ t in a..b, 1 / W t :=
  intervalIntegral.integral_nonneg hab fun _ h =>
    one_div_nonneg.mpr (weight_pos hl (ha.trans h.1)).le

include hm hd

private lemma sharp_aux {s : Finset ℝ} {u : ℝ} (hu : 1 ≤ u)
    (hs : ∀ t ∈ s, 1 ≤ t) (hp : (s : Set ℝ).Pairwise (fun x y => Δ ≤ |x - y|))
    (he : ∀ t ∈ s, t ≤ u) :
    ∑ t ∈ s, 1 / W t ≤ 1 + (∫ t in (1:ℝ)..u, 1 / W t) / Δ := by
  have hbnd {u : ℝ} (hu : 1 ≤ u) : 1 ≤ 1 + (∫ t in (1:ℝ)..u, 1 / W t) / Δ :=
    le_add_of_nonneg_right (div_nonneg (int_nonneg hl le_rfl hu) hd.le)
  induction s using Finset.induction_on_max generalizing u with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_le_one.trans (hbnd hu)
  | insert t s hlt ih =>
    have ht : t ∈ insert t s := Finset.mem_insert_self ..
    have h1 := hs t ht
    have htu := he t ht
    rw [Finset.sum_insert (fun h => lt_irrefl t (hlt _ h))]
    rcases s.eq_empty_or_nonempty with rfl | hn
    · rw [Finset.sum_empty, add_zero]
      exact ((div_le_one (weight_pos hl h1)).mpr (hl _ h1)).trans (hbnd hu)
    have hsub : (s : Set ℝ) ⊆ ↑(insert t s) := Finset.subset_insert ..
    have hs' (x) hx := hs x (hsub hx)
    have he' (x) (hx : x ∈ s) : x ≤ t - Δ := by
      have h : Δ ≤ |t - x| := hp ht (hsub hx) (hlt _ hx).ne'
      rw [abs_of_pos (sub_pos.mpr (hlt _ hx))] at h
      linarith
    have ha : 1 ≤ t - Δ := by
      obtain ⟨x, hx⟩ := hn
      exact (hs' x hx).trans (he' x hx)
    specialize ih ha hs' (hp.mono hsub) he'
    have hanti : AntitoneOn (fun x => 1 / W x) (Set.Ici 1) :=
      fun _ hx _ hy hxy => one_div_le_one_div_of_le (weight_pos hl hx) (hm hx hy hxy)
    have hi' {x y} (hx : 1 ≤ x) (hy : 1 ≤ y) :
        IntervalIntegrable (fun x => 1 / W x) volume x y :=
      (hanti.mono (fun _ h => (le_min hx hy).trans h.1)).intervalIntegrable
    -- Charge this term to its disjoint preceding interval.
    have hterm : 1 / W t ≤ (∫ x in t - Δ..t, 1 / W x) / Δ := by
      rw [le_div_iff₀' hd]
      simpa [smul_eq_mul] using intervalIntegral.integral_mono_on (sub_le_self _ hd.le)
        (f := fun _ => 1 / W t) intervalIntegrable_const (hi' ha h1)
        (fun _ hx => hanti (ha.trans hx.1) h1 hx.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi' le_rfl h1) (hi' h1 hu),
      ← intervalIntegral.integral_add_adjacent_intervals (hi' le_rfl ha) (hi' ha h1),
      add_div, add_div]
    linarith only [ih, hterm, div_nonneg (int_nonneg hl h1 htu) hd.le]

include hi

/-- Separation sum bound when the reciprocal integral converges. -/
theorem sharp {s : Finset ℝ} (hs : ∀ t ∈ s, 1 ≤ t)
    (hp : (s : Set ℝ).Pairwise (fun x y => Δ ≤ |x - y|)) :
    ∑ t ∈ s, 1 / W t ≤ 1 + I / Δ := by
  obtain ⟨m,h⟩ := s.finite_toSet.bddAbove
  apply ge_of_tendsto (tendsto_const_nhds.add (hi.div_const Δ))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop m] with u hu hmu
  exact sharp_aux hl hm hd hu hs hp (fun _ ht => (h ht).trans hmu)

/-- Hence the needed Cauchy bound for *any* amplitudes. -/
theorem sharp_cost (b : ℝ → ℝ) {s : Finset ℝ} (hs : ∀ t ∈ s, 1 ≤ t)
    (hp : (s : Set ℝ).Pairwise (fun x y => Δ ≤ |x - y|)) :
    (∑ t ∈ s, b t)^2 ≤ (1 + I / Δ) * ∑ t ∈ s, W t * b t ^ 2 := by
  have hw (t) ht := weight_pos hl (hs t ht)
  have hh (t) ht := mul_nonneg (hw t ht).le (sq_nonneg (b t))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sharp hl hm hi hd hs hp) (Finset.sum_nonneg hh))
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun t ht => one_div_nonneg.mpr (hw t ht).le)
    hh (fun t ht => ?_)
  rw [one_div, inv_mul_cancel_left₀ (hw t ht).ne']

/-- Counterexample to `positive` if convergence replaces the divergence hypothesis. -/
theorem sharpness :
    let q (x : ℝ) := -x ^ 2
    let z (_ : ℝ) (_ : Unit) := (1 : ℝ)
    let e (_ : ℝ) (_ : Unit) := (0 : ℝ)
    let b (t : ℝ) := 1 / W t
    let X := (0 : ℝ)
    let C := 1 + I / Δ
    Continuous q ∧
    (∀ (a : ℝ) x, q (a • x) = a ^ 2 * q x) ∧
    (∀ g, Recurrent (fun t => z t g)) ∧
    (∀ g, Tendsto (fun t => e t g) atTop (𝓝 0)) ∧
    (∀ t, 1 ≤ t → 1 ≤ W t * b t ∧ W t * b t ≤ 2) ∧
    0 < C ∧
    (∀ s : Finset ℝ, (∀ t ∈ s, 1 ≤ t) →
      (s : Set ℝ).Pairwise (fun x y => Δ ≤ |x - y|) → ∀ g : ℝ → Unit,
      ∃ f : ℝ → ℝ, (∀ t ∈ s, ‖f t - z t (g t)‖ ≤ e t (g t)) ∧
        -C * (1 + ∑ t ∈ s, W t * b t ^ 2) ≤ q (X + ∑ t ∈ s, b t • f t)) ∧
    ¬ closure (Submodule.span ℝ≥0 (Set.range (Function.uncurry z)) : Set ℝ) ⊆ {Y | 0 ≤ q Y} := by
  intro q z e b X C
  have hI : 0 ≤ I := ge_of_tendsto hi <| (eventually_ge_atTop 1).mono
    (fun _ hu => int_nonneg hl le_rfl hu)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨by unfold q; fun_prop, ?_, ?_, fun _ => tendsto_const_nhds, ?_, hC, ?_, ?_⟩
  · intro a x
    simp [q, mul_pow]
  · intro g u ε hε
    refine ⟨1, one_pos, fun a => ⟨a, ⟨le_rfl, by linarith⟩, ?_⟩⟩
    simpa [z]
  · intro t ht
    simp [b, (weight_pos hl ht).ne']
  · intro s hs hp g
    refine ⟨fun _ => 1, by simp [z,e], ?_⟩
    simp only [X, q, smul_eq_mul, mul_one, zero_add, neg_mul, neg_le_neg_iff]
    exact (sharp_cost hl hm hi hd b hs hp).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC.le)
  · intro h
    have : 0 ≤ q 1 := h <| subset_closure <| Submodule.subset_span ⟨(0, ()), rfl⟩
    norm_num [q] at this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Recurrence

module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Translation

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Finset Filter Topology
open scoped BigOperators

variable {k : ℕ}

/-- Squared-distance tolerance for cube exclusion. -/
lemma exclusion [Laws] (fail : ¬Flat k) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : Price ℚ (Finset (Fin k)),
      ¬ (∀ s t, |hop q s t - (symmDiff s t).card| ≤ η) := by
  by_contra! bad
  choose p near using fun n : ℕ => bad (1 / (n + 1)) (by positivity)
  let U := Ultrafilter.of (atTop (α := ℕ))
  have lim (s t) : Tendsto (fun n => hop (p n) s t) U
      (𝓝 ((symmDiff s t).card : ℝ)) := by
    apply Tendsto.mono_left _ (Ultrafilter.of_le _)
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => near n s t)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have bounded (s t) : ∃ c, ∀ᶠ n in U, (p n).d s t ≤ c := by
    refine ⟨(symmDiff s t).card + 2, ?_⟩
    filter_upwards [(lim s t).eventually_le_const (lt_add_one _)] with n h
    unfold hop at h
    nlinarith
  obtain ⟨q, end_⟩ := ultralimit U p bounded
  exact fail (cube q (fun s t => by
    apply (sq_eq_sq₀ (d_nn ..) dist_nonneg).mp
    rw [corner_sq]
    exact tendsto_nhds_unique ((end_ s t).pow 2) (lim s t)))

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Small scatter in squared distance for each translation. -/
def Concentrated (p : Price ℚ G) (e : ℝ) :=
  ∀ a, scatter (fun x => hop p x (x + a)) ≤ e

/-- Sampling subset sums at a common translate, nearly realizing expected squared distances. -/
lemma sample_cube (p : Price ℚ G) (bit : ∀ x : G, x + x = 0)
    {e : ℝ} (h : Concentrated p e) (a : Fin k → G) :
    ∃ q : Price ℚ (Finset (Fin k)), ∀ s t,
      |hop q s t - shift (hop p) (∑ i ∈ symmDiff s t, a i)| ≤
        Fintype.card (Finset (Fin k) × Finset (Fin k)) * e := by
  let f (st : Finset (Fin k) × Finset (Fin k)) (x) :=
    let y := x + ∑ i ∈ st.1, a i
    hop p y (y + ∑ i ∈ symmDiff st.1 st.2, a i)
  have cost st : scatter (f st) ≤ e :=
    le_trans (scatter_shift (fun x => hop p x (x + _)) _).le (h _)
  obtain ⟨x, l⟩ := find_near f cost
  refine ⟨p.pull (fun s => x + ∑ i ∈ s, a i), fun s t => ?_⟩
  have avg : (𝔼 y, f (s, t) y) = shift (hop p) (∑ i ∈ symmDiff s t, a i) :=
    around (fun y => hop p y (y + _)) _
  have id : x + (∑ i ∈ t, a i) = x + (∑ i ∈ s, a i) + ∑ i ∈ symmDiff s t, a i := by
    rw [add_assoc, add_right_inj]
    have as_filter (s : Finset (Fin k)) :
        (∑ i ∈ s, a i) = ∑ i, if i ∈ s then a i else 0 := by
      rw [← sum_filter]
      simp
    rw [as_filter t, as_filter s, as_filter (symmDiff s t), ← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    by_cases u : i ∈ s <;> by_cases v : i ∈ t <;> simp [u, v, bit, mem_symmDiff]
  rw [← avg, hop, Price.d_pull, id]
  exact l (s, t)

/-- Near saturation in subadditivity (with uniform budget on component energies) forces near
saturation on each subsum. -/
lemma near_max [Laws] (p : Price ℚ G) (bit : ∀ x : G, x + x = 0)
    (a : Fin k → G) {w δ : ℝ} (d0 : 0 ≤ δ)
    (edge : ∀ i, shift (hop p) (a i) ≤ w)
    (diag : k * w - δ ≤ shift (hop p) (∑ i, a i)) (s : Finset (Fin k)) :
    |shift (hop p) (∑ i ∈ s, a i) - s.card * w| ≤ δ := by
  have high (t) : shift (hop p) (∑ i ∈ t, a i) ≤ t.card * w := by
    apply ((square_hop p).grid bit a t).trans
    simpa using sum_le_card_nsmul t _ _ (fun i _ => edge i)
  have h := (square_hop p).subadd bit (∑ i ∈ s, a i) (∑ i ∈ sᶜ, a i)
  rw [sum_add_sum_compl] at h
  have c : (k : ℝ) = s.card + sᶜ.card := by exact_mod_cast (by simp : k = s.card + sᶜ.card)
  have cw := congrArg (· * w) c
  exact abs_le.mpr ⟨by linarith [high sᶜ], by linarith [high s]⟩

/-- Energy of any sum of `k` increments is bounded by `ρ * (k * w)` if increments have energy at
most `w` and there's concentration on that scale (`τ * w`). -/
def Gain (k : ℕ) (ρ τ : ℝ) : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (p : Price ℚ G),
    (∀ x : G, x + x = 0) → ∀ (w : ℝ), 0 < w → Concentrated p (τ * w) →
      ∀ (a : Fin k → G), (∀ i, shift (hop p) (a i) ≤ w) →
        shift (hop p) (∑ i, a i) ≤ ρ * (k * w)

lemma gain [Laws] (fail : ¬Flat k) (k0 : 0 < k) :
    ∃ ρ τ : ℝ, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < τ ∧ Gain k ρ τ := by
  obtain ⟨η, pos, gap⟩ := exclusion fail
  obtain ⟨t, t0, t1⟩ := exists_between (lt_min pos (show 0 < (k : ℝ) by positivity))
  let N := Fintype.card (Finset (Fin k) × Finset (Fin k))
  refine ⟨1 - t / 2 / k, t / 2 / N, ⟨?_, ?_⟩, by unfold N; positivity, ?_⟩
  · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [(lt_min_iff.mp t1).2]))
  · exact sub_lt_self _ (by positivity)
  intro H _ _ p bit w w0 conc a edge
  by_contra! diag
  rw [sub_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at diag
  obtain ⟨q, near⟩ := sample_cube p bit conc a
  apply gap (q.scale (Real.sqrt w)⁻¹ (by positivity))
  intro s r
  rw [hop, Price.d_scale, mul_pow, inv_pow, Real.sq_sqrt w0.le]
  apply le_of_mul_le_mul_right _ w0
  rw [show ∀ x, |x| * w = |x * w| by simp [abs_mul, abs_of_pos w0], sub_mul,
    mul_right_comm, inv_mul_cancel₀ w0.ne', one_mul]
  apply (abs_sub_le _ (shift (hop p) (∑ i ∈ symmDiff s r, a i)) _).trans
  apply (add_le_add (near s r) (near_max p bit a (by positivity) edge diag.le _)).trans
  change (N : ℝ) * _ + _ ≤ _
  rw [← mul_assoc, mul_div_cancel₀ _ (by unfold N; positivity)]
  nlinarith [(lt_min_iff.mp t1).1]

end OAI.NumberTheory.HeckeWeil.Flats.Euc

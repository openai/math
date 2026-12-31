module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model.Ink

/-!
# Tariff criterion

Concrete choices of leakage fees and enlargement. Tariffs can omit some
signed clauses if those clauses do not appear above-head-mark in the
corresponding half-plane (more precisely: on head contact the clause
must be strictly above the head there).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model

open MeasureTheory Filter
open scoped Topology

variable {I J W : Type} [Fintype J] [Finite W] [Nonempty W] [Nonempty J]
variable {m : Model I J W} {i : I}

/-- Limiting criterion: nonnegative tariffs with approximately the
target numbers. -/
lemma permits_of_approx {L G : ℝ} (hi : m.h i < 0) (hL : 1 ≤ L)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : Bool → J → ℝ, (∀ s j, 0 ≤ t s j) ∧
      (∑ s, ∑ j, Real.exp (-t s j)) ≤ L + ε ∧ m.leakage i t ≤ G + ε) :
    m.Permits i L G := by
  refine ⟨hL,fun ε hε => ?_⟩
  let S := m.aperture i 0
  obtain ⟨d,hd,hfee⟩ : ∃ d : ℝ, 0 < d ∧ (Λ Plane).real S * d ≤ ε/2 := by
    have c : ContinuousAt (fun d => (Λ Plane).real S * d) 0 := by fun_prop
    exact ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
      (c.continuousWithinAt (ge_mem_nhds (by simpa using half_pos hε)))).exists
  have hs : MeasurableSet S := m.measurableSet_aperture i _
  have hμ : Λ Plane S ≠ ⊤ := (m.aperture_lt (by simpa using hi)).ne
  obtain ⟨t,ht,hbound,hleak⟩ := h (min (d/2) (ε/2)) (by positivity)
  let t' := fun s j => t s j + d
  have ht' s j : 0 < t' s j := add_pos_of_nonneg_of_pos (ht s j) hd
  refine ⟨t',ht',?_,?_⟩
  · rw [← mul_lt_mul_iff_left₀ (Real.exp_pos d)]
    simp only [Finset.sum_mul, ← Real.exp_add, t', show ∀ a, -(a + d) + d = -a from
      fun _ => by ring]
    exact hbound.trans_lt (by
      nlinarith [Real.add_one_le_exp d, min_le_left (d/2) (ε/2)])
  calc
    _ ≤ ∫ q, m.ink i t q + S.indicator (fun _ => d) q ∂Λ Plane := by
      apply integral_mono (m.integrable_ink i t' (fun s j => (ht' s j).le) hi)
        ((m.integrable_ink i t ht hi).add
          ((integrable_indicator_iff hs).mpr (integrableOn_const hμ)))
      intro q
      refine m.ink_le i t' (add_nonneg (m.ink_nonneg i t ht q)
        (Set.indicator_nonneg (fun _ _ => hd.le) q)) ?_
      rintro j ⟨hq,hc,hj⟩
      have hj' : q ∈ m.zone i t j := ⟨hq,hc,fun k hk =>
        (add_le_add_iff_right d).mp (hj k hk)⟩
      rw [Pi.add_apply,Set.indicator_of_mem (show q ∈ S by simpa [S,aperture] using hq)]
      exact add_le_add_left (m.le_ink i t hj') d
    _ = m.leakage i t + (Λ Plane).real S * d := by
      rw [integral_add (m.integrable_ink i t ht hi)
        ((integrable_indicator_iff hs).mpr (integrableOn_const hμ)), integral_indicator hs,
        setIntegral_const]
      rfl
    _ ≤ _ := by linarith [min_le_right (d/2) (ε/2)]

/-- Nonnegative tariffs, with omissions by sign. In particular, if
the aperture has points of only one sign, can omit the other sign. -/
lemma permits_of_signed {L : ℝ} (hi : m.h i < 0) (hL : 1 ≤ L)
    (active : Bool → Finset J)
    (ha : ∀ q, m.g q ≤ m.head i q → ∀ j, m.clause i j q ≤ m.head i q →
      j ∈ active (sign q))
    {t : Bool → J → ℝ} (ht : ∀ s j, 0 ≤ t s j)
    (he : (∑ s, ∑ j ∈ active s, Real.exp (-t s j)) ≤ L) :
    m.Permits i L (m.leakage i t) := by
  classical
  let v (x : ℝ) (s j) := if j ∈ active s then t s j else x
  have htend : Tendsto (fun x => ∑ s, ∑ j, Real.exp (-v x s j)) atTop
      (𝓝 (∑ s, ∑ j ∈ active s, Real.exp (-t s j))) := by
    apply tendsto_finsetSum; intro s _
    rw [show active s = Finset.univ.filter (· ∈ active s) by ext; simp, Finset.sum_filter]
    apply tendsto_finsetSum; intro j _
    by_cases h : j ∈ active s
    · simp only [v, ite_eq_left h]; exact tendsto_const_nhds
    simp only [v, ite_eq_right h]; exact Real.tendsto_exp_neg_atTop_nhds_zero
  refine permits_of_approx hi hL fun ε hε => ?_
  obtain ⟨x,hx,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (htend.eventually (ge_mem_nhds (lt_add_of_le_of_pos he hε)))).exists
  have hv : ∀ s j, 0 ≤ v x s j := fun s j => by dsimp [v]; split; exact ht s j; exact hx
  refine ⟨v x,hv,hb,le_trans ?_ (le_add_of_nonneg_right hε.le)⟩
  refine integral_mono (m.integrable_ink i _ hv hi) (m.integrable_ink i _ ht hi)
    (fun q => m.ink_le i _ (m.ink_nonneg i _ ht q) ?_)
  rintro j ⟨hq,hc,hj⟩
  have eq k (hk : m.clause i k q ≤ m.head i q) :
      rates (v x) k q = rates t k q := ite_eq_left (ha q hq k hk)
  rw [eq j hc]
  exact m.le_ink i t ⟨hq,hc,fun k hk => by rw [← eq j hc, ← eq k (hk.le.trans hq)]; exact hj k hk⟩

lemma permits_of_live (hi : m.h i < 0) {active} (ha : m.Live active)
    {t : Bool → J → ℝ} (ht : ∀ s j, 0 ≤ t s j) :
    m.Permits i (factor (active i) t) (m.leakage i t) :=
  permits_of_signed hi (le_max_left ..) (fun _ => active i)
    (fun _ _ j hj => Classical.byContradiction fun hn => hj.not_gt (ha i j hn _))
    ht (le_max_right ..)

lemma permits_zero (hi : m.h i < 0) {active} (ha : m.Live active) :
    m.Permits i (max 1 (2 * (active i).card)) 0 := by
  let t := fun (_ : Bool) (_ : J) => (0 : ℝ)
  have k : m.ink i t = 0 := by
    funext q
    refine le_antisymm (m.ink_le i t le_rfl fun _ _ => le_rfl)
      (m.ink_nonneg i t (fun _ _ => le_rfl) q)
  have h := permits_of_live hi ha (t := t) (fun _ _ => le_rfl)
  unfold leakage at h
  rw [k] at h
  simpa [factor,t,two_mul] using h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model

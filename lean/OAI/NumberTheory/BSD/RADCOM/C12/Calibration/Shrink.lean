module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Gauges

/-! # Gauge limits on shrinking events -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Gauges
open scoped Quaternion
open Filter Topology

variable {a : ℕ} {I : Type} [Fintype I] {Z : Type*} {s : Z → ℍ}
  {S : FrameSet a I} {g : Gauges S Z}
  {κ : Type*} {H : Filter κ} {J : κ → Set S.Fine} {p : S.Fine}
  (hj : ∀ k, g.Thick (J k)) (shrink : Tendsto J H (𝓝 p).smallSets)
  {n : κ → ℝ} {ρ τ : κ → Setting Z} {z w : ℍ}
  (hz : Tendsto (fun k => n k • (ρ k).val s) H (𝓝 z))

private theorem shrink_aux {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MetricSpace T] {f : X × Y → T} {u : κ → X} {J : κ → Set Y} {x : X} {y : Y}
    (hf : Continuous f) (hu : Tendsto u H (𝓝 x)) (hj : Tendsto J H (𝓝 y).smallSets)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in H, ∀ l ∈ J k, dist (f (u k, l)) (f (x,y)) ≤ ε := by
  have m := hf.continuousAt (x := (x,y)) (Metric.closedBall_mem_nhds _ hε)
  rw [nhds_prod_eq] at m
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp m
  filter_upwards [hu.eventually hU, hj.eventually (eventually_smallSets_subset.mpr hV)]
    with k ku kv l hl
  exact h (show (_,l) ∈ U ×ˢ V from ⟨ku,kv hl⟩)

include shrink hz

lemma near (x : I → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in H, ∀ l ∈ J k,
      ‖S.read ((ρ k).val s) l (n k • x) - S.read z p x‖ ≤ ε := by
  have hc : Continuous (fun u : ℍ × S.Fine => S.read u.1 u.2 x) :=
    S.continuous_read continuous_fst continuous_snd continuous_const
  filter_upwards [shrink_aux hc hz shrink hε] with k hk l hl
  rw [map_smul, ← S.read_smul, ← dist_eq_norm]
  exact hk l hl

omit shrink hz in
private theorem small (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ R * δ < ε := by
  refine ⟨ε / (|R| + 1), by positivity, ?_⟩
  rw [mul_comm, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt (lt_add_one _)) hε

variable {R : ℝ} (hs : g.Score s R (‖·‖))
include hj hs

lemma tendsto_unary (x : I → ℝ) :
    Tendsto (fun k => g.unary (ρ k) (J k) (n k • x)) H (𝓝 ‖S.read z p x‖) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,d⟩ := small R hε
  filter_upwards [near shrink hz x hδ] with k hk
  rw [Real.dist_eq]
  exact (hs.approx _ (hj k) _ _ hδ.le hk).trans_lt d

lemma tendsto_pair (hw : Tendsto (fun k => n k • (τ k).val s) H (𝓝 w))
    (hne : z ≠ 0) (hf : g.FineBound s R) (hg : g.Sound s) (x y : I → ℝ) :
    Tendsto (fun k => g.pair (ρ k) (τ k) (J k ×ˢ J k) (n k • x, n k • y))
      H (𝓝 ‖S.read z p x + S.read w p y‖) := by
  obtain ⟨b,hb⟩ := S.read_surjective hne p (S.read z p x + S.read w p y)
  rw [← hb]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,d⟩ := small R (half_pos hε)
  filter_upwards [near shrink hz (x-b) (half_pos hδ), near shrink hw y (half_pos hδ),
    Metric.tendsto_nhds.mp (tendsto_unary hj shrink hz hs b) _ (half_pos hε)] with k hx hy hk
  refine (dist_triangle _ (g.unary (ρ k) (J k) (n k • b)) _).trans_lt ?_
  refine (add_lt_add ?_ hk).trans_eq (add_halves ε)
  rw [← hg.left (ρ k) (τ k) (hj k) (hj k), Real.dist_eq]
  refine (abs_sub_map_le_sub _ _ _).trans_lt (lt_of_le_of_lt ?_ d)
  rw [Prod.mk_sub_mk, sub_zero, ← smul_sub]
  refine hf.bound _ _ (hj k) (hj k) _ _ hδ.le fun l hl m hm => ?_
  have u := hx l hl
  rw [map_sub (S.read z p), hb, sub_add_cancel_left, sub_neg_eq_add] at u
  rw [← add_add_sub_cancel _ _ (S.read w p y)]
  exact (norm_add_le ..).trans ((add_le_add u (hy m hm)).trans_eq (add_halves δ))

end OAI.NumberTheory.BSD.RADCOM.C12.Gauges

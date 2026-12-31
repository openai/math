module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Route
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermDepth

/-!
# Choosing return windows and integrating fee bounds

Paper 1, for `transfer:successive` and `transfer:finite`.
Duration (already includes scaling in physical depth) lower bound
and depth-controlled germ behavior via a continuous test function.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {s : Sample P G} {m : ℝ}

lemma Sample.Valid.sound (hs : s.Valid m) : s.Sound :=
  ⟨hs.toIsMeasurable, hs.places⟩

/-- Bounded routes escaping to infinity. -/
structure Sample.Visit (r : ℝ → s.Route) : Prop where
  window : ∃ K, IsCompact K ∧ ∀ n, (r n).W = returnWindow n K
  bound : ∃ b, ∀ n q, (r n).depth q ≤ b

namespace Sample

private lemma sandwich {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {g h : X → ℝ} (gc : Continuous g) (hc : Continuous h)
    {S : Set X} (hS : IsCompact S) (hle : ∀ x ∈ S, g x < h x) :
    ∃ F : SimpleFunc X ℝ, ∀ x ∈ S, g x ≤ F x ∧ F x ≤ h x := by
  refine hS.induction_on ⟨0, fun x hx => hx.elim⟩
    (fun _ _ hsub ⟨F, hF⟩ => ⟨F, fun x hx => hF x (hsub hx)⟩) ?_ ?_
  · rintro U V ⟨F, hF⟩ ⟨G, hG⟩
    let W := {x | g x ≤ F x ∧ F x ≤ h x}
    have hm : MeasurableSet W := (measurableSet_le gc.measurable F.measurable).inter
      (measurableSet_le F.measurable hc.measurable)
    refine ⟨SimpleFunc.piecewise W hm F G, fun x hx => ?_⟩
    by_cases hx' : x ∈ W
    · simpa [hx'] using (show _ ∧ _ from hx')
    · simpa [hx'] using hG x (hx.resolve_left fun hu => hx' (hF x hu))
  · intro x hx
    obtain ⟨d, hg, hd⟩ := exists_between (hle x hx)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds
      (inter_mem (gc.continuousAt.eventually (ge_mem_nhds hg))
        (hc.continuousAt.eventually (le_mem_nhds hd))), SimpleFunc.const _ d, fun _ hy => hy⟩

lemma Valid.exists_visit (hs : s.Valid m)
    {f g h : TimeGroup G → ℝ} (fc : Continuous f) (fk : HasCompactSupport f)
    (gc : Continuous g) (hc : Continuous h)
    (hle : ∀ z ∈ tsupport f, f z ≤ g z ∧ g z < h z)
    {a : ℝ} (ha : m * a < ∫ z, f z ∂kappa G) :
    ∃ r : ℝ → s.Route, Visit r ∧ (∀ᶠ n in atTop, a ≤ (r n).duration) ∧
      ∀ γ : ReturnGerm P, ∃ d,
        (∀ᶠ i in γ.filter, (r i.1).depth i.2 = d) ∧
        (0 < d → γ.theta s ∈ tsupport f ∧ g (γ.theta s) ≤ d ∧ d ≤ h (γ.theta s)) := by
  obtain ⟨F, hF⟩ := sandwich gc hc fk (fun z hz => (hle z hz).2)
  let B := SimpleFunc.piecewise _ (isClosed_tsupport f).measurableSet F 0
  let K := (fun z : TimeGroup G => z.1.toAdd) '' tsupport f
  have hK : IsCompact K := IsCompact.image fk continuous_fst
  let r (n : ℝ) : s.Route := ⟨returnWindow n K, B.comp _ (hs.measurable_theta n)⟩
  obtain ⟨b, hb⟩ := B.finite_range.bddAbove
  refine ⟨r, ⟨⟨K, hK, fun _ => rfl⟩, ⟨b, fun n q => hb (Set.mem_range_self (s.theta (n,q)))⟩⟩,
    ?_, ?_⟩
  · have ht := hs.tendsto_integral fc fk hK.bddAbove
      (fun z hz => ⟨z, subset_closure hz, rfl⟩)
    filter_upwards [ht.eventually (le_mem_nhds ((lt_div_iff₀' hs.pos).mpr ha))] with n hn
    exact le_trans hn (integral_mono (hs.integrable_theta fc.measurable
        (fc.bounded_above_of_compact_support fk) n _) (r n).integrable_clock
      (fun q => by
        change f (s.theta (n,q)) ≤ max (B (s.theta (n,q))) 0
        generalize s.theta (n,q) = z
        by_cases hz : z ∈ tsupport f
        · exact ((hle z hz).1.trans (hF z hz).1).trans (by simp [B, hz])
        · rw [image_eq_zero_of_notMem_tsupport hz]
          exact le_max_right ..))
  · intro γ
    obtain ⟨d, hd⟩ : ∃ d, ∀ᶠ i in γ.filter, B (s.theta i) = d := by
      by_contra hn
      obtain ⟨i, hi⟩ := ((eventually_all_finite B.finite_range).mpr
        (fun d _ => not_frequently.mp (mt Ultrafilter.frequently_iff_eventually.mp
          (not_exists.mp hn d)))).exists
      exact hi _ (Set.mem_range_self (s.theta i)) rfl
    refine ⟨d, hd, fun hd' =>
      ((isClosed_tsupport f).inter ((isClosed_le gc continuous_const).inter
        (isClosed_le continuous_const hc))).mem_of_tendsto (γ.tendsto_theta s) ?_⟩
    filter_upwards [hd] with i hi
    by_cases hx : s.theta i ∈ tsupport f
    · simp only [B, SimpleFunc.piecewise_apply, hx, ite_true] at hi
      rw [← hi]
      exact ⟨hx, hF _ hx⟩
    · simp [B, hx] at hi
      exact (hd'.ne hi).elim

variable {r : ℝ → s.Route}

lemma Visit.bdd (hr : Visit r) (hs : s.Valid m) :
    ∃ C, ∀ᶠ n in atTop, (r n).duration ≤ C := by
  obtain ⟨K, hK, hr'⟩ := hr.window
  obtain ⟨b, hb⟩ := hr.bound
  obtain ⟨C, _, hc⟩ := hs.eventually_weight_le hK
  refine ⟨C * max b 0, ?_⟩
  filter_upwards [hc] with n hn
  apply (integral_mono (r n).integrable_clock (integrable_const (max b 0))
    (fun q => max_le_max (hb n q) le_rfl)).trans
  rw [integral_const, Route.weight, hr', smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn (le_max_right ..)

variable [GermRankAPI] [Arith.EvalRank]

lemma Visit.sum_fee (hr : Visit r) (hs : s.Valid m)
    (A : R.Bundle) {ι : Type*} (I : Finset ι) (X Y : ι → ℝ → A.Cut)
    {p : ℝ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h : ∀ γ : ReturnGerm P, γ.Selected s → ∃ d c : ℝ,
      (∀ᶠ i in γ.filter, (r i.1).depth i.2 = d) ∧
      Tendsto (fun i : PIndex P => p i.1) γ.filter (𝓝 c) ∧
      (0 < d → ∑ j ∈ I, gap (γ.bar A d (X j)) (γ.bar A d (Y j)) ≤ d * c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∑ j ∈ I, (r n).fee A (X j n) (Y j n) ≤ (r n).duration * p n + ε := by
  obtain ⟨K, hK, hW⟩ := hr.window
  obtain ⟨b, hb⟩ := hr.bound
  let F j (i : PIndex P) := (r i.1).cost A (X j i.1) (Y j i.1) i.2
  let f i := (∑ j ∈ I, F j i) - (r i.1).clock i.2 * p i.1
  have hi (n j) : Integrable (fun q => F j (n, q)) (r n).weight :=
    (r n).integrable_cost A hs.sound (X j n) (Y j n)
  have hi' n := integrable_finsetSum I (fun j _ => hi n j)
  have hi'' n := (r n).integrable_clock.mul_const (p n)
  refine (hs.integral_upper le_rfl hK (f := f) (B := ∑ _ ∈ I, max b 0 * A.rank)
    (.of_forall fun n => ?_) (.of_forall fun n => ?_) ?_ hε).mono (fun n hn => ?_)
  · rw [← hW]; exact (hi' n).sub (hi'' n)
  · rw [← hW]
    filter_upwards [(ae_ball_iff I.countable_toSet).mpr
      (fun j _ => (r n).ae_loss_nonneg A hs.sound (X j n) (Y j n))] with q hq
    apply (sub_le_self _ (mul_nonneg ((r n).clock_nonneg q) (hp n))).trans
    refine Finset.sum_le_sum fun j hj => ?_
    have hl : 0 ≤ (r n).loss A (X j n) (Y j n) q := hq j hj
    rw [(r n).loss_eq, sub_nonneg] at hl
    apply hl.trans
    exact mul_le_mul (max_le_max (hb n q) le_rfl)
      ((sub_le_self _ ((Sb.rk_bot _).symm.trans_le (rk_mono bot_le))).trans
        ((rk_mono le_top).trans_eq (Sb.rk_top _)))
      (gap_nonneg ..) (le_max_right ..)
  · intro γ _ hγ _ δ hδ
    obtain ⟨d, c, hd, hc, hle⟩ := h γ hγ
    have ht j : Tendsto (F j) γ.filter
        (𝓝 (gap (γ.bar A d (X j)) (γ.bar A d (Y j)))) := by
      apply ((γ.depthValid A d).tendsto_gap _ _).congr'
      filter_upwards [hd] with i hi
      rw [← hi]; rfl
    have hk : Tendsto (fun i : PIndex P => (r i.1).clock i.2) γ.filter (𝓝 (max d 0)) :=
      tendsto_const_nhds.congr' (hd.mono fun i hi => by simp only [Route.clock, hi])
    refine ((tendsto_finsetSum I fun j _ => ht j).sub (hk.mul hc)).eventually
      (ge_mem_nhds (lt_of_le_of_lt ?_ hδ))
    rw [sub_nonpos]
    rcases le_or_gt d 0 with hd'|hd'
    · have := γ.subsingleton_cut A hd'
      rw [max_eq_right hd', zero_mul]
      exact (Finset.sum_eq_zero fun _ _ => gap_eq_zero.mpr (Subsingleton.elim ..).le).le
    · rw [max_eq_left hd'.le]; exact hle hd'
  · unfold f at hn
    rw [← hW, integral_sub (hi' n) (hi'' n), integral_finsetSum _ (fun j _ => hi n j),
      integral_mul_const] at hn
    exact sub_le_iff_le_add'.mp hn

lemma Visit.fee (hr : Visit r) (hs : s.Valid m)
    (A : R.Bundle) (X Y : ℝ → A.Cut) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ γ : ReturnGerm P, γ.Selected s → ∃ d,
      (∀ᶠ i in γ.filter, (r i.1).depth i.2 = d) ∧
      (0 < d → gap (γ.bar A d X) (γ.bar A d Y) ≤ d * p))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (r n).fee A (X n) (Y n) ≤ (r n).duration * p + ε := by
  refine (hr.sum_fee hs A {()} (fun _ => X) (fun _ => Y) (fun _ => hp) ?_ hε).mono
    fun _ ht => by simpa using ht
  intro γ hγ
  obtain ⟨d, hd, hl⟩ := h γ hγ
  exact ⟨d, p, hd, tendsto_const_nhds, by simpa using hl⟩

end Sample
end OAI.NumberTheory.Langlands.ArithmeticIntersections

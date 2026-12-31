module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
public import OAI.NumberTheory.Langlands.ProfileFiber

/-!
# Orbit fiber mass of unramified masks
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

open TimeGroup _root_.MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction (TimeGroup G) X]
    [ContinuousSMul (TimeGroup G) X] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {r p : ℝ} (B : Box r) {s : Set G} (hs : MeasurableSet s) {x : X}

theorem fiber_bar (hper : HasPeriod (stab G x) p) (hlen : B.band.len ≤ p)
    (hi : ∀ z : TimeGroup G, z • x = x → z.1 = 1 → ∀ k, k ∈ s ↔ k * z.2 ∈ s)
    {a : TimeGroup G} (ha : a.1.toAdd ∈ B.band.region) :
    (B.bar hs).fiber x (a • x) = p * (B.bar hs) a := by
  have hp := B.band.len_pos.trans_le hlen
  let U := tau (stab G x) ⁻¹' {0}
  have m : MeasurableSet U := (measurableSet_singleton _).preimage (continuous_tau _).measurable
  rw [Profile.fiber_smul]
  have H (d : stab G x) :
      (B.bar hs) (a*d) = U.indicator (fun _ => (B.bar hs) a) d := by
    by_cases hd : d ∈ U
    · rw [Set.indicator_of_mem hd]
      have hd' : d.val.1 = 1 := hd
      have hi' := hi d d.property hd' a.2
      by_cases hk : a.2 ∈ s
      · rw [bar_mem, bar_mem B hs ⟨ha,hk⟩]
        exact ⟨by simpa only [Prod.fst_mul, hd', mul_one] using ha, hi'.mp hk⟩
      · rw [bar_notMem, bar_notMem]
        · exact fun h => hk h.2
        · exact fun h => hk (hi'.mpr h.2)
    · rw [Set.indicator_of_notMem hd]
      apply bar_notMem
      rintro ⟨⟨hl,hu⟩,_⟩
      have h := grid_dist hp (hper.mem_grid d) hd
      change _ < a.1.toAdd + tau _ d at hl
      change a.1.toAdd + tau _ d ≤ _ at hu
      unfold FBand.len at hlen
      exact (not_lt.mpr h) (abs_lt.mpr ⟨by linarith only [hl, ha.2, hlen],
        by linarith only [hu, ha.1, hlen]⟩)
  have hm : beta _ U = ENNReal.ofReal p :=
    hper.beta_time_singleton hp (by simpa using hper.mem_grid 1)
  simp_rw [H]
  rw [integral_indicator m, setIntegral_const, smul_eq_mul, measureReal_def,
    hm, ENNReal.toReal_ofReal hp.le]

theorem fiber_bar_min (hper : HasPeriod (stab G x) p) (hlen : B.band.len ≤ p)
    (hi : ∀ z : TimeGroup G, z • x = x → z.1 = 1 → ∀ k, k ∈ s ↔ k * z.2 ∈ s) :
    (B.bar hs).fiber x ⊓ (B.bar hs.compl).fiber x = 0 := by
  ext y
  change min _ _ = 0
  rcases ((B.bar hs).fiber_nonneg x y).eq_or_lt with h | h
  · rw [← h, min_eq_left]
    exact Profile.fiber_nonneg ..
  obtain ⟨a,ha,rfl⟩ := (B.bar hs).fiber_support x h.ne'
  have hpa := (B.bar hs).nonneg a
  obtain ⟨ha,hk⟩ := (B.bar_pos_iff hs).mp (lt_of_le_of_ne hpa (Ne.symm ha))
  rw [B.fiber_bar hs.compl hper hlen (fun z hz h1 k => not_congr (hi z hz h1 k)) ha,
    bar_notMem B hs.compl (fun e => e.2 hk), mul_zero, min_eq_right h.le]

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem bar_add_compl :
    B.bar hs + B.bar hs.compl = B.profile := by
  ext z
  change B.bar hs z + _ = B.bar MeasurableSet.univ z
  by_cases h : z.1.toAdd ∈ B.band.region
  · rw [bar_mem B MeasurableSet.univ ⟨h,trivial⟩]
    by_cases hz : z.2 ∈ s
    · rw [bar_mem B hs ⟨h,hz⟩, bar_notMem B hs.compl (fun e => e.2 hz), add_zero]
    · rw [bar_notMem B hs (fun e => hz e.2), bar_mem B hs.compl ⟨h,hz⟩, zero_add]
  · rw [bar_notMem B hs (fun e => h e.1), bar_notMem B hs.compl (fun e => h e.1),
      bar_notMem B MeasurableSet.univ (fun e => h e.1), add_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

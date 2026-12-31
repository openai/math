module

public import OAI.Geometry.Langlands.EF.GeoAPI
import OAI.Geometry.Langlands.EF.Chart

/-!
# Frames force flats

Realize a frame in CAT(0), extend to the convex hull, blow up.
-/

@[expose] public section

noncomputable section

open Filter Topology

/-! ## Elementary axis distances and sums -/

namespace OAI.Geometry.Langlands.EF.Axis

variable {k : ℕ}

theorem dist_opp (a : Axis k) : dist (axisVec a) (axisVec (axisOpp a)) = 2 := by
  rw [axisVec_axisOpp, dist_eq_norm_sub, sub_neg_eq_add, ← two_smul ℝ,
    norm_smul, norm_axisVec]
  norm_num

theorem sq_dist {a b : Axis k} (h : a.1 ≠ b.1) :
    dist (axisVec a) (axisVec b) ^ 2 = 2 := by
  have hi : inner ℝ (axisVec a) (axisVec b) = 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases ha : i = a.1
    · rw [ha, axisVec_apply b, ite_eq_right h, inner_zero_right]
    · rw [axisVec_apply a, ite_eq_right ha, inner_zero_left]
  rw [dist_eq_norm_sub, norm_sub_sq_real, hi, norm_axisVec, norm_axisVec]
  norm_num

theorem eq_or_opp {a b : Axis k} (h : a.1 = b.1) : b = a ∨ b = axisOpp a := by
  rcases a with ⟨i, u⟩
  rcases b with ⟨j, v⟩
  change i = j at h
  subst j
  cases u <;> cases v <;> first | exact .inl rfl | exact .inr rfl

theorem expansion (x : Flat k) :
    (∑ i, x i • axisVec (i, false)) = x := by
  ext i
  simp [axisVec_apply]

end OAI.Geometry.Langlands.EF.Axis

/-! ## From a frame to the full flat -/

namespace OAI.Geometry.Langlands.EF

open NumberTheory.Langlands

variable {k : ℕ}

private theorem absorb [NeZero k] {s : Set (Flat k)}
    (hc : ∀ {a b}, a ∈ s → b ∈ s → ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → Chart.mix a b u ∈ s)
    (ha : ∀ i, axisVec i ∈ s) (x : Flat k) :
    ∀ᶠ t : ℝ in 𝓝 0, t • x ∈ s := by
  have axis (i) (r : ℝ) (hr : -1 ≤ r) (hr' : r ≤ 1) : r • axisVec i ∈ s := by
    convert hc (ha (axisOpp i)) (ha i) (u := (1+r)/2) (by linarith) (by linarith) using 1
    rw [axisVec_axisOpp, Chart.mix, smul_neg, ← neg_smul, ← add_smul]
    congr 1
    ring
  let p (y : Flat k) := ∀ᶠ t : ℝ in 𝓝 0, t • y ∈ s
  have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
  suffices p (∑ i, x i • axisVec (i, false)) by rwa [Axis.expansion] at this
  apply Finset.sum_induction
  · intro y z hy hz
    have h : Tendsto (fun t : ℝ => 2*t) (𝓝 0) (𝓝 0) := by
      simpa using ht.const_mul 2
    filter_upwards [h.eventually hy, h.eventually hz] with t hy hz
    convert hc hy hz (u := 1/2) (by norm_num) (by norm_num) using 1
    rw [Chart.mix, smul_add, smul_smul, smul_smul]
    ring_nf

  · exact Eventually.of_forall fun _ => by
      simpa using axis (0, false) 0 (by norm_num) (by norm_num)
  · intro i _
    have h : Tendsto (fun t : ℝ => t*x i) (𝓝 0) (𝓝 0) := by
      simpa using ht.mul_const (x i)
    filter_upwards [h.eventually (Icc_mem_nhds (show (-1:ℝ)<0 by norm_num) zero_lt_one)]
      with t ht
    rw [smul_smul]
    exact axis _ _ ht.1 ht.2

variable {W : World} {X : Type} [MetricSpace X] [CAT0 X]

private theorem has_of_unit [NeZero k] (hX : W.Has (dist (α := X)))
    (x : Axis k → X)
    (ho : ∀ a, dist (x a) (x (axisOpp a)) = 2)
    (hc : ∀ a b, a.1 ≠ b.1 → dist (x a) (x b)^2 ≤ 2) :
    W.Has (dist (α := Flat k)) := by
  have good : Chart.Good (Set.range fun a => (axisVec a, x a)) := by
    constructor
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      dsimp only
      by_cases he : a.1 = b.1
      · rcases Axis.eq_or_opp he with rfl|rfl
        · simp
        rw [ho, Axis.dist_opp]
      rw [Axis.sq_dist he]
      exact hc a b he
    · rintro _ ⟨a, rfl⟩
      refine ⟨x (axisOpp a), ⟨axisOpp a, ?_⟩, ?_⟩
      · simp only [axisVec_axisOpp]
      · dsimp only
        rw [ho, ← axisVec_axisOpp, Axis.dist_opp]
  obtain ⟨m, hsub, hm, hconv⟩ := good.enlarge

  let : Nonempty X := ⟨x (0, false)⟩
  let f (v : Flat k) := Classical.epsilon fun y => (v, y) ∈ m
  have ha (v : Flat k) : ∀ᶠ t : ℝ in 𝓝[>] 0, (t • v, f (t • v)) ∈ m := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (absorb hconv (fun i => ⟨_, hsub ⟨i, rfl⟩, rfl⟩) v)] with t ht
    obtain ⟨⟨z, y⟩, hy, hz⟩ := ht
    dsimp only at hz
    subst z
    exact Classical.epsilon_spec (show ∃ y, (t • v, y) ∈ m from ⟨y, hy⟩)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  let d (t : ℝ) (v w : Flat k) := t⁻¹ * dist (f (t • v)) (f (t • w))
  have htend : Tendsto d (𝓝[>] 0) (𝓝 dist) := by
    refine tendsto_pi_nhds.mpr fun v => tendsto_pi_nhds.mpr fun w =>
      tendsto_const_nhds.congr' ?_
    filter_upwards [ha v, ha w, ht] with t hv hw h
    dsimp only [d]
    rw [hm.eq hv hw]
    dsimp only
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos h, inv_mul_cancel_left₀ h.ne']
  apply (W.closed _).mem_of_tendsto htend
  filter_upwards [ht] with t h
  exact W.smul (W.pull hX fun v => f (t • v)) (inv_nonneg.mpr h.le)

theorem frameAPI : FrameAPI where
  no_frame := by
    intro W k hr V d hd x r hr' ho hc
    obtain ⟨X, _, _, hX, f, he⟩ := W.realize (W.smul (W.pull hd x) (inv_nonneg.mpr hr'.le))
    apply hr
    refine has_of_unit hX f ?_ ?_
    · intro a
      rw [← he, ho, mul_comm 2, inv_mul_cancel_left₀ hr'.ne']
    · intro a b h
      rw [← he, mul_pow, inv_pow, inv_mul_le_iff₀ (pow_pos hr' 2), mul_comm _ 2]
      exact hc a b h

end OAI.Geometry.Langlands.EF

/-! ## Compactness: also exclude approximate frames -/

namespace OAI.Geometry.Langlands.EF

open Set

variable {W : World} {k : ℕ}

private abbrev Distances (k : ℕ) := Axis k → Axis k → ℝ

private def tests (W : World) (k : ℕ) : Set (ℝ × Distances k) :=
  {z | W.Has z.2 ∧ z.1 ∈ Icc 0 1 ∧
    (∀ a, |z.2 a (axisOpp a) - 2| ≤ z.1) ∧
    (∀ a b, a.1 ≠ b.1 → z.2 a b ^ 2 ≤ 2 + z.1)}

private theorem closed_tests : IsClosed (tests W k) := by
  have hc (a b : Axis k) : Continuous (fun z : ℝ × Distances k => z.2 a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_snd)
  unfold tests
  simp only [ofPred_and, ofPred_forall]
  apply IsClosed.inter ((W.closed _).preimage continuous_snd)
  apply IsClosed.inter (isClosed_Icc.preimage continuous_fst)
  apply IsClosed.inter
  · exact isClosed_iInter fun a =>
      isClosed_le ((hc a _).sub continuous_const).abs continuous_fst
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le ((hc a b).pow 2) (continuous_const.add continuous_fst)

private theorem compact_tests : IsCompact (tests W k) := by
  have h : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : Distances k) (fun _ _ => 3)) :=
    isCompact_Icc.prod isCompact_Icc
  refine h.of_isClosed_subset closed_tests ?_
  rintro z ⟨hd, hr, ho, hc⟩
  refine ⟨hr, hd.nonneg, ?_⟩
  intro a b
  change z.2 a b ≤ 3
  by_cases he : a.1 = b.1
  · rcases Axis.eq_or_opp he with rfl|rfl
    · rw [hd.self]; norm_num
    linarith only [(abs_le.mp (ho a)).2, hr.2]
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [hc a b he, hr.2]

private theorem separates (hr : W.RankLE k) :
    ∃ ε ∈ Ioc 0 1, ε ∉ Prod.fst '' tests W (k+1) := by
  have h : (0:ℝ) ∈ (Prod.fst '' tests W (k+1))ᶜ := by
    rintro ⟨z, ⟨hd, -, ho, hc⟩, hz⟩
    rw [hz] at ho hc
    simp only [abs_nonpos_iff, sub_eq_zero] at ho
    simp only [add_zero] at hc
    let := frameAPI
    exact hr.no_frame hd id zero_lt_one (by rwa [mul_one]) (by rwa [one_pow, mul_one])
  have m := (compact_tests.image continuous_fst).isClosed.isOpen_compl.mem_nhds h
  obtain ⟨ε, hε, h'⟩ := Filter.nonempty_of_mem
    (inter_mem (Ioc_mem_nhdsGT zero_lt_one) (mem_nhdsWithin_of_mem_nhds m))
  exact ⟨ε, hε, h'⟩

theorem World.RankLE.separation (hr : W.RankLE k) :
    ∃ ε ∈ Ioc 0 1, ∀ {V} {d : V → V → ℝ}, W.Has d →
      ∀ x : Axis (k+1) → V,
        (∀ a, |d (x a) (x (axisOpp a)) - 2| ≤ ε) →
        (∀ a b, a.1 ≠ b.1 → d (x a) (x b) ^ 2 ≤ 2 + ε) → False := by
  obtain ⟨ε, hε, h⟩ := separates hr
  refine ⟨ε, hε, ?_⟩
  intro V d hd x ho hc
  exact h ⟨(ε, _), ⟨W.pull hd x, ⟨hε.1.le, hε.2⟩, ho, hc⟩, rfl⟩

end OAI.Geometry.Langlands.EF

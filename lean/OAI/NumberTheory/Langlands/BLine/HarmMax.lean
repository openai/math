module

public import OAI.NumberTheory.Langlands.BLine.HarmBasic
public import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-! # Strong maximum principle -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

variable [IsUltrametricDist K]
variable {x : BLine K} {f g : K → ℝ}

/-- Local expansion, one pole per active direction. -/
theorem HarmAt.reduced (hf : HarmAt x f) :
    ∃ (s : Finset K) (m : K → ℝ) (c : ℝ),
      (∀ a ∈ s, 0 < x a) ∧
      (∀ᶠ z in x.cn, f z = c + ∑ a ∈ s, m a * Real.log (dist z a)) ∧
      (∀ a ∈ s, x a = x.rad) ∧
      (∀ a ∈ s, m a ≠ 0) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → dist a b = x.rad) := by
  classical
  obtain ⟨s, ⟨m, c, hp, he⟩, hmin⟩ := wellFounded_lt.has_min
    {s : Finset K | ∃ (m : K → ℝ) (c : ℝ), (∀ a ∈ s, 0 < x a) ∧
      (∀ᶠ z in x.cn, f z = c + ∑ a ∈ s, m a * Real.log (dist z a))} hf
  have hne (a) (ha : a ∈ s) (v : ℝ) :
      ¬ ∀ᶠ z in x.cn, m a * Real.log (dist z a) = v := by
    intro hv
    apply hmin (s.erase a) _ (Finset.erase_ssubset ha)
    refine ⟨m, c + v, fun b hb => hp b (Finset.mem_of_mem_erase hb), ?_⟩
    filter_upwards [he, hv] with z he hv
    rw [he, ← Finset.add_sum_erase _ _ ha, hv, add_assoc]
  have hr (a) (ha : a ∈ s) : x a = x.rad := by
    have e : x = gauss a (x a) := by
      by_contra h
      apply hne a ha (m a * Real.log (x a))
      filter_upwards [(tendsto_pt_cn x).eventually (eventually_eval_eq h)] with z hz
      rw [pt_apply] at hz
      rw [hz]
    exact (congrArg rad e |>.trans (rad_gauss a (x.nonneg a))).symm
  refine ⟨s, m, c, hp, he, hr, fun a ha h => hne a ha 0 (by simp [h]), ?_⟩
  intro a ha b hb hab
  refine le_antisymm ((x.dist_le _ _).trans (max_le (hr a ha).le (hr b hb).le)) ?_
  by_contra! h
  apply hmin (s.erase a) _ (Finset.erase_ssubset ha)
  have hb' := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  refine ⟨fun i => (if i = b then m a else 0) + m i, c,
    fun i hi => hp i (Finset.mem_of_mem_erase hi), ?_⟩
  filter_upwards [he, tendsto_iff.mp (tendsto_pt_cn x) a
    (lt_mem_nhds (h.trans_le (x.rad_le a)))] with z he hz
  have hz' : dist z b = dist z a := eval_of_dist_lt (x := pt z) hz
  rw [he, ← Finset.add_sum_erase _ _ ha]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hb',
    hz']

theorem HarmAt.constant_pt {a : K} (hf : HarmAt (pt a) f) :
    ∀ᶠ z in 𝓝 a, f z = f a := by
  obtain ⟨s, m, c, hp, he, hr, -⟩ := hf.reduced
  have hs : s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact (show (pt a).rad ≤ 0 by simpa using (pt a).rad_le a).not_gt
      ((hp b hb).trans_eq (hr b hb))
  simp only [hs, Finset.sum_empty, add_zero, cn_pt] at he
  exact he.mono fun z hz => hz.trans he.self_of_nhds.symm

variable [IsAlgClosed K]

theorem HarmAt.strong_max (hf : HarmAt x f) (h : IsLocalMax (extend f) x) :
    ∀ᶠ y in 𝓝 x, extend f y = extend f x := by
  obtain ⟨s, m, c, hp, he, hr, hm, hd⟩ := hf.reduced
  have he := eventually_extend_repr hp he
  rcases s.eq_empty_or_nonempty with rfl|hs
  · filter_upwards [he] with y hy
    rw [hy, he.self_of_nhds]
    simp
  exfalso
  have hmax : ∀ᶠ y : BLine K in 𝓝 x,
      ∑ a ∈ s, m a * Real.log (y a) ≤ ∑ a ∈ s, m a * Real.log (x a) := by
    filter_upwards [he, h] with y hy hm
    rw [hy, he.self_of_nhds] at hm
    exact le_of_add_le_add_left hm
  have hpos (a) (ha : a ∈ s) : 0 < m a := by
    refine (hm a ha).symm.lt_or_gt.resolve_right fun hneg => ?_
    have ht : Tendsto (gauss a) (𝓝[<] x.rad) (𝓝 x) := by
      conv_rhs => rw [eq_gauss le_rfl (hr a ha).le]
      exact (continuous_gauss a).continuousAt.continuousWithinAt
    have hr0 := (hp a ha).trans_eq (hr a ha)
    obtain ⟨r, hle, hr', hr0⟩ := ((ht.eventually hmax).and ((eventually_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hr0)))).exists
    apply hle.not_gt
    have hlt : m a * Real.log (x a) < m a * Real.log (gauss a r a) := by
      rw [gauss_self _ hr0.le, hr a ha]
      exact mul_lt_mul_of_neg_left (Real.log_lt_log hr0 hr') hneg
    apply Finset.sum_lt_sum _ ⟨a, ha, hlt⟩
    intro b hb
    by_cases h : a = b
    · subst b
      exact hlt.le
    · rw [gauss_apply, hd a ha b hb h, max_eq_left (le_of_lt hr'), hr b hb]
  have ht : Tendsto x.expand (𝓝[>] x.rad) (𝓝 x) := by
    simpa [ContinuousWithinAt, expand_left] using
      x.continuous_expand.continuousAt.continuousWithinAt
        (x := x.rad) (s := Ioi x.rad)
  obtain ⟨r, hle, hr'⟩ := ((ht.eventually hmax).and eventually_mem_nhdsWithin).exists
  apply hle.not_gt
  exact Finset.sum_lt_sum_of_nonempty hs fun a ha =>
    mul_lt_mul_of_pos_left (Real.log_lt_log (hp a ha)
      ((hr a ha).trans_lt (lt_of_lt_of_le hr' (le_max_right _ _)))) (hpos a ha)

/-- If locally maxima propagate to a neighborhood, then a maximum is reached on
the boundary of a compact set. -/
theorem max_principle {X : Type*} [TopologicalSpace X] [T2Space X]
    {C B : Set X} (hc : IsCompact C)
    (hi : C \ B ⊆ interior C)
    (hn : ∀ S : Set X, IsClopen S → S ⊆ C \ B → ¬ S.Nonempty)
    {u : X → ℝ}
    (hu : ∀ x ∈ C, UpperSemicontinuousAt u x)
    (hm : ∀ x ∈ C \ B, IsLocalMax u x → ∀ᶠ y in 𝓝 x, u y = u x)
    {r : ℝ} (hb : ∀ x ∈ B, u x ≤ r) :
    ∀ x ∈ C, u x ≤ r := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨_, hx⟩ hc
    (fun x hx => (hu x hx).upperSemicontinuousWithinAt C)
  apply (hmax hx).trans
  by_contra! h
  let S := {z ∈ C | u y ≤ u z}
  have hs : S ⊆ C \ B := fun z hz => ⟨hz.1, fun he => h.not_ge (hz.2.trans (hb z he))⟩
  apply hn S _ hs ⟨y, hy, le_rfl⟩
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    by_cases hz' : z ∈ C
    · filter_upwards [hu z hz' _ (lt_of_not_ge fun e => hz ⟨hz', e⟩)]
        with w hw using fun e => (show u w < u y from hw).not_ge e.2
    · filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hz'] with w hw using fun e => hw e.1
  · rw [isOpen_iff_mem_nhds]
    intro z hz
    have he := mem_interior_iff_mem_nhds.mp (hi (hs hz))
    have hl : IsLocalMax u z := by
      filter_upwards [he] with w hw using (hmax hw).trans hz.2
    filter_upwards [he, hm z (hs hz) hl] with w hw hw' using ⟨hw, hz.2.trans_eq hw'.symm⟩

omit [IsAlgClosed K] in
theorem Box.max_principle (b : Box K) {u : BLine K → ℝ}
    (hu : ∀ x ∈ b.set, UpperSemicontinuousAt u x)
    (hm : ∀ x ∈ interior b.set, IsLocalMax u x → ∀ᶠ y in 𝓝 x, u y = u x)
    {r : ℝ} (hb : ∀ x ∈ b.bd, u x ≤ r) :
    ∀ x ∈ b.set, u x ≤ r := by
  rw [b.interior_set] at hm
  refine BLine.max_principle b.isCompact b.interior_set.symm.subset ?_ hu hm hb
  rintro S hS hs ⟨x, hx⟩
  have hsub := b.isConnected.isPreconnected.subset_isClopen hS ⟨x, (hs hx).1, hx⟩
  exact (hs (hsub b.outer_mem)).2 (b.mem_bd.mpr (Or.inl rfl))

variable {b : Box K}

theorem HarmOn.box_max (hf : HarmOn b.set f) {r : ℝ}
    (hb : ∀ x ∈ b.bd, extend f x ≤ r) :
    ∀ x ∈ b.set, extend f x ≤ r :=
  b.max_principle (fun x hx => (hf x hx).continuousAt.upperSemicontinuousAt)
    (fun x hx => (hf x (interior_subset hx)).strong_max) hb

theorem HarmOn.box_le (hf : HarmOn b.set f) (hg : HarmOn b.set g)
    (hb : ∀ x ∈ b.bd, extend f x ≤ extend g x) :
    ∀ x ∈ b.set, extend f x ≤ extend g x := by
  intro x hx
  rw [← sub_nonpos, ← (hf x hx).extend_sub (hg x hx)]
  apply (hf.sub hg).box_max _ x hx
  intro y hy
  rw [(hf y (b.bd_subset hy)).extend_sub (hg y (b.bd_subset hy)), sub_nonpos]
  exact hb y hy

theorem HarmOn.box_eq (hf : HarmOn b.set f) (hg : HarmOn b.set g)
    (hb : ∀ x ∈ b.bd, extend f x = extend g x) :
    ∀ x ∈ b.set, extend f x = extend g x :=
  fun x hx => le_antisymm
    (hf.box_le hg (fun y hy => (hb y hy).le) x hx)
    (hg.box_le hf (fun y hy => (hb y hy).ge) x hx)

end OAI.NumberTheory.Langlands.BLine

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Money

/-!
# Envelopes for a spray

At continuous seam, the smallest required eroded profile exists
(lower semicontinuous). One may enlarge the input to its upper semicontinuous
envelope without changing this output (use the inequality at each output
point separately, by limiting on input pairs having this fixed output).
Same after transporting profiles when the seam is on a Lie level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

open TimeGroup Set Function
open scoped Pointwise

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K]

/-- Minimal erosion. -/
structure Emerges (F U E : Profile K) : Prop where
  cover : Cover F U E
  least (x : TimeGroup K) (c : ℝ) : 0 ≤ c →
    (∀ a z, a * z = x → 0 < F a → 0 < U z → F a + U z / scale a ≤ c) →
    E x ≤ c

omit [IsTopologicalGroup K] [BorelSpace K] in
lemma Emerges.exists_pair {F U E : Profile K} (h : Emerges F U E)
    {x : TimeGroup K} (hp : 0 < E x) :
    ∃ a z, a * z = x ∧ 0 < F a ∧ 0 < U z := by
  by_contra! hn
  exact hp.not_ge (h.least x 0 le_rfl (fun a z e ha hz ↦ ((hn _ _ e ha).not_gt hz).elim))

lemma emerges_lsc {F : Profile K} (hf : Continuous F) (U : Profile K) :
    ∃ E, Emerges F U E ∧ LowerSemicontinuous E := by
  let S (x : TimeGroup K) := insert 0 {w | ∃ a z, a * z = x ∧ 0 < F a ∧
    0 < U z ∧ w = F a + U z / scale a}
  let E (x : TimeGroup K) := sSup (S x)
  have ns (x) : (S x).Nonempty := ⟨0,Or.inl rfl⟩
  obtain ⟨B,hB⟩ := U.bdd
  let q a := F a + B / scale a
  have cq : Continuous q := hf.add (continuous_const.div continuous_scale scale_ne_zero)
  obtain ⟨C,hC⟩ := (F.hasCompactSupport.image cq).bddAbove
  have bd x : max C 0 ∈ upperBounds (S x) := by
    rintro _ (rfl | ⟨a,z,rfl,ha,hz,rfl⟩)
    · exact le_max_right _ _
    calc
      _ ≤ q a := add_le_add le_rfl (div_le_div_of_nonneg_right
        ((le_abs_self _).trans (hB z)) (scale_pos _).le)
      _ ≤ C := hC ⟨a,subset_tsupport _ ha.ne',rfl⟩
      _ ≤ _ := le_max_left ..
  have nn x : 0 ≤ E x := le_csSup ⟨_,bd x⟩ (Or.inl rfl)
  have cov : Cover F U E := fun a z ha hz ↦
    le_csSup ⟨_,bd _⟩ (Or.inr ⟨a,z,rfl,ha,hz,rfl⟩)
  have cl : LowerSemicontinuous E := by
    intro x w hw
    obtain ⟨_, (rfl | ⟨a,z,rfl,ha,hz,rfl⟩), h⟩ := exists_lt_of_lt_csSup (ns x) hw
    · exact Filter.Eventually.of_forall (fun y ↦ h.trans_le (nn y))
    have hq : Continuous (fun a ↦ F a + U z / scale a) :=
      hf.add (continuous_const.div continuous_scale scale_ne_zero)
    have ht : Filter.Tendsto (fun y ↦ y / z) (nhds (a*z)) (nhds a) := by
      simpa using (continuous_id'.div_const z).tendsto (a*z)
    filter_upwards [(hf.continuousAt.tendsto.comp ht).eventually (lt_mem_nhds ha),
      (hq.continuousAt.tendsto.comp ht).eventually (lt_mem_nhds h)] with y hay hy
    simpa using hy.trans_le (cov (y/z) z hay hz)
  have cs : HasCompactSupport E := by
    refine .of_support_subset_isCompact (F.hasCompactSupport.mul U.hasCompactSupport) ?_
    intro x hx
    obtain ⟨_,hmem,hpos⟩ := exists_lt_of_lt_csSup (ns x) (lt_of_le_of_ne' (nn x) hx)
    obtain rfl | ⟨a,z,rfl,ha,hz,_⟩ := hmem
    · exact (lt_irrefl _ hpos).elim
    exact mul_mem_mul (subset_tsupport _ ha.ne') (subset_tsupport _ hz.ne')
  have bdd x : ‖E x‖ ≤ max C 0 := by
    rw [Real.norm_of_nonneg (nn _)]
    exact csSup_le (ns x) (bd x)
  refine ⟨⟨E, ⟨cl.measurable, cs, _, bdd⟩, nn⟩, ⟨cov, ?_⟩, cl⟩
  intro x c hc h
  apply csSup_le (ns x)
  rintro _ (rfl | ⟨a,z,rfl,ha,hz,rfl⟩)
  · exact hc
  exact h _ _ rfl ha hz

lemma emerges {F : Profile K} (hf : Continuous F) (U : Profile K) : ∃ E, Emerges F U E :=
  (emerges_lsc hf U).imp fun _ ↦ And.left

variable {G : Type} [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [Group K] [IsTopologicalGroup K] [BorelSpace K] in
lemma upper_envelope (U : Profile K) (p : TimeGroup K → TimeGroup G) (hp : Continuous p) :
    ∃ V : Profile G, UpperSemicontinuous V ∧ (∀ x, U x ≤ V (p x)) ∧
      ∀ y, 0 < V y → (y, V y) ∈ closure ((fun x ↦ (p x,U x)) '' {x | 0 < U x}) := by
  obtain ⟨B,hB⟩ := U.bdd
  let S := closure ((fun x ↦ (p x,U x)) '' {x | 0 < U x})
  have hc := (U.hasCompactSupport.image hp).prod (isCompact_Icc (a := 0) (b := B))
  have hS : IsCompact S :=
    hc.of_isClosed_subset isClosed_closure (closure_minimal (by
      rintro _ ⟨x,(hx : 0 < U x),rfl⟩
      exact ⟨⟨x,subset_tsupport _ hx.ne',rfl⟩,hx.le, (le_abs_self _).trans (hB x)⟩) hc.isClosed)
  have hv y : ∃ b : ℝ, 0 ≤ b ∧ (∀ t, (y,t) ∈ S → t ≤ b) ∧
      (0 < b → (y,b) ∈ S) := by
    by_cases h : ∃ t, (y,t) ∈ S ∧ 0 < t
    · obtain ⟨t,hs,ht⟩ := h
      have c := hS.inter_right (isClosed_eq continuous_fst (continuous_const (y := y)))
      obtain ⟨⟨_,b⟩, ⟨hb,rfl : _ = y⟩, h⟩ :=
        c.exists_isMaxOn ⟨_,hs,rfl⟩ continuous_snd.continuousOn
      exact ⟨b, ht.le.trans (h ⟨hs,rfl⟩), fun _ ht ↦ h ⟨ht,rfl⟩, fun _ ↦ hb⟩
    · push Not at h
      exact ⟨0, le_rfl, h, by simp⟩
  choose V nn hle hpos using hv
  have usc : UpperSemicontinuous V := by
    intro y r hr
    have c := hS.inter_right (isClosed_le (continuous_const (y := r)) continuous_snd)
    have hm := (c.image continuous_fst).isClosed.isOpen_compl
    apply Filter.eventually_of_mem (hm.mem_nhds (x := y) ?_)
    · intro z hz
      exact lt_of_not_ge fun h ↦ hz ⟨_, ⟨hpos _ (((nn _).trans_lt hr).trans_le h), h⟩, rfl⟩
    · rintro ⟨⟨_,t⟩,⟨hs,ht⟩,rfl⟩
      exact hr.not_ge (le_trans ht (hle _ _ hs))
  have cs : HasCompactSupport V :=
    .of_support_subset_isCompact (hS.image continuous_fst) fun y hy ↦
      ⟨_, hpos y (lt_of_le_of_ne' (nn y) hy), rfl⟩
  obtain ⟨C,hC⟩ := (hS.image continuous_snd).bddAbove
  have bd y : ‖V y‖ ≤ max C 0 := by
    rw [Real.norm_of_nonneg (nn _)]
    rcases lt_or_ge 0 (V y) with h | h
    · exact le_max_of_le_left (hC ⟨_, hpos _ h, rfl⟩)
    · exact le_max_of_le_right h
  refine ⟨⟨V,⟨usc.measurable,cs,_,bd⟩,nn⟩, usc, fun x ↦ ?_, hpos⟩
  rcases lt_or_ge 0 (U x) with h | h
  · exact hle _ _ (subset_closure ⟨x,h,rfl⟩)
  · exact h.trans (nn _)

variable [Group G] [IsTopologicalGroup G]

omit [IsTopologicalGroup K] [BorelSpace K] in
lemma cover_quotient (p : K →ₜ* G) {F U E : Profile K} {f : Profile G}
    (hf : Continuous f) (he : ∀ a, f (TimeGroup.map p a) = F a) (h : Cover F U E) :
    ∃ V D : Profile G, Cover f V D ∧ (∀ a, U a ≤ (V : Profile G) (TimeGroup.map p a)) ∧
      ∀ a, (D : Profile G) (TimeGroup.map p a) ≤ E a := by
  let m := TimeGroup.map p
  obtain ⟨V, _, hv, hcl⟩ := upper_envelope U m (map_continuous m)
  obtain ⟨D,hD⟩ := emerges hf V
  refine ⟨V,D,hD.cover,hv,fun x ↦ hD.least _ _ (E.nonneg x) ?_⟩
  let a (z : TimeGroup G) := m x * z⁻¹
  let S := {w : TimeGroup G × ℝ | f (a w.1) ≤ 0 ∨ f (a w.1) + w.2 / scale (a w.1) ≤ E x}
  have ca : Continuous a := by unfold a; fun_prop
  have cf := hf.comp (ca.comp (continuous_fst (Y := ℝ)))
  have cs : IsClosed S := by
    unfold S
    rw [ofPred_or]
    exact (isClosed_le cf continuous_const).union
      (isClosed_le (cf.add (continuous_snd.div
        (continuous_scale.comp (ca.comp continuous_fst)) (fun _ ↦ scale_ne_zero _)))
        continuous_const)
  have sub : (fun z ↦ (m z,U z)) '' {z | 0 < U z} ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    have e : a (m z) = TimeGroup.map p (x * z⁻¹) := by simp [a,m]
    simp only [S, mem_ofPred, e, he, scale_map]
    exact or_iff_not_imp_left.mpr fun ha ↦ by simpa using h _ _ (lt_of_not_ge ha) hz
  intro b z e hb hz
  have ea : a z = b := by unfold a m; rw [← e]; simp
  have mem := closure_minimal sub cs (hcl _ hz)
  simpa [S, ea, hb.not_ge] using mem

end OAI.NumberTheory.Langlands.BlochKato.TP

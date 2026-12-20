module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Scale
public import OAI.NumberTheory.BSD.RADCOM.HMat.Positive

/-!
# Positive matrices: combining blocks, positive completion
-/

public section

open Filter Topology
namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι : Type} {s t : Finset ι} {A B : HMat ι}

theorem posDefOn_onSet_self :
    (A.onSet s).PosDefOn s ↔ A.PosDefOn s :=
  posDefOn_onSet _ _ (Set.Subset.refl _)

theorem PosDefOn.onSet_self (h : A.PosDefOn s) :
    (A.onSet s).PosDefOn s :=
  posDefOn_onSet_self.mpr h

theorem PosDefOn.of_onSet_le (h : A.PosDefOn s) (hab : A.onSet s ≤ B.onSet s) :
    B.PosDefOn s :=
  posDefOn_onSet_self.mp (h.onSet_self.of_le hab)

theorem PosDefOn.of_onSet_eq (h : A.PosDefOn s) (hab : A.onSet s = B.onSet s) :
    B.PosDefOn s :=
  h.of_onSet_le hab.le

theorem PosDefOn.scale (h : A.PosDefOn s) (u : Set ι) {r : ℚ} (hr : r ≠ 0) :
    (A.scale u r).PosDefOn s := by
  classical
  intro x hx ne
  rw [quad_scale]
  apply h
  · intro i j hne
    apply hx (j := j)
    intro hz
    exact hne (by rw [QMat.rowsScale_apply, hz, smul_zero])
  · intro hz
    refine ne (QMat.ext fun i j => ?_)
    have hij : (x.rowsScale u r) i j = 0 := by simp [hz]
    rw [QMat.rowsScale_apply] at hij
    exact (smul_eq_zero.mp hij).resolve_left (by split <;> simp [hr])

variable [DecidableEq ι]

theorem diagId_union_le (s t : Finset ι) :
    diagId (s ∪ t) ≤ diagId s + diagId t := by
  rw [← Finset.union_sdiff_self_eq_union, diagId_union Finset.disjoint_sdiff]
  exact add_le_add le_rfl (diagId_mono Finset.sdiff_subset)

theorem PosDefOn.add_union (ha : A.PosDefOn s) (hb : B.PosDefOn t)
    (has : A.On s) (hbt : B.On t) :
    (A + B).PosDefOn (s ∪ t) := by
  obtain ⟨a, a0, ha⟩ := ha.exists_pos_lower has
  obtain ⟨b, b0, hb⟩ := hb.exists_pos_lower hbt
  have h0 := lt_min a0 b0
  apply ((posDefOn_diagId _).smul h0).of_le
  calc
    _ ≤ min a b • (diagId s + diagId t) :=
      smul_le_smul_of_nonneg_left (diagId_union_le s t) h0.le
    _ ≤ _ := by
      rw [smul_add]
      exact add_le_add
        ((smul_le_smul_of_nonneg_right (min_le_left ..) (diagId_nonneg _)).trans ha)
        ((smul_le_smul_of_nonneg_right (min_le_right ..) (diagId_nonneg _)).trans hb)

theorem posDefOn_add_union_iff (ha : A.On s) (hb : B.On t) (hst : Disjoint s t) :
    (A+B).PosDefOn (s ∪ t) ↔ A.PosDefOn s ∧ B.PosDefOn t := by
  refine ⟨fun h => ⟨?_,?_⟩, fun h => h.1.add_union h.2 ha hb⟩
  · exact (h.mono Finset.subset_union_left).of_onSet_eq
      (by rw [onSet_add, hb.onSet_eq_zero hst.symm, add_zero])
  · exact (h.mono Finset.subset_union_right).of_onSet_eq
      (by rw [onSet_add, ha.onSet_eq_zero hst, zero_add])

private theorem extend_aux (h : A.PosDefOn s) (ha : A.On (s ∪ t)) (hst : Disjoint s t) :
    ∃ r : ℚ, 0 < r ∧ (A + r • diagId t).PosDefOn (s ∪ t) := by
  -- scale t by q. At q=0 the added t term gives a block direct sum.
  let f (q : ℚ) := A.scale t q + diagId t
  have hc : Continuous f := (continuous_scale_param _ _).add continuous_const
  have h0 : (f 0).PosDefOn (s ∪ t) := by
    unfold f
    rw [scale_zero_eq_onSet, ha.onSet_compl hst]
    exact h.onSet_self.add_union (posDefOn_diagId _) (on_onSet_coe ..) (on_diagId _)
  have he : ∀ᶠ q in 𝓝[>] (0 : ℚ), (f q).PosDefOn (s ∪ t) :=
    (hc.continuousWithinAt).eventually h0.eventually
  obtain ⟨q, hq, hq0⟩ := (he.and self_mem_nhdsWithin).exists
  change 0 < q at hq0
  refine ⟨q⁻¹^2, by positivity, ?_⟩
  have hh := hq.scale (t : Set ι) (inv_ne_zero hq0.ne')
  unfold f at hh
  rwa [scale_add, scale_scale, inv_mul_cancel₀ hq0.ne',
    scale_one, (on_diagId _).scale_self] at hh

/-- Positive completion: enough extra identity on t makes the larger block positive definite. -/
theorem PosDefOn.extend (h : A.PosDefOn s) (t : Finset ι) :
    ∃ r : ℚ, 0 < r ∧ (A + r • diagId t).PosDefOn (s ∪ t) := by
  have e : s ∪ (t \ s) = s ∪ t := Finset.union_sdiff_self_eq_union
  have h' : (A.onSet (s ∪ t : Finset ι)).PosDefOn s :=
    (posDefOn_onSet _ _ (Finset.coe_subset.mpr Finset.subset_union_left)).mpr h
  obtain ⟨r, hr, hpd⟩ := extend_aux (t := t \ s) h'
    (by rw [e]; exact on_onSet_coe ..) Finset.disjoint_sdiff
  rw [e] at hpd
  refine ⟨r, hr, ?_⟩
  have hon : (diagId t).On (s ∪ t) := (on_diagId _).mono Finset.subset_union_right
  rw [← posDefOn_onSet_self, onSet_add, onSet_rat_smul, hon.onSet_eq]
  exact hpd.of_le (add_le_add le_rfl <| smul_le_smul_of_nonneg_left
    (diagId_mono Finset.sdiff_subset) hr.le)

theorem PosDefOn.extend_nonneg (h : A.PosDefOn s) (ha : A.On (s ∪ t)) :
    ∃ r : ℚ, 0 < r ∧ 0 ≤ A + r • diagId t := by
  obtain ⟨r, hr, hpd⟩ := h.extend t
  exact ⟨r, hr, hpd.nonneg (ha.add (((on_diagId _).mono Finset.subset_union_right).rat_smul r))⟩

theorem On.le_add_small (ha : A.On (s ∪ t)) (hz : A.onSet s = 0) {ε : ℚ} (he : 0 < ε) :
    ∃ r : ℚ, 0 < r ∧ A ≤ ε • diagId s + r • diagId t := by
  have h : (ε • diagId s - A).PosDefOn s :=
    ((posDefOn_diagId s).rat_smul he).of_onSet_eq
      (by rw [onSet_sub, hz, sub_zero])
  obtain ⟨r, hr, h⟩ := h.extend_nonneg
    ((((on_diagId _).mono Finset.subset_union_left).rat_smul ε).sub ha)
  exact ⟨r, hr, sub_nonneg.mp (by simpa only [sub_add_eq_add_sub] using h)⟩

theorem On.le_add_smul_sq (ha : A.On (s ∪ t)) (hst : Disjoint s t)
    (hs : A.onSet s = 0) (ht : A.onSet t = 0) {ε : ℚ} (he : 0 < ε) :
    ∃ r : ℚ, 0 < r ∧ ∀ n : ℚ, n • A ≤ r • diagId s + n^2 • ε • diagId t := by
  obtain ⟨r, hr, hb⟩ := On.le_add_small (t := s) (by rwa [Finset.union_comm]) ht he
  refine ⟨r, hr, fun n => ?_⟩
  have h := scale_mono t n hb
  rw [ha.scale_eq hst, hs, ht, smul_zero, add_zero, sub_zero, sub_zero, zero_add, scale_add,
    ((on_diagId _).rat_smul ε).scale_self,
    ((on_diagId _).rat_smul r).scale_disjoint hst, add_comm] at h
  exact h

end OAI.NumberTheory.BSD.RADCOM.HMat

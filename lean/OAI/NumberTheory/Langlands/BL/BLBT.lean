module

public import OAI.NumberTheory.Langlands.Length.BLLength
public import OAI.NumberTheory.Langlands.BTDefs
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# BT on bounded lattices

With faithful finite length, bounded lattices form a BT lattice,
and length completeness implies rank completeness on all intervals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BL

variable {C : Ac} [Abel C] [Tau C] [Measured C] {B : FB C}
variable {L M : BL B}

instance : Ranked (BL B) where
  rk := (len C).bRank
  rk_strictMono := (len C).bRank_strictMono (len_faithful C)
  rk_sup_add_rk_inf := (len C).bRank_modular

theorem rk_sub_of_le (h : L ≤ M) : rk M - rk L = (len C).bGap M L :=
  (len C).bRank_sub_of_le h

theorem gap_eq_bGap (L M : BL B) : gap L M = (len C).bGap L M := by
  rw [gap, rk_sub_of_le inf_le_left, Length.bGap_inf]

@[simp] theorem rk_base (B : FB C) : rk (base B) = 0 :=
  (len C).bRank_base B

open MeasureTheory in
instance : BT (BL B) where
  mass := len C (win 1 B)
  mass_nonneg := (len C).nonneg _
  shift := move
  shift_zero := move_zero
  shift_shift := move_move
  shift_mono := move_mono
  rk_shift := (len C).bRank_move
  integrable_gap L M := by
    obtain ⟨t, h⟩ := M.exists_le_move L
    rw [← Set.Icc_union_Ici_eq_Ici (le_max_left 0 t), integrableOn_union]
    constructor
    · exact AntitoneOn.integrableOn_isCompact isCompact_Icc fun _ _ _ _ k =>
        gap_anti_right (move_mono le_rfl k) M
    · refine integrableOn_zero.congr_fun (fun x hx => Eq.symm (gap_eq_zero.mpr ?_))
        measurableSet_Ici
      exact h.trans (move_mono le_rfl ((le_max_right _ _).trans hx))

theorem shift_eq_move (L : BL B) (t : ℝ) : shift L t = L.move t := rfl

theorem mass_eq (B : FB C) : BT.mass (X := BL B) = len C (win 1 B) := rfl

theorem isScalarBound (L M : BL B) : IsScalarBound L M := by
  obtain ⟨s, h⟩ := L.exists_le_move M
  obtain ⟨t, k⟩ := M.exists_le_move L
  have h' : L ≤ M.move (max s t) := h.trans (move_mono le_rfl (le_max_left ..))
  refine ⟨max s t, ?_, k.trans (move_mono le_rfl (le_max_right ..))⟩
  rw [shift_eq_move]
  simpa using move_mono h' (le_refl (-max s t))

namespace Layer

variable (R : Layer L M)

theorem rk_intervalIso (hm : M ≤ L) (A : Sb R.obj) :
    rk (R.intervalIso hm A).val = rk M + rk A := by
  let W := R.intervalIso hm A
  have e : R.sb W.property.2 = A := R.sb_lift A
  rw [← sub_eq_iff_eq_add', rk_sub_of_le W.property.1]
  exact ((len C).layer_sb R W.property.2).symm.trans (congrArg (len C).sb e)

theorem rdist_intervalIso (hm : M ≤ L) (A A' : Sb R.obj) :
    rdist (R.intervalIso hm A).val (R.intervalIso hm A').val = rdist A A' := by
  rw [rdist_eq, rdist_eq, ← Set.Icc.coe_sup, ← Set.Icc.coe_inf,
    ← map_sup, ← map_inf, rk_intervalIso, rk_intervalIso, add_sub_add_left_eq_sub]

end Layer

instance [LengthComplete C] : RankCC (BL B) where
  complete M L := by
    let := Ranked.metricSpace (BL B)
    apply completeSpace_coe_iff_isComplete.mp
    by_cases hm : M ≤ L
    · let R := layer L M
      let e : Sb R.obj ≃ᵢ Set.Icc M L :=
        { toEquiv := (R.intervalIso hm).toEquiv
          isometry_toFun := isometry_iff_dist_eq.mpr (R.rdist_intervalIso hm) }
      exact e.symm.completeSpace
    · rw [Set.Icc_eq_empty hm]
      infer_instance

end OAI.NumberTheory.Langlands.BL

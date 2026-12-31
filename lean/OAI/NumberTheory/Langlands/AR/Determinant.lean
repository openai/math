module

public import OAI.NumberTheory.Langlands.AR.Basic
public import OAI.NumberTheory.Langlands.AF.AFProdSb

/-!
# Determinant inequality

The stronger two-cut angle formula for an arrow. Apply supermodularity to
the graph restricted to U and the product of source with V.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ} (R : AR n) {X Y : R.C} (v : I)

theorem push_sp_le (f : Mor X Y) (U : Sb (R.gen X)) (a b : ℝ) :
    ((R.winAt v a b).map f).push (R.sp v U a b) ≤ R.sp v ((R.gen.map f).push U) a b :=
  R.sp_naturalAt v f le_rfl a b

theorem sp_pull_le (f : Mor X Y) (V : Sb (R.gen Y)) (a b : ℝ) :
    R.sp v ((R.gen.map f).pull V) a b ≤ ((R.winAt v a b).map f).pull (R.sp v V a b) :=
  Mor.push_le_iff.mp (R.sp_naturalAt v f (Mor.push_le_iff.mpr le_rfl) a b)

theorem sp_iso (e : IsoA X Y) (U : Sb (R.gen X)) (a b : ℝ) :
    R.sp v ((R.gen.map e.hom).push U) a b = ((R.winAt v a b).map e.hom).push (R.sp v U a b) := by
  apply le_antisymm _ (R.push_sp_le _ _ _ _ _)
  have h := R.push_sp_le v e.inv ((R.gen.map e.hom).push U) a b
  rw [← Mor.seq_push, ← AF.map_seq, e.hom_inv, AF.map_aid, Mor.aid_push] at h
  have H := ((R.winAt v a b).map e.hom).push_mono h
  rw [← Mor.seq_push, ← AF.map_seq, e.inv_hom, AF.map_aid, Mor.aid_push] at H
  exact H

variable (f : Mor X Y) (U : Sb (R.gen X)) (V : Sb (R.gen Y)) (a b : ℝ)

@[simp]
theorem d_prodSb :
    R.d _ (R.gen.prodSb U V) = R.d X U + R.d Y V := by
  rw [AF.prodSb_eq, R.d_bip]

theorem sp_prodSb :
    R.sp v (R.gen.prodSb U V) a b =
      (R.winAt v a b).prodSb (R.sp v U a b) (R.sp v V a b) := by
  apply le_antisymm
  · exact le_inf
      (Mor.push_le_iff.mp (R.sp_naturalAt v bip.fst (by simp) a b))
      (Mor.push_le_iff.mp (R.sp_naturalAt v bip.snd (by simp) a b))
  · rw [(R.winAt v a b).prodSb_eq_sup]
    exact sup_le
      (R.sp_naturalAt v bip.inl (by rw [AF.prodSb_eq_sup]; exact le_sup_left) a b)
      (R.sp_naturalAt v bip.inr (by rw [AF.prodSb_eq_sup]; exact le_sup_right) a b)

theorem d_graphOver :
    R.d _ (R.gen.graphOver (R.gen.map f) U) = R.d X U := by
  rw [← AF.push_shear, R.d_iso, R.d_prodSb, R.d_bot, add_zero]

theorem sp_graphOver :
    R.sp v (R.gen.graphOver (R.gen.map f) U) a b =
      (R.winAt v a b).graphOver ((R.winAt v a b).map f) (R.sp v U a b) := by
  rw [← AF.push_shear, R.sp_iso, R.sp_prodSb, R.sp_bot, AF.push_shear]

theorem d_graphSb : R.d _ (R.gen.graphSb (R.gen.map f)) = R.d X ⊤ := by
  rw [← AF.graphOver_top, d_graphOver]

theorem sp_graphSb :
    R.sp v (R.gen.graphSb (R.gen.map f)) a b =
      (R.winAt v a b).graphSb ((R.winAt v a b).map f) := by
  rw [← AF.graphOver_top, sp_graphOver, sp_top, AF.graphOver_top]

private theorem gap_graph {C D : Ac} [Abel D] [Measured D]
    (F : AF C D) {A B : C} (g : Mor (F A) (F B)) (S : Sb (F A)) (T : Sb (F B)) :
    gap (F.graphOver g S) (F.prodSb ⊤ T) = gap (g.push S) T := by
  rw [← F.pull_snd, ← Mor.gap_gc, AF.snd_push_graphOver]

/-- Defect of specialization on a pair of cuts across an arrow. -/
def loss : ℝ :=
  max (b - a) 0 * gap ((R.gen.map f).push U) V -
    gap (((R.winAt v a b).map f).push (R.sp v U a b)) (R.sp v V a b)

theorem loss_eq_defect : R.loss v f U V a b =
    R.defect v (R.gen.graphOver (R.gen.map f) U) (R.gen.prodSb ⊤ V) a b := by
  rw [defect_eq_gap, gap_graph, sp_graphOver, sp_prodSb, sp_top, gap_graph, loss]

theorem loss_nonneg : 0 ≤ R.loss v f U V a b := by
  rw [loss_eq_defect]
  exact R.defect_nonneg ..

theorem loss_aid (W : Sb (R.gen X)) : R.loss v (aid X) U W a b = R.defect v U W a b := by
  simp [defect_eq_gap, loss]

theorem loss_eq_sup :
    R.loss v f U V a b =
      rk (R.sp v ((R.gen.map f).push U ⊔ V) a b) -
      rk (((R.winAt v a b).map f).push (R.sp v U a b) ⊔ R.sp v V a b) := by
  rw [loss, gap_eq, gap_eq, R.rk_sp, R.rk_sp, mul_sub, sub_sub_sub_cancel_right]

theorem loss_eq_inf :
    R.loss v f U V a b =
      rk (R.sp v U a b ⊓ ((R.winAt v a b).map f).pull (R.sp v V a b)) -
      rk (R.sp v (U ⊓ (R.gen.map f).pull V) a b) := by
  rw [loss, Mor.gap_gc, Mor.gap_gc, gap, gap, R.rk_sp, R.rk_sp, mul_sub,
    sub_sub_sub_cancel_left]

theorem loss_eq_zero :
    R.loss v f U V a b = 0 ↔ R.sp v (U ⊓ (R.gen.map f).pull V) a b =
      R.sp v U a b ⊓ ((R.winAt v a b).map f).pull (R.sp v V a b) := by
  rw [loss_eq_inf, sub_eq_zero]
  refine ⟨fun h => eq_of_le_of_rk_ge ?_ h.le, fun h => by rw [h]⟩
  exact (R.sp_inf_le ..).trans (inf_le_inf le_rfl (R.sp_pull_le ..))

theorem loss_eq_zero' :
    R.loss v f U V a b = 0 ↔ R.sp v ((R.gen.map f).push U ⊔ V) a b =
      ((R.winAt v a b).map f).push (R.sp v U a b) ⊔ R.sp v V a b := by
  rw [loss_eq_sup, sub_eq_zero]
  refine ⟨fun h => (eq_of_le_of_rk_ge ?_ h.le).symm, fun h => by rw [h]⟩
  exact (sup_le_sup (R.push_sp_le ..) le_rfl).trans (R.le_sp_sup ..)

theorem angle_map (s : Finset I) (l r : I → ℝ) :
    R.d X U + R.d Y V + ((∑ v ∈ s, n v * R.loss v f U V (l v) (r v)) : ℝ)
      ≤ R.d Y ((R.gen.map f).push U ⊔ V) + R.d X (U ⊓ (R.gen.map f).pull V) := by
  have h := R.angle_defect (R.gen.graphOver (R.gen.map f) U) (R.gen.prodSb ⊤ V) s l r
  rw [AF.graphOver_sup_prodSb, AF.graphOver_inf_prodSb, d_graphOver, d_graphOver,
    d_prodSb, d_prodSb, add_left_comm, add_assoc, add_assoc (R.d X ⊤),
    ← R.coe_deg, (EReal.addLECancellable_coe _).add_le_add_iff_left] at h
  simpa only [loss_eq_defect] using h

theorem d_map :
    R.d X U + R.d Y V ≤ R.d Y ((R.gen.map f).push U ⊔ V) + R.d X (U ⊓ (R.gen.map f).pull V) := by
  simpa using R.angle_map f U V ∅ (fun _ => 0) (fun _ => 0)

theorem loss_zero_of_eq {U : Sb (R.gen X)} {V : Sb (R.gen Y)}
    (hU : R.d X U ≠ ⊥) (hV : R.d Y V ≠ ⊥)
    (h : R.d Y ((R.gen.map f).push U ⊔ V) + R.d X (U ⊓ (R.gen.map f).pull V)
      ≤ R.d X U + R.d Y V) (a b : ℝ) : R.loss v f U V a b = 0 := by
  have he := (R.angle_map f U V {v} (fun _ => a) (fun _ => b)).trans h
  rw [Finset.sum_singleton,
    ← EReal.coe_toReal (R.d_ne_top _ _) hU, ← EReal.coe_toReal (R.d_ne_top _ _) hV,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, add_le_iff_nonpos_right] at he
  exact le_antisymm (nonpos_of_mul_nonpos_right he (R.n_pos v)) (R.loss_nonneg ..)

theorem d_push :
    R.d X U ≤ R.d Y ((R.gen.map f).push U) + R.d X (U ⊓ (R.gen.map f).ker) := by
  simpa using R.d_map f U ⊥

theorem d_pull :
    R.d X ⊤ + R.d Y V ≤
      R.d Y ((R.gen.map f).range ⊔ V) + R.d X ((R.gen.map f).pull V) := by
  simpa using R.d_map f ⊤ V

theorem d_range :
    R.d X ⊤ ≤ R.d Y (R.gen.map f).range + R.d X (R.gen.map f).ker := by
  simpa using R.d_push f ⊤

theorem d_push_ne_bot {U : Sb (R.gen X)} (hU : R.d X U ≠ ⊥) :
    R.d Y ((R.gen.map f).push U) ≠ ⊥ :=
  (EReal.add_ne_bot_iff.mp (ne_bot_of_le_ne_bot hU (R.d_push f U))).1

theorem d_pull_ne_bot {V : Sb (R.gen Y)} (hV : R.d Y V ≠ ⊥) :
    R.d X ((R.gen.map f).pull V) ≠ ⊥ :=
  (EReal.add_ne_bot_iff.mp (ne_bot_of_le_ne_bot
    (EReal.add_ne_bot_iff.mpr ⟨R.d_top_ne_bot _, hV⟩) (R.d_pull f V))).2

theorem d_range_ne_bot : R.d Y (R.gen.map f).range ≠ ⊥ := by
  rw [← Mor.push_top]
  exact R.d_push_ne_bot f (R.d_top_ne_bot _)

theorem d_ker_ne_bot : R.d X (R.gen.map f).ker ≠ ⊥ := by
  rw [← Mor.pull_bot]
  exact R.d_pull_ne_bot f (by simp)

theorem range_le_sp :
    ((R.winAt v a b).map f).range ≤ R.sp v (R.gen.map f).range a b := by
  simpa using R.push_sp_le v f ⊤ a b

theorem sp_le_ker :
    R.sp v (R.gen.map f).ker a b ≤ ((R.winAt v a b).map f).ker := by
  simpa using R.sp_pull_le v f ⊥ a b

theorem winAt_map_congr {f g : Mor X Y} (h : R.gen.map f = R.gen.map g) (a b : ℝ) :
    (R.winAt v a b).map f = (R.winAt v a b).map g := by
  rw [← (R.winAt v a b).graphSb_inj, ← R.sp_graphSb, ← R.sp_graphSb, h]

theorem win_map_congr {f g : Mor X Y} (h : R.gen.map f = R.gen.map g) :
    (R.win v).map f = (R.win v).map g :=
  Mor.seg_ext (R.winAt_map_congr v h)

/-- Determinant inequality (Prop. AR7det, for arrows in the system). -/
theorem determinant (s : Finset I) (l r : I → ℝ) :
    R.d X U + ((∑ v ∈ s, n v *
        (rk (R.sp v ((R.gen.map f).push U) (l v) (r v)) -
        rk (((R.winAt v (l v) (r v)).map f).push (R.sp v U (l v) (r v))))) : ℝ)
      ≤ R.d Y ((R.gen.map f).push U) + R.d X (U ⊓ (R.gen.map f).ker) := by
  simpa [loss_eq_sup] using R.angle_map f U ⊥ s l r

end OAI.NumberTheory.Langlands.AR

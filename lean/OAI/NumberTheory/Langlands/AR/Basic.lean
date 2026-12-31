module

public import OAI.NumberTheory.Langlands.AR.Defs
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankedDegree

/-!
# Basic formulas for arithmetic degree and specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ} (R : AR n) {X Y : R.C}

@[simp]
theorem d_ne_top (X : R.C) (U : Sb (R.gen X)) : R.d X U ≠ ⊤ := by
  obtain ⟨r, hr⟩ := R.d_bdd X
  exact ((hr U).trans_lt (EReal.coe_lt_top _)).ne

theorem d_super (X : R.C) : Supermodular (R.d X) := by
  intro U V
  simpa using R.angle X U V ∅ (fun _ => 0) (fun _ => 0)

/-- The supermodular degree. -/
def degree (X : R.C) : Degree (Sb (R.gen X)) where
  toFun := R.d X
  bot := R.d_bot X
  top_ne_bot := R.d_top_ne_bot X
  bounded := R.d_bdd X
  supermod := R.d_super X
  usc := by
    intro U b hb
    obtain ⟨r, h, h'⟩ := EReal.exists_between_coe_real hb
    obtain ⟨ε, hε, hy⟩ := R.d_usc X U r h
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun {V} hd => lt_trans (hy V ?_) h'⟩
    rwa [← Sb.dist_eq, dist_comm]

@[simp]
theorem degree_apply (X : R.C) (U : Sb (R.gen X)) : R.degree X U = R.d X U := rfl

@[simp]
theorem coe_deg (X : R.C) : (R.deg X : EReal) = R.d X ⊤ := (R.degree X).coe_total

variable (v : I)

/-- The functor at one window. -/
@[instance_reducible]
def winAt (a b : ℝ) : AF R.C (R.L v) where
  obj X := R.win v X a b
  map f := ((R.win v).map f).seg a b
  map_aid X := ((R.win v).seq (Win.eval _ a b)).map_aid X
  map_seq := ((R.win v).seq (Win.eval _ a b)).map_seq
  map_add := ((R.win v).seq (Win.eval _ a b)).map_add

theorem winAt_map (a b : ℝ) (f : Mor X Y) :
    (R.winAt v a b).map f = ((R.win v).map f).seg a b := rfl

theorem sp_naturalAt (f : Mor X Y) {U : Sb (R.gen X)} {V : Sb (R.gen Y)}
    (h : (R.gen.map f).push U ≤ V) (a b : ℝ) :
    ((R.winAt v a b).map f).push (R.sp v U a b) ≤ R.sp v V a b :=
  R.sp_natural v f h a b

theorem sp_mono {U V : Sb (R.gen X)} (h : U ≤ V) (a b : ℝ) :
    R.sp v U a b ≤ R.sp v V a b := by
  simpa using R.sp_naturalAt v (aid X) (U := U) (V := V) (by simpa) a b

theorem len_win (X : R.C) (a b : ℝ) :
    len (R.L v) (R.win v X a b) = max (b - a) 0 * len R.G (R.gen X) := by
  rcases le_total a b with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    exact (R.win_law v X).len h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    exact (len _).isZero ((R.win_law v X).zero h)

theorem rk_sp (U : Sb (R.gen X)) (a b : ℝ) :
    rk (R.sp v U a b) = max (b - a) 0 * rk U := by
  rcases le_total a b with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    exact (R.sp_strict v U).len h
  · apply le_antisymm
    · refine (rk_mono le_top).trans ?_
      rw [Sb.rk_top, R.len_win, max_eq_right (sub_nonpos.mpr h), zero_mul, zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
      exact rk_nonneg _

@[simp]
theorem sp_top (X : R.C) (a b : ℝ) : R.sp v (⊤ : Sb (R.gen X)) a b = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [R.rk_sp, Sb.rk_top, Sb.rk_top, R.len_win]

@[simp]
theorem sp_bot (X : R.C) (a b : ℝ) : R.sp v (⊥ : Sb (R.gen X)) a b = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [R.rk_sp, Sb.rk_bot, Sb.rk_bot, mul_zero]

variable (U V : Sb (R.gen X)) (a b : ℝ)

theorem sp_inf_le : R.sp v (U ⊓ V) a b ≤ R.sp v U a b ⊓ R.sp v V a b :=
  le_inf (R.sp_mono v inf_le_left a b) (R.sp_mono v inf_le_right a b)

theorem le_sp_sup : R.sp v U a b ⊔ R.sp v V a b ≤ R.sp v (U ⊔ V) a b :=
  sup_le (R.sp_mono v le_sup_left a b) (R.sp_mono v le_sup_right a b)

theorem defect_nonneg : 0 ≤ R.defect v U V a b :=
  sub_nonneg.mpr (rk_mono (R.sp_inf_le ..))

theorem defect_eq : R.defect v U V a b =
    rk (R.sp v U a b ⊓ R.sp v V a b) - rk (R.sp v (U ⊓ V) a b) := rfl

theorem defect_eq_gap :
    R.defect v U V a b = max (b - a) 0 * gap U V - gap (R.sp v U a b) (R.sp v V a b) := by
  rw [defect_eq, gap, gap, R.rk_sp, R.rk_sp, mul_sub, sub_sub_sub_cancel_left]

theorem defect_eq_sup :
    R.defect v U V a b = rk (R.sp v (U ⊔ V) a b) - rk (R.sp v U a b ⊔ R.sp v V a b) := by
  rw [R.defect_eq_gap, gap_eq, gap_eq, R.rk_sp, R.rk_sp, mul_sub, sub_sub_sub_cancel_right]

theorem gap_sp : gap (R.sp v U a b) (R.sp v V a b) ≤ max (b - a) 0 * gap U V := by
  rw [← sub_nonneg, ← R.defect_eq_gap]
  exact R.defect_nonneg ..

theorem dist_sp : dist (R.sp v U a b) (R.sp v V a b) ≤ max (b - a) 0 * dist U V := by
  change rdist _ _ ≤ _ * rdist _ _
  rw [rdist, rdist, mul_add]
  exact add_le_add (R.gap_sp ..) (R.gap_sp ..)

theorem defect_eq_zero :
    R.defect v U V a b = 0 ↔ R.sp v (U ⊓ V) a b = R.sp v U a b ⊓ R.sp v V a b := by
  rw [R.defect_eq, sub_eq_zero]
  exact ⟨fun h => eq_of_le_of_rk_ge (R.sp_inf_le ..) h.le, fun h => by rw [h]⟩

theorem defect_eq_zero' :
    R.defect v U V a b = 0 ↔ R.sp v (U ⊔ V) a b = R.sp v U a b ⊔ R.sp v V a b := by
  rw [R.defect_eq_sup, sub_eq_zero]
  exact ⟨fun h => (eq_of_le_of_rk_ge (R.le_sp_sup ..) h.le).symm, fun h => by rw [h]⟩

theorem angle_defect (s : Finset I) (l r : I → ℝ) :
    R.d X U + R.d X V + ((∑ v ∈ s, n v * R.defect v U V (l v) (r v)) : ℝ)
      ≤ R.d X (U ⊔ V) + R.d X (U ⊓ V) :=
  R.angle X U V s l r

theorem defect_zero_of_eq {U V : Sb (R.gen X)} (hU : R.d X U ≠ ⊥) (hV : R.d X V ≠ ⊥)
    (h : R.d X (U ⊔ V) + R.d X (U ⊓ V) ≤ R.d X U + R.d X V) (a b : ℝ) :
    R.defect v U V a b = 0 := by
  have he := (R.angle_defect U V {v} (fun _ => a) (fun _ => b)).trans h
  rw [Finset.sum_singleton,
    ← EReal.coe_toReal (R.d_ne_top _ _) hU, ← EReal.coe_toReal (R.d_ne_top _ _) hV,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, add_le_iff_nonpos_right] at he
  exact le_antisymm (nonpos_of_mul_nonpos_right he (R.n_pos v)) (R.defect_nonneg ..)

end OAI.NumberTheory.Langlands.AR

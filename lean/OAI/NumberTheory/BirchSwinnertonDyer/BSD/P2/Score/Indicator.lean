module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Grade

/-!
# Indicators as scores
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
open BSD.SharedCat Set

variable {L : Type*} [CompleteLattice L]

/-- Indicator flag. -/
@[expose] def ind (U : L) : Score L where
  level t := if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥
  left a := by
    apply le_antisymm
    · refine le_iInf₂ fun b hb => ?_
      split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | linarith
    · split
      · exact le_top
      · rename_i h
        split
        · obtain ⟨b,hb,hba⟩ := exists_between (lt_of_not_ge h)
          apply iInf₂_le_of_le b hba
          rw [_root_.ite_eq_right hb.not_ge, _root_.ite_eq_left (by linarith)]
        · rename_i ha
          obtain ⟨b,hb,hba⟩ := exists_between (lt_of_not_ge ha)
          apply iInf₂_le_of_le b hba
          rw [_root_.ite_eq_right (by linarith), _root_.ite_eq_right hb.not_ge]
  exhaustive := top_unique <| le_iSup_of_le 0 <| by simp
  separates := bot_unique <| iInf_le_of_le 2 <| by norm_num

@[simp] theorem level_ind (U : L) (t) :
    (ind U).level t = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥ := rfl

@[simp] theorem strict_ind (U : L) (t) :
    (ind U).strict t = if t < 0 then ⊤ else if t < 1 then U else ⊥ := by
  apply le_antisymm
  · refine iSup₂_le fun b hb => ?_
    rw [level_ind]
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | linarith
  · split
    · exact le_trans (by simp) ((ind U).level_le_strict ‹t < 0›)
    · split
      · exact le_trans (by norm_num) ((ind U).level_le_strict ‹t < 1›)
      exact bot_le

@[simp] theorem ind_top : ind (⊤ : L) = const 1 := ext fun t => by
  rw [level_ind, level_const]; split_ifs <;> first | rfl | linarith

@[simp] theorem ind_bot : ind (⊥ : L) = 0 := ext fun _ => by simp

@[gcongr] theorem ind_mono : Monotone (ind (L := L)) := fun _ _ h _ => by
  rw [level_ind, level_ind]; split_ifs; exacts [le_rfl, h, le_rfl]

@[simp] theorem ind_nonneg (U : L) : 0 ≤ ind U := by
  rw [←ind_bot]; exact ind_mono bot_le

@[simp] theorem ind_le_one (U : L) : ind U ≤ const 1 := by
  rw [←ind_top]; exact ind_mono le_top

@[simp] theorem ind_bounded (U : L) : (ind U).Bounded := ⟨0,1,ind_nonneg _,ind_le_one _⟩

@[simp] theorem ind_le_ind {U V : L} : ind U ≤ ind V ↔ U ≤ V := by
  refine ⟨fun h => ?_, fun h => ind_mono h⟩
  have := h 1
  norm_num at this
  exact this

theorem ind_injective : Function.Injective (ind (L := L)) :=
  fun _ _ h => le_antisymm (ind_le_ind.mp h.le) (ind_le_ind.mp h.ge)

@[simp] theorem ind_inj {U V : L} : ind U = ind V ↔ U = V :=
  ind_injective.eq_iff

theorem ind_le_iff (U : L) (f : Score L) :
    ind U ≤ f ↔ 0 ≤ f ∧ U ≤ f.level 1 := by
  constructor
  · intro h
    exact ⟨(ind_nonneg U).trans h, le_trans (by norm_num) (h 1)⟩
  · rintro ⟨h,hU⟩ t
    rw [level_ind]
    split
    · exact le_trans (by simp [*]) (h t)
    split
    · exact hU.trans (f.antitone ‹_›)
    exact bot_le

theorem le_ind_iff (f : Score L) (U : L) :
    f ≤ ind U ↔ f ≤ const 1 ∧ f.strict 0 ≤ U := by
  constructor
  · intro h
    exact ⟨h.trans (ind_le_one U), le_trans (strict_mono h _) (by simp)⟩
  · rintro ⟨h,hU⟩ t
    rw [level_ind]
    split
    · exact le_top
    split
    · exact (f.level_le_strict (lt_of_not_ge ‹_›)).trans hU
    exact le_trans (h t) (by simp [*])

theorem ind_inf [HasGap L] (U V : L) : ind (U ⊓ V) = ind U ⊓ ind V :=
  ext fun _ => by simp only [level_inf, level_ind]; split_ifs <;> simp

theorem ind_sup [HasGap L] (U V : L) : ind (U ⊔ V) = ind U ⊔ ind V :=
  ext fun _ => by simp only [level_sup, level_ind]; split_ifs <;> simp

@[simp] theorem map_ind {K : Type*} [CompleteLattice K] (φ : L → K) (h : IsMap φ) (U : L) :
    (ind U).map φ h = ind (φ U) :=
  ext fun _ => by simp only [level_map, level_ind]; split_ifs <;> simp [h.bot,h.top]

@[simp] theorem grade_ind [HasGap L] (a b : L) [Fact (a ≤ b)] (U : L) :
    (ind U).grade a b = ind (gradeMap a b U) := map_ind _ _ _

@[simp] theorem restrict_ind [HasGap L] (U x : L) :
    (ind U).restrict x = ind (restrictMap x U) := map_ind _ _ _

theorem alignedAt_ind {U x : L} : (ind U).AlignedAt x ↔ x ≤ U ∨ U ≤ x := by
  constructor
  · intro h
    have h' := h 1
    norm_num at h'
    exact h'
  · intro h t
    rw [level_ind]
    split_ifs
    · exact .inl le_top
    · exact h
    · exact .inr bot_le

theorem op_ind (U : L) :
    (ind U).op = (ind (OrderDual.toDual U)).shift (-1) := ext fun t => by
  rw [level_op, strict_ind, level_shift, level_ind]
  split_ifs <;> first | rfl | linarith

theorem scale_ind_level {a} (ha : 0 ≤ a) (U : L) (t) :
    ((ind U).scale a).level t = if t ≤ 0 then ⊤ else if t ≤ a then U else ⊥ := by
  rcases ha.eq_or_lt with rfl | h
  · rw [scale_zero, level_zero]; split_ifs <;> rfl
  rw [level_scale _ h, level_ind]
  simp only [div_le_iff₀ h, one_mul, zero_mul]

theorem scale_ind_strict {a} (ha : 0 ≤ a) (U : L) (t) :
    ((ind U).scale a).strict t = if t < 0 then ⊤ else if t < a then U else ⊥ := by
  rcases ha.eq_or_lt with rfl | h
  · rw [scale_zero, strict_zero]; split_ifs <;> rfl
  rw [strict_scale _ h, strict_ind]
  simp only [div_lt_iff₀ h, one_mul, zero_mul]

theorem scale_ind_le_iff {a} (ha : 0 ≤ a) (U : L) (f : Score L) :
    (ind U).scale a ≤ f ↔ 0 ≤ f ∧ U ≤ f.level a := by
  constructor
  · intro h
    constructor
    · intro t
      exact le_trans (by rw [level_zero, scale_ind_level ha]; split <;> simp) (h t)
    exact le_trans (by rw [scale_ind_level ha]; split <;> simp) (h a)
  · rintro ⟨h,hU⟩ t
    rw [scale_ind_level ha]
    split
    · exact le_trans (by simp [*]) (h t)
    split
    · exact hU.trans (f.antitone ‹_›)
    exact bot_le

theorem le_scale_ind_iff {a} (ha : 0 ≤ a) (f : Score L) (U : L) :
    f ≤ (ind U).scale a ↔ f ≤ const a ∧ f.strict 0 ≤ U := by
  constructor
  · intro h
    constructor
    · intro t
      exact le_trans (h t) (by
        rw [scale_ind_level ha, level_const]; split_ifs <;> first | exact le_top | exact bot_le | linarith)
    exact le_trans (strict_mono h _) (by rw [scale_ind_strict ha]; simp; split <;> simp)
  · rintro ⟨h,hU⟩ t
    rw [scale_ind_level ha]
    split
    · exact le_top
    split
    · exact (f.level_le_strict (lt_of_not_ge ‹_›)).trans hU
    exact le_trans (h t) (by simp [*])

variable [MetricSpace L] [LengthLattice L] [CompleteSpace L]

@[simp] theorem ind_L1 (U : L) : (ind U).L1 := (ind_bounded U).l1
@[simp] theorem ind_L2 (U : L) : (ind U).L2 := (ind_bounded U).l2

omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
private theorem ind_layer (U : L) (G : L → ℝ) :
    ∫ t in (0:ℝ)..1, G ((ind U).level t) = G U := by
  have step : ∫ t in (0:ℝ)..1, G ((ind U).level t) = ∫ _ in (0:ℝ)..1, G U := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [level_ind, _root_.ite_eq_right ht.1.not_ge, _root_.ite_eq_left ht.2]
  rw [step]
  simp

@[simp] theorem trace_ind (U : L) : (ind U).trace = size U := by
  rw [trace_interval zero_le_one (ind_nonneg U) (ind_le_one U), zero_mul, zero_add]
  exact ind_layer _ _

@[simp] theorem ind_deg (U x : L) : (ind U).deg x = size (U ⊓ x) := by
  rw [deg_interval zero_le_one (ind_nonneg U) (ind_le_one U), zero_mul, zero_add]
  exact ind_layer _ (fun z => size (z ⊓ x))

theorem inner_ind {f : Score L} (hf : f.L2) (U : L) :
    f.inner (ind U) = f.deg U := by
  rw [inner_interval hf zero_le_one (ind_nonneg U) (ind_le_one U), zero_mul, zero_add]
  exact ind_layer _ _

theorem ind_inner {f : Score L} (hf : f.L2) (U : L) :
    (ind U).inner f = f.deg U := by rw [inner_comm, inner_ind hf]

@[simp] theorem ind_inner_ind (U V : L) :
    (ind U).inner (ind V) = size (U ⊓ V) := by rw [inner_ind (ind_L2 U), ind_deg]

@[simp] theorem d₁_ind (U V : L) : (ind U).d₁ (ind V) = dist U V := by
  rw [d₁_trace (ind_L1 U) (ind_L1 V), ←ind_sup, ←ind_inf, trace_ind, trace_ind, LengthLattice.dist_eq]

theorem d₂_ind_sq (U V : L) : (ind U).d₂ (ind V) ^ 2 = dist U V := by
  rw [d₂_sq_inner (ind_L2 U) (ind_L2 V), ind_inner_ind, ind_inner_ind, ind_inner_ind,
      inf_idem, inf_idem, dist_eq_dirDist_add, dirDist, dirDist, inf_comm V U]
  ring

theorem d₂_ind (U V : L) : (ind U).d₂ (ind V) = Real.sqrt (dist U V) := by
  rw [←d₂_ind_sq,Real.sqrt_sq (d₂_nonneg ..)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score

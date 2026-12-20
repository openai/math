module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxDefs

/-!
# Elementary geometry of bands and boxes

See `BoxPartition` for subdivisions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

namespace Band

variable {I J K : Band} {x : ℝ}

lemma mem_carrier : x ∈ I.carrier ↔ I.lo < x ∧ x < I.hi := Iff.rfl
lemma mem_oc : x ∈ I.oc ↔ I.lo < x ∧ x ≤ I.hi := Iff.rfl

lemma carrier_subset : I.carrier ⊆ I.oc := Set.Ioo_subset_Ioc_self
lemma hi_mem_oc (I : Band) : I.hi ∈ I.oc := ⟨I.lo_lt_hi, le_rfl⟩
lemma carrier_nonempty (I : Band) : I.carrier.Nonempty := Set.nonempty_Ioo.mpr I.lo_lt_hi
lemma oc_nonempty (I : Band) : I.oc.Nonempty := ⟨_, I.hi_mem_oc⟩

lemma carrier_subset_carrier : I.carrier ⊆ J.carrier ↔ I ≤ J :=
  Set.Ioo_subset_Ioo_iff I.lo_lt_hi

lemma oc_subset_oc : I.oc ⊆ J.oc ↔ I ≤ J :=
  (Set.Ioc_subset_Ioc_iff I.lo_lt_hi).trans and_comm

lemma disjoint_carrier : Disjoint I.carrier J.carrier ↔ I.Disj J := by
  rw [carrier, carrier, Set.Ioo_disjoint_Ioo, min_le_iff, le_max_iff, le_max_iff]
  simp [not_le.mpr I.lo_lt_hi, not_le.mpr J.lo_lt_hi, Disj]

lemma disjoint_oc : Disjoint I.oc J.oc ↔ I.Disj J := by
  rw [oc, oc, Set.Ioc_disjoint_Ioc, ←Set.Ioo_disjoint_Ioo]
  exact disjoint_carrier

lemma Disj.carrier (h : I.Disj J) : Disjoint I.carrier J.carrier := disjoint_carrier.mpr h
lemma Disj.oc (h : I.Disj J) : Disjoint I.oc J.oc := disjoint_oc.mpr h

lemma Disj.mono_left (h : I.Disj J) (g : K ≤ I) : K.Disj J :=
  disjoint_oc.mp (h.oc.mono_left (oc_subset_oc.mpr g))

lemma Disj.mono_right (h : I.Disj J) (g : K ≤ J) : I.Disj K :=
  (h.symm.mono_left g).symm

lemma Disj.mono {I' J' : Band} (h : I.Disj J) (g : I' ≤ I) (g' : J' ≤ J) : I'.Disj J' :=
  (h.mono_left g).mono_right g'

lemma not_disj : ¬ I.Disj J ↔ J.lo < I.hi ∧ I.lo < J.hi := by
  rw [Disj, not_or, not_le, not_le]

@[simp] lemma not_disj_self (I : Band) : ¬ I.Disj I := not_disj.mpr ⟨I.lo_lt_hi, I.lo_lt_hi⟩

lemma Disj.not_le (h : I.Disj J) : ¬ I ≤ J := fun g ↦ not_disj_self I (h.mono_right g)
lemma Disj.ne (h : I.Disj J) : I ≠ J := fun e ↦ h.not_le e.le

/-- A band avoiding two endpoints is either contained in their interval or outside it. -/
lemma le_or_disj (lo : J.lo ∉ I.carrier) (hi : J.hi ∉ I.carrier) :
    I ≤ J ∨ I.Disj J := by
  grind only [le_def, Disj, mem_carrier]

/-- Nondegenerate intersection. -/
def inter (I J : Band) (h : ¬ I.Disj J) : Band where
  lo := max I.lo J.lo
  hi := min I.hi J.hi
  lo_lt_hi := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨I.lo_lt_hi, (not_disj.mp h).2⟩, (not_disj.mp h).1, J.lo_lt_hi⟩
  small :=
    (sub_le_sub (min_le_left ..) (le_max_left ..)).trans I.small

section
variable (h : ¬ I.Disj J)

@[simp] lemma lo_inter : (I.inter J h).lo = max I.lo J.lo := rfl
@[simp] lemma hi_inter : (I.inter J h).hi = min I.hi J.hi := rfl

lemma inter_le_left : I.inter J h ≤ I := ⟨le_max_left .., min_le_left ..⟩
lemma inter_le_right : I.inter J h ≤ J := ⟨le_max_right .., min_le_right ..⟩

lemma le_inter : K ≤ I.inter J h ↔ K ≤ I ∧ K ≤ J := by
  rw [le_def, lo_inter, hi_inter, max_le_iff, le_min_iff]
  exact and_and_and_comm

lemma carrier_inter : (I.inter J h).carrier = I.carrier ∩ J.carrier :=
  Set.Ioo_inter_Ioo.symm

lemma oc_inter : (I.inter J h).oc = I.oc ∩ J.oc :=
  Set.Ioc_inter_Ioc.symm

end

lemma not_disj_iff : ¬ I.Disj J ↔ ∃ K : Band, K ≤ I ∧ K ≤ J :=
  ⟨fun h ↦ ⟨_, inter_le_left h, inter_le_right h⟩,
    fun ⟨_,h,g⟩ d ↦ (d.mono_left h).not_le g⟩

@[simp] lemma translate_le_translate_iff (t : ℝ) :
    I.translate t ≤ J.translate t ↔ I ≤ J := by simp [le_def]

@[simp] lemma disj_translate_translate_iff (t : ℝ) :
    (I.translate t).Disj (J.translate t) ↔ I.Disj J := by simp [Disj]

@[gcongr] lemma translate_le_translate (h : I ≤ J) (t : ℝ) :
    I.translate t ≤ J.translate t := (translate_le_translate_iff t).mpr h

lemma Disj.translate (h : I.Disj J) (t : ℝ) :
    (I.translate t).Disj (J.translate t) := (disj_translate_translate_iff t).mpr h

@[simp] lemma translate_neg_translate (I : Band) (t : ℝ) :
    (I.translate t).translate (-t) = I := by simp [translate_translate]

@[simp] lemma translate_translate_neg (I : Band) (t : ℝ) :
    (I.translate (-t)).translate t = I := by simp [translate_translate]

lemma translate_le_iff (t : ℝ) : I.translate t ≤ J ↔ I ≤ J.translate (-t) := by
  rw [← translate_le_translate_iff (-t), translate_neg_translate]

lemma le_translate_iff (t : ℝ) : I ≤ J.translate t ↔ I.translate (-t) ≤ J := by
  rw [translate_le_iff, neg_neg]

@[simp] lemma add_mem_translate_carrier (t : ℝ) :
    x+t ∈ (I.translate t).carrier ↔ x ∈ I.carrier := by simp [mem_carrier]

@[simp] lemma add_mem_translate_oc (t : ℝ) :
    x+t ∈ (I.translate t).oc ↔ x ∈ I.oc := by simp [mem_oc]

lemma mem_translate_carrier (t : ℝ) : x ∈ (I.translate t).carrier ↔ x-t ∈ I.carrier := by
  rw [← add_mem_translate_carrier (I := I) t, sub_add_cancel]

lemma mem_translate_oc (t : ℝ) : x ∈ (I.translate t).oc ↔ x-t ∈ I.oc := by
  rw [← add_mem_translate_oc (I := I) t, sub_add_cancel]

@[gcongr] lemma lo_le_lo (h : I ≤ J) : J.lo ≤ I.lo := h.1
@[gcongr] lemma hi_le_hi (h : I ≤ J) : I.hi ≤ J.hi := h.2

@[gcongr] lemma ell_le_ell (h : I ≤ J) : I.ell ≤ J.ell := sub_le_sub h.2 h.1

lemma eq_of_le_of_ell_ge (h : I ≤ J) (g : J.ell ≤ I.ell) : I = J := by
  ext <;> grind only [ell, le_def]

@[gcongr] lemma ell_lt_ell (h : I < J) : I.ell < J.ell :=
  lt_of_not_ge (fun g ↦ h.ne (eq_of_le_of_ell_ge h.le g))

@[gcongr] lemma nuLo_le_nuLo (h : I ≤ J) : J.nuLo ≤ I.nuLo := Real.exp_le_exp.mpr h.1
@[gcongr] lemma nuHi_le_nuHi (h : I ≤ J) : I.nuHi ≤ J.nuHi := Real.exp_le_exp.mpr h.2

@[gcongr] lemma dNu_le_dNu (h : I ≤ J) : I.dNu ≤ J.dNu :=
  sub_le_sub (nuHi_le_nuHi h) (nuLo_le_nuLo h)

variable (I)

lemma lo_add_ell : I.lo + I.ell = I.hi := by simp [ell]
lemma hi_sub_ell : I.hi - I.ell = I.lo := by simp [ell]

lemma ell_lt_one : I.ell < 1 := I.ell_le.trans_lt (by norm_num)

/-- Rewrite upper in terms of lower frequency. -/
lemma nuHi_eq : I.nuHi = I.nuLo * Real.exp I.ell := by
  rw [nuLo, ← Real.exp_add, lo_add_ell]
  rfl

lemma nuLo_eq : I.nuLo = I.nuHi * Real.exp (-I.ell) := by
  rw [nuHi, ← Real.exp_add, ← sub_eq_add_neg, hi_sub_ell]
  rfl

lemma dNu_eq : I.dNu = I.nuLo * (Real.exp I.ell - 1) := by
  rw [mul_sub, mul_one, ← nuHi_eq, dNu]

lemma nuLo_mul_ell_lt_dNu : I.nuLo * I.ell < I.dNu := by
  rw [dNu_eq, mul_lt_mul_iff_right₀ I.nuLo_pos, lt_sub_iff_add_lt]
  exact Real.add_one_lt_exp I.ell_pos.ne'

lemma dNu_lt_nuHi_mul_ell : I.dNu < I.nuHi * I.ell := by
  rw [dNu, nuLo_eq, ← mul_one_sub, mul_lt_mul_iff_right₀ I.nuHi_pos]
  linarith only [Real.add_one_lt_exp (neg_ne_zero.mpr I.ell_pos.ne')]

lemma avgNu_mul_ell : I.avgNu * I.ell = I.dNu := div_mul_cancel₀ _ I.ell_pos.ne'

lemma nuLo_lt_avgNu : I.nuLo < I.avgNu :=
  (lt_div_iff₀ I.ell_pos).mpr I.nuLo_mul_ell_lt_dNu

lemma avgNu_lt_nuHi : I.avgNu < I.nuHi :=
  (div_lt_iff₀ I.ell_pos).mpr I.dNu_lt_nuHi_mul_ell

/-- This rough estimate is often convenient for comparing slot costs. -/
lemma exp_lt_two {e : ℝ} (h : e ≤ 0.54) : Real.exp e < 2 :=
  (Real.exp_le_exp.mpr h).trans_lt <|
    (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt (by norm_num)

lemma nuHi_lt_two_mul_nuLo : I.nuHi < 2 * I.nuLo := by
  rw [nuHi_eq, mul_comm 2, mul_lt_mul_iff_right₀ I.nuLo_pos]
  exact exp_lt_two I.ell_le

lemma dNu_lt : I.dNu < 2 * I.nuLo * I.ell :=
  I.dNu_lt_nuHi_mul_ell.trans
    (mul_lt_mul_of_pos_right I.nuHi_lt_two_mul_nuLo I.ell_pos)

lemma nuHi_lt : I.nuHi < I.nuLo * (1 + 2 * I.ell) := by
  have h := I.dNu_lt
  rw [dNu] at h
  linarith only [h]

lemma nuLo_translate (t : ℝ) : (I.translate t).nuLo = I.nuLo * Real.exp t :=
  Real.exp_add _ _

lemma nuHi_translate (t : ℝ) : (I.translate t).nuHi = I.nuHi * Real.exp t :=
  Real.exp_add _ _

lemma dNu_translate (t : ℝ) : (I.translate t).dNu = I.dNu * Real.exp t := by
  rw [dNu, dNu, nuLo_translate, nuHi_translate, sub_mul]

lemma avgNu_translate (t : ℝ) : (I.translate t).avgNu = I.avgNu * Real.exp t := by
  rw [avgNu, avgNu, dNu_translate, ell_translate, div_mul_eq_mul_div]

/-- Useful constraints to feed inequality tactics. -/
lemma bounds : 0 < I.ell ∧ I.ell ≤ 0.54 ∧ 0 < I.nuLo ∧ I.nuLo < I.avgNu ∧
    I.avgNu < I.nuHi ∧ I.nuHi < 2 * I.nuLo ∧ I.nuHi < I.nuLo * (1 + 2 * I.ell) ∧
    I.avgNu * I.ell = I.dNu :=
  ⟨I.ell_pos, I.ell_le, I.nuLo_pos, I.nuLo_lt_avgNu, I.avgNu_lt_nuHi,
    I.nuHi_lt_two_mul_nuLo, I.nuHi_lt, I.avgNu_mul_ell⟩

end Band

namespace Box

variable {A B : Box} {I : Band} {t : ℝ}

@[gcongr] lemma band_le_band (h : A ≤ B) : A.band ≤ B.band := h.1
@[gcongr] lemma h_le_h (h : A ≤ B) : A.h ≤ B.h := h.2

@[gcongr] lemma mass_le_mass (h : A ≤ B) : A.mass ≤ B.mass :=
  mul_le_mul h.2 (Band.ell_le_ell h.1) A.ell_pos.le B.h_nonneg

@[gcongr] lemma vol_le_vol (h : A ≤ B) : A.vol ≤ B.vol :=
  mul_le_mul h.2 (Band.dNu_le_dNu h.1) A.dNu_pos.le B.h_nonneg

lemma mass_eq_zero : A.mass = 0 ↔ A.h = 0 :=
  mul_eq_zero.trans (or_iff_left A.ell_pos.ne')

lemma vol_eq_zero : A.vol = 0 ↔ A.h = 0 :=
  mul_eq_zero.trans (or_iff_left A.dNu_pos.ne')

@[simp] lemma translate_le_translate_iff (t : ℝ) : A.translate t ≤ B.translate t ↔ A ≤ B := by
  simp [le_def]

@[gcongr] lemma translate_le_translate (h : A ≤ B) (t : ℝ) : A.translate t ≤ B.translate t :=
  (translate_le_translate_iff t).mpr h

@[simp] lemma translate_neg_translate (A : Box) (t : ℝ) :
    (A.translate t).translate (-t) = A := by simp [translate_translate]

@[simp] lemma translate_translate_neg (A : Box) (t : ℝ) :
    (A.translate (-t)).translate t = A := by simp [translate_translate]

lemma translate_le_iff (t : ℝ) : A.translate t ≤ B ↔ A ≤ B.translate (-t) := by
  rw [← translate_le_translate_iff (-t), translate_neg_translate]

lemma le_translate_iff (t : ℝ) : A ≤ B.translate t ↔ A.translate (-t) ≤ B := by
  rw [translate_le_iff, neg_neg]

lemma box_le : I.box t ≤ B ↔ I ≤ B.band ∧ t ≤ B.h := by
  simp only [le_def, Band.band_box, Band.h_box, max_le_iff, and_iff_left B.h_nonneg]

@[gcongr] lemma box_le_box {J : Band} {u : ℝ} (h : I ≤ J) (g : t ≤ u) :
    I.box t ≤ J.box u := ⟨h, max_le_max g le_rfl⟩

lemma box_le_box_iff {J : Band} {u : ℝ} (hu : 0 ≤ u) :
    I.box t ≤ J.box u ↔ I ≤ J ∧ t ≤ u := by simp [box_le, max_eq_left hu]

lemma band_box_le (g : t ≤ B.h) : B.band.box t ≤ B := box_le.mpr ⟨le_rfl, g⟩

lemma le_band_box (g : B.h ≤ t) : B ≤ B.band.box t :=
  ⟨le_rfl, g.trans (le_max_left _ _)⟩

lemma translate_box (I : Band) (h t : ℝ) :
    (I.box h).translate t = (I.translate t).box h := rfl

variable (B)

lemma withBand_eq_box (I : Band) : B.withBand I = I.box B.h :=
  (box_h _).symm

lemma vol_translate (t : ℝ) : (B.translate t).vol = B.vol * Real.exp t := by
  rw [vol, vol, band_translate, h_translate, Band.dNu_translate, mul_assoc]

lemma avgNu_mul_mass : B.avgNu * B.mass = B.vol := by
  rw [mass, vol, mul_left_comm, Band.avgNu_mul_ell]

lemma le_vol : B.nuLo * B.mass ≤ B.vol := by
  rw [← avgNu_mul_mass]
  exact mul_le_mul_of_nonneg_right B.nuLo_lt_avgNu.le B.mass_nonneg

lemma vol_le : B.vol ≤ B.nuHi * B.mass := by
  rw [← avgNu_mul_mass]
  exact mul_le_mul_of_nonneg_right B.avgNu_lt_nuHi.le B.mass_nonneg

lemma vol_le_two_mul : B.vol ≤ 2 * B.nuLo * B.mass :=
  B.vol_le.trans (mul_le_mul_of_nonneg_right B.nuHi_lt_two_mul_nuLo.le B.mass_nonneg)

lemma mass_le_h : B.mass ≤ B.h :=
  mul_le_of_le_one_right B.h_nonneg B.ell_lt_one.le

end Box
end OAI.NumberTheory.BSD.RADCOM

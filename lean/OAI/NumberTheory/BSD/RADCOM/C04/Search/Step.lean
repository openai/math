module
public import OAI.NumberTheory.ShaFiniteness.Flags.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory
universe u

/-- Endpoints for an interval; the ordering hypothesis is kept separate
for convenience (often only holds for sufficiently large indices). -/
structure Step (L : Type*) where
  lo : L
  hi : L

namespace Step

variable {L : Type u} [RankLat L]

def full : Step L := ⟨⊥, ⊤⟩

def Valid (s : Step L) : Prop := s.lo ≤ s.hi

def Inside (s t : Step L) : Prop := t.lo ≤ s.lo ∧ s.hi ≤ t.hi

def Apart (s t : Step L) : Prop := s.hi ≤ t.lo ∨ t.hi ≤ s.lo

def grade (s : Step L) (x : L) : L := s.lo ⊔ (s.hi ⊓ x)

def diff (s : Step L) (f : L → ℝ) : ℝ := f s.hi - f s.lo

def rank (s : Step L) : ℝ := s.diff len

/-- Meet is preserved on grading these two cuts. -/
def Clean (s : Step L) (x y : L) : Prop := s.grade (x ⊓ y) = s.grade x ⊓ s.grade y

variable {s t r : Step L} {x y : L}

lemma full_valid : (full : Step L).Valid := bot_le

lemma inside_full (s : Step L) : s.Inside full := ⟨bot_le, le_top⟩

lemma inside_self (s : Step L) : s.Inside s := ⟨le_rfl, le_rfl⟩

lemma Inside.trans (h : s.Inside t) (k : t.Inside r) : s.Inside r :=
  ⟨k.1.trans h.1, h.2.trans k.2⟩

lemma Apart.symm (h : s.Apart t) : t.Apart s := Or.symm h

lemma Apart.left (h : s.Apart t) (k : r.Inside s) : r.Apart t :=
  Or.imp (k.2.trans ·) (·.trans k.1) h

lemma Apart.right (h : s.Apart t) (k : r.Inside t) : s.Apart r :=
  (h.symm.left k).symm

lemma Valid.rank_nonneg (h : s.Valid) : 0 ≤ s.rank := sub_nonneg.mpr (len_mono h)

lemma full_rank : (full : Step L).rank = total L := by
  simp [full, rank, diff]

lemma lo_grade (s : Step L) (x) : s.lo ≤ s.grade x := le_sup_left

lemma Valid.grade_hi (h : s.Valid) (x) : s.grade x ≤ s.hi := sup_le h inf_le_left

lemma grade_mono (s : Step L) : Monotone s.grade :=
  fun _ _ h => sup_le_sup le_rfl (inf_le_inf le_rfl h)

lemma full_grade (x : L) : full.grade x = x := by simp [full, grade]

lemma grade_low (h : x ≤ s.lo) : s.grade x = s.lo :=
  sup_eq_left.mpr (inf_le_right.trans h)

lemma grade_bot (s : Step L) : s.grade ⊥ = s.lo := grade_low bot_le

lemma Valid.grade_high (h : s.Valid) (hx : s.hi ≤ x) : s.grade x = s.hi := by
  rw [grade, inf_eq_left.mpr hx, sup_eq_right.mpr h]

lemma grade_fix (lo : s.lo ≤ x) (hi : x ≤ s.hi) : s.grade x = x := by
  rw [grade, inf_eq_right.mpr hi, sup_eq_right.mpr lo]

lemma Valid.grade_comp (h : s.Valid) (k : s.Inside t) (x) :
    s.grade (t.grade x) = s.grade x := by
  unfold grade
  rw [inf_comm s.hi, sup_inf_assoc_of_le _ (k.1.trans h), ← sup_assoc, sup_eq_left.mpr k.1,
    inf_comm _ s.hi, ← inf_assoc, inf_eq_left.mpr k.2]

lemma Clean.symm (c : s.Clean x y) : s.Clean y x := by
  rw [Clean, inf_comm y, c, inf_comm]

lemma clean_le (h : x ≤ y) : s.Clean x y := by
  rw [Clean, inf_eq_left.mpr h, inf_eq_left.mpr (s.grade_mono h)]

lemma clean_low (hx : x ≤ s.lo) (y) : s.Clean x y := by
  rw [Clean, grade_low (inf_le_left.trans hx), grade_low hx, inf_eq_left.mpr (lo_grade ..)]

lemma Valid.clean_high (h : s.Valid) (hx : s.lo ≤ x) (y) : s.Clean x y := by
  rw [Clean, grade, grade, sup_eq_right.mpr (le_inf h hx), grade,
    inf_comm _ (s.lo ⊔ _), sup_inf_assoc_of_le _ (le_inf h hx)]
  rw [inf_comm (s.hi ⊓ y), inf_assoc, inf_left_comm x s.hi, ← inf_assoc s.hi s.hi, inf_idem]

lemma Valid.len_grade (h : s.Valid) (x) :
    len (s.grade x) - len s.lo = len (s.hi ⊓ x) - len (s.lo ⊓ x) := by
  have := len_val s.lo (s.hi ⊓ x)
  rw [← inf_assoc, inf_eq_left.mpr h] at this
  rw [grade]
  linarith

lemma Clean.len_sub (h : s.Clean x y) (v : s.Valid) :
    len (s.grade x ⊓ y) - len (s.lo ⊓ y) =
    len (s.hi ⊓ x ⊓ y) - len (s.lo ⊓ x ⊓ y) := by
  have e := v.len_grade (s.grade x ⊓ y)
  rw [v.clean_high (s.lo_grade x) y, v.grade_comp (inside_self _) x,
    ← h, v.len_grade] at e
  rw [← inf_assoc _ (s.grade x), inf_eq_right.mpr (v.grade_hi _),
    ← inf_assoc _ (s.grade x), inf_eq_left.mpr (s.lo_grade _)] at e
  rw [← e, inf_assoc, inf_assoc]

end Step

variable [FlagTheory.{u}] {L : Type u} [RankLat L]

def bill (f : F L) (x : L) : ℝ := pair (indic x) f

lemma bill_bot (f : F L) : bill f ⊥ = 0 := by
  change pair (ind ⊥) f = 0
  rw [ind_bot]; simp

lemma bill_top (f : F L) : bill f ⊤ = len f := by
  change pair (ind ⊤) f = _
  rw [ind_top]; simp

lemma bill_anchor (a : ℝ) (x : L) : bill (anchor a) x = a * len x := by
  simp [bill, indic]

lemma bill_indic (y x : L) : bill (indic y) x = len (x ⊓ y) :=
  pair_ind (X := F L) x y

lemma bill_sup (f : F L) (x y : L) :
    bill f x + bill f y ≤ bill f (x ⊓ y) + bill f (x ⊔ y) := by
  have := pair_supermod (indic x) (indic y) f
  unfold indic at this
  rw [← ind_inf, ← ind_sup] at this
  exact this

abbrev B01 (f : F L) := InCap 0 1 f

lemma b01_indic (x : L) : B01 (indic x) :=
  ⟨by simpa using ind_nonneg (X := F L) x,
   by rw [← ind_top]; exact ind_mono le_top⟩

abbrev UnitBand : Set ℝ := Set.Ioc 0 1

lemma cut_indic (x : L) {t} (ht : t ∈ UnitBand) : cut (indic x) t = x := by
  simp [indic, cut_ind, not_le.mpr ht.1, ht.2]

variable {s r : Step L} {f g : F L}

lemma B01.low (h : B01 f) {t} (ht : t ≤ 0) : cut f t = ⊤ := by
  have := le_iff_cut.mp h.1 t
  simpa only [cut_anchor, ite_eq_left ht, top_le_iff] using this

lemma B01.high (h : B01 f) {t} (ht : ¬t ≤ 1) : cut f t = ⊥ := by
  have := le_iff_cut.mp h.2 t
  simpa only [cut_anchor, ite_eq_right ht, le_bot_iff] using this

/-- A small unit-interval integration notation. -/
def Area (f : ℝ → ℝ) (x : ℝ) : Prop :=
  IntegrableOn f UnitBand volume ∧ (∫ t in UnitBand, f t) = x

namespace Area

section
omit [FlagTheory]
variable {p q : ℝ → ℝ} {a b : ℝ}

lemma eq (h : Area p a) (k : Area q b) (same : ∀ t ∈ UnitBand, p t = q t) : a = b := by
  rw [← h.2, ← k.2]
  exact setIntegral_congr_fun measurableSet_Ioc (fun t => same t)

lemma le (h : Area p a) (k : Area q b) (cmp : ∀ t ∈ UnitBand, p t ≤ q t) : a ≤ b := by
  rw [← h.2, ← k.2]
  exact setIntegral_mono_on h.1 k.1 measurableSet_Ioc cmp

lemma sub (h : Area p a) (k : Area q b) : Area (fun t => p t - q t) (a - b) :=
  ⟨h.1.sub k.1, by rw [integral_sub h.1 k.1, h.2, k.2]⟩

lemma mul (c : ℝ) (h : Area p a) : Area (fun t => c * p t) (c * a) :=
  ⟨h.1.const_mul _, by rw [integral_const_mul, h.2]⟩

lemma through {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (c) :
    Area ((Set.Iic u).indicator (fun _ => c)) (u * c) := by
  refine ⟨IntegrableOn.indicator (integrableOn_const (by simp [UnitBand])) measurableSet_Iic, ?_⟩
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hu.2,
    setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hu.1, smul_eq_mul]

end

lemma layers (hf : B01 f) (g : F L) : Area (fun t => bill g (cut f t)) (pair f g) := by
  have e : layer (fun x => pair (ind x) g) f =
      UnitBand.indicator (fun t => bill g (cut f t)) := by
    funext t
    unfold layer
    split
    · rename_i ht
      rw [Set.indicator_of_notMem (fun h => (not_lt.mpr ht) h.1), hf.low ht, sub_self]
    · rename_i ht
      rw [sub_zero]
      by_cases h : t ≤ 1
      · rw [Set.indicator_of_mem (show t ∈ UnitBand from ⟨lt_of_not_ge ht, h⟩)]; rfl
      · rw [Set.indicator_of_notMem (fun k => h k.2), hf.high h]
        exact bill_bot g
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff measurableSet_Ioc, ← e]
    exact integrable_layer_pair f g
  · rw [← integral_indicator measurableSet_Ioc, ← e]
    exact integral_layer_pair f g

lemma stake (hf : B01 f) (x : L) :
    Area (fun t => len (x ⊓ cut f t)) (bill f x) := by
  rw [bill, pair_comm]
  have e : (fun t => len (x ⊓ cut f t)) = (fun t => bill (indic x) (cut f t)) := by
    funext t
    rw [bill_indic, inf_comm x]
  rw [e]
  exact layers hf _

lemma diff (hf : B01 f) (s : Step L) :
    Area (fun t => len (s.hi ⊓ cut f t) - len (s.lo ⊓ cut f t)) (s.diff (bill f)) :=
  (stake hf s.hi).sub (stake hf s.lo)

end Area

namespace Step

lemma Valid.diff_mono (v : s.Valid) (h : f ≤ g) :
    s.diff (bill f) ≤ s.diff (bill g) :=
  pair_mono_diff (ind_mono (X := F L) v) h

lemma diff_anchor (s : Step L) (a : ℝ) : s.diff (bill (anchor a)) = a * s.rank := by
  rw [rank, diff, bill_anchor, bill_anchor, ← mul_sub]
  rfl

lemma full_diff (f : F L) : full.diff (bill f) = len f := by
  simp [full, diff, bill_top, bill_bot]

/-- Full grade on every positive level through a. -/
def Solid (s : Step L) (f : F L) (a : ℝ) : Prop :=
  ∀ t ∈ UnitBand, t ≤ a → s.grade (cut f t) = s.hi

def Dark (s : Step L) (f : F L) : Prop :=
  ∀ t ∈ UnitBand, s.grade (cut f t) = s.lo

def Same (s : Step L) (f g : F L) : Prop :=
  ∀ t ∈ UnitBand, s.grade (cut f t) = s.grade (cut g t)

lemma Solid.diff {a : ℝ} (h : s.Solid f a) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (v : s.Valid) (hf : B01 f) :
    a * s.rank ≤ s.diff (bill f) := by
  apply (Area.through ha _).le (Area.diff hf s)
  intro t ht
  rw [← v.len_grade]
  by_cases k : t ∈ Set.Iic a
  · rw [Set.indicator_of_mem k, h t ht k]
    exact le_rfl
  · rw [Set.indicator_of_notMem k]
    exact sub_nonneg.mpr (len_mono (lo_grade ..))

lemma Same.diff (h : s.Same f g) (v : s.Valid) (hf : B01 f) (hg : B01 g) :
    s.diff (bill f) = s.diff (bill g) := by
  apply (Area.diff hf s).eq (Area.diff hg s)
  intro t ht
  rw [← v.len_grade, ← v.len_grade, h t ht]

lemma Dark.diff (h : s.Dark f) (v : s.Valid) (hf : B01 f) :
    s.diff (bill f) = 0 := by
  rw [← (Area.diff hf s).2]
  calc
    _ = ∫ _ in UnitBand, (0 : ℝ) := by
      exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => by
        rw [← v.len_grade, h _ ht, sub_self])
    _ = 0 := by simp

/-- A graded flag, with a high score inserted at the bottom. -/
def piece (s : Step L) (f : F L) : F L :=
  indic s.lo ⊔ (indic s.hi ⊓ f)

lemma b01_piece (s : Step L) (hf : B01 f) : B01 (s.piece f) :=
  (b01_indic _).sup ((b01_indic _).inf hf)

lemma cut_piece (s : Step L) (f) {t} (ht : t ∈ UnitBand) :
    cut (s.piece f) t = s.grade (cut f t) := by
  rw [piece, cut_sup, cut_inf, cut_indic _ ht, cut_indic _ ht]
  rfl

/-- Covariance with the increment of the graded score. -/
def earn (s : Step L) (f g : F L) : ℝ :=
  pair (s.piece f) g - bill g s.lo

lemma earn_mono (s : Step L) (f : F L) {g g'} (h : g ≤ g') : s.earn f g ≤ s.earn f g' :=
  pair_mono_diff le_sup_left h

def Exact (s : Step L) (f g : F L) : Prop :=
  ∀ t ∈ UnitBand, ∀ u ∈ UnitBand, s.Clean (cut f t) (cut g u)

lemma exact_self (s : Step L) (f : F L) : s.Exact f f := by
  intro t _ u _
  rcases le_total t u with h | h
  · exact (clean_le ((isFil_cut f).anti h)).symm
  · exact clean_le ((isFil_cut f).anti h)

/-- g has cuts (through (0,1]) comparable with step bottom. -/
def Sorted (s : Step L) (g : F L) : Prop :=
  ∀ t ∈ UnitBand, s.lo ≤ cut g t ∨ cut g t ≤ s.lo

lemma exact_sorted (v : s.Valid) (h : s.Sorted g) (f) : s.Exact f g := by
  intro _ _ u hu
  rcases h u hu with hi | lo
  · exact (v.clean_high hi _).symm
  · exact (clean_low lo _).symm

/-- Telescoping formula under exactness. -/
lemma Exact.earn (h : s.Exact f g) (v : s.Valid) (hf : B01 f) (hg : B01 g) :
    s.earn f g = s.diff (fun x => pair (indic x ⊓ f) g) := by
  apply ((Area.layers (s.b01_piece hf) g).sub (Area.layers (b01_indic _) g)).eq
    ((Area.layers ((b01_indic _).inf hf) g).sub (Area.layers ((b01_indic _).inf hf) g))
  intro t ht
  rw [cut_piece _ _ ht, cut_inf, cut_inf, cut_indic _ ht, cut_indic _ ht]
  apply ((Area.stake hg _).sub (Area.stake hg _)).eq
    ((Area.stake hg _).sub (Area.stake hg _))
  intro u hu
  exact (h t ht u hu).len_sub v

/-- Save a piece of the deficit wherever a lower bound on the grade score is known. -/
lemma Solid.earn {a b : ℝ} (h : s.Solid f a) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (v : s.Valid) (hf : B01 f) (hg : g ≤ anchor b) :
    s.earn f g ≤ b * s.diff (bill f) - a * (b * s.rank - s.diff (bill g)) := by
  apply ((Area.layers (s.b01_piece hf) g).sub (Area.layers (b01_indic _) g)).le
    (((Area.diff hf s).mul b).sub (Area.through ha _))
  intro t ht
  rw [cut_piece _ _ ht, cut_indic _ ht, ← v.len_grade]
  by_cases k : t ∈ Set.Iic a
  · rw [Set.indicator_of_mem k, h _ ht k]
    exact le_of_eq (by unfold rank Step.diff; ring)
  · rw [Set.indicator_of_notMem k, sub_zero]
    rw [mul_sub, ← bill_anchor, ← bill_anchor]
    exact pair_mono_diff (ind_mono (X := F L) (lo_grade ..)) hg

lemma earn_le {b : ℝ} (v : s.Valid) (hf : B01 f) (hg : g ≤ anchor b) :
    s.earn f g ≤ b * s.diff (bill f) := by
  have h : s.Solid f 0 := fun _ ht le => False.elim (ht.1.not_ge le)
  simpa using h.earn ⟨le_rfl, zero_le_one⟩ v hf hg

end Step

end OAI.NumberTheory.BSD.RADCOM.Find.Search

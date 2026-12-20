module

public import OAI.NumberTheory.HeckeWeil.AR.Flags
public import OAI.NumberTheory.HeckeWeil.AR.WBT

/-!
# Reading levels (elementary)

Basic API for `Flags`: order, regularity from `IsFil`, comparisons to anchors,
indicator embedding. See `CutLaw` for more.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set

variable {X : Type*} [Flags X] {x y : X} {U V : Obj X} {a b t : ℝ}

lemma cut_ext (h : ∀ t, cut x t = cut y t) : x = y :=
  le_antisymm (le_iff_cut.mpr fun t => (h t).le) (le_iff_cut.mpr fun t => (h t).ge)

lemma cut_mono (h : x ≤ y) (t : ℝ) : cut x t ≤ cut y t := le_iff_cut.mp h t

lemma antitone_cut (x : X) : Antitone (cut x) := (isFil_cut x).anti
lemma cut_left (x : X) (t : ℝ) : ContinuousWithinAt (cut x) (Iic t) t :=
  (isFil_cut x).left t

lemma cut_assemble {f : ℝ → Obj X} (hf : IsFil f) : cut (assemble X f) = f := by
  simp only [assemble, dite_eq_left hf]
  exact (exists_cut f hf).choose_spec

@[simp] lemma assemble_cut (x : X) : assemble X (cut x) = x :=
  cut_ext (congrFun (cut_assemble (isFil_cut x)))

lemma cut_anchor (a t : ℝ) :
    cut (anchor a : X) t = if t ≤ a then ⊤ else ⊥ := by
  simp [anchor, cut_shift, cut_zero]

lemma anchor_le_iff : anchor t ≤ x ↔ cut x t = ⊤ := by
  rw [le_iff_cut]
  constructor
  · intro h; simpa [cut_anchor] using h t
  · intro h s
    rw [cut_anchor]
    split
    · exact h.ge.trans (antitone_cut x ‹_›)
    · exact bot_le

lemma le_anchor_iff : x ≤ anchor a ↔ ∀ t, a < t → cut x t = ⊥ := by
  rw [le_iff_cut]
  constructor
  · intro h t ht
    simpa [cut_anchor, not_le.mpr ht] using h t
  · intro h t
    rw [cut_anchor]
    split
    · exact le_top
    · exact (h t (not_le.mp ‹_›)).le

lemma InCap.cut_top (hx : InCap a b x) (ht : t ≤ a) : cut x t = ⊤ :=
  anchor_le_iff.mp ((anchor_mono ht).trans hx.1)

lemma InCap.cut_bot (hx : InCap a b x) (ht : b < t) : cut x t = ⊥ :=
  le_anchor_iff.mp hx.2 _ ht

lemma cut_ind_of_mem (U : Obj X) (ht : 0 < t) (ht' : t ≤ 1) : cut (ind U) t = U := by
  rw [cut_ind, ite_eq_right (not_le.mpr ht), ite_eq_left ht']

@[simp] lemma cut_ind_one (U : Obj X) : cut (ind U) 1 = U :=
  cut_ind_of_mem _ zero_lt_one le_rfl

@[simp] lemma ind_le_ind_iff : ind U ≤ ind V ↔ U ≤ V := by
  constructor
  · intro h; simpa using cut_mono h 1
  · intro h
    rw [le_iff_cut]
    intro t
    rw [cut_ind, cut_ind]
    split_ifs <;> first | exact h | exact le_rfl

lemma ind_mono : Monotone (ind : Obj X → X) :=
  fun _ _ => ind_le_ind_iff.mpr

@[simp] lemma ind_inj : ind U = ind V ↔ U = V := by
  rw [le_antisymm_iff, ind_le_ind_iff, ind_le_ind_iff, ← le_antisymm_iff]

@[simp] lemma ind_bot : ind (⊥ : Obj X) = 0 := by
  apply cut_ext; intro t; simp [cut_ind, cut_zero]

@[simp] lemma ind_top : ind (⊤ : Obj X) = anchor 1 := by
  apply cut_ext; intro t
  rw [cut_ind, cut_anchor]
  rcases le_total t 0 with h | _
  · rw [ite_eq_left h, ite_eq_left (h.trans zero_le_one)]
  · split_ifs <;> first | rfl | exfalso; linarith

lemma ind_nonneg (U : Obj X) : 0 ≤ ind U := by
  rw [← ind_bot, ind_le_ind_iff]
  exact bot_le

lemma ind_le_one (U : Obj X) : ind U ≤ anchor 1 := by
  rw [← ind_top, ind_le_ind_iff]
  exact le_top

lemma inCap_ind (U : Obj X) : InCap 0 1 (ind U) :=
  ⟨by simpa using ind_nonneg U, ind_le_one U⟩

lemma cut_dil_ind (U : Obj X) (s t : ℝ) :
    cut (dil s (ind U)) t = if t ≤ 0 then ⊤ else if t ≤ s then U else ⊥ := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h, cut_zero]
    split
    · rfl
    · rw [ite_eq_right (fun k => (show ¬ t ≤ 0 from ‹_›) (k.trans h))]
  · simp [cut_dil h, cut_ind, div_le_iff₀ h]

lemma dil_ind_le (hs : 0 < a) (hx : 0 ≤ x) :
    dil a (ind U) ≤ x ↔ U ≤ cut x a := by
  constructor
  · intro h
    simpa [cut_dil_ind, not_le.mpr hs] using cut_mono h a
  · intro h
    rw [le_iff_cut]
    intro t
    rw [cut_dil_ind]
    split
    · exact (anchor_le_iff.mp ((anchor_nonpos ‹_›).trans hx)).ge
    split
    · exact h.trans (antitone_cut x ‹_›)
    · exact bot_le

end OAI.NumberTheory.HeckeWeil.AR

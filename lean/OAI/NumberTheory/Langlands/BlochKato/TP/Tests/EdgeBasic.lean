module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pole.Basic
public import OAI.NumberTheory.Langlands.Profile.Zoom

/-!
# Edge tests

A compact seam is read by a family of two-box tests. Each test uses a
*triangle* on independent anchor coordinates, with depths constrained
by lag (including the group variable). Pointwise version including equality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- Triangle admissibility. The edge coordinate is first endpoint times
inverse second endpoint. Widths are measured in slot units at the respective
endpoints; switching endpoints uses the dual profile. -/
structure Tests (F : Profile K) (X Y : Anchor K) : Prop where
  left : 0 ≤ X
  right : 0 ≤ Y
  bound (a b : TimeGroup K) : 0 < X a → 0 < Y b →
    X a ≤ F (a * b⁻¹) ∧ Y b ≤ F.dual (b * a⁻¹)

namespace Tests

variable {F G : Profile K} {X X' Y Y' : Anchor K}

lemma dual (h : Tests F X Y) : Tests F.dual Y X where
  left := h.right
  right := h.left
  bound a b ha hb := by rw [Profile.dual_dual]; exact (h.bound _ _ hb ha).symm

lemma dual_iff : Tests F.dual Y X ↔ Tests F X Y := ⟨fun h ↦ by simpa using h.dual, dual⟩

lemma mono (h : Tests F X Y) (hle : F ≤ G) : Tests G X Y where
  left := h.left
  right := h.right
  bound a b ha hb := by
    obtain ⟨h₁, h₂⟩ := h.bound _ _ ha hb
    exact ⟨h₁.trans (hle _), h₂.trans ((Profile.dual_le_dual_iff ..).mpr hle _)⟩

lemma smaller (h : Tests F X Y) (hx : X' ≤ X) (hy : Y' ≤ Y) (hX : 0 ≤ X') (hY : 0 ≤ Y') :
    Tests F X' Y' where
  left := hX
  right := hY
  bound a b ha hb := by
    obtain ⟨h₁, h₂⟩ := h.bound _ _ (ha.trans_le (hx _)) (hb.trans_le (hy _))
    exact ⟨(hx a).trans h₁, (hy b).trans h₂⟩

lemma zero_left (hy : 0 ≤ Y) : Tests F 0 Y := ⟨le_rfl, hy, by simp⟩
lemma zero_right (hx : 0 ≤ X) : Tests F X 0 := ⟨hx, le_rfl, by simp⟩

lemma zero_seam (h : Tests 0 X Y) : X = 0 ∨ Y = 0 := by
  by_cases e : X ≤ 0
  · exact .inl (le_antisymm e h.left)
  obtain ⟨a, ha⟩ := not_forall.mp e
  right
  refine le_antisymm ?_ h.right
  intro b
  exact le_of_not_gt fun hb ↦ ha (h.bound _ _ (lt_of_not_ge ha) hb).1

lemma scale (h : Tests F X Y) (t : ℝ≥0) :
    Tests (t • F) ((t : ℝ) • X) ((t : ℝ) • Y) where
  left := smul_nonneg t.2 h.left
  right := smul_nonneg t.2 h.right
  bound a b ha hb := by
    obtain ⟨h₁, h₂⟩ := h.bound a b (pos_of_mul_pos_right ha t.2) (pos_of_mul_pos_right hb t.2)
    rw [Profile.dual_smul]
    exact ⟨mul_le_mul_of_nonneg_left h₁ t.2, mul_le_mul_of_nonneg_left h₂ t.2⟩

lemma width_left (h : Tests F X Y) (hy : Y ≠ 0) : Anchor.width X ≤ F.mass := by
  obtain ⟨b, hb⟩ := not_forall.mp (show ¬ Y ≤ 0 from fun e ↦ hy (le_antisymm e h.right))
  have hem : (F.right b).mass = F.mass :=
    MeasureTheory.integral_mul_right_eq_self F b⁻¹
  rw [← hem]
  apply MeasureTheory.integral_mono X.integrable (F.right b).integrable
  intro a
  rcases (h.left a).eq_or_lt with e | ha
  · exact le_trans (le_of_eq e.symm) ((F.right b).nonneg _)
  exact (h.bound a b ha (lt_of_not_ge hb)).1

lemma add_scale {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : Tests F (r • X) (r • Y)) (h' : Tests G (s • X) (s • Y)) :
    Tests (F + G) ((r + s) • X) ((r + s) • Y) := by
  rcases hr.eq_or_lt with e | hr
  · rw [← e, zero_add]; exact h'.mono le_add_self
  rcases hs.eq_or_lt with e | hs
  · rw [← e, add_zero]; exact h.mono le_self_add
  refine ⟨?_, ?_, ?_⟩
  · rw [add_smul]; exact add_nonneg h.left h'.left
  · rw [add_smul]; exact add_nonneg h.right h'.right
  intro a b ha hb
  rw [Voice.smul_apply] at ha hb
  have hx := pos_of_mul_pos_right ha (add_pos hr hs).le
  have hy := pos_of_mul_pos_right hb (add_pos hr hs).le
  obtain ⟨i, j⟩ := h.bound a b (mul_pos hr hx) (mul_pos hr hy)
  obtain ⟨k, l⟩ := h'.bound a b (mul_pos hs hx) (mul_pos hs hy)
  rw [Profile.dual_add, add_smul, add_smul]
  exact ⟨add_le_add i k, add_le_add j l⟩

lemma right_shift (h : Tests F X Y) (z : TimeGroup K) : Tests F (X.right z) (Y.right z) where
  left x := h.left (x * z⁻¹)
  right x := h.right (x * z⁻¹)
  bound a b ha hb := by simpa [mul_assoc] using h.bound (a * z⁻¹) (b * z⁻¹) ha hb

end Tests

end OAI.NumberTheory.Langlands.BlochKato.TP

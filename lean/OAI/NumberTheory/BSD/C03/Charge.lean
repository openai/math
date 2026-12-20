module

public import OAI.NumberTheory.HeckeWeil.AR.Register
public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import OAI.NumberTheory.HeckeWeil.AR.Shift
import OAI.NumberTheory.HeckeWeil.AR.AngleAPI

public section
noncomputable section
open Filter

namespace OAI.NumberTheory.HeckeWeil.AR

variable {L X : Type*} [RankLat L] [ShiftLat X]

def specCharge (S : L → ℝ → X) (x : L) (z : X) : ℝ :=
  limUnder atTop fun b => b * len x - gap (S x (b - -b)) (shift z b)

namespace IsSpec

-- Avoid namespace conflicts with IsSpec.len
local notation "ℓ" => Len.len

variable {S : L → ℝ → X} (h : IsSpec S)
include h

variable {x y : L} {z w : X} {a b c t : ℝ}

private theorem expand_lo (x : L) (hc : c ≤ a) (ha : a ≤ b) (hz : anchor a ≤ z) :
    gap (S x (b - c)) (shift z (-c)) =
      gap (S x (b - a)) (shift z (-a)) := by
  have hl : anchor (a - c) ≤ shift z (-c) := by
    simpa only [shift_anchor, sub_eq_add_neg] using shift_mono (-c) hz
  have he := h.sup_anchor x (sub_nonneg.mpr hc) (show a - c ≤ b - c from sub_le_sub ha le_rfl)
  rw [show b - c - (a - c) = b - a by ring] at he
  rw [← gap_shift (S x (b - a)) _ (a - c), shift_shift, show -a + (a - c) = -c by ring, ← he]
  rw [gap_eq_sup, gap_eq_sup, sup_assoc, sup_eq_right.mpr hl]

private theorem expand_hi (x : L) (ha : a ≤ b) (hb : b ≤ c) (hz : z ≤ anchor b) :
    c * ℓ x - gap (S x (c - a)) (shift z (-a)) =
      b * ℓ x - gap (S x (b - a)) (shift z (-a)) := by
  have hu : shift z (-a) ≤ anchor (b - a) := by
    simpa only [shift_anchor, sub_eq_add_neg] using shift_mono (-a) hz
  have he := h.inf_anchor x (sub_nonneg.mpr ha) (show b - a ≤ c - a from sub_le_sub hb le_rfl)
  rw [gap_eq, gap_eq,
    h.len _ (sub_nonneg.mpr ha), h.len _ (sub_nonneg.mpr (ha.trans hb)),
    ← he, inf_assoc, inf_eq_right.mpr hu]
  ring

theorem specCharge_eq_gap (x : L) (ha : a ≤ b) (hz : InCap a b z) :
    specCharge S x z = b * ℓ x - gap (S x (b - a)) (shift z (-a)) := by
  unfold specCharge
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b] with c h₁ h₂
  have he := h.expand_lo x (neg_le.mp h₁) (ha.trans h₂) hz.1
  rw [neg_neg] at he
  rw [he, h.expand_hi x ha h₂ hz.2]

theorem specCharge_eq (x : L) (ha : a ≤ b) (hz : InCap a b z) :
    specCharge S x z = a * ℓ x + ℓ (S x (b - a) ⊓ shift z (-a)) := by
  rw [h.specCharge_eq_gap x ha hz, gap_eq, h.len x (sub_nonneg.mpr ha)]
  ring

theorem specCharge_eq_zero_based (x : L) (ht : 0 ≤ t) (hz : InCap 0 t z) :
    specCharge S x z = ℓ (S x t ⊓ z) := by
  simpa using h.specCharge_eq x ht hz

theorem specCharge_anchor (x : L) (t : ℝ) :
    specCharge S x (anchor t) = t * ℓ x := by
  rw [h.specCharge_eq_gap x le_rfl ⟨le_rfl, le_rfl⟩, sub_self,
    h.nonpos _ le_rfl, shift_anchor, add_neg_cancel, anchor_zero, gap_self, sub_zero]

theorem specCharge_zero (x : L) : specCharge S x 0 = 0 := by
  simpa using h.specCharge_anchor x 0

theorem specCharge_bot (hz : Capped z) : specCharge S ⊥ z = 0 := by
  obtain ⟨b, hb, h₁, _⟩ := hz.common hz
  have hlo : (0 : X) ≤ shift z (- -b) := by
    simpa [shift_anchor] using shift_mono (- -b) h₁.1
  rw [h.specCharge_eq_gap ⊥ (by linarith : -b ≤ b) h₁, len_bot, h.bot, gap_of_le hlo]
  ring

theorem specCharge_top (hz : Capped z) : specCharge S ⊤ z = ℓ z := by
  obtain ⟨b, hb, h₁, _⟩ := hz.common hz
  have hhi : shift z (- -b) ≤ anchor (b - -b) := by
    simpa [shift_anchor] using shift_mono (- -b) h₁.2
  have hbb : -b ≤ b := by linarith
  rw [h.specCharge_eq ⊤ hbb h₁, len_top, h.top (sub_nonneg.mpr hbb),
    inf_eq_right.mpr hhi, len_shift, h.rate]
  ring

theorem specCharge_shift (x : L) (hz : Capped z) (t : ℝ) :
    specCharge S x (shift z t) = specCharge S x z + t * ℓ x := by
  obtain ⟨b, hb, h₁, _⟩ := hz.common hz
  have hbb : -b ≤ b := by linarith
  rw [h.specCharge_eq x (add_le_add hbb le_rfl) (h₁.shift t), h.specCharge_eq x hbb h₁,
    add_sub_add_right_eq_sub, shift_shift, show t + -(-b + t) = - -b by ring]
  ring

theorem specCharge_gap (x : L) (hz : Capped z) (hw : Capped w) :
    specCharge S x z - specCharge S x w ≤ gap z w := by
  obtain ⟨b, hb, h₁, h₂⟩ := hz.common hw
  have hbb : -b ≤ b := by linarith
  rw [h.specCharge_eq_gap x hbb h₁, h.specCharge_eq_gap x hbb h₂]
  have htri := gap_triangle (S x (b - -b)) (shift z (- -b)) (shift w (- -b))
  rw [gap_shift] at htri
  linarith only [htri]

theorem specCharge_mono (x : L) (hz : Capped z) (hw : Capped w) (hle : z ≤ w) :
    specCharge S x z ≤ specCharge S x w :=
  sub_nonpos.mp ((h.specCharge_gap x hz hw).trans_eq (gap_of_le hle))

theorem specCharge_increasing (hxy : x ≤ y) (hz : Capped z) (hw : Capped w) (hle : z ≤ w) :
    specCharge S y z - specCharge S x z ≤ specCharge S y w - specCharge S x w := by
  obtain ⟨b, hb, h₁, h₂⟩ := hz.common hw
  have hbb : -b ≤ b := by linarith
  simp only [h.specCharge_eq_gap _ hbb h₁, h.specCharge_eq_gap _ hbb h₂]
  have hgap := gap_sort (S x (b - -b)) (S y (b - -b)) (shift w (- -b)) (shift z (- -b))
  rw [inf_eq_left.mpr (h.mono hxy _), sup_eq_right.mpr (h.mono hxy _),
    inf_eq_right.mpr (shift_mono _ hle), sup_eq_left.mpr (shift_mono _ hle)] at hgap
  linarith only [hgap]

theorem specCharge_step (hxy : x ≤ y) (hz : InCap a b z) :
    a * (ℓ y - ℓ x) ≤ specCharge S y z - specCharge S x z ∧
    specCharge S y z - specCharge S x z ≤ b * (ℓ y - ℓ x) := by
  constructor
  · simpa only [mul_sub, h.specCharge_anchor] using
      h.specCharge_increasing hxy (capped_anchor a) hz.capped hz.1
  · simpa only [mul_sub, h.specCharge_anchor] using
      h.specCharge_increasing hxy hz.capped (capped_anchor b) hz.2

theorem specCharge_bounds (x : L) (hz : InCap a b z) :
    a * ℓ x ≤ specCharge S x z ∧ specCharge S x z ≤ b * ℓ x := by
  simpa only [h.specCharge_bot hz.capped, len_bot, sub_zero] using
    h.specCharge_step (bot_le (a := x)) hz

theorem specCharge_variation (x y : L) (hz : Capped z) (hw : Capped w)
    (hle : z ≤ shift w t) (hge : w ≤ shift z t) :
    |(specCharge S x z - specCharge S x w) - (specCharge S y z - specCharge S y w)| ≤
      t * dist x y := by
  have hstep {x y : L} (hxy : x ≤ y) :
      |(specCharge S y z - specCharge S y w) - (specCharge S x z - specCharge S x w)| ≤
        t * gap y x := by
    have hu := h.specCharge_increasing hxy hz (hw.shift _) hle
    have hl := h.specCharge_increasing hxy hw (hz.shift _) hge
    rw [h.specCharge_shift _ hw, h.specCharge_shift _ hw] at hu
    rw [h.specCharge_shift _ hz, h.specCharge_shift _ hz] at hl
    rw [gap_of_ge hxy, mul_sub, abs_le]
    constructor <;> linarith only [hu, hl]
  have hlo := hstep (show x ⊓ y ≤ x from inf_le_left)
  have hhi := hstep (show x ⊓ y ≤ y from inf_le_right)
  rw [gap_inf] at hlo
  rw [gap_inf', abs_sub_comm] at hhi
  rw [dist_eq_d1, d1_eq, mul_add]
  exact (abs_sub_le ..).trans (add_le_add hlo hhi)

theorem specCharge_lip (x y : L) (hz : InCap (-t) t z) :
    |specCharge S x z - specCharge S y z| ≤ t * dist x y := by
  simpa only [h.specCharge_zero, sub_zero] using
    h.specCharge_variation x y hz.capped capped_zero hz.2 (le_shift_iff.mpr hz.1)

theorem continuous_specCharge (hz : Capped z) : Continuous (fun x => specCharge S x z) := by
  obtain ⟨b, hb, h₁, _⟩ := hz.common hz
  refine LipschitzWith.continuous (K := ⟨b, hb.le⟩) (LipschitzWith.of_dist_le_mul ?_)
  intro x y
  rw [Real.dist_eq]
  exact h.specCharge_lip x y h₁

theorem specCharge_defect_le (x y : L) (ha : a ≤ b) (hz : InCap a b z) :
    specCharge S x z + specCharge S y z -
      (specCharge S (x ⊓ y) z + specCharge S (x ⊔ y) z) ≤ defect S x y (b - a) := by
  simp only [h.specCharge_eq_gap _ ha hz, h.defect_sup x y (sub_nonneg.mpr ha)]
  have hgap := gap_sort (S x (b - a)) (S y (b - a)) (shift z (-a)) (shift z (-a))
  rw [inf_idem, sup_idem] at hgap
  have hlo := gap_mono_left
    (le_inf (h.mono (show x ⊓ y ≤ x from inf_le_left) (b - a)) (h.mono inf_le_right _))
    (shift z (-a))
  have hhi := gap_triangle (S (x ⊔ y) (b - a)) (S x (b - a) ⊔ S y (b - a)) (shift z (-a))
  linear_combination hgap + hlo + hhi - b * len_val x y

theorem specCharge_defect_eq (x y : L) (ht : 0 ≤ t) :
    let z := S x t ⊓ S y t
    specCharge S x z + specCharge S y z -
      (specCharge S (x ⊓ y) z + specCharge S (x ⊔ y) z) = defect S x y t := by
  intro z
  have hz : InCap 0 t z := (h.cap x ht).inf (h.cap y ht)
  have h₁ : z ≤ S x t := inf_le_left
  have h₂ : z ≤ S y t := inf_le_right
  have h₃ : S (x ⊓ y) t ≤ z := le_inf (h.mono inf_le_left _) (h.mono inf_le_right _)
  have h₄ : z ≤ S (x ⊔ y) t := h₁.trans (h.mono le_sup_left _)
  simp only [h.specCharge_eq_zero_based _ ht hz, inf_eq_right.mpr h₁, inf_eq_right.mpr h₂,
    inf_eq_left.mpr h₃, inf_eq_right.mpr h₄, h.len _ ht]
  unfold z defect
  ring

theorem specCharge_self (x : L) (ht : 0 ≤ t) :
    specCharge S x (S x t) = t * ℓ x := by
  rw [h.specCharge_eq_zero_based _ ht (h.cap _ ht), inf_idem, h.len _ ht]

end IsSpec

end OAI.NumberTheory.HeckeWeil.AR

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tidy.TidyLens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.Band

/-! Efficient pane operations. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3

open P2 Rect SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {b : Budget I}
variable {p d : I → Pole} {v : I → Place ℚ}
variable {A B : ∀ i, Pane (v i)}

namespace WidthOK

lemma pole_iff : WidthOK b p ↔ ScaledModerate b.v b.T (fun i => (p i).width⁺) := Iff.rfl

lemma pane_iff :
    WidthOK b (fun i => (A i).τ) ↔ ScaledModerate b.v b.T (fun i => (A i).depth.width) := by
  simp [pole_iff, show ∀ i, 0 ≤ (A i).depth.width from fun i =>
    Pole.width_nonneg (A i).depth_nonneg]

lemma band_iff {x y : I → ℝ} :
    WidthOK b (fun i => (Pane.band (v i) (x i) (y i)).τ) ↔
    ScaledModerate b.v b.T (fun i => (y i - x i)⁺) := by
  simp [pane_iff]

lemma band_shorter {x y z t : I → ℝ}
    (h : WidthOK b (fun i => (Pane.band (v i) (x i) (y i)).τ))
    (le : ∀ i, Set.Ico (z i) (t i) ⊆ Set.Ico (x i) (y i)) :
    WidthOK b (fun i => (Pane.band (v i) (z i) (t i)).τ) := by
  apply h.of_mass_le
  intro i
  simp only [Pole.mass_eq_width, Pane.width_τ, Pane.width_band_depth]
  rcases le_or_gt (t i) (z i) with ht | ht
  · rw [posPart_eq_zero.mpr (sub_nonpos.mpr ht)]
    exact posPart_nonneg _
  · obtain ⟨l,r⟩ := (Set.Ico_subset_Ico_iff ht).mp (le i)
    exact posPart_mono (sub_le_sub r l)

end WidthOK

variable {R : Type*} [Ring R] {S : I → Subring R} {L : Plot R}
variable {V W : ∀ i, Pole ⥤ RawOver (S i)}

namespace Tidy

variable (hW : Tidy L b W)
include hW

lemma pane_read (hp : WidthOK b p) (ha : WidthOK b (fun i => (A i).τ))
    (h : ∀ i, (A i).Fits (p i)) :
    L.GoodOver b (fun i => (A i).read (W i) (p i)) :=
  hW.read hp (A := fun i => (A i).lens) ha (fun i => (h i).lens)

lemma pane_move (ha : WidthOK b (fun i => (A i).τ)) (hb : WidthOK b (fun i => (B i).τ))
    (h : ∀ i, (A i).CanMove 0 (B i)) :
    L.GoodOver b (fun i => (A i).move (B i) (W i)) :=
  hW.pane_read ha hb (fun i => ((h i).below' (A i).below_τ).fits)

lemma pane_readIso_inv (hp : WidthOK b p) (h : ∀ i, (A i).Matches (p i))
    (hw : ∀ i, (p i).width = (A i).depth.width) :
    L.GoodOver b (fun i => (Pane.readIso (hW.binary i) (h i) (hw i)).inv) :=
  hW.readIso_inv hp (fun i => (h i).lens) hw

lemma crop {x y z t : I → ℝ}
    (h : WidthOK b (fun i => (Pane.band (v i) (x i) (y i)).τ))
    (g : WidthOK b (fun i => (Pane.band (v i) (z i) (t i)).τ)) :
    L.GoodOver b (fun i => Pane.crop (v i) (W i) (x i) (y i) (z i) (t i)) := by
  have m : WidthOK b (fun i => (Pane.band (v i) (min (x i) (t i)) (min (y i) (t i))).τ) := by
    apply h.band_shorter
    rintro i r ⟨hr,h'⟩
    rw [min_le_iff] at hr
    rw [lt_min_iff] at h'
    exact ⟨hr.resolve_right h'.2.not_ge, h'.1⟩
  exact (hW.pane_read h m (fun i => (Pane.below_band _ (min_le_left ..)).fits)).comp
    (hW.read m (A := fun i => Pane.back (v i) (z i) (t i)) g (fun i => Pane.mid_fit _))

end Tidy

lemma TidySat.onPane {f : ∀ i, Sat (V i) (W i) (d i)} (hf : TidySat L b f)
    (hW : Tidy L b W) (ha : WidthOK b (fun i => (A i).τ)) (hb : WidthOK b (fun i => (B i).τ))
    (h : ∀ i, (A i).CanMove (d i) (B i)) :
    L.GoodOver b (fun i => (f i).onPane (A i) (B i)) :=
  (hf.app_self ha).comp
    (hW.pane_read (ha.add hf.width) hb (fun i => ((h i).below (A i).below_τ).fits))

end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer

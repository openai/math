module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SwatchIso
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.PaletteOK

/-! # Unary splitting geometry -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Edge v is split as two complementary edges d and w, along axis i.
Here d has width exactly p (i.e., that of p), and p and a are disjoint. -/
structure BoxSplit (b : ℕ → ℝ) (i : ℕ) (a p : Pole K) (v d w : ℕ →₀ Pole K) : Prop where
  high : BoxHigh b d
  v_eq : v = d + Finsupp.single i a
  w_eq : w = v - Finsupp.single i p
  inf : a ⊓ p = 0
  width : Pole.width p = boxWidth b d i

variable {b : ℕ → ℝ}

namespace BoxSplit
variable {i : ℕ} {a p : Pole K} {v d w : ℕ →₀ Pole K}
variable (s : BoxSplit b i a p v d w)
include s

lemma nonneg : 0 ≤ a := s.inf ▸ inf_le_left (a := a) (b := p)

lemma le : d ≤ v :=
  s.v_eq.symm ▸ le_add_of_nonneg_right (Finsupp.single_nonneg.mpr s.nonneg)

lemma high_top : BoxHigh b v :=
  s.high.mono s.le

lemma width_top : boxWidth b v i = boxWidth b d i + Pole.width a := by
  rw [s.v_eq]
  simp [boxWidth,add_assoc]

lemma off_axis {j : ℕ} (hj : j ≠ i) : boxWidth b v j = boxWidth b d j := by
  rw [s.v_eq]
  simp [boxWidth,Ne.symm hj]

lemma symm : BoxSplit b i p a v w d := by
  have h : Pole.width a = boxWidth b w i := by
    have : boxWidth b w i = boxWidth b v i - Pole.width p := by
      rw [s.w_eq]
      simp [boxWidth, add_sub_assoc]
    rw [this,s.width_top,s.width]
    abel
  refine ⟨fun j => ?_, by rw [s.w_eq,sub_add_cancel], by rw [s.v_eq,add_sub_cancel_right],
    by rw [inf_comm]; exact s.inf,h⟩
  by_cases hj : j = i
  · rw [hj,← h]
    exact Pole.width_nonneg s.nonneg
  rw [s.w_eq]
  simpa [boxWidth,Ne.symm hj] using s.high_top j


lemma corner : d ⊓ w = d - Finsupp.single i p := by
  have he : Finsupp.single i p ⊓ Finsupp.single i a = 0 := by
    ext j : 1
    by_cases h : i = j
    · subst j; simp [inf_comm p,s.inf]
    · simp [h]
  rw [s.w_eq,s.v_eq,add_sub_right_comm]
  conv_lhs => lhs; rw [← sub_add_cancel d (Finsupp.single i p)]
  rw [← add_inf, he, add_zero]

lemma width_corner : boxWidth b (d ⊓ w) i = 0 := by
  rw [s.corner]
  have hp : Pole.width p = b i + Pole.width (d i) := s.width
  simp [boxWidth,hp]

end BoxSplit

lemma BoxHigh.split {d v : ℕ →₀ Pole K} (hd : BoxHigh b d)
    {i : ℕ} {a : Pole K} (ha : 0 ≤ a) (hv : v = d + Finsupp.single i a) :
    ∃ p w, BoxSplit b i a p v d w := by
  obtain ⟨t,h⟩ := fresh_bar ha
  have hs := h t le_rfl _ (hd i)
  exact ⟨_,_,hd,hv,rfl, (inf_comm ..).trans hs.2.1, hs.2.2⟩


lemma BoxHigh.induct {d : ℕ →₀ Pole K} (hd : BoxHigh b d)
    (P : (ℕ →₀ Pole K) → Prop) (h : P d)
    (hstep : ∀ {i a p v e w}, BoxSplit b i a p v e w → d ≤ e → P e → P v)
    {v} (hv : d ≤ v) : P v := by
  suffices k : ∀ z : ℕ →₀ Pole K, 0 ≤ z → P (d+z) by
    simpa using k _ (sub_nonneg.mpr hv)
  intro z
  induction z using Finsupp.induction with
  | zero => intro; simpa
  | single_add i a z hz _ ih =>
    have he : z i = 0 := by simpa using hz
    intro g
    have ha : 0 ≤ a := by simpa [he] using g i
    have hz : 0 ≤ z := by
      intro j
      by_cases hj : i = j
      · subst j; simp [he]
      · simpa [hj] using g j
    have l := le_add_of_nonneg_right (a := d) hz
    obtain ⟨_,_,s⟩ := (hd.mono l).split (i := i) ha rfl
    rw [add_comm _ z,← add_assoc]
    exact hstep s l (ih hz)

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP

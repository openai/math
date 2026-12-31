module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators.Pack
public import OAI.NumberTheory.Langlands.ScoreProd
public import OAI.NumberTheory.Langlands.IsoA.MapFlag
import OAI.NumberTheory.Langlands.ArrowSys.ArrowBasic
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Layers in generic score coordinates

Arrow comparisons on generic points are equivalent to subobject comparisons
on all their superlevel cuts at equal thresholds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Scene

variable {C : Ac.{0}} (S : Scene C) {X Y : C}

/-- A soft cut in a cone, by clipping to `[s,t]` and normalizing to `[0,1]`. -/
def ramp (x : S.P X) (s t : ℝ) : S.P X :=
  S.anchor X 0 ⊔ (dilate (t - s)⁻¹ (shift x (-s)) ⊓ S.anchor X 1)

theorem arr_ramp [S.IsCone] {x : S.P X} {y : S.P Y} {f : Mor X Y}
    (h : S.arrow.arr x f y) {s t : ℝ} (hst : s < t) :
    S.arrow.arr (S.ramp x s t) f (S.ramp y s t) :=
  S.arrow.arr_sup_sup (S.arr_anchor f 0)
    (S.arrow.arr_inf_inf
      (IsCone.arr_dilate (inv_pos.mpr (sub_pos.mpr hst)) (S.arr_shift (-s) h))
      (S.arr_anchor f 1))

namespace Indicators

open Geometry.Langlands

variable [RecognitionAPI.{0}] {S} [S.IsCone] (I : S.Indicators)

theorem ge_pack_ramp (x : S.P X) {s t : ℝ} (h : s < t) (r : ℝ) :
    (I.pack (S.ramp x s t)).ge r =
      if r ≤ 0 then ⊤ else if r ≤ 1 then (I.pack x).ge (r * (t-s) + s) else ⊥ := by
  rw [ramp, pack_sup, pack_inf, pack_dilate, pack_shift, pack_anchor, pack_anchor]
  have hp := inv_pos.mpr (sub_pos.mpr h)
  split_ifs with h₀ h₁ <;> simp [Score.ge_scale _ hp, *, div_inv_eq_mul]

theorem read_ge_le_ramp (x : S.P X) {s t : ℝ} (h : s < t) :
    I.lens.read ((I.pack x).ge t) ≤ S.ramp x s t := by
  rw [← I.pack_le_pack, pack_read]
  intro r
  rw [ge_pack_ramp I x h, Score2.toScore_ind, Score.ge_ind]
  split_ifs with _ h₁
  · exact le_rfl
  · apply (I.pack x).ge_antitone
    exact (le_sub_iff_add_le).mp (mul_le_of_le_one_left (sub_nonneg.mpr h.le) h₁)
  · exact le_rfl

theorem ramp_le_read_gt (x : S.P X) {s t : ℝ} (h : s < t) :
    S.ramp x s t ≤ I.lens.read ((I.pack x).gt s) := by
  rw [← I.pack_le_pack, pack_read]
  intro r
  rw [ge_pack_ramp I x h, Score2.toScore_ind, Score.ge_ind]
  split_ifs with h₀
  · exact le_rfl
  · apply (I.pack x).ge_le_gt
    exact lt_add_of_pos_left s (mul_pos (not_le.mp h₀) (sub_pos.mpr h))
  · exact le_rfl

theorem push_ge_le {x : S.P X} {y : S.P Y} {f : Mor X Y}
    (h : S.arrow.arr x f y) (t : ℝ) :
    (I.gen.map f).push ((I.pack x).ge t) ≤ (I.pack y).ge t := by
  rw [(I.pack y).ge_eq_iInf_gt]
  refine le_iInf₂ fun s hs => (I.lens.test ..).mpr ?_
  exact S.arrow.mono_right
    (S.arrow.anti_left (S.arr_ramp h hs) (I.read_ge_le_ramp x hs))
    (I.ramp_le_read_gt y hs)

theorem arr_ge {x : S.P X} {y : S.P Y} {f : Mor X Y}
    (h : S.arrow.arr x f y) (t : ℝ) :
    S.arrow.arr (I.lens.read ((I.pack x).ge t)) f (I.lens.read ((I.pack y).ge t)) :=
  (I.lens.test ..).mp (I.push_ge_le h t)

theorem read_ge_tr (e : IsoA X Y) (x : S.P X) (t : ℝ) :
    I.lens.read ((I.pack (S.arrow.tr e x)).ge t) =
      S.arrow.tr e (I.lens.read ((I.pack x).ge t)) :=
  ((S.arrow.tr_eq ..).mpr
    ⟨I.arr_ge (S.arrow.tr_hom e x) t, I.arr_ge (S.arrow.tr_inv e x) t⟩).symm

theorem pack_tr (e : IsoA X Y) (x : S.P X) :
    (I.pack (S.arrow.tr e x)).toScore = (I.gen.iso e).score (I.pack x) := by
  apply Score.ext
  funext t
  exact I.lens.read_injective ((I.read_ge_tr ..).trans (I.lens.read_tr ..).symm)

theorem read_ge_pair (x : S.P X) (y : S.P Y) (t : ℝ) :
    I.lens.read ((I.pack (S.arrow.pair x y)).ge t) =
      S.arrow.pair (I.lens.read ((I.pack x).ge t)) (I.lens.read ((I.pack y).ge t)) :=
  le_antisymm
    ((S.arrow.le_pair ..).mpr
      ⟨I.arr_ge (S.arrow.pair_fst x y) t, I.arr_ge (S.arrow.pair_snd x y) t⟩)
    ((S.arrow.pair_le ..).mpr
      ⟨I.arr_ge (S.arrow.pair_inl x y) t, I.arr_ge (S.arrow.pair_inr x y) t⟩)

theorem pack_pair (x : S.P X) (y : S.P Y) :
    (I.pack (S.arrow.pair x y)).toScore =
      (I.gen.bipIso X Y).symm.score ((I.pack x).prod (I.pack y)) := by
  apply Score.ext
  funext t
  exact I.lens.read_injective ((I.read_ge_pair ..).trans (I.lens.read_prod ..).symm)

/-- Test on all superlevel cuts. -/
theorem arr_iff_ge {x : S.P X} {y : S.P Y} {f : Mor X Y} :
    S.arrow.arr x f y ↔
      ∀ t, (I.gen.map f).push ((I.pack x).ge t) ≤ (I.pack y).ge t := by
  refine ⟨I.push_ge_le, fun h => ?_⟩
  rw [← S.arrow.tr_shear_le, ← I.pack_le_pack]
  intro t
  rw [← I.lens.read_le_read, I.read_ge_tr, I.read_ge_pair, S.arrow.tr_shear_le]
  exact (I.lens.test ..).mp (h t)

theorem arr_iff_gt {x : S.P X} {y : S.P Y} {f : Mor X Y} :
    S.arrow.arr x f y ↔
      ∀ t, (I.gen.map f).push ((I.pack x).gt t) ≤ (I.pack y).gt t := by
  rw [I.arr_iff_ge]
  refine ⟨fun h t => ?_, fun h t => ?_⟩
  · exact Mor.push_le_iff.mpr (iSup₂_le fun s hs =>
      Mor.push_le_iff.mp ((h s).trans ((I.pack y).ge_le_gt hs)))
  · rw [(I.pack y).ge_eq_iInf_gt]
    exact le_iInf₂ fun s hs => ((I.gen.map f).push_mono ((I.pack x).ge_le_gt hs)).trans (h s)

end Indicators
end OAI.NumberTheory.Langlands.Arrows.Scene

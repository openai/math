module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleLMS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleStrip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.Score2.ScoreGeneration
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strips

/-! # Specialization on rescaling -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable [HaveSun] {R : Arith} [Full R]

private lemma cont (v : R.Place) (A : Row R.B) {a b : ℝ} (h : a ≤ b) :
    Continuous fun x => ((v.canSpec.strip a b A.bdl x).pt : v.system A) := by
  rcases h.eq_or_lt with rfl | h
  · have e (x) : v.canSpec.strip a a A.bdl x = _ :=
      le_antisymm (v.canSpec.strip_upper _ _ _ _) (by simpa using v.canSpec.strip_lower a a A.bdl x)
    simp_rw [e]
    exact continuous_const
  · have e (x) :
        (v.canSpec.strip a b A.bdl x).pt =
          BT.shift (v.canSpec.app (dilate (b-a) (A.ofScore (.ind x)))) a := by
      rw [v.canSpec.app_dilate_ind _ (sub_pos.mpr h), ← Lat.pt_shift,
        v.canSpec.shift_strip,zero_add,sub_add_cancel]
    simp_rw [e]
    have hi : Continuous (Score2.ind : A.bdl.Cut → _) := by
      simpa [one_dilate] using Score2.continuous_dilate_ind (L := A.bdl.Cut) zero_le_one
    exact BTMetric.continuous_shift.comp (((v.canSpec.continuous_app A).comp
      (show Continuous fun x => dilate (b-a) (A.ofScore (.ind x)) from by
        have := A.continuous_ofScore.comp hi; fun_prop)).prodMk continuous_const)

namespace Scales
variable {c : {x : ℝ // 0 < x}} [Full (R.scale c)]
  {v : R.Place} {w : (R.scale c).Place} (s : v.Scales w c)

lemma resize_strip (A : Row R.B) {a b : ℝ} (h : a ≤ b) (x : A.bdl.Cut) :
    (s.resize (v.canSpec.strip a b A.bdl x).pt) =
      (w.canSpec.strip (c*a) (c*b) ((R.scaleRow c).row A).bdl x).pt := by
  have ht : Continuous (fun y : v.system A => s.resize y) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨c.val,c.prop.le⟩)
      fun _ _ => (s.resize.dist_eq ..).le).continuous
  refine closure_minimal ?_ (isClosed_eq (ht.comp (cont v A h))
    (cont w ((R.scaleRow c).row A) (mul_le_mul_of_nonneg_left h c.prop.le)))
      (IsDense.dense A.bdl x)
  intro x hx
  exact (s.resize_pt _).trans (congrArg Lat.pt (s.strip_rat hx h))

lemma resize_canSun {A : Row R.B} (x : R.generic A) :
    s.resize (v.canSun x) = w.canSun (R.genericResize c x) := by
  change _ = w.canSpec.app _
  symm
  apply eq_of_le_of_rk_ge
  · apply (w.sun_le_iff _ _).mpr
    intro a b hab
    have h := (s.resize.le_iff ..).mpr
      ((v.sun_le_iff x _).mp le_rfl _ _ (div_le_div_of_nonneg_right hab c.prop.le))
    rw [s.resize_strip _ (div_le_div_of_nonneg_right hab c.prop.le),
      s.resize.map_sup,s.resize.map_shift,
      show s.resize (0 : v.system A) = 0 from s.resize.map_center _,
      mul_div_cancel₀ _ c.prop.ne',mul_div_cancel₀ _ c.prop.ne'] at h
    rw [genericResize_toScore]
    erw [Score.ge_scale _ c.prop]
    exact h
  · rw [w.canSpec.rk_app,s.resize.rk_eq,(R.genericResize c).rk_eq]
    change c.val * (rk (v.canSpec.app _) - rk 0) ≤ c.val * (_ - rk 0)
    simp [v.canSpec.rk_app]

end Scales
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

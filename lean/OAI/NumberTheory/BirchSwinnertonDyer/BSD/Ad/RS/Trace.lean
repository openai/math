module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CATBasic
import OAI.NumberTheory.BirchSwinnertonDyer.Bus

/-! # Trace formula in CAT(0)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real


namespace HasSpeed

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace M]
  [CAT0 M] {f : E → M} {x : E} (hf : HasSpeed f x)
include hf

private lemma four (a b c d : E) :
    speed f x (a-c)^2 + speed f x (b-d)^2 ≤
    speed f x (b-c)^2 + speed f x (a-d)^2 + speed f x (a-b)^2 + speed f x (c-d)^2 := by
  have h u v := (hf.tendsto_pair u v).pow 2
  refine le_of_tendsto_of_tendsto ((h _ _).add (h _ _))
    ((((h _ _).add (h _ _)).add (h _ _)).add (h _ _)) ?_
  filter_upwards with t
  simp only [div_pow,← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  let g u := f (x+t • u)
  linarith only [quad (g a) (g b) (g c) (g d), sq_nonneg (dist (g a) (g b)-dist (g c) (g d))]

lemma parallelogram (u v : E) :
    speed f x (u+v)^2 + speed f x (u-v)^2 = 2*(speed f x u ^ 2 + speed f x v ^ 2) := by
  have h := hf.four (u+v) u 0 v
  have h' := hf.four u v (-u) (-v)
  simp [hf.neg] at h h'

  rw [← two_smul ℝ u,← two_smul ℝ v,hf.smul,hf.smul,abs_of_pos (by norm_num),
    add_comm v u, show -u+v = -(u-v) by abel,hf.neg] at h'
  linarith

omit hf in
def cross (f : E → M) (x u v : E) : ℝ :=
  speed f x (u+v)^2 - speed f x u ^ 2 - speed f x v ^ 2

omit hf [CAT0 M] in
lemma cross_symm (f : E → M) (x u v : E) : cross f x u v = cross f x v u := by
  unfold cross; rw [add_comm]; ring

lemma cross_neg (u v : E) : cross f x u (-v) = -cross f x u v := by
  unfold cross; rw [hf.neg,← sub_eq_add_neg]
  linarith [hf.parallelogram u v]

lemma cross_add (u v w : E) : cross f x u (v+w) = cross f x u v + cross f x u w := by
  have h v w : cross f x u (v+w) + cross f x u (v-w) = 2 * cross f x u v := by
    unfold cross
    rw [← add_assoc,← add_sub_assoc u v w]
    linarith [hf.parallelogram (u+v) w,hf.parallelogram v w]
  have h' := h w v
  rw [add_comm w v,← neg_sub v w,hf.cross_neg] at h'
  linarith [h v w]


lemma cross_smul (u v : E) (a : ℝ) : cross f x u (a • v) = a * cross f x u v := by
  have h : Continuous (cross f x u) :=
    (((hf.continuous.comp (continuous_const.add continuous_id)).pow 2).sub continuous_const).sub
      (hf.continuous.pow 2)
  exact map_real_smul (AddMonoidHom.mk' _ (hf.cross_add u)) h a v

lemma combo (u v : E) (a b : ℝ) :
    speed f x (a • u + b • v) ^ 2 =
    a^2 * speed f x u ^ 2 + b^2 * speed f x v ^ 2 + a*b*cross f x u v := by
  have h := hf.cross_smul (a • u) v b
  rw [cross_symm _ _ _ v,hf.cross_smul v u,cross_symm _ _ v u] at h
  rw [cross,hf.smul,hf.smul,mul_pow,mul_pow,sq_abs,sq_abs] at h
  linarith

end HasSpeed

variable {M : Type*} [MetricSpace M] [CAT0 M] {f : ℂ → M} {z : ℂ}
open Complex (I)

lemma HasSpeed.frame (hf : HasSpeed f z) (v : ℂ) :
    frameSq f z v = ‖v‖^2 * frameSq f z 1 := by
  have h := hf.combo 1 I v.re v.im
  have h' := hf.combo 1 I (-v.im) v.re
  rw [show v.re • 1 + v.im • I = v by apply Complex.ext <;> simp] at h
  rw [show -v.im • 1 + v.re • I = I*v by apply Complex.ext <;> simp] at h'
  rw [frameSq,h,h',frameSq,mul_one,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring


lemma HasSpeed.trace (hf : HasSpeed f z) :
    dirDensity f z = (speed f z 1 ^ 2 + speed f z I ^ 2)/2 := by
  obtain ⟨v,hv,he⟩ := hf.exists_frame
  rw [← he,hf.frame,hv,one_pow,one_mul,frameSq,mul_one]

lemma dir_mass_real_trace {s : Set ℂ} (hs : MeasurableSet s) (hf : ∀ z ∈ s, LipAt f z) :
    ((dir M).mass f).real s =
      ∫ z in s, (speed f z 1 ^ 2 + speed f z I ^ 2)/2 := by
  rw [dir_mass_real hs hf]
  exact integral_congr_ae ((ae_hasSpeed_of_lip hf).mono fun z hz ↦ hz.trace)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

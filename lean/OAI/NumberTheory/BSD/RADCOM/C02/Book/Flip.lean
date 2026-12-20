module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Enc
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.StrictCutAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
import OAI.NumberTheory.HeckeWeil.AR.Flat

/-!
# Dual flags at rank one
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Book.Enc

open OAI.NumberTheory.HeckeWeil AR Filter MeasureTheory Sheet ProbabilityTheory
open scoped Topology

variable {C : Sheet} [C.Length] [C.Complete]

variable {X : C.Ob}

@[wt] public lemma host_flip (x : X.Flag) : (flip x).host = X.back := rfl

lemma ae_strict (x : X.Flag) : ∀ᵐ t, strictCut x t = cut x t := by
  simp_rw [strictCut_eq_cut_iff_continuousAt]
  exact (countable_cut x).measure_zero volume

variable [BackAPI]

def ann (u : Set.Iic X.full) : NC X.back :=
  ⟨X.perp u.1, X.perp_le _⟩

variable (r : X.rk = 1)
include r

omit [C.Complete] in
lemma gap_ann (u v : Set.Iic X.full) : gap (ann u) (ann v) = gap v u := by
  rw [NC.gap_eq, Ob.rk_back, r, div_one]
  exact Ob.gap_perp _ v.2

omit [C.Complete] in
lemma len_ann (u : Set.Iic X.full) : len (ann u) = 1 - len u := by
  rw [NC.len_eq, Ob.rk_back, r, div_one]
  exact (Ob.len_perp u.2).trans (by rw [r]; rfl)

lemma continuous_ann : Continuous (ann (X := X)) := by
  refine (isometry_iff_dist_eq.mpr fun u v => ?_).continuous
  rw [dist_eq_d1, dist_eq_d1, d1, d1, gap_ann r, gap_ann r, add_comm]

lemma isFil_ann (x : X.Flag) : IsFil fun t => ann (strictCut x (-t)) where
  anti _ _ h := X.perp_anti (antitone_strictCut x (neg_le_neg h))
  left t := continuousWithinAt_Iio_iff_Iic.mp <| ((continuous_ann r).tendsto _).comp
    ((tendsto_strictCut_right x _).comp tendsto_neg_nhdsLT)
  tail := by
    have flipInt (f : ℝ → ℝ) (h : Integrable (fun t => f (-t))) : Integrable f := by
      simpa only [neg_neg] using h.comp_neg
    apply flipInt
    refine (isFil_cut x).tail.neg.congr ?_
    filter_upwards [ae_strict x, Measure.ae_ne volume 0] with t h ht
    have total₁ : total (Obj X.Flag) = 1 := r
    rw [Pi.neg_apply, tailLen, tailLen, total₁, NC.total_eq, Ob.rk_back, r, div_one,
      neg_neg, abs_neg, h, len_ann r]
    simp only [neg_nonpos]
    rcases ht.lt_or_gt with ht|ht
    · rw [ite_eq_left ht.le, ite_eq_right ht.not_ge]; ring
    · rw [ite_eq_right ht.not_ge, ite_eq_left ht.le]; ring

def mirror (x : X.Flag) : OAI.NumberTheory.ShaFiniteness.F (NC X.back) :=
  assemble _ fun t => ann (strictCut x (-t))

lemma cut_mirror (x : X.Flag) (t : ℝ) : cut (mirror x) t = ann (strictCut x (-t)) :=
  congrFun (cut_assemble (isFil_ann r x)) t

lemma flip_eq (x : X.Flag) : flip x = ⟨_, mirror x⟩ := by
  unfold flip
  refine (congrArg X.back.flag ?_).trans (NFlag.flag_cut rfl)
  funext t
  exact congrArg NC.val (cut_mirror r x t).symm

public lemma cut_flip (x : X.Flag) (t : ℝ) :
    (flip x).cut t = X.perp (strictCut x (-t)).val := by
  rw [flip_eq r]; exact congrArg NC.val (cut_mirror r x t)

lemma mirror_zero : mirror (X := X) 0 = 0 := by
  refine cut_ext fun t => ?_
  rw [cut_mirror r, strictCut_zero, cut_zero]
  simp only [neg_lt_zero]
  by_cases ht : t ≤ 0
  · rw [ite_eq_left ht, ite_eq_right ht.not_gt]
    exact NC.ext (X.perp_bot)
  · rw [ite_eq_right ht, ite_eq_left (not_le.mp ht)]
    exact NC.ext (X.perp_full)

lemma mirror_shift (x : X.Flag) (t : ℝ) :
    mirror (shift x t) = shift (mirror x) (-t) := by
  refine cut_ext fun s => ?_
  rw [cut_mirror r, strictCut_shift, cut_shift, cut_mirror r,
    show -s - t = -(s - -t) by ring]

lemma mirror_gap (x y : X.Flag) : gap (mirror x) (mirror y) = gap y x := by
  rw [← integral_gap_cut, ← integral_gap_cut y, ← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards [ae_strict x, ae_strict y] with t hx hy
  rw [cut_mirror r, cut_mirror r, neg_neg, hx, hy, gap_ann r]

public lemma flip_zero : flip (X := X) 0 = X.back.anchor 0 := by
  rw [flip_eq r, mirror_zero r, Ob.anchor, anchor_zero]

variable [StrikeAPI]

lemma mirror_displ (x y : X.Flag) : displ (mirror x) (mirror y) = displ y x := by
  refine displ_unique (displ_int ..) (fun t => ?_)
  rw [displ_call, call_left, ← mirror_shift r, mirror_gap r]; rfl

lemma mirror_dist (x y : X.Flag) : dist (mirror x) (mirror y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← area_bt, ← displ_area, mirror_displ r, displ_area, area_bt, dist_comm]

public lemma flip_displ (x y : X.Flag) : (flip x).displ (flip y) = displ y x := by
  rw [flip_eq r, flip_eq r]
  flag_at X.back
  exact mirror_displ r x y

public lemma flip_dist (x y : X.Flag) : (flip x).d₂ (flip y) = dist x y := by
  rw [flip_eq r, flip_eq r]
  flag_at X.back
  exact mirror_dist r x y

public lemma flip_cadd (x y : X.Flag) : flip (cadd x y) = flip x + flip y := by
  rw [flip_eq r, flip_eq r, flip_eq r]
  flag_at X.back
  exact similarity_cadd (c := 1) (mirror_zero r)
    (fun x y => by rw [mirror_dist r, one_mul]) x y

omit [StrikeAPI] in
public lemma ae_flip (x : X.Flag) :
    ∀ᵐ t, (flip x).cut (-t) = X.perp (x.atCut t) := by
  filter_upwards [ae_strict x] with t h
  rw [cut_flip r, neg_neg, h]; rfl

omit r [StrikeAPI] [BackAPI] in
public lemma ae_ext {x y : C.NFlag} (host : x.host = y.host)
    (h : ∀ᵐ t, x.cut (-t) = y.cut (-t)) : x = y := by
  cases x; cases y
  simp only at host
  subst host
  rename_i A x y
  congr 1
  apply d1_eq_zero.mp
  rw [← integral_dist_cut, ← integral_neg_eq_self]
  refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
  filter_upwards [h] with t ht
  exact dist_eq_zero.mpr (NC.ext ht)

end OAI.NumberTheory.BSD.RADCOM.Coh.Book.Enc

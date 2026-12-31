module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Prism
public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.PrismPost
public import OAI.NumberTheory.Langlands.Weight.BTWeight
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.PrismWide
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripTensor

/-!
# Solar specialization

`Specialization.app` bundled as a solar map. P1 calculus:specialize.

For tensor compatibility we test on two sufficiently wide strips.
Their tensor is below a single strip ending at the sum of depths.
If the two strips are labeled by the corresponding score levels,
that larger strip is below the specialization of the product, for
bounded scores and sufficiently large width. This proves an inequality;
conclude by rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} [LMS.CompletionTheory.{0}]

namespace Place

/-- System space with rank and squared distance in total units. -/
abbrev Total (v : R.Place) (A : Row R.B) := Weight A.dimPos (v.system A)

/-- Passing a lattice to `system`, in total units. -/
lemma totalSolar (v : R.Place) (A : Row R.B) :
    IsSolar (0 : v.Lat A.bdl) (0 : v.Total A) (fun x => ⟨x.pt⟩) where
  norm x := by
    rw [← dist_eq_d₂, Weight.dist_eq, Weight.val_zero,
      ← Lat.pt_zero, Lat.dist_pt, ← dist_eq_d₂]
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr A.dim_pos).ne'
  map_shift x t := Weight.ext (x.pt_shift t)
  monotone := fun _ _ h => Lat.pt_le.mpr h

end Place

variable [LengthComplete R.G]

namespace Specialization

variable {v : R.Place} (s : Specialization v) [s.Good]

def prismSystem (A : Row R.B) : Prism A.bdl.Cut (0 : v.Total A) :=
  (s.prism A.bdl).post (v.totalSolar A)

lemma strip_prismSystem (A : Row R.B) {a b : ℝ} (hab : a ≤ b) (u : A.bdl.Cut) :
    ((s.prismSystem A).strip a b u).val = (s.strip a b A.bdl u).pt := by
  rw [prismSystem, Prism.strip_post, strip_prism _ _ hab]

lemma rect_prismSystem (A : Row R.B) (w : PosReal) (u : A.bdl.Cut) :
    ((s.prismSystem A).rect w u).val.val.val = (s.strip 0 w A.bdl u).pt := rfl

def app {A : Row R.B} (x : R.generic A) : v.system A :=
  ((s.prismSystem A).send (A.toScore x).toScore).val

end Specialization

namespace Place

variable (v : R.Place) [v.canSpec.Good]

abbrev canApp {A} (x : R.generic A) : v.system A := v.canSpec.app x

end Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} [LMS.CompletionTheory.{0}] [LengthComplete R.G]

namespace Specialization

variable {v : R.Place} (s : Specialization v) [s.Good] {A B : Row R.B}

open Place

theorem sends_app (x : R.generic A) :
    (s.prismSystem A).Sends (A.toScore x).toScore ⟨s.app x⟩ :=
  (s.prismSystem A).sends (A.toScore x).l2

omit [LengthComplete R.G] in
private lemma dist_total (x y : v.system A) :
    dist (⟨x⟩ : v.Total A) ⟨y⟩ = √A.dim * dist x y := Weight.dist_eq ..

theorem dist_app (x y : R.generic A) :
    dist (s.app x) (s.app y) ≤ dist x y := by
  have := BTMetric.rankCC (v.Total A)
  rw [← mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr A.dim_pos),
    ← Row.dist_toScore, ← dist_total, dist_eq_d₂]
  exact (s.sends_app x).d₂_le (s.sends_app y)

theorem continuous_app (A : Row R.B) : Continuous (s.app (A := A)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using (s.dist_app (A := A)))).continuous

theorem dist_app_zero (x : R.generic A) :
    dist (s.app x) 0 = dist x 0 := by
  have := BTMetric.rankCC (v.Total A)
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr A.dim_pos).ne'
  rw [← Row.dist_toScore, ← dist_total, dist_eq_d₂]
  exact (s.sends_app x).d₂_base

theorem rk_app (x : R.generic A) : rk (s.app x) = rk x := by
  have := BTMetric.rankCC (v.Total A)
  apply mul_left_cancel₀ A.dim_pos.ne'
  have h := (s.sends_app x).rk_sub
  rw [Row.mean_toScore, Weight.rk_def, Weight.rk_def, Weight.val_zero, LMS.rk_zero,
    mul_zero, sub_zero] at h
  exact h

theorem app_shift (x : R.generic A) (t : ℝ) :
    s.app (shift x t) = shift (s.app x) t := by
  have h := s.sends_app (shift x t)
  rw [Row.toScore_shift] at h
  exact congrArg Weight.val (h.unique ((s.sends_app x).addConst t))

theorem app_dilate_ind (A : Row R.B) {w : ℝ} (hw : 0 < w) (u : A.bdl.Cut) :
    s.app (dilate w (A.ofScore (.ind u))) = (s.strip 0 w A.bdl u).pt := by
  have h := s.sends_app (dilate w (A.ofScore (.ind u)))
  rw [Row.toScore_dilate, Row.toScore_ofScore, Score2.dilate_eq] at h
  rw [← strip_prismSystem _ _ hw.le]
  exact congrArg Weight.val (h.unique ((s.prismSystem A).sends_scale_ind u hw))

private lemma strip_le_app (x : R.generic A) {a b : ℝ} (h : a ≤ b) :
    (s.strip a b A.bdl ((A.toScore x).ge b)).pt ≤ s.app x ⊔ shift 0 a := by
  rw [← strip_prismSystem _ _ h]
  exact (s.sends_app x).strip_le _ _

private lemma app_le (x : R.generic A) (y : v.system A)
    (h : ∀ a b : ℝ, a ≤ b →
      (s.strip a b A.bdl ((A.toScore x).ge b)).pt ≤ y ⊔ shift 0 a) :
    s.app x ≤ y := by
  apply (s.sends_app x).le (y := ⟨y⟩)
  intro a b
  rcases le_total b a with k|k
  · rw [Prism.strip_le_case _ k]
    exact le_sup_right
  · rw [← Weight.val_le, strip_prismSystem _ _ k]
    exact h a b k

omit [LengthComplete R.G] in
private lemma act_strip (e : A.Iso B) (a b : ℝ) (u : A.bdl.Cut) :
    v.system.act e (s.strip a b A.bdl u).pt =
      (s.strip a b B.bdl (e.bdlGen.hom.push u)).pt := by
  rw [Lat.act_pt]
  apply congrArg
  exact Lat.form_injective (s.reframe_strip a b A.bdl B.bdl e.bdlGen
    (R.reframe_gen_iso e.toIsoA) u)

theorem app_act (e : A.Iso B) (x : R.generic A) :
    s.app (R.generic.act e x) = v.system.act e (s.app x) := by
  refine eq_of_le_of_rk_ge (s.app_le _ _ ?_) (by simp [rk_app])
  intro a b h
  have k := v.system.act_mono e (s.strip_le_app x h)
  rw [s.act_strip, LMS.act_sup, LMS.act_shift, LMS.act_zero] at k
  rw [Row.toScore_act]
  exact k

omit [LengthComplete R.G] in
private lemma sum_strip (h : A.Same B) (a b : ℝ) (u : A.bdl.Cut) (w : B.bdl.Cut) :
    (s.strip a b h.sum.bdl (u.prod w)).pt ≤
      v.system.sum h (s.strip a b A.bdl u).pt (s.strip a b B.bdl w).pt := by
  rw [Lat.sum_pt, Lat.pt_le]
  change (s.strip a b (A.bdl.bip B.bdl) (u.prod w)).form ≤
    (s.strip a b A.bdl u).form.bip (s.strip a b B.bdl w).form
  rw [Form.le_bip_iff]
  constructor
  · apply s.integral_strip_generic
    · apply (Bundle.integral_form ..).mp
      rw [← Bundle.bip_form]
      exact A.bdl.form.integral_fst B.bdl.form
    · exact (Sb.push_fst_prod ..).le
  · apply s.integral_strip_generic
    · apply (Bundle.integral_form ..).mp
      rw [← Bundle.bip_form]
      exact A.bdl.form.integral_snd B.bdl.form
    · exact (Sb.push_snd_prod ..).le

theorem app_sum (h : A.Same B) (x : R.generic A) (y : R.generic B) :
    s.app (R.generic.sum h x y) = v.system.sum h (s.app x) (s.app y) := by
  apply eq_of_le_of_rk_ge
  · apply s.app_le
    intro a b k
    rw [Row.toScore_sum]
    have m := v.system.sum_mono h (s.strip_le_app x k) (s.strip_le_app y k)
    rw [LMS.sum_sup, LMS.sum_shift, LMS.sum_zero_zero] at m
    exact (s.sum_strip ..).trans m
  · rw [rk_app, ← mul_le_mul_iff_right₀ h.sum.dim_pos, LMS.rk_sum, LMS.rk_sum,
      rk_app, rk_app]

lemma app_mono : Monotone (s.app (A := A)) :=
  fun x y h => (s.sends_app x).mono (s.sends_app y) (A.toScore.monotone h)

lemma app_zero : s.app (A := A) 0 = 0 :=
  dist_eq_zero.mp (by rw [dist_app_zero, dist_self])

open _root_.Filter _root_.Topology Set

private lemma wide {a b w : ℝ} (hab : a ≤ b) (hw : b - a ≤ w)
    {x : R.generic A} (hx : x ∈ Icc (shift 0 a) (shift 0 b)) :
    IsLUB ((fun t => (s.strip (t-w) t A.bdl ((A.toScore x).ge t)).pt) '' Icc a b)
      (s.app x) := by
  have e (t : ℝ) : (A.toScore (shift 0 t)).toScore = Score.constant t := by
    rw [Row.toScore_shift, Row.toScore_zero]
    exact Score2.isScoreChart.map_scalar t
  have h : (A.toScore x).toScore.InRange a b :=
    ⟨by rw [← e]; exact A.toScore.monotone hx.1,
     by rw [← e]; exact A.toScore.monotone hx.2⟩
  have hz := (s.sends_app x).wide h hab hw
  have ht (t : ℝ) : t - w ≤ t := by linarith
  constructor
  · rintro _ ⟨t,m,rfl⟩
    dsimp only
    rw [← strip_prismSystem _ _ (ht _)]
    exact hz.1 ⟨t,m,rfl⟩
  · intro y hy
    change (⟨s.app x⟩ : v.Total A) ≤ ⟨y⟩
    apply hz.2
    rintro _ ⟨t,m,rfl⟩
    dsimp only
    rw [← Weight.val_le, strip_prismSystem _ _ (ht _)]
    exact hy ⟨t,m,rfl⟩

private lemma wide_pair {a : ℝ} {x : R.generic A} {y : R.generic B}
    (hx : shift 0 a ≤ x) (hy : shift 0 a ≤ y) (t u w : ℝ) (hw : 0 ≤ w)
    (h : t+u-w ≤ a+a) :
    v.system.mul (s.strip (t-w) t A.bdl ((A.toScore x).ge t)).pt
      (s.strip (u-w) u B.bdl ((B.toScore y).ge u)).pt ≤ s.app (R.generic.mul x y) := by
  have lo : shift 0 (t+u-w) ≤ s.app (R.generic.mul x y) := by
    have z := s.app_mono (R.generic.mul_mono hx hy)
    rw [LMS.shift_mul_shift, LMS.mul_zero_zero, app_shift, app_zero] at z
    exact (shift_mono le_rfl h).trans z
  have he :
      ((A.toScore x).ge t).tensor ((B.toScore y).ge u) ≤
        ((A * B).toScore (R.generic.mul x y)).ge (t+u) := by
    rw [Row.toScore_mul, ← Sb.rect_eq_tensor]
    exact IndepPair.rect_le_ge_tensor ..
  have k := s.strip_tensor_strip t u w A.bdl B.bdl ((A.toScore x).ge t) ((B.toScore y).ge u)
  rw [Lat.mul_pt]
  suffices
      (s.strip (t+u-w) (t+u) (A * B).bdl
        (((A.toScore x).ge t).tensor ((B.toScore y).ge u))).pt ≤
      s.app (R.generic.mul x y) from (Lat.pt_le.mpr k).trans this
  rw [← strip_prismSystem _ _ (sub_le_self _ hw)]
  exact (s.sends_app _).strip_le_of_lower lo he

private lemma app_mul_bounded {a b : ℝ} (hab : a ≤ b)
    {x : R.generic A} (hx : x ∈ Icc (shift 0 a) (shift 0 b))
    {y : R.generic B} (hy : y ∈ Icc (shift 0 a) (shift 0 b)) :
    s.app (R.generic.mul x y) = v.system.mul (s.app x) (s.app y) := by
  symm
  refine eq_of_le_of_rk_ge ?_ (by rw [rk_app,LMS.rk_mul,LMS.rk_mul,rk_app,rk_app])
  have := BTMetric.rankCC (v.system A)
  have := BTMetric.rankCC (v.system B)
  let w := 2 * (b-a)
  have hw : b-a ≤ w := by unfold w; linarith
  have m := nonempty_Icc.mpr hab
  refine map_le_of_gap (m.image _) (s.wide hab hw hx) (fun x => v.system.mul x (s.app y))
    (fun _ _ => v.system.mul_sup_left ..) (fun _ _ => v.system.gap_mul_left ..) ?_
  rintro _ ⟨t,⟨-,ht⟩,rfl⟩
  refine map_le_of_gap (m.image _) (s.wide hab hw hy) (v.system.mul _)
    (fun _ _ => v.system.mul_sup_right ..) (fun _ _ => v.system.gap_mul_right ..) ?_
  rintro _ ⟨u,⟨-,hu⟩,rfl⟩
  exact s.wide_pair hx.1 hy.1 t u w (by linarith) (by unfold w; linarith)

theorem app_mul (x : R.generic A) (y : R.generic B) :
    s.app (R.generic.mul x y) = v.system.mul (s.app x) (s.app y) := by
  have hx := tendsto_chop 0 x
  have hy := tendsto_chop 0 y
  have l := ((s.continuous_app _).tendsto _).comp
    (((R.generic.continuous_mul _ _).tendsto _).comp (hx.prodMk_nhds hy))
  have l' := ((v.system.continuous_mul _ _).tendsto _).comp
    ((((s.continuous_app _).tendsto _).comp hx).prodMk_nhds
      (((s.continuous_app _).tendsto _).comp hy))
  refine tendsto_nhds_unique (l.congr' ?_) l'
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact s.app_mul_bounded ((neg_nonpos.mpr ht).trans ht)
    ⟨le_chop ..,chop_le _ _ ht⟩ ⟨le_chop ..,chop_le _ _ ht⟩

/-- Solar specialization. -/
def solar : R.generic.Solar v.system where
  toFun := s.app
  dist_le := s.dist_app
  dist_zero := s.dist_app_zero
  map_shift := s.app_shift
  map_act := s.app_act
  map_sum := s.app_sum
  map_mul := s.app_mul

lemma solar_apply (x : R.generic A) : s.solar x = s.app x := rfl

end Specialization

namespace Place

abbrev canSun (v : R.Place) [v.canSpec.Good] : R.generic.Solar v.system :=
  v.canSpec.solar

end Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

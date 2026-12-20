module
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Defs
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR


class StarEst (W : Coh) : Prop where
  loss {A B f X U V} : W.Integral A B f → U ≤ V → X ≤ f.comap V → ∀ t,
    W.cap A X t - W.cap A (X ⊓ f.comap U) t ≤ W.cap B V t - W.cap B U t
  left {A B X Y} : W.Reg A X → W.Host B Y → ∀ s t,
    W.cap (A*B) (X*Y) (s+t) ≤ len Y * W.cap A X s + len X * W.cap B Y t
  right {A B X Y} : W.Host A X → W.Reg B Y → ∀ s t,
    W.cap (A*B) (X*Y) (s+t) ≤ len Y * W.cap A X s + len X * W.cap B Y t

/-- Total absolute slope of a regular cut. -/
@[expose] def kFee (W : Coh) (A : W.C.Ob) (X : W.G.Cut) :=
  2 * W.cap A X 0 - W.deg A X

variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Cut}
variable [W.Core]

lemma Reg.cap_le_kFee (h : W.Reg A X) : W.cap A X 0 ≤ W.kFee A X := by
  have := h.le_cap le_rfl 0
  unfold kFee
  linarith

lemma Reg.kFee_nonneg (h : W.Reg A X) : 0 ≤ W.kFee A X :=
  (h.bundle.cap_nonneg ..).trans h.cap_le_kFee

lemma Reg.neg_le_kFee (h : W.Reg A X) : -W.deg A X ≤ W.kFee A X := by
  unfold kFee
  linarith only [h.bundle.cap_nonneg X 0]

lemma Neutral.kFee (h : W.Neutral A) (X) : W.kFee A X = -W.deg A X := by
  simp [Coh.kFee, h.cap_zero]

lemma Neutral.kFee_full (h : W.Neutral A) : W.kFee A (W.η.ob A).full = 0 := by
  rw [h.kFee, deg_full, h.eq, neg_zero]

lemma Integral.deg_loss {f} (hf : W.Integral A B f) (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.deg A X - W.deg A (X ⊓ f.comap Y) ≤ W.cap B (W.η.ob B).full 0 - W.deg B Y := by
  have h := hy.sup (hf.reg_map hx)
  linarith only [hf.map_supermod hx hy, h.le_cap h.le 0]

variable {ι : Type*} [Fintype ι] {b : ι → W.C.Ob}

lemma Reg.deg_meets_loss (hx : W.Reg A X) {f : ι → W.G.Arr} {U : ι → W.G.Cut}
    (hf : ∀ i, W.Integral A (b i) (f i)) (hu : ∀ i, W.Reg (b i) (U i)) :
    W.Reg A (meets X fun i => (f i).comap (U i)) ∧
    W.deg A X - W.deg A (meets X fun i => (f i).comap (U i)) ≤
      ∑ i, (W.cap (b i) (W.η.ob (b i)).full 0 - W.deg (b i) (U i)) := by
  classical
  rw [← meetsFin_univ]
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp [hx]
  | @insert i s hi ih =>
    rw [meetsFin_insert, Finset.sum_insert hi, add_comm]
    exact ⟨ih.1.inf ((hf i).reg_comap (hu i)), by
      linear_combination ih.2 + (hf i).deg_loss ih.1 (hu i)⟩

variable [W.StarEst]

lemma cap_meets_loss {f : ι → W.G.Arr} {U V : ι → W.G.Cut}
    (hf : ∀ i, W.Integral A (b i) (f i)) (hu : ∀ i, U i ≤ V i)
    (hv : ∀ i, X ≤ (f i).comap (V i)) (t : ℝ) :
    W.cap A X t - W.cap A (meets X (fun i => (f i).comap (U i))) t ≤
      ∑ i, (W.cap (b i) (V i) t - W.cap (b i) (U i) t) := by
  classical
  rw [← meetsFin_univ]
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [meetsFin_insert, Finset.sum_insert hi]
    have l : meetsFin X (fun i => (f i).comap (U i)) s ≤ X := meetsFin_le_self ..
    linear_combination ih + StarEst.loss (hf i) (hu i) (l.trans (hv i)) t

lemma Host.cap_mul_loss (hv : W.Host A X) {U} (hu : U ≤ X) (hy : W.Reg B Y) (t) :
    W.cap (A*B) (X*Y) t - W.cap (A*B) (U*Y) t ≤
      len Y * (W.cap A X t - W.cap A U t) + W.r A * W.kFee B Y := by
  have ub := StarEst.right hv hy t 0
  rw [add_zero] at ub
  obtain ⟨Z, hz, lz, e⟩ := hv.bundle.exists_cap U t
  have lb := (hz.mul hy).le_cap (mul_le_mul_left lz _) t
  rw [hz.deg_mul hy, Cut.len_mul hz.le hy.le] at lb
  rw [← e]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show len X ≤ W.r A from len_mono hv.le) hy.kFee_nonneg))
  have k : 0 ≤ W.cap B Y 0 - W.deg B Y := by
    linarith only [hy.le_cap le_rfl 0]
  unfold kFee
  linear_combination ub + lb +
    mul_le_mul_of_nonneg_right (len_mono (lz.trans hu)) k +
    mul_nonneg Z.len_nonneg (hy.bundle.cap_nonneg Y 0)

lemma Clear.loss_mul (hx : W.Clear A X) (hb : W.Bundle B) :
    W.cap (A*B) (W.η.ob (A*B)).full 0 - W.deg (A*B) (X*(W.η.ob B).full) ≤
      W.r A * W.kFee B (W.η.ob B).full := by
  rw [hx.reg.deg_mul hb.reg_full, hx.eq, W.η.ob_mulT, full_mul]
  have ub := StarEst.left hx.bundle.reg_full hb.reg_full.toHost 0 0
  rw [hx.neutral.cap_zero, add_zero, mul_zero, zero_add] at ub
  have k : 0 ≤ W.cap B (W.η.ob B).full 0 - W.deg B (W.η.ob B).full := by
    linarith only [hb.reg_full.le_cap le_rfl 0]
  unfold kFee
  rw [show W.r A = len (W.η.ob A).full from rfl]
  linear_combination ub +
    mul_le_mul_of_nonneg_right (len_mono hx.le) k +
    mul_nonneg X.len_nonneg (hb.cap_nonneg (W.η.ob B).full 0)

/-! ## Two-step rectangular sum -/

namespace Reg
variable {K L M : W.G.Cut}

/-- Project modulo `K` on the first factor. -/
private lemma cap_flag_proj (hk : W.Reg A K) (hl : W.Reg A L) (h : K ≤ L)
    (hm : W.Reg B M) (hy : Y ≤ M) (t : ℝ) :
    W.cap (A*B) (K*M ⊔ L*Y) t ≤ W.cap (A*B) (K*M) t +
      W.cap (W.post A K * B) (((W.η.ob A).proj K).map L * Y) t := by
  let f := (W.η.ob A).proj K * (W.η.ob B).id
  have hf : W.Integral _ _ f := hk.integral_proj.mul (W.integral_id hm.bundle)
  have l : K*M ⊔ L*Y ≤ L*M := sup_le (mul_le_mul_left h _) (mul_le_mul_right hy _)
  have m1 : K*M ≤ f.ker := by
    rw [ker_mul_id, Ob.ker_proj hk.le]
    exact mul_le_mul_right hm.le _
  have m2 := (map_mono f m1).trans_eq (map_ker _)
  have m : K*M ⊔ L*Y ≤ f.comap (((W.η.ob A).proj K).map L * Y) := by
    rw [← map_le_iff_le_comap, Arr.map_sup, le_bot_iff.mp m2, bot_sup_eq]
    · rw [map_mul_id (by simpa only [Ob.src_proj] using hl.le) (hy.trans hm.le)]
    · rw [hf.on.src]
      exact l.trans (hl.mul hm).le
  have d : (K*M ⊔ L*Y) ⊓ f.comap ⊥ ≤ K*M := by
    refine (inf_le_inf_right f.ker l).trans ?_
    rw [ker_mul_id, Ob.ker_proj hk.le, mul_inf_mul_cut hl.le hk.le hm.le le_rfl,
      inf_eq_right.mpr h, inf_eq_left.mpr hm.le]
  have p := StarEst.loss hf bot_le m t
  rw [hf.right.cap_bot, sub_zero, sub_le_iff_le_add'] at p
  exact p.trans (add_le_add (hf.left.cap_mono d t) le_rfl)

omit [W.StarEst] in
private lemma cap_flag_test (hk : W.Reg A K) (hl : W.Reg A L) (h : K ≤ L)
    (hm : W.Reg B M) (hy : W.Reg B Y) (ly : Y ≤ M) (t : ℝ) :
    len M * (W.deg A K + t * len K) + len K * W.deg B M +
      (len L - len K) * (W.deg B Y + t * len Y) +
      len Y * (W.deg A L - W.deg A K) ≤
        W.cap (A*B) (K*M ⊔ L*Y) t := by
  refine le_trans ?_ (((hk.mul hm).sup (hl.mul hy)).le_cap le_rfl t)
  have d := W.supermod (hk.mul hm) (hl.mul hy)
  have l := len_val (K*M) (L*Y)
  rw [mul_inf_mul_cut hk.le hl.le hm.le hy.le, inf_eq_left.mpr h, inf_eq_right.mpr ly] at d l
  rw [hk.deg_mul hm, hl.deg_mul hy, hk.deg_mul hy] at d
  rw [Cut.len_mul hk.le hy.le, Cut.len_mul hk.le hm.le, Cut.len_mul hl.le hy.le] at l
  linear_combination d - t * l

private lemma proj_bound (hk : W.Reg A K) (hl : W.Reg A L) (h : K ≤ L)
    (hy : W.Host B Y) {s t : ℝ} (ht : 0 ≤ t) :
    W.cap (W.post A K * B) (((W.η.ob A).proj K).map L * Y) t ≤
      len Y * ((W.slope (W.cell A K L)).dev s + t * (len L - len K)) +
        (len L - len K) * W.cap B Y s := by
  have hr := hk.integral_proj.reg_map hl
  have m : len (((W.η.ob A).proj K).map L) = len L - len K := by
    rw [len_map, Ob.ker_proj hk.le, gap_of_ge h]
    rw [Ob.src_proj]; exact hl.le
  have ub := StarEst.left hr hy (t-s) s
  rw [sub_add_cancel, m] at ub
  refine ub.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ Y.len_nonneg) le_rfl)
  have lip := (abs_le.mp (hr.bundle.abs_sub_cap (((W.η.ob A).proj K).map L) (t-s) (-s))).2
  have d := hk.cap_post_proj hl h (-s)
  rw [hk.eta_proj, neg_neg, ← (hk.cell hl h).slope_call] at d
  rw [m, sub_neg_eq_add, sub_add_cancel, abs_of_nonneg ht, sub_le_iff_le_add', d] at lip
  exact lip.trans (add_le_add (SLaw.call_le_dev ..) le_rfl)

omit [W.StarEst] in
private lemma cap_flag_lower (hk : W.Reg A K) (hl : W.Reg A L) (h : K ≤ L)
    (hm : W.Reg B M) (hy : Y ≤ M)
    {t s e : ℝ} (ht : 0 ≤ t)
    (hobj : -e ≤ W.deg A K + t * len K)
    (hdev : (W.slope (W.cell A K L)).dev s ≤ e) :
    (len L - len K) * W.cap B Y s ≤
      W.cap (A*B) (K*M ⊔ L*Y) t + (2*e * len M + len K * W.kFee B M) := by
  have d := (abs_le.mp ((SLaw.le_dev ..).trans hdev)).1
  have b := hk.cell hl h
  rw [b.slope_moment, b.slope_mass, hk.d_cell hl h, hk.r_cell hl h] at d
  obtain ⟨Z, hz, lz, eq⟩ := hm.bundle.exists_cap Y s
  rw [← eq]
  have lb := (hk.cap_flag_test hl h hm hz (lz.trans hy) t).trans
    ((hk.mul hm).bundle.cap_mono (sup_le_sup_left (mul_le_mul_right lz _) _) t)
  have he := (SLaw.dev_nonneg ..).trans hdev
  linear_combination lb +
    mul_le_mul_of_nonneg_left d Z.len_nonneg +
    mul_le_mul_of_nonneg_left (len_mono (lz.trans hy)) he +
    mul_le_mul_of_nonneg_left hobj M.len_nonneg +
    mul_le_mul_of_nonneg_left hm.neg_le_kFee K.len_nonneg +
    mul_nonneg (mul_nonneg ht Z.len_nonneg) (sub_nonneg.mpr (len_mono h))

/-- Capacity estimate for two-step rectangular sum. -/
lemma cap_flag (hk : W.Reg A K) (hl : W.Reg A L) (h : K ≤ L)
    (hm : W.Reg B M) (hy : Y ≤ M)
    {m t s e : ℝ} (hm' : len L - len K = m) (ht : 0 ≤ t)
    (hc : W.cap A K t = 0)
    (hobj : -e ≤ W.deg A K + t * len K)
    (hdev : (W.slope (W.cell A K L)).dev s ≤ e) (he : t*m ≤ e) :
    |W.cap (A*B) (K*M ⊔ L*Y) t - m * W.cap B Y s| ≤
      2*e * len M + W.r A * W.kFee B M := by
  subst m
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show len K ≤ W.r A from len_mono hk.le) hm.kFee_nonneg))
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨?_, hk.cap_flag_lower hl h hm hy ht hobj hdev⟩
  have ub := StarEst.left hk hm.toHost t 0
  rw [add_zero, hc, mul_zero, zero_add] at ub
  refine (hk.cap_flag_proj hl h hm hy t).trans ?_
  rw [add_comm (2*e * _), add_left_comm]
  refine add_le_add (ub.trans (mul_le_mul_of_nonneg_left hm.cap_le_kFee K.len_nonneg))
    ((hk.proj_bound (s := s) hl h ⟨hm.bundle, hy.trans hm.le⟩ ht).trans ?_)
  rw [add_comm, mul_comm (2*e), two_mul]
  have ne := (SLaw.dev_nonneg ..).trans hdev
  exact add_le_add le_rfl (mul_le_mul_of_nonneg (len_mono hy) (add_le_add hdev he)
    Y.len_nonneg (add_nonneg ne ne))

end Reg
end OAI.NumberTheory.BSD.RADCOM.Coh

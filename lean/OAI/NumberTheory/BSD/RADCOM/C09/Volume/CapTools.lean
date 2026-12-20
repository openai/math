module

public import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapMap
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorRect
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Batched

/-!
# Capacity tools for the volume inequalities
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {W : Coh} {A B : W.C.Ob} {x y : W.G.Cut} {t : ℝ}
section
variable [W.Metric]

lemma Clear.cap_exact (hx : W.Clear A x) (ht : 0 ≤ t) :
    W.cap A x t = t * len x := by
  refine (hx.neutral.cap_le_mul x ht).antisymm ?_
  simpa [hx.eq] using hx.reg.le_cap le_rfl t

lemma Reg.call_slope_pre (hx : W.Reg A x) (t : ℝ) :
    (W.slope (W.pre A x)).call t = W.cap A x (-t) := by
  rw [hx.bundle_pre.slope_call, hx.cap_eq, neg_neg]

lemma Reg.upper_pre (hx : W.Reg A x) (hz : W.cap A x 0 = 0) :
    (W.slope (W.pre A x)).Upper 0 := by
  rw [SLaw.upper_iff, hx.call_slope_pre, neg_zero]
  exact hz

variable [W.Strict]

lemma Reg.slope_cell_as_pre (hx : W.Reg A x) (hy : W.Reg A y) (l : x ≤ y) :
    W.slope (W.cell A x y) = W.slope (W.pre (W.post A x) (((W.η.ob A).proj x).map y)) := by
  have r := hx.integral_proj.reg_map hy
  apply SLaw.call_ext
  intro t
  rw [r.call_slope_pre, ← hx.eta_proj, hx.cap_post_proj hy l,
    (hx.cell hy l).slope_call, neg_neg]

lemma Reg.mul_cap_le (hx : W.Reg A x) (hb : W.Bundle B) (y : W.G.Cut)
    {s t : ℝ} (h : (s-t)*len x ≤ W.deg A x) :
    len x * W.cap B y s ≤ W.cap (A*B) (x*y) t := by
  obtain ⟨z, r, l, e⟩ := hb.exists_cap y s
  refine le_trans ?_ ((hx.mul r).le_cap (mul_le_mul_right l x) t)
  rw [hx.deg_mul r, Cut.len_mul hx.le r.le, ← e]
  linarith only [mul_le_mul_of_nonneg_right h z.len_nonneg]

lemma Reg.mul_cap_le_right (hx : W.Reg A x) (hy : W.Host B y)
    {s t : ℝ} (h : (s-t)*len x ≤ W.deg A x) :
    len x * W.cap B y s ≤ W.cap (B*A) (y*x) t := by
  rw [hx.toHost.cap_swap hy]
  exact hx.mul_cap_le hy.bundle y h

variable [W.TiltCompat] [TensorPressureTheory]

lemma Clear.cap_mul (hx : W.Clear A x) (hy : W.Host B y) (t : ℝ) :
    W.cap (A*B) (x*y) t = len x * W.cap B y t := by
  refine le_antisymm ?_ (hx.reg.mul_cap_le hy.bundle y (by simp [hx.eq]))
  simpa [hx.neutral.cap_zero] using hx.reg.cap_mul_le_left hy 0 t

/-- Submultiplicativity of normalized capacity at a common width, on cuts
with nonpositive slopes. -/
lemma Reg.cap_mul_ratio (hx : W.Reg A x) (hy : W.Host B y)
    (a : W.cap A x 0 = 0) (b : W.cap B y 0 = 0) (ht : 0 ≤ t) :
    t * W.cap (A*B) (x*y) t ≤ W.cap A x t * W.cap B y t := by
  rw [hx.cap_mul_left hy,
    show W.cap A x t = (W.slope (W.pre A x)).call (-t) by rw [hx.call_slope_pre, neg_neg],
    SLaw.call, ← integral_mul_const, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (.of_forall fun _ => mul_nonneg ht (hy.bundle.cap_nonneg ..))
    ((SLaw.call_int ..).mul_const _) ?_
  filter_upwards [show ∀ᵐ z ∂(W.slope (W.pre A x)).μ, z ≤ 0 from hx.upper_pre a]
    with z hz
  rcases le_total (t+z) 0 with h | h
  · rw [max_eq_right (by linarith : z - -t ≤ 0), zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ht ((hy.bundle.monotone_cap y h).trans_eq b)
  rw [show z - -t = t+z by ring, max_eq_left h]
  obtain ⟨u, r, l, e⟩ := hy.bundle.exists_cap y (t+z)
  rw [← e]
  have d := (r.le_cap l 0).trans_eq b
  rw [zero_mul, add_zero] at d
  linarith only [mul_le_mul_of_nonneg_left (r.le_cap l t) h,
    mul_nonneg_of_nonpos_of_nonpos hz d]

end

/-- Closed prefix for capacity, parameterized by width. -/
def capHi (W : Coh) (A : W.C.Ob) (x : W.G.Cut) (t : ℝ) : W.G.Cut :=
  ((W.D A).restrict (· ≤ x)).hi (-t)

lemma capHi_full (W : Coh) (A : W.C.Ob) (t : ℝ) :
    W.capHi A (W.η.ob A).full t = W.hi A (-t) := by
  have e : (W.D A).restrict (· ≤ (W.η.ob A).full) = W.D A :=
    Deg.ext (fun _ => ⟨And.left, fun h => ⟨h, (show W.Reg _ _ from h).le⟩⟩) (fun _ => rfl)
  rw [capHi, e]

variable [W.Metric]

namespace Bundle
variable (ha : W.Bundle A)
include ha

lemma reg_capHi (x : W.G.Cut) (t : ℝ) : W.Reg A (W.capHi A x t) :=
  ((ha.good.restrict_le x).hi_reg _).1

lemma capHi_le (x : W.G.Cut) (t : ℝ) : W.capHi A x t ≤ x :=
  ((ha.good.restrict_le x).hi_reg _).2

lemma capHi_eq (x : W.G.Cut) (t : ℝ) :
    W.deg A (W.capHi A x t) + t * len (W.capHi A x t) = W.cap A x t := by
  rw [← sub_neg_eq_add, ← neg_mul]
  exact ((ha.good.restrict_le x).hi_opt _).2

lemma le_capHi (hy : W.Reg A y) (l : y ≤ x)
    (e : W.cap A x t ≤ W.deg A y + t * len y) : y ≤ W.capHi A x t := by
  apply (ha.good.restrict_le x).le_hi (t := -t)
  refine ⟨⟨hy,l⟩, ?_⟩
  have h := (hy.le_cap l t).antisymm e
  rw [← sub_neg_eq_add, ← neg_mul] at h
  exact h

lemma cap_tangent (x : W.G.Cut) (s t : ℝ) :
    (t-s)*len (W.capHi A x s) ≤ W.cap A x t - W.cap A x s := by
  linarith only [ha.capHi_eq x s, (ha.reg_capHi x s).le_cap (ha.capHi_le x s) t]

end Bundle

lemma Integral.map_capHi {f : W.G.Arr} (h : W.Integral A B f)
    (l : f.map x ≤ y) (t : ℝ) : f.map (W.capHi A x t) ≤ W.capHi B y t := by
  have a := h.left.reg_capHi x t
  have b := h.right.reg_capHi y t
  have al := h.left.capHi_le x t
  have bl := h.right.capHi_le y t
  refine le_sup_right.trans (h.right.le_capHi (b.sup (h.reg_map a))
    (sup_le bl ((f.map_mono al).trans l)) ?_)
  have u := h.score_le a b (-t)
  simp only [Deg.score, D_deg, neg_mul, sub_neg_eq_add] at u
  linarith only [u, h.left.capHi_eq x t, h.right.capHi_eq y t,
    (a.inf (h.reg_comap b)).le_cap (inf_le_left.trans al) t]

lemma Bundle.capHi_mono (ha : W.Bundle A) (l : x ≤ y) (t : ℝ) :
    W.capHi A x t ≤ W.capHi A y t := by
  have e := (W.integral_id ha).map_capHi (x := x) (y := y)
    (by rw [Ob.map_id]; exact inf_le_left.trans l) t
  rwa [Ob.map_id, inf_eq_left.mpr (ha.reg_capHi x t).le] at e

variable [W.Strict]

lemma Reg.capHi_pre (hx : W.Reg A x) (t : ℝ) :
    W.capHi A x t = ((W.η.ob A).incl x).map (W.hi (W.pre A x) (-t)) := by
  rw [← hx.eta_inc]
  exact (hx.pull_hi_pre (-t)).symm

lemma Reg.len_capHi (hx : W.Reg A x) (t : ℝ) :
    len (W.capHi A x t) = (W.slope (W.pre A x)).μ.real (Set.Ici (-t)) := by
  rw [hx.capHi_pre, (Ob.mono_incl ..).len_map, hx.bundle_pre.slope_Ici]
  rw [Ob.src_incl, ← hx.eta_pre]
  exact hx.bundle_pre.hi_le_full _

variable [W.TensorCompat]

lemma Reg.capHi_mul (hx : W.Reg A x) (hy : W.Reg B y) (s t : ℝ) :
    W.capHi A x s * W.capHi B y t ≤ W.capHi (A*B) (x*y) (s+t) := by
  have i := hx.integral_incl
  have j := hy.integral_incl
  have k := i.mul j
  have e := k.map_capHi (x := (W.η.ob (W.pre A x * W.pre B y)).full) (y := x*y)
    (by rw [Arr.map_full k.on.src, Arr.im_mul, Ob.im_incl hx.le, Ob.im_incl hy.le]) (s+t)
  rw [capHi_full, neg_add] at e
  rw [hx.capHi_pre, hy.capHi_pre, ← Arr.map_mul_cut]
  · exact (Arr.map_mono _ (TensorCompat.hi_mul hx.bundle_pre hy.bundle_pre _ _)).trans e
  · rw [i.on.src]; exact hx.bundle_pre.hi_le_full _
  · rw [j.on.src]; exact hy.bundle_pre.hi_le_full _

end OAI.NumberTheory.BSD.RADCOM.Coh

module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Secant
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # Spectral speed from stability -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Station

open Filter Set Real
open scoped Topology

variable {D : Deck} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {w : D.X → H} {j k : Station D}

lemma miss_peer (e : j.peer k) :
    j.miss k.z ≤ halfDist k.x j.x := by
  have h := half_support (D.d.mix k.a k.b) one_pos k.x j.x
  rw [one_mul] at h
  have h' : j.M - k.M ≤ k.δ + halfDist k.x j.x - halfDist j.x k.z := by
    rw [M, e.1, e.2]
    exact h
  rw [miss]
  linear_combination h' - val_peer e

lemma speed_bound (hw : HS.Trace D.d w 0) (e : j.peer k)
    {r : ℝ} (h : dist k.x j.x ≤ r) :
    dist (w k.z) (w j.z) ≤ r * √(2*j.S + r^2/(j.a*j.b)) := by
  have hr := dist_nonneg.trans h
  have hp := j.ab_pos
  have hs := j.S_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  apply (j.stable_sq hw k.z_mem).trans
  rw [mul_pow, sq_sqrt (by positivity)]
  have hm : j.miss k.z ≤ r^2/2 := (miss_peer e).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg h _) (by norm_num))

  have := j.miss_nonneg k.z_mem
  calc
    _ ≤ 4 * (r^2/2) * (j.S + (r^2/2)/(j.a*j.b)) := by gcongr
    _ = _ := by ring

lemma length (hw : HS.Trace D.d w 0)
    {p : ℝ → Station D} (e : ∀ x y, (p x).peer (p y))
    {a b K : ℝ} (hab : a ≤ b)
    (lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (p x).x (p y).x ≤ |x-y| * K)
    (F f : ℝ → ℝ) (c : ContinuousOn F (Icc a b))
    (df : ∀ x ∈ Ico a b, HasDerivWithinAt F (f x) (Ici x) x)
    (bound : ∀ x ∈ Ico a b, K * √(2*(p x).S) ≤ f x) :
    dist (w (p b).z) (w (p a).z) ≤ F b - F a := by
  let W (t : ℝ) := w (p t).z
  let v x y := K * √(2*(p x).S + (|y-x| * K)^2/((p x).a*(p x).b))
  have cv (x) : Continuous (v x) := by unfold v; fun_prop
  have step : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (W y) (W x) ≤ |y-x| * v x y := by
    intro x hx y hy
    unfold v
    rw [← mul_assoc]
    exact speed_bound hw (e x y) (lip y hy x hx)

  have cw : ContinuousOn W (Icc a b) := by
    intro x hx
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ((eventually_mem_nhdsWithin).mono (step x hx))
    have cv' : Continuous fun y => |y-x| * v x y := by fun_prop
    simpa [ContinuousWithinAt] using (cv'.continuousAt (x := x)).continuousWithinAt (s := Icc a b)
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun x => dist (W x) (W a))
    ((continuous_id.dist continuous_const).comp_continuousOn cw)
    (B := fun x => F x - F a) (B' := f) (by simp)
    (c.sub continuousOn_const)
    (fun x hx => (df x hx).sub_const _) ?_ ⟨hab, le_rfl⟩
  intro x hx r hr
  have hvr : v x x < r := by simpa [v] using (bound x hx).trans_lt hr
  apply Eventually.frequently
  filter_upwards [Ioc_mem_nhdsGT hx.2,
    mem_nhdsWithin_of_mem_nhds ((cv x).continuousAt (gt_mem_nhds hvr))]
    with y hy hyr
  rw [slope_def_field, div_lt_iff₀' (sub_pos.mpr hy.1)]
  apply (sub_le_iff_le_add.mpr (dist_triangle ..)).trans_lt
  apply (step x ⟨hx.1,hx.2.le⟩ y ⟨hx.1.trans hy.1.le,hy.2⟩).trans_lt
  rw [abs_of_pos (sub_pos.mpr hy.1)]
  exact mul_lt_mul_of_pos_left hyr (sub_pos.mpr hy.1)

lemma length_const (hw : HS.Trace D.d w 0)
    (p : ℝ → Station D) (e : ∀ x y, (p x).peer (p y))
    {K C : ℝ} (hk : 0 ≤ K)
    (lip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, dist (p x).x (p y).x ≤ |x-y| * K)
    (bd : ∀ x ∈ Icc (0:ℝ) 1, (p x).S ≤ C) :
    dist (w (p 1).z) (w (p 0).z) ≤ K * √(2*C) := by
  let L := K * √(2*C)
  simpa [L] using length hw e zero_le_one lip
    (fun x => x * L) (fun _ => L) (by fun_prop)
    (fun x _ => by simpa using ((hasDerivAt_id' x).mul_const L).hasDerivWithinAt (s := Ici x))
    (fun x hx => mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (bd x ⟨hx.1,hx.2.le⟩) (by norm_num))) hk)

end OAI.NumberTheory.Langlands.BlochKato.SR.Station

module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorEst
import OAI.NumberTheory.BSD.RADCOM.Pressure.CapMap
import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul

/-!
# Pressures of rectangles

If one factor is a regular cut, pressure is given by integrating against
its slope distribution. Here we give the formula and estimates with
penalties emanating from the other factor, as well as the simpler
consequences for capacity.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {W : Coh} {A B : W.C.Ob} {x y : W.G.Cut}
  {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

lemma Host.P_le_swap [W.Strict] (hx : W.Host A x) (hy : W.Host B y)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob B).full) (t : ℝ) :
    ((W.D (B * A)).restrict (· ≤ y * x)).P (p.map (· * (W.η.ob A).full)) t =
      ((W.D (A * B)).restrict (· ≤ x * y)).P (p.map ((W.η.ob A).full * ·)) t := by
  rw [← (W.isom_swap hx.bundle hy.bundle).capMono.P_le,
    Ob.map_swap_mul hx.le hy.le,p.map_map]
  congr 1
  exact Pens.ext rfl (funext fun i => (Ob.map_swap_mul le_rfl (hle i)).symm)

lemma Host.cap_swap [W.Strict] (hx : W.Host A x) (hy : W.Host B y) (t : ℝ) :
    W.cap (B * A) (y * x) t = W.cap (A * B) (x * y) t := by
  rw [← (W.isom_swap hx.bundle hy.bundle).cap, Ob.map_swap_mul hx.le hy.le]

namespace Reg

variable [W.Strict] (hx : W.Reg A x) (hy : W.Host B y)
include hx hy

lemma P_le_mul_pre (hle : ∀ i, p.tgt i ≤ (W.η.ob B).full) (t : ℝ) :
    ((W.D (A * B)).restrict (· ≤ x * y)).P (p.map ((W.η.ob A).full * ·)) t =
      ((W.D (W.pre A x * B)).restrict (· ≤ (W.η.ob (W.pre A x)).full * y)).P
        (p.map ((W.η.ob (W.pre A x)).full * ·)) t := by
  let j := ((W.η.ob A).incl x) * (W.η.ob B).id
  have h : W.CapMono (W.pre A x * B) (A * B) j := by
    have eq : j = W.η.arr (W.inc A x * B.id) := by
      rw [W.η.arr_mulT,hx.eta_inc,W.η.arr_idT]
    rw [eq]
    apply (hx.bundle.mul hy.bundle).capMono (by wt) (hy.bundle.flat.mono_mul_id (W.mono_inc _ _))
    rw [Arr.im_mul,Ob.im_id]
    exact hx.saturated_inc.mul_full hy.bundle
  rw [hx.eta_pre]
  have e : j.map (((W.η.ob A).sub x).full * y) = x * y := by
    rw [Arr.map_mul_id (by wt) hy.le, Arr.map_full (by wt), Ob.im_incl hx.le]
  rw [← e, h.P_le_comap,p.map_map]
  congr 1
  refine Pens.ext rfl (funext fun i => ?_)
  change j.comap ((W.η.ob A).full * p.tgt i) = _ * p.tgt i
  rw [Arr.comap_mul_mul (by wt) (by rw [Ob.tgt_id]; exact hle i), h.mono.ker, bot_sup_eq,
    Arr.comap_full (by wt), Ob.src_incl, Ob.comap_id, inf_eq_left.mpr (hle i)]

variable [W.Metric] [W.TiltCompat] [TensorPressureTheory]

section
variable (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ (W.η.ob B).full)
include hp hle

lemma P_le_mul_left (t : ℝ) :
    ((W.D (A * B)).restrict (· ≤ x * y)).P (p.map ((W.η.ob A).full * ·)) t =
      ∫ z, ((W.D B).restrict (· ≤ y)).P p (t + z) ∂(W.slope (W.pre A x)).μ := by
  rw [hx.P_le_mul_pre hy hle]
  exact (hx.bundle_pre.P_full_mul hy.bundle hp hle).hard hy.le t

lemma P_le_mul_right (t : ℝ) :
    ((W.D (B * A)).restrict (· ≤ y * x)).P (p.map (· * (W.η.ob A).full)) t =
      ∫ z, ((W.D B).restrict (· ≤ y)).P p (t + z) ∂(W.slope (W.pre A x)).μ := by
  rw [hx.toHost.P_le_swap hy hle]
  exact hx.P_le_mul_left hy hp hle t

lemma dev_P_le_mul_left (t u : ℝ) :
    |((W.D (A * B)).restrict (· ≤ x * y)).P (p.map ((W.η.ob A).full * ·)) t -
        len x * ((W.D B).restrict (· ≤ y)).P p (t + u)| ≤
      len y * (W.slope (W.pre A x)).dev u := by
  rw [hx.P_le_mul_left hy hp hle, ← hx.r_pre, ← hx.bundle_pre.slope_mass]
  exact (hy.bundle.good.restrict_le y).feasible.dev_integral_P (fun _ h => h.2) _ _ _ _

lemma dev_P_le_mul_right (t u : ℝ) :
    |((W.D (B * A)).restrict (· ≤ y * x)).P (p.map (· * (W.η.ob A).full)) t -
        len x * ((W.D B).restrict (· ≤ y)).P p (t + u)| ≤
      len y * (W.slope (W.pre A x)).dev u := by
  rw [hx.toHost.P_le_swap hy hle]
  exact hx.dev_P_le_mul_left hy hp hle t u

lemma P_le_mul_le_left (t u : ℝ) :
    ((W.D (A * B)).restrict (· ≤ x * y)).P (p.map ((W.η.ob A).full * ·)) (t + u) ≤
      len x * ((W.D B).restrict (· ≤ y)).P p u + len y * W.cap A x t := by
  rw [hx.P_le_mul_left hy hp hle, ← hx.r_pre, ← hx.bundle_pre.slope_mass,
    hx.cap_eq, ← hx.bundle_pre.slope_call]
  exact (hy.bundle.good.restrict_le y).feasible.integral_P_le (fun _ h => h.2) _ _ _ _

lemma P_le_mul_le_right (t u : ℝ) :
    ((W.D (B * A)).restrict (· ≤ y * x)).P (p.map (· * (W.η.ob A).full)) (t + u) ≤
      len x * ((W.D B).restrict (· ≤ y)).P p u + len y * W.cap A x t := by
  rw [hx.toHost.P_le_swap hy hle]
  exact hx.P_le_mul_le_left hy hp hle t u

end

lemma cap_mul_left (t : ℝ) :
    W.cap (A * B) (x * y) t =
      ∫ z, W.cap B y (t + z) ∂(W.slope (W.pre A x)).μ := by
  simpa only [cap,Deg.cap_eq_P,Pens.map_empty] using
    hx.P_le_mul_left hy Pens.empty_nonneg (by simp) t


lemma cap_mul_right (t : ℝ) :
    W.cap (B * A) (y * x) t =
      ∫ z, W.cap B y (t + z) ∂(W.slope (W.pre A x)).μ := by
  rw [hx.toHost.cap_swap hy, hx.cap_mul_left hy]

lemma dev_cap_mul_left (t u : ℝ) :
    |W.cap (A * B) (x * y) t - len x * W.cap B y (t + u)| ≤
      len y * (W.slope (W.pre A x)).dev u := by
  simpa only [cap,Deg.cap_eq_P,Pens.map_empty] using
    hx.dev_P_le_mul_left hy Pens.empty_nonneg (by simp) t u

lemma dev_cap_mul_right (t u : ℝ) :
    |W.cap (B * A) (y * x) t - len x * W.cap B y (t + u)| ≤
      len y * (W.slope (W.pre A x)).dev u := by
  rw [hx.toHost.cap_swap hy]
  exact hx.dev_cap_mul_left hy t u

lemma cap_mul_le_left (t u : ℝ) :
    W.cap (A * B) (x * y) (t + u) ≤ len y * W.cap A x t + len x * W.cap B y u := by
  rw [add_comm (_*_)]
  simpa only [cap,Deg.cap_eq_P,Pens.map_empty] using
    hx.P_le_mul_le_left hy Pens.empty_nonneg (by simp) t u

lemma cap_mul_le_right (t u : ℝ) :
    W.cap (B * A) (y * x) (t + u) ≤ len x * W.cap B y t + len y * W.cap A x u := by
  rw [hx.toHost.cap_swap hy, add_comm t, add_comm (_*_)]
  exact hx.cap_mul_le_left hy u t

end Reg
end OAI.NumberTheory.BSD.RADCOM.Coh

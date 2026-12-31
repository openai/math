module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVacLambda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame

/-!
# Homothety of Cauchy data

For a change in measured lengths by a factor `a > 0`, i.e. spacetime metric
multiplied by `a ^ 2`. No change of marking (as distinguished from
`Data.zoom`). Used e.g. for scaling to the core mass in the reflecting
insertion experiment (ADc, ADk).

* `Data.scale`, regularity, interaction with pullback.
* `VacAtΛ.scale`: vacuum constraints.
* `Coord.sliceData_smul` and `Lor.scale_data`: slice data of the new metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace Data

/-- Scale data with length factor `a`. -/
def scale (d : Data) (a : ℝ) : Data :=
  fun x => (a ^ 2 • (d x).1, a • (d x).2)

lemma h_scale (d : Data) (a : ℝ) : (d.scale a).h = a ^ 2 • d.h := rfl
lemma k_scale (d : Data) (a : ℝ) : (d.scale a).k = a • d.k := rfl

lemma scale_congr {d e : Data} {x : V 3} (he : d x = e x) (a : ℝ) :
    d.scale a x = e.scale a x := by unfold scale; rw [he]

lemma scale_one (d : Data) : d.scale 1 = d :=
  funext fun _ => by rw [scale, one_pow, one_smul, one_smul]

lemma scale_scale (d : Data) (a b : ℝ) :
    (d.scale a).scale b = d.scale (b * a) := by
  funext x
  simp only [scale, smul_smul, mul_pow]

lemma scale_inv_scale (d : Data) {a : ℝ} (ha : a ≠ 0) :
    (d.scale a⁻¹).scale a = d := by
  rw [scale_scale, mul_inv_cancel₀ ha, scale_one]

lemma scale_scale_inv (d : Data) {a : ℝ} (ha : a ≠ 0) :
    (d.scale a).scale a⁻¹ = d := by
  rw [scale_scale, inv_mul_cancel₀ ha, scale_one]

lemma scale_eq_iff {d e : Data} {x : V 3} {a : ℝ} (ha : a ≠ 0) :
    d.scale a x = e.scale a x ↔ d x = e x := by
  refine ⟨fun h => ?_, fun h => scale_congr h _⟩
  simpa only [scale_scale_inv _ ha] using scale_congr h a⁻¹

lemma scale_pullback (d : Data) (a : ℝ) (f : V 3 → V 3) :
    (d.scale a).pullback f = (d.pullback f).scale a := by
  funext x
  refine Prod.ext ?_ ?_
  · exact smul_pull ..
  · exact smul_pull ..

lemma contDiffAt_scale {d : Data} {x : V 3} {j : ℕ∞ω} (hd : ContDiffAt ℝ j d x) (a : ℝ) :
    ContDiffAt ℝ j (d.scale a) x :=
  (hd.fst.const_smul _).prodMk (hd.snd.const_smul _)

lemma contDiff_scale {d : Data} {j : ℕ∞ω} (hd : ContDiff ℝ j d) (a : ℝ) :
    ContDiff ℝ j (d.scale a) :=
  (hd.fst.const_smul _).prodMk (hd.snd.const_smul _)

lemma tendsCAt_scale {ι : Type*} {l : Filter ι} {d : ι → Data} {d₀ : Data} {x : V 3}
    {a : ι → ℝ} {a₀ : ℝ} {j : ℕ∞ω} (hd : TendsCAt j l d d₀ x) (ha : Tendsto a l (𝓝 a₀)) :
    TendsCAt j l (fun i => (d i).scale (a i)) (d₀.scale a₀) x :=
  ((tendsCAt_const (ha.pow 2)).smul hd.fst).prodMk ((tendsCAt_const ha).smul hd.snd)

/-! ## Constraints -/

lemma ValidAt.scale {d : Data} {x : V 3} (hd : d.ValidAt x) {a : ℝ} (ha : a ≠ 0) :
    (d.scale a).ValidAt x :=
  ⟨hd.pos.smul (sq_pos_of_ne_zero ha), hd.symm.smul _⟩

lemma ham_scale (d : Data) {a : ℝ} (ha : a ≠ 0) (x : V 3) :
    (d.scale a).ham x = (a ^ 2)⁻¹ * d.ham x := by
  have hc : (a ^ 2)⁻¹ * a = a⁻¹ := by rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ ha, mul_one]
  have hfg (A B : Mat 3 3) : (a ^ 2 • A)⁻¹ * (a • B) = a⁻¹ • (A⁻¹ * B) := by
    rw [Coord.inv_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc]
  rw [ham, h_scale, k_scale, ham]
  simp only [Coord.ham, Coord.scalar_smul (pow_ne_zero _ ha),
    Pi.smul_apply, hfg]
  rw [Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.trace_smul, smul_eq_mul]
  ring

lemma mom_scale (d : Data) {a : ℝ} (ha : a ≠ 0) (x : V 3) :
    (d.scale a).mom x = a⁻¹ • d.mom x := by
  have h (i j k) : Coord.nabla (a ^ 2 • d.h) (a • d.k) x i j k =
      a * Coord.nabla d.h d.k x i j k := by
    rw [Coord.nabla]
    erw [pd_const_smul (f := d.k) a]
    simp only [Coord.nabla, Coord.christ_smul (pow_ne_zero _ ha),
      Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_sub, Finset.mul_sum]
    refine congrArg (Sub.sub (_ : ℝ)) (Finset.sum_congr rfl fun l _ => ?_)
    rw [mul_add, mul_left_comm a, mul_left_comm a]
  have hc : (a ^ 2)⁻¹ * a = a⁻¹ := by rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ ha, mul_one]
  rw [mom, h_scale, k_scale, mom]
  funext i
  simp only [Coord.mom, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, h, Coord.inv_smul,
    Matrix.smul_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, mul_mul_mul_comm, hc]

lemma VacAtΛ.scale {d : Data} {x : V 3} {Λ : ℝ} (hd : d.VacAtΛ Λ x) {a : ℝ} (ha : a ≠ 0) :
    (d.scale a).VacAtΛ ((a ^ 2)⁻¹ * Λ) x :=
  ⟨hd.toValidAt.scale ha, by rw [ham_scale _ ha, hd.ham, mul_left_comm],
    by rw [mom_scale _ ha, hd.mom, smul_zero]⟩

lemma VacAt.scale {d : Data} {x : V 3} (hd : d.VacAt x) {a : ℝ} (ha : a ≠ 0) :
    (d.scale a).VacAt x := by
  simpa only [mul_zero, vacAtΛ_zero] using (vacAtΛ_zero.mpr hd).scale ha

lemma SmoothVacΛ.scale {d : Data} {Λ : ℝ} (hd : d.SmoothVacΛ Λ) {a : ℝ} (ha : a ≠ 0) :
    (d.scale a).SmoothVacΛ ((a ^ 2)⁻¹ * Λ) :=
  ⟨contDiff_scale hd.cd _, fun x => (hd.vac x).scale ha⟩

lemma SmoothVac.scale {d : Data} (hd : d.SmoothVac) {a : ℝ} (ha : a ≠ 0) :
    (d.scale a).SmoothVac :=
  ⟨contDiff_scale hd.cd _, fun x => (hd.vac x).scale ha⟩

end Data

/-! ## Induced data -/

variable {m n : ℕ} {a : ℝ}

lemma sliceNormal_smul_sq [NeZero n] (g : Mat n n) (ha : 0 < a) :
    sliceNormal (a ^ 2 • g) = a⁻¹ • sliceNormal g := by
  have hu : ((a ^ 2)⁻¹ • g⁻¹).col 0 = (a ^ 2)⁻¹ • g⁻¹.col 0 := rfl
  rw [sliceNormal, sliceNormal, Coord.inv_smul, Matrix.smul_apply, smul_eq_mul, hu, smul_smul,
    smul_smul, ← mul_neg, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq ha.le,
    mul_inv, inv_inv]
  rw [sq, mul_inv, ← mul_assoc]
  congr 1
  field_simp

namespace Coord

lemma scaled_second (g : V n → Mat n n) (f : V m → V n) (x : V m)
    (ν : V n) (r s : ℝ) :
    second (r • g) f x (s • ν) = (r * s) • second g f x ν := by
  ext i j
  rw [second, Matrix.of_apply, Pi.smul_apply, smul_bil, bil_smul_left,
    Matrix.smul_apply, second, Matrix.of_apply, smul_eq_mul, mul_neg, mul_assoc]
  by_cases hr : r = 0
  · simp only [hr, zero_mul]
  · unfold acc along
    rw [christApply_smul hr]

lemma sliceData_smul (ha : 0 < a) (g : V 4 → Mat 4 4) (t : ℝ) :
    sliceData (a ^ 2 • g) t = (sliceData g t).scale a := by
  funext x
  unfold sliceData Data.scale
  refine Prod.ext rfl ?_
  dsimp only
  rw [Pi.smul_apply, sliceNormal_smul_sq _ ha, scaled_second,
    sq, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]

end Coord

namespace Lor

variable {N : Mfd 4}

lemma scale_first (g : Lor N) (r : ℝ) (M : Mfd m) (f : M → N) (x : M) :
    (g.scale r).first M f x = r • g.first M f x :=
  smul_pull r (g.mat (f x)) _

lemma scaled_second (g : Lor N) (r : ℝ) (M : Mfd m) (f : M → N) (x : M)
    (s : ℝ) (ν : V 4) :
    (g.scale r).second M f x (s • ν) = (r * s) • g.second M f x ν := by
  unfold second
  rw [show (g.scale r).mat = r • g.mat from rfl, Mfd.inChart_smul, Coord.scaled_second]

lemma scale_second (g : Lor N) (r : ℝ) (M : Mfd m) (f : M → N) (x : M)
    (ν : V 4) :
    (g.scale r).second M f x ν = r • g.second M f x ν := by
  simpa only [one_smul, mul_one] using scaled_second g r M f x 1 ν

variable {g : Lor N} {M : Mfd 3} {f : M → N} {x : M}

lemma scale_normal (hg : (g.cone (f x)).Good) (hp : (g.first M f x).PosDef)
    {r : ℝ} (hr : 0 < r) :
    (g.scale (r ^ 2)).normal M f x = r⁻¹ • g.normal M f x := by
  have h := hg.normal_scale (A := jac M N f x) hp (sq_pos_of_pos hr)
  rw [Real.sqrt_sq hr.le] at h
  exact h

lemma scale_dataK (hg : (g.cone (f x)).Good) (hp : (g.first M f x).PosDef)
    {r : ℝ} (hr : 0 < r) :
    (g.scale (r ^ 2)).dataK M f x = r • g.dataK M f x := by
  unfold dataK
  rw [scale_normal hg hp hr, scaled_second, sq, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]

lemma scale_data {σ : V 3 → N} {x : V 3}
    (hg : (g.cone (σ x)).Good) (hp : ((g.data σ).h x).PosDef) (ha : 0 < a) :
    (g.scale (a ^ 2)).data σ x = (g.data σ).scale a x :=
  Prod.ext (g.scale_first _ _ _ _) (scale_dataK hg hp ha)

end Lor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

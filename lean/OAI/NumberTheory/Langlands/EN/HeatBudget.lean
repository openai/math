module

public import OAI.NumberTheory.Langlands.EN.Recession
public import OAI.NumberTheory.Langlands.EN.EntropyWorld
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.CAT0Sector
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.LinearCombination

/-!
# Heat budget

The weighted budget both controls squared errors and propagates along
interpolations and heat additions. Cf. P4 heat:compare and heat:iteration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

variable {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X]

namespace SunMap

variable {Y : Type} [MetricSpace Y] [Zero Y] [CAT0 Y] [CompleteSpace Y]
  (R : SunMap X Y) {T : ℝ} (x y : X)

theorem heat_compare (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    dist (R (dilate T (coneAdd x (dilate s y))))
      ((R.dir y).ray (R (dilate T x)) (s*T)) ^ 2 ≤
        2*s*T * (R.J y (R (dilate T x)) - T * pairing x y) := by
  let w := coneAdd x (dilate s y)
  have hp : pairing x y + s * dist y 0 ^ 2 ≤ pairing y w := by
    rw [← pairing_self, ← pairing_dilate _ _ hs, pairing_comm y w]
    exact pairing_coneAdd_ge ..
  have hd : dist (R (dilate T x)) (R (dilate T w)) ≤ T * (s * dist y 0) := by
    apply (R.dist_le ..).trans
    rw [dist_dilate _ _ hT.le]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    simpa [dist_comm (0 : X), dist_dilate_zero y hs] using dist_coneAdd_le x 0 x (dilate s y)
  have hj : T * (pairing x y + s * dist y 0 ^ 2) ≤ R.J y (R (dilate T w)) :=
    (le_div_iff₀' hT).mp (hp.trans (sub_nonneg.mp (R.J_div_sub_pairing_nonneg hT ..)))

  rw [dist_comm]
  apply ((R.dir y).dist_ray_sq_le _ _ (mul_nonneg hs hT.le)).trans
  rw [R.dir_speed, ← (R.dir y).busemann_sub 0]
  unfold J at *
  linear_combination pow_le_pow_left₀ dist_nonneg hd 2 + 2 * s * T * hj

lemma heatEnergy_image (hT : 0 ≤ T) :
    R.heatEnergy T x (R (dilate T x)) = 0 := by
  rw [heatEnergy, J, R.norm, dist_dilate_zero x hT,
    ← R.dir_ray x T, Tits.busemann_ray _ _ hT, R.dir_speed]
  ring

-- HeatBudget propagation uses height convexity with the updated reference `q`.

private lemma energy_interp (hT : 0 < T) {w : ℝ} (hw : 0 ≤ w)
    (z z' : Y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let q := interp z z' t
    let r := w / (2*T)
    r * R.heatEnergy T (interp x y t) q ≤
      (1-t) * (r * R.heatEnergy T x z) + t * (r * R.heatEnergy T y z') +
      w * ((1-t) * R.J x q + t * R.J y q - R.J (interp x y t) q) := by
  intro q r
  have turn : (1-t) * (R.J x z - R.J x q) + t * (R.J y z' - R.J y q) ≤
      (1-t) * t * dist z z' * dist x y := by
    have : 0 ≤ 1-t := sub_nonneg.mpr ht'
    linear_combination ((1-t)*t) * (abs_le.mp (R.J_cross x y z z')).2 +
      (1-t) * (R.J_interp_right x z z' ht ht') + t * (R.J_interp_right y z z' ht ht')
  rw [show w = r * (2*T) from (div_mul_cancel₀ _ (by positivity)).symm]
  unfold heatEnergy
  have hr : 0 ≤ r := by unfold r; positivity
  have : 0 ≤ 1-t := sub_nonneg.mpr ht'

  linear_combination (r*T^2) * dist_interp_sq_le x y 0 ht ht' +
    r * dist_interp_sq_le z z' 0 ht ht' +
    (2*T*r) * turn + (r*t*(1-t)) * sq_nonneg (dist z z' - T * dist x y)

private lemma energy_add (hT : 0 < T) {w : ℝ} (hw : 0 ≤ w) (z : Y) :
    let q := (R.dir y).ray z T
    let r := w / (2*T)
    r * R.heatEnergy T (coneAdd x y) q ≤
      r * R.heatEnergy T x z + 2 * (w *
        ((1-1/2)*R.J x q + 1/2*R.J y q - R.J (interp x y (1/2)) q)) := by
  intro q r
  have hx : R.J x z + T * pairing x y ≤ R.J x q := R.J_dir_ray x y z hT.le
  have hy : R.J y z + T * dist y 0 ^ 2 = R.J y q := by
    rw [J, J, (R.dir y).busemann_ray' _ _ hT.le, R.dir_speed]
    ring
  have hq : dist q 0 ^ 2 ≤ dist z 0 ^ 2 + 2*T * R.J y z + T^2 * dist y 0 ^ 2 := by
    rw [J, ← (R.dir y).busemann_comm]
    simpa using (R.dir y).dist_ray_sq_le z 0 hT.le

  have hc : R.J (coneAdd x y) q = 2 * R.J (interp x y (1/2)) q :=
    R.J_dilate _ _ zero_le_two
  rw [show w = r * (2*T) from (div_mul_cancel₀ _ (by positivity)).symm]
  unfold heatEnergy
  have hr : 0 ≤ r := by unfold r; positivity
  rw [hc, ← pairing_self, pairing_coneAdd_self, pairing_self, pairing_self]
  linear_combination r*hq + (2*T*r)*hx + (2*T*r)*hy

end SunMap

section

variable {V : Type} {Y : V → Type} [∀ v, MetricSpace (Y v)] [∀ v, Zero (Y v)]
  {wt : V → ℝ} {height : X → EReal} {R : ∀ v, SunMap X (Y v)}
  {s : Finset V} {T : V → ℝ}
  {x y : X} {a b : ℝ} {z z' : ∀ v, Y v}

omit [CAT0Cone X] in
lemma heatBudget_le_iff :
    heatBudget wt height R s T x z ≤ a ↔
    height x ≤ ↑(a - ∑ v ∈ s, wt v / (2 * T v) * (R v).heatEnergy (T v) x (z v)) := by
  rw [heatBudget, EReal.coe_sub, EReal.le_sub_iff_add_le (by simp) (by simp)]

variable [∀ v, CAT0 (Y v)] [∀ v, CompleteSpace (Y v)]

lemma le_heatBudget (hw : ∀ v ∈ s, 0 ≤ wt v) (hT : ∀ v ∈ s, 0 ≤ T v) :
    height x + ↑(∑ v ∈ s, wt v / (2 * T v) * dist (R v (dilate (T v) x)) (z v) ^ 2 : ℝ)
      ≤ heatBudget wt height R s T x z :=
  add_le_add le_rfl (EReal.coe_le_coe_iff.mpr <| Finset.sum_le_sum fun v hv ↦
    mul_le_mul_of_nonneg_left ((R v).dist_sq_le_heatEnergy (hT v hv) ..)
      (div_nonneg (hw v hv) (mul_nonneg (by norm_num) (hT v hv))))

lemma heatBudget_sun (hT : ∀ v ∈ s, 0 ≤ T v) :
    heatBudget wt height R s T x (fun v ↦ R v (dilate (T v) x)) = height x := by
  rw [heatBudget, Finset.sum_eq_zero, EReal.coe_zero, add_zero]
  intro v hv
  rw [SunMap.heatEnergy_image _ _ (hT v hv), mul_zero]

theorem CostConvex.heatBudget_interp_le (h : CostConvex wt height R)
    (hw : ∀ v ∈ s, 0 ≤ wt v) (hT : ∀ v ∈ s, 0 < T v)
    (hx : heatBudget wt height R s T x z ≤ a)
    (hy : heatBudget wt height R s T y z' ≤ b)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    heatBudget wt height R s T (interp x y t) (fun v ↦ interp (z v) (z' v) t)
      ≤ ↑((1-t) * a + t * b) := by
  rw [heatBudget_le_iff] at hx hy ⊢
  let q (v : V) := interp (z v) (z' v) t
  apply (h.interp_budget hx hy ht ht' s q).trans
  refine EReal.coe_le_coe_iff.mpr ?_
  have k := Finset.sum_le_sum fun v hv ↦
    (R v).energy_interp x y (hT v hv) (hw v hv) (z v) (z' v) ht ht'
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at k
  linear_combination k

theorem CostConvex.heatBudget_add_le (h : CostConvex wt height R)
    (hom : ∀ u, height (dilate 2 u) = ↑(2 : ℝ) * height u)
    (hw : ∀ v ∈ s, 0 ≤ wt v) (hT : ∀ v ∈ s, 0 < T v)
    (hx : heatBudget wt height R s T x z ≤ a) (hy : height y ≤ b) :
    heatBudget wt height R s T (coneAdd x y) (fun v ↦ ((R v).dir y).ray (z v) (T v))
      ≤ ↑(a + b) := by
  rw [heatBudget_le_iff] at hx ⊢
  let q (v : V) := ((R v).dir y).ray (z v) (T v)
  have hm := h.interp_budget hx hy (t := 1/2) (by norm_num) (by norm_num) s q
  have hd := mul_le_mul_of_nonneg_left hm (EReal.coe_nonneg.mpr zero_le_two)
  rw [← hom, ← EReal.coe_mul] at hd
  apply hd.trans
  refine EReal.coe_le_coe_iff.mpr ?_
  have k := Finset.sum_le_sum fun v hv ↦
    (R v).energy_add x y (hT v hv) (hw v hv) (z v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at k
  linear_combination k

end

namespace World

open Lab

variable {K : LabelKit} {V : Type} (W : World K V) {A : Lab K}

abbrev heatBudget (s : Finset V) (T : V → ℝ) (x : State W.gen A)
    (z : ∀ v, State (W.loc v) A) : EReal :=
  EN.heatBudget W.wt W.height (fun v ↦ (W.sun v).atLab A) s T x z

variable [WorldLaw W] {s : Finset V} {T : V → ℝ} {x y : State W.gen A}
  {a b : ℝ} {z z' : ∀ v, State (W.loc v) A}

theorem recession_bound (hx : W.height x ≤ a) (hy : W.height y ≤ b)
    (hT : ∀ v ∈ s, 0 < T v) :
    ∑ v ∈ s, W.wt v * T v * ((W.sun v).atLab A).defect (T v) x y ^ 2 ≤
      32 * (dist x 0 ^ 2 + dist y 0 ^ 2) * (a + b) := by
  simpa only [mul_zero, sub_zero] using
    (WorldLaw.convex A).recession_bound hx hy (c := 0)
      (by simpa using WorldLaw.height_nonneg _)
      s (fun _ _ ↦ WorldLaw.wt_nonneg _) T hT

theorem dist_sun_clear (hx : W.height x = 0) (hy : W.height y = 0)
    {v : V} (hv : 0 < W.wt v) :
    dist (W.sun v x) (W.sun v y) = dist x y :=
  (WorldLaw.convex A).dist_sun_clear WorldLaw.height_nonneg hx hy hv

lemma le_heatBudget (hT : ∀ v ∈ s, 0 ≤ T v) :
    W.height x +
      ↑(∑ v ∈ s, W.wt v / (2 * T v) * dist (W.sun v (dilate (T v) x)) (z v) ^ 2 : ℝ)
      ≤ W.heatBudget s T x z :=
  EN.le_heatBudget (R := fun v ↦ (W.sun v).atLab A)
    (fun _ _ ↦ WorldLaw.wt_nonneg _) hT

lemma heatBudget_interp_le (hT : ∀ v ∈ s, 0 < T v)
    (hx : W.heatBudget s T x z ≤ a) (hy : W.heatBudget s T y z' ≤ b)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    W.heatBudget s T (interp x y t) (fun v ↦ interp (z v) (z' v) t)
      ≤ ↑((1-t) * a + t * b) :=
  (WorldLaw.convex A).heatBudget_interp_le (fun _ _ ↦ WorldLaw.wt_nonneg _) hT hx hy ht ht'

lemma heatBudget_add_le (hT : ∀ v ∈ s, 0 < T v)
    (hx : W.heatBudget s T x z ≤ a) (hy : W.height y ≤ b) :
    W.heatBudget s T (coneAdd x y) (fun v ↦ ((W.sun v).dir y).ray (z v) (T v))
      ≤ ↑(a + b) :=
  (WorldLaw.convex A).heatBudget_add_le
    (fun _ ↦ WorldLaw.height_hom _ (by norm_num))
    (fun _ _ ↦ WorldLaw.wt_nonneg _) hT hx hy

end World

end OAI.NumberTheory.Langlands.EN

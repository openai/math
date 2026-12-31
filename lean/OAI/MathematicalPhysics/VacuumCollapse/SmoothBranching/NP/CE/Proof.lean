module

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE.Integral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Stress

/-!
# Completion of the conormal estimates

Massless energy current estimates and first variation formulas for
weighted conormal energy. Bootstrap to an a priori bound;
propagation through the seam; persistence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching.Extensions Ultra.Extensions

open Ultra _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open MeasureTheory Gate

def fiber : Fiber ℝ := ContinuousLinearMap.mul ℝ ℝ

lemma pos_fiber : PosFiber fiber where
  symm := mul_comm
  pos _ h := mul_self_pos.mpr h

def flow (b : Mat 4 4) (p : V 4) := stress b fiber (0,p)

lemma flow_smul (b) (c : ℝ) (p) : flow b (c • p) = c ^ 2 • flow b p := by
  unfold flow
  rw [← stress_smul]
  simp

lemma flow_zero (b) : flow b 0 = 0 := by simpa using flow_smul b 0 0

lemma continuous_flow : Continuous (Function.uncurry flow) :=
  continuous_stress continuous_fst continuous_const (continuous_const.prodMk continuous_snd)

lemma wave [StressAPI] {g : Mat 4 4} (h : Sliced g) : GoodWave g⁻¹ := by
  rwa [StressAPI.goodWave_iff, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_ne)]

lemma flow_pos [StressAPI] {g : Mat 4 4} (h : Sliced g) {p : V 4} (hp : p ≠ 0) :
    0 < flow g⁻¹ p 0 :=
  StressAPI.positive (wave h) pos_fiber (fun e => hp (congrArg Prod.snd e))

lemma flow_temporal [StressAPI] {g : Mat 4 4} (h : Sliced g)
    {k : V 4} (hk : (Cone.ofSlice g).temporal k) {p : V 4} (hp : p ≠ 0) :
    0 < k ⬝ᵥ flow g⁻¹ p := by
  have he : waveCone g⁻¹ = Cone.ofSlice g := by
    unfold waveCone
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_ne)]
  apply hk
  · rw [← he]
    exact StressAPI.causal (wave h) pos_fiber _
  · exact fun e => (flow_pos h hp).ne' (congrFun e 0)

@[simp] lemma fiber_apply (x y : ℝ) : fiber x y = x*y := rfl

lemma flow_dot (b : Mat 4 4) (k p : V 4) :
    k ⬝ᵥ flow b p = 2 * bil b k p * (b *ᵥ p) 0 - (b *ᵥ k) 0 * bil b p p := by
  rw [mul_comm (_ * bil _ _ _) _, mul_comm ((b *ᵥ k) 0) _]
  simp only [flow, dotProduct, stress, fiber_apply, mul_zero, sub_zero, stressCoeff, bil,
    Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma flow_gauge {b : Mat 4 4} (hb : b.IsSymm) {k} (hk : bil b k k = 0) (p) (s : ℝ) :
    k ⬝ᵥ flow b (p + s • k) = k ⬝ᵥ flow b p := by
  rw [flow_dot, flow_dot]
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, hk, bil_comm hb p k,
    Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

def current (b : BField) (u : V 4 → ℝ) (x : V 4) := flow (b x) (grad u x)

section
variable {b : BField} {u : V 4 → ℝ} {x : V 4}

lemma cd_current (hb : ContDiffAt ℝ ∞ b x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (current b u) x :=
  contDiffAt_stress hb contDiffAt_const (contDiffAt_const.prodMk (hu.grad (by simp)))

lemma div_current [StressAPI] (hb : ContDiffAt ℝ ∞ b x) (hu : ContDiffAt ℝ ∞ u x)
    (hw : GoodWave (b x)) :
    currentDiv (current b u) x =
      rawbulk (b x) (grad b x) fiber 0 (0, grad u x) (box b u x) := by
  let v := fun y => u y - u x
  have hv : ContDiffAt ℝ 2 v x := (hu.of_le (by decide)).sub contDiffAt_const
  have ev : v x = 0 := sub_self _
  have eg : grad v = grad u := funext fun _ => funext fun _ => pd_sub_const _
  have ew : wavePrincipal (b x) v x = box b u x := by simp [box, wavePrincipal,
    show ∀ i, pd i v = pd i u from fun _ => funext fun _ => pd_sub_const _]
  have e := StressAPI.divergence (hb.of_le (by simp)) (contDiffAt_const (c := fiber))
    hv hw pos_fiber
  simp only [ev, eg, ew, grad_const] at e
  rw [← e]
  apply Finset.sum_congr rfl; intro i _
  have ee : (fun y => stress (b y) fiber (v y, grad u y) i) =
      fun y => current b u y i - b y 0 i * (v y * v y) := by
    ext; simp [current, flow, stress]
  have dv := hv.differentiableAt (by decide)
  have db : DifferentiableAt ℝ (fun y => b y 0 i) x :=
    (entry 0 i).differentiableAt.comp x (hb.differentiableAt (by simp))
  have dc := differentiableAt_pi.mp ((cd_current hb hu).differentiableAt (by simp)) i
  rw [ee, fderiv_fun_sub dc (db.fun_mul (dv.fun_mul dv)), fderiv_fun_mul db (dv.fun_mul dv),
    fderiv_fun_mul dv dv]
  simp [ev]

end

lemma coeff' {a b c : Hy ℝ} (ha : a ≲ b) (hc : c ≲ 1) : a * c ≲ b := by
  simpa only [mul_one] using ha.mul hc

lemma raw_bound {b : Hy (Mat 4 4)} {d : Hy (I → Mat 4 4)}
    {p : Hy (V 4)} {ν s e : Hy ℝ} (hb : ∀ i j, b i j ≲ 1)
    (hd : ∀ a i j, d a i j ≲ ν) (hp : ∀ i, p i ≲ s)
    (he : e ≲ ν * s) :
    rawbulk b d fiber 0 (0,p) e ≲ ν * s ^ 2 := by
  have hdc (a i j) : dStressCoeff b (d a) a i j ≲ ν :=
    ((coeff' ((hd ..).const_mul _) (hb ..)).add
      (coeff ((hb ..).const_mul _) (hd ..))).sub
      ((coeff' (hd ..) (hb ..)).add (coeff (hb ..) (hd ..)))
  unfold rawbulk freebulk
  simp only [fiber_apply, sq, smul_eq_mul]
  apply Bound.add
  · refine Bound.sum fun a _ => ?_
    simp only [freeTerm, fiber_apply, Pi.zero_apply, zero_apply, mul_zero,
      add_zero, sub_zero]
    exact Bound.sum fun i _ => Bound.sum fun j _ => (hdc ..).mul ((hp i).mul (hp j))
  apply Bound.const_mul
  apply Bound.trans (y := s * (ν * s)) _ (.of_ev_eq (.of_forall (mul_left_comm ..)))
  exact (Bound.sum fun i _ => coeff (hb ..) (hp i)).mul he

lemma polar (v : V 4) : ∃ p ∈ Metric.sphere (0 : V 4) 1, ‖v‖ • p = v := by
  by_cases h : v = 0
  · subst v
    exact ⟨fun _ => 1, by simp, by simp⟩
  exact ⟨_, by simp [norm_smul, h], smul_inv_smul₀ (norm_ne_zero_iff.mpr h) v⟩

lemma flow_compare {b : Hy (Mat 4 4)} {k : Hy (V 4)} {b₀ k₀}
    (hb : Near (𝓝 b₀) b) (hk : Near (𝓝 k₀) k) (v : Hy (V 4)) :
    k ⬝ᵥ flow b v ≲ ‖v‖ ^ 2 ∧
    ((∀ p, p ≠ 0 → 0 < k₀ ⬝ᵥ flow b₀ p) → ‖v‖ ^ 2 ≲ k ⬝ᵥ flow b v) := by
  have hh : Ev (∃ p ∈ Metric.sphere (0 : V 4) 1, ‖v‖ • p = v) := .of_forall (polar v)
  obtain ⟨p, hp⟩ := ev_exists.mp hh
  obtain ⟨p₀, hp₀, hn⟩ := (isCompact_sphere ..).exists_near hp.left
  have hf := (hb.prodMk hn).map_nhds continuous_flow.continuousAt
  have he : Near (𝓝 (k₀ ⬝ᵥ flow b₀ p₀)) (k ⬝ᵥ flow b p) :=
    (hk.prodMk hf).map_nhds (continuousAt_fst.dotProduct continuousAt_snd)
  have eq : Ev (‖v‖ ^ 2 * (k ⬝ᵥ flow b p) = k ⬝ᵥ flow b v) :=
    hp.mono fun h => by rw [← smul_eq_mul, ← dotProduct_smul, ← flow_smul, h.2]
  constructor
  · exact (coeff' (Bound.refl (‖v‖ ^ 2)) he.boundOne).congr eq (.of_forall rfl)
  intro h
  have hne : p₀ ≠ 0 := by rintro rfl; simp at hp₀
  exact ((Bound.refl (‖v‖ ^ 2)).mul (he.orderOne (h _ hne).ne').2).congr
    (.of_forall (mul_one _)) eq

/-! ## Slanted slices -/

namespace Chamber

def slope : Chamber → ℝ
  | .vertex => 0
  | .tail _ => 0.4

lemma shift_eq (c : Chamber) (x) : c.shift x = c.slope * rad x := by cases c <;> simp [shift, slope]

def S (c : Chamber) (x : Space) := slant c.slope (c.X x)

lemma S_vertex : vertex.S = fun _ => Pi.single 0 1 := by ext; simp [S, slope, slant_eq]

variable {c : Chamber} {x : Space}

lemma cd_S (hx : x ∈ c.Ω) : ContDiffAt ℝ ∞ c.S x := by
  cases c
  · rw [S_vertex]; exact contDiffAt_const
  · exact (contDiffAt_slant _ (by rw [sp_X]; exact tail_nonzero hx)).comp x (cd_X hx)

lemma S_pos [StressAPI] (hx : x ∈ c.Ω) {g : Mat 4 4} (hg : c.Hyperbolic g) (p : V 4) (hp : p ≠ 0) :
    0 < c.S x ⬝ᵥ flow g⁻¹ p := by
  cases c
  · rw [S_vertex, single_dotProduct, one_mul]
    exact flow_pos hg.1 hp
  · exact flow_temporal hg.1 (hg.2 _ (by rw [sp_X]; exact tail_nonzero hx) _
      (right_mem_Icc.mpr (by norm_num))) hp

lemma S_nonneg [StressAPI] (hx : x ∈ c.Ω) {g : Mat 4 4} (hg : c.Hyperbolic g) (p : V 4) :
    0 ≤ c.S x ⬝ᵥ flow g⁻¹ p :=
  if h : p = 0 then by simp [h, flow_zero] else (S_pos hx hg p h).le

lemma shift_pd (hx : x ∈ c.Ω) (j) : pd j c.shift x = -c.S x j.succ := by
  simp only [S, slant, sp_X, tx_succ, Pi.smul_apply, smul_eq_mul, neg_mul, neg_neg]
  cases c
  · simp [pd_const, slope, show vertex.shift = fun _ => 0 from rfl]
  · rw [funext (shift_eq _), pd_const_mul, ← grad_rad (tail_nonzero hx)]
    rfl

lemma X_pd (hx : x ∈ c.Ω) (j) :
    pd j c.X x = Pi.single j.succ 1 - (c.S x j.succ) • Pi.single 0 1 := by
  ext i
  rw [← pd_apply (diff_X hx)]
  cases i using Fin.cases
  · simp [shift_pd hx, pd_const_add]
  · simp [X, Pi.single_apply, pd_proj]

lemma S_smul {d : ℝ} (hd : 0 < d) : c.S (d • x) = c.S x := by simp [S, slant, dir_smul hd]

lemma X_smul {d : ℝ} (hd : 0 < d) :
    c.X (d • x) = d • c.X x + (1-d) • (c.sign • Pi.single 0 1) := by
  ext i; cases i using Fin.cases
  · rw [X_zero, Pi.add_apply, Pi.smul_apply, X_zero]
    simp [shift_eq, rad_smul, abs_of_pos hd]; ring
  · simp [X]

def dotL (k : V 4) : V 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := dotProduct k
    map_add' := dotProduct_add k
    map_smul' := fun _ _ => dotProduct_smul .. }

def density (c : Chamber) (J : V 4 → V 4) (x : Space) := c.S x ⬝ᵥ J (c.X x)

def side (c : Chamber) (J : V 4 → V 4) (x : Space) :=
  (c.sign * c.density J x) • x - sp (J (c.X x))

variable {J : V 4 → V 4}

lemma cd_density (hx : x ∈ c.Ω) (hJ : ContDiffAt ℝ ∞ J (c.X x)) :
    ContDiffAt ℝ ∞ (c.density J) x :=
  (cd_S hx).dotProduct (hJ.comp x (cd_X hx))

lemma cd_side (hx : x ∈ c.Ω) (hJ : ContDiffAt ℝ ∞ J (c.X x)) :
    ContDiffAt ℝ ∞ (c.side J) x :=
  ((contDiffAt_const.mul (cd_density hx hJ)).smul contDiffAt_id).sub
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mp (hJ.comp x (cd_X hx)) i.succ)

lemma radial_density (hx : x ∈ c.Ω) (hJ : ContDiffAt ℝ ∞ J (c.X x)) :
    fderiv ℝ (c.density J) x x = c.S x ⬝ᵥ
      (fderiv ℝ J (c.X x) (c.X x) - c.sign • pd 0 J (c.X x)) := by
  have sd {n} (y : V n) : HasDerivAt (fun t : ℝ => t • y) y 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const y
  have d1 := ((cd_density hx hJ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (1:ℝ) (sd x) (one_smul _ _).symm
  apply d1.unique
  have d2 : HasDerivAt (fun t : ℝ => c.X (t • x)) (c.X x - c.sign • Pi.single 0 1) 1 := by
    have d := (sd (c.X x)).add (((hasDerivAt_id' (1:ℝ)).const_sub 1).smul_const
      (c.sign • (Pi.single 0 1 : V 4)))
    rw [neg_smul, one_smul, ← sub_eq_add_neg] at d
    exact d.congr_of_eventuallyEq ((eventually_gt_nhds zero_lt_one).mono fun _ ht => X_smul ht)
  have d3 := (dotL (c.S x)).hasFDerivAt.comp_hasDerivAt (1:ℝ)
    ((hJ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (1:ℝ) d2 (by simp))
  rw [map_sub (f := fderiv ℝ _ _), map_smul] at d3
  apply d3.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds zero_lt_one] with t ht
  simp only [Function.comp_apply, density, S_smul ht]
  rfl

lemma side_pd (hx : x ∈ c.Ω) (hJ : ContDiffAt ℝ ∞ J (c.X x)) (j : Fin 3) :
    pd j (fun z => c.side J z j) x =
      c.sign * c.density J x + c.sign * (x j * pd j (c.density J) x) -
      (pd j.succ J (c.X x) j.succ - c.S x j.succ * pd 0 J (c.X x) j.succ) := by
  have dd := (cd_density hx hJ).differentiableAt (by simp)
  have ds : DifferentiableAt ℝ (fun z => c.sign * c.density J z) x :=
    differentiableAt_const _ |>.mul dd
  have dp := differentiableAt_pi.mp (differentiableAt_id (x := x) (𝕜 := ℝ)) j
  have dj := hJ.differentiableAt (by simp)
  have dc := dj.comp x (diff_X hx)
  change pd j (((fun z => c.sign * c.density J z) * (fun z : Space => id z j)) -
    fun z => (J ∘ c.X) z j.succ) x = _
  rw [pd_sub (ds.mul dp) (differentiableAt_pi.mp dc _), pd_apply dc, pd_comp dj (diff_X hx),
    X_pd hx, map_sub, map_smul, pd_mul ds dp, pd_const_mul]
  simp only [id_eq, pd_proj, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  unfold pd
  ring

lemma side_div (hx : x ∈ c.Ω) (hJ : ContDiffAt ℝ ∞ J (c.X x)) :
    currentDiv J (c.X x) + div (c.side J) x = 3 * c.sign * c.density J x +
      c.sign * (c.S x ⬝ᵥ fderiv ℝ J (c.X x) (c.X x)) := by
  have h := radial_density hx hJ
  rw [fderiv_apply_eq_sum_pd, dotProduct_sub, dotProduct_smul] at h
  simp only [smul_eq_mul] at h
  have hj : currentDiv J (c.X x) = ∑ i, pd i J (c.X x) i :=
    Finset.sum_congr rfl fun _ _ => pd_apply (hJ.differentiableAt (by simp)) _
  have hs : c.S x ⬝ᵥ pd 0 J (c.X x) =
      pd 0 J (c.X x) 0 + ∑ j : Fin 3, c.S x j.succ * pd 0 J (c.X x) j.succ := by
    rw [dotProduct, Fin.sum_univ_succ, show c.S x 0 = 1 from slant_zero .., one_mul]
  rw [hj, Fin.sum_univ_succ, div_eq ((cd_side hx hJ).differentiableAt (by simp))]
  simp only [side_pd hx hJ, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, h]
  push_cast
  linear_combination -hs - (c.S x ⬝ᵥ pd 0 J (c.X x)) * c.sign_sq

lemma side_flux {a : ℝ} (ha : c.X x 0 = a * rad x) :
    x ⬝ᵥ c.side J x = c.sign * rad x ^ 2 * (slant a (c.X x) ⬝ᵥ J (c.X x)) := by
  let v := sp (J (c.X x))
  have e : x ⬝ᵥ v = rad x * (dir x ⬝ᵥ v) := by
    rw [← smul_eq_mul, ← smul_dotProduct, rad_smul_dir]
  rw [X_zero, shift_eq] at ha
  rw [side, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← rad_sq, density, S, slant_dot,
    slant_dot, sp_X, e]
  linear_combination
    -c.sign * rad x * (dir x ⬝ᵥ v) * ha + rad x * (dir x ⬝ᵥ v) * c.sign_sq

lemma rim_ne (he : c.edge (c.X x) = 0) : sp (c.X x) ≠ 0 := by
  rw [sp_X, ← rad_pos_iff, edge_X_zero.mp he]
  exact c.rim_pos

lemma side_rim (he : c.edge (c.X x) = 0) :
    x ⬝ᵥ c.side J x =
      c.sign * c.rim ^ 2 * (grad c.edge (c.X x) ⬝ᵥ J (c.X x)) := by
  have ha := sub_eq_zero.mp he
  rw [sp_X] at ha
  rw [side_flux ha, edge_X_zero.mp he, grad_edge c (rim_ne he), slant_eq]

lemma side_exit [StressAPI] {a : ℝ} (hc : (tail a).Valid) (hx : rad x = (tail a).high)
    {g : Mat 4 4} (hg : (tail a).Hyperbolic g) {p} (he : J ((tail a).X x) = flow g⁻¹ p) :
    x ⬝ᵥ (tail a).side J x ≤ 0 := by
  have ha : (tail a).X x 0 = a * rad x := by
    simp only [X_zero, shift, sign, hx, high]
    field_simp [hc.tail_pos.ne']
    ring
  rw [side_flux ha, he, sign]
  apply mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  by_cases hp : p = 0
  · simp [hp, flow_zero]
  have hn : sp ((tail a).X x) ≠ 0 := by rw [sp_X, ← rad_pos_iff, hx]; exact hc.high_pos
  exact (flow_temporal hg.1 (hg.2 _ hn _ ⟨hc.1.le, by linarith [hc.2]⟩) hp).le

lemma cont_currentDiv {y} (hJ : ContDiffAt ℝ ∞ J y) : ContinuousAt (currentDiv J) y := by
  have h (i : I) : ContinuousAt (pd i (fun y => J y i)) y :=
    (((contDiffAt_pi.mp hJ i).pd i (by simp : (0:ℕ∞ω) + 1 ≤ ∞)).continuousAt)
  change ContinuousAt (fun y => ∑ i, pd i (fun y => J y i) y) y
  fun_prop

end Chamber

open Chamber

/-! ## Terms in the energy sum -/

def Term (k : ℕ) := Slot × Words k × I × I

instance (k) : Fintype (Term k) := by unfold Term; infer_instance

namespace Term

variable {k : ℕ} (t : Term k)

def i : Slot := t.1
def w : List Gen := t.2.1.val
lemma length : t.w.length ≤ k := t.2.1.property
def l : List I := [t.2.2.1, t.2.2.2]
def n := (grade t.i).val + 3

def test (u : WField) := pds t.l (word t.w (compSlot u t.i))
def J (r : Run) := current r.principal (t.test r.u)

lemma grad_test (u j y) :
    grad (t.test u) y j = pds (j :: t.l) (word t.w (compSlot u t.i)) y := by
  rfl

lemma J_scale (r : Run) (d y) :
    t.J (r.scale d) y = (d ^ t.n) ^ 2 • t.J r (d • y) := by
  unfold J current test
  rw [Run.scale, slot_zoom, word_scale, pds_scale, grad_scale, flow_smul]
  rfl

variable {c : Chamber} {r : Run} {x : Space} {y : V 4}

lemma cd_test {u : WField} (hu : ContDiffAt ℝ ∞ u y) : ContDiffAt ℝ ∞ (t.test u) y :=
  cd_pds (cd_word (cd_slot hu _) _) _

lemma cd_J (h : r.Good c) (hy : y ∈ r.region c) : ContDiffAt ℝ ∞ (t.J r) y :=
  cd_current (h.null_principal.cd _ hy) (t.cd_test (h.smooth _ hy).1)

lemma cd_J_unit (hc : c.Valid) (h : r.Normalized c) (hx : x ∈ c.Ω) :
    ContDiffAt ℝ ∞ (t.J r) (c.X x) :=
  t.cd_J h.toGood (h.mem ((X_mem hc).mpr hx))

lemma rim (hc : c.Valid) (h : r.Normalized c) (hx : x ∈ c.Ω) (he : c.edge (c.X x) = 0) :
    x ⬝ᵥ c.side (t.J r) x = c.sign * c.rim ^ 2 *
      (grad c.edge (c.X x) ⬝ᵥ current r.principal (t.test r.v) (c.X x)) := by
  have hy := h.mem ((X_mem hc).mpr hx)
  have hv : Run.Vanishes c r (fun y => t.test r.u y - t.test r.v y) :=
    (h.match_word hc h.long _ _).vanishes (l := t.l) le_rfl
  have hg := hv.grad_eq hc h.long hy he
  rw [grad_sub ((t.cd_test (h.smooth _ hy).1).differentiableAt (by simp))
    ((t.cd_test (h.trace _ hy he).1).differentiableAt (by simp))] at hg
  have hn := h.null _ hy he
  have hne := neg_ne_zero.mpr (time_ne (rim_ne he) he)
  rw [eta_grad (rim_ne he) he, bil_smul_left, bil_smul_right,
    mul_eq_zero_iff_left hne, mul_eq_zero_iff_left hne] at hn
  rw [side_rim he]
  unfold J current Run.principal
  rw [sub_eq_iff_eq_add'.mp hg, flow_gauge ((h.symm _).inv) hn]

def energy (c : Chamber) (r : Run) := ∫ x in c.Ω, c.density (t.J r) x

def bulk (c : Chamber) (r : Run) := ∫ x in c.Ω, currentDiv (t.J r) (c.X x)
def flux (c : Chamber) (r : Run) := ∫ x in c.Ω, div (c.side (t.J r)) x

lemma cont_density (hc : c.Valid) (h : r.Normalized c) :
    ContinuousOn (c.density (t.J r)) c.Ω :=
  fun _ hx => (cd_density hx (t.cd_J_unit hc h hx)).continuousAt.continuousWithinAt

lemma nonneg_density [StressAPI] (hc : c.Valid) (h : r.Normalized c) (hx : x ∈ c.Ω) :
    0 ≤ c.density (t.J r) x :=
  S_nonneg hx (h.sliced _ (h.mem ((X_mem hc).mpr hx))) _

lemma energy_nonneg [StressAPI] (hc : c.Valid) (h : r.Normalized c) :
    0 ≤ t.energy c r :=
  setIntegral_nonneg c.meas fun _ hx => t.nonneg_density hc h hx

lemma cont_bulk (hc : c.Valid) (h : r.Normalized c) :
    ContinuousOn (fun x => currentDiv (t.J r) (c.X x)) c.Ω :=
  fun _ hx => ((cont_currentDiv (t.cd_J_unit hc h hx)).comp (cont_X hx)).continuousWithinAt

lemma cont_flux (hc : c.Valid) (h : r.Normalized c) :
    ContinuousOn (div (c.side (t.J r))) c.Ω :=
  fun _ hx => (cont_div ((cd_side hx (t.cd_J_unit hc h hx)).of_le
    (by simp))).continuousWithinAt

lemma tube {P : ℝ × Space → Prop} {a : ℝ} (h : ∀ x ∈ c.Ω, ∀ᶠ p in 𝓝 (a,x), P p) :
    ∃ K, IsCompact K ∧ K ∈ 𝓝 a ∧ ∀ p ∈ K ×ˢ c.Ω, P p := by
  have hs : {a} ×ˢ c.Ω ⊆ interior {p | P p} := by
    rintro ⟨_, x⟩ ⟨rfl : _ = a, hx⟩
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨u, v, hu, -, ha, hv, hs⟩ :=
    generalized_tube_lemma isCompact_singleton c.compact isOpen_interior hs
  obtain ⟨K, hK, hk, hk'⟩ := exists_compact_subset hu (ha rfl)
  exact ⟨K, hK, mem_interior_iff_mem_nhds.mp hk, fun _ hp =>
    interior_subset (hs ⟨hk' hp.1, hv hp.2⟩)⟩

lemma differentiate {F : ℝ → Space → ℝ} {D : Space → ℝ} {a : ℝ}
    (hf : ∀ x ∈ c.Ω, ContDiffAt ℝ 1 (Function.uncurry F) (a,x))
    (hd : ∀ x ∈ c.Ω, HasDerivAt (fun z => F z x) (D x) a) :
    HasDerivAt (fun z => ∫ x in c.Ω, F z x) (∫ x in c.Ω, D x) a := by
  obtain ⟨K, hK, ha, hs⟩ := tube (fun x hx => (hf x hx).eventually (by decide))
  have ha' := mem_of_mem_nhds ha
  have hc : ContinuousOn (Function.uncurry F) (K ×ˢ c.Ω) :=
    fun p hp => (hs p hp).continuousAt.continuousWithinAt
  let F' := fun z x => fderiv ℝ (Function.uncurry F) (z,x) (1,0)
  have hc' : ContinuousOn (Function.uncurry F') (K ×ˢ c.Ω) :=
    fun p hp => (((hs p hp).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  obtain ⟨C, hC⟩ := (hK.prod c.compact).exists_bound_of_continuousOn hc'
  have d (x) (hx : x ∈ c.Ω) (z) (hz : z ∈ K) :
      HasDerivAt (fun y => F y x) (F' z x) z :=
    ((hs (z,x) ⟨hz, hx⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq z
      ((hasDerivAt_id' z).prodMk (hasDerivAt_const z x)) rfl
  rw [setIntegral_congr_fun c.meas (show EqOn D (F' a) c.Ω from fun x hx =>
    (hd x hx).unique (d x hx a ha'))]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F') (bound := fun _ => C) ha
    (mem_of_superset ha (fun _ hz => (slice_cont hc hz).aestronglyMeasurable c.meas))
    ((slice_cont hc ha').integrableOn_compact c.compact)
    ((slice_cont hc' ha').aestronglyMeasurable c.meas)
    ((ae_restrict_mem c.meas).mono fun x hx z hz => hC (z,x) ⟨hz, hx⟩)
    (integrableOn_const c.compact.measure_lt_top.ne)
    ((ae_restrict_mem c.meas).mono d)).2

def moment (c : Chamber) (r : Run) (z : ℝ) := ∫ x in c.Ω, c.S x ⬝ᵥ t.J r (z • c.X x)

lemma moment_one : t.moment c r 1 = t.energy c r := by simp [moment, energy, density]

lemma moment_deriv (hc : c.Valid) (h : r.Normalized c) :
    HasDerivAt (t.moment c r)
      (c.sign * (t.bulk c r + t.flux c r) - 3 * t.energy c r) 1 := by
  have ib := (t.cont_bulk hc h).integrableOn_compact (μ := volume) c.compact
  have ifl := (t.cont_flux hc h).integrableOn_compact (μ := volume) c.compact
  have idn := (t.cont_density hc h).integrableOn_compact (μ := volume) c.compact
  rw [bulk, flux, energy, ← integral_add ib ifl, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((show IntegrableOn (fun x => currentDiv (t.J r) (c.X x) +
      div (c.side (t.J r)) x) c.Ω volume from ib.add ifl).const_mul c.sign) (idn.const_mul 3)]
  unfold moment
  apply differentiate
  · intro x hx
    have cj : ContDiffAt ℝ ∞ (t.J r) ((1:ℝ) • c.X x) := by
      simpa using t.cd_J_unit hc h hx
    have s := (cd_S hx).comp ((1:ℝ),x) contDiffAt_snd
    have u := (cd_X hx).comp ((1:ℝ),x) contDiffAt_snd
    have v := contDiffAt_fst.smul u
    have w := cj.comp ((1:ℝ),x) v
    exact (s.dotProduct w).of_le (by simp)
  intro x hx
  have cj := t.cd_J_unit hc h hx
  rw [side_div hx cj]
  have ds : HasDerivAt (fun z : ℝ => z • c.X x) (c.X x) 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const (c.X x)
  have d : HasDerivAt (fun z : ℝ => c.S x ⬝ᵥ t.J r (z • c.X x))
      (c.S x ⬝ᵥ fderiv ℝ (t.J r) (c.X x) (c.X x)) 1 :=
    (dotL (c.S x)).hasFDerivAt.comp_hasDerivAt 1
      ((cj.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 1 ds (by simp))
  convert d using 1
  linear_combination (3 * c.density (t.J r) x +
    (c.S x ⬝ᵥ fderiv ℝ (t.J r) (c.X x) (c.X x))) * c.sign_sq

lemma energy_mul (d z : ℝ) :
    t.energy c (r.scale (d*z)) = (z ^ t.n)^2 * t.moment c (r.scale d) z := by
  unfold energy moment density
  rw [← integral_const_mul]
  apply setIntegral_congr_fun c.meas
  intro x _
  dsimp only
  rw [J_scale, J_scale, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_smul,
    mul_pow]
  ring

def rate (c : Chamber) : ℝ := 2 * (t.n - c.weight t.i)

def diag (c : Chamber) := c.sign * (t.rate c - 3)

lemma diag_neg (c) : t.diag c ≤ -0.2 := by
  have hi : ((grade t.i).val : ℝ) ≤ 2 := by exact_mod_cast (show (grade t.i).val ≤ 2 by omega)
  have lo : 0 ≤ ((grade t.i).val : ℝ) := by positivity
  cases c <;> simp [diag, sign, rate, n, weight, Chamber.p] <;> linarith

def factorAt (c : Chamber) (d : ℝ) := d ^ (-2 * c.weight t.i)

def normalized (c : Chamber) (r : Run) (d : ℝ) := t.factorAt c d * t.energy c r

/-- weighted summand at depth d -/
def atDepth (c : Chamber) (r : Run) (d : ℝ) := t.normalized c (r.scale d) d

def rhs (c : Chamber) (r : Run) (d : ℝ) :=
  t.diag c * t.normalized c r d + t.factorAt c d * (t.bulk c r + t.flux c r)

variable {d z : ℝ}

lemma rpow_rate (hc : 0 < z) :
    z ^ t.rate c = t.factorAt c z * (z ^ t.n)^2 := by
  rw [show t.rate c = -2 * c.weight t.i + t.n * (2:ℕ) by unfold rate; push_cast; ring,
    Real.rpow_add hc, Real.rpow_mul_natCast hc.le, Real.rpow_natCast]
  rfl

lemma atDepth_mul (hd : 0 < d) (hz : 0 < z) :
    t.atDepth c r (d*z) = t.factorAt c d * (z ^ t.rate c * t.moment c (r.scale d) z) := by
  rw [atDepth, normalized, energy_mul, t.rpow_rate hz]
  unfold factorAt
  rw [Real.mul_rpow hd.le hz.le]
  ring

lemma radial_deriv (hd : 0 < d) (hc : c.Valid) (h : (r.scale d).Normalized c) :
    HasDerivAt (fun z => t.atDepth c r (d*z)) (c.sign * t.rhs c (r.scale d) d) 1 := by
  have hpow : HasDerivAt (fun z : ℝ => z ^ t.rate c) (t.rate c) 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := t.rate c) (.inl one_ne_zero)
  have D := (hpow.mul (t.moment_deriv hc h)).const_mul (t.factorAt c d)
  rw [moment_one, Real.one_rpow] at D
  apply HasDerivAt.congr_of_eventuallyEq _
    ((eventually_gt_nhds zero_lt_one).mono fun _ hz => t.atDepth_mul hd hz)
  convert! D using 1
  unfold rhs diag normalized
  linear_combination ((t.rate c - 3) * t.factorAt c d * t.energy c (r.scale d)) * c.sign_sq

def termTime (c : Chamber) (r : Run) (a : ℝ) :=
  if a = 0 then 0 else t.atDepth c r (c.sign * a)

lemma term_eq {a : ℝ} (ha : c.sign * a = d) (hd : 0 < d) :
    t.termTime c r a = t.normalized c (r.scale d) d := by
  have hn : a ≠ 0 := by rintro rfl; rw [← ha, mul_zero] at hd; exact lt_irrefl _ hd
  rw [termTime, ite_eq_right hn, ha, atDepth]

lemma term_deriv {a : ℝ} (ha : c.sign * a = d) (hd : 0 < d) (hc : c.Valid)
    (h : (r.scale d).Normalized c) :
    HasDerivAt (t.termTime c r) (t.rhs c (r.scale d) d / d) a := by
  have hl : HasDerivAt (fun b => c.sign * b / d) (c.sign / d) a := by
    simpa using ((hasDerivAt_id' a).const_mul c.sign).div_const d
  have D := (t.radial_deriv hd hc h).comp_of_eq a hl (by rw [ha, div_self hd.ne'])
  rw [← mul_div_assoc, mul_right_comm c.sign, ← sq, c.sign_sq, one_mul] at D
  apply D.congr_of_eventuallyEq
  have hn : a ≠ 0 := by rintro rfl; rw [← ha, mul_zero] at hd; exact lt_irrefl _ hd
  filter_upwards [eventually_ne_nhds hn] with b hb
  rw [termTime, ite_eq_right hb, Function.comp_apply, mul_div_cancel₀ _ hd.ne']

/-! ## Continuity at the point of the vertex

For grade zero, we use one order of vanishing of the gradient in
our current, giving two extra powers of depth.
-/

lemma atDepth_moment (hd : 0 < d) :
    t.atDepth c r d = d ^ t.rate c * t.moment c r d := by
  rw [rpow_rate _ hd, atDepth, normalized, mul_assoc]
  congr 1
  rw [moment, energy, ← integral_const_mul]
  apply setIntegral_congr_fun c.meas
  intro x _
  dsimp only
  rw [density, J_scale, dotProduct_smul, smul_eq_mul]

lemma cd_through {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {g : Y → Z} {x y}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g y) (he : f x = y) :
    ContDiffAt ℝ 1 (g ∘ f) x := by subst y; exact hg.comp _ hf

lemma tip_aux (h : r.Vertex) :
    ∃ (m : ℕ) (p : ℝ × V 4 → V 4), 0 < t.rate vertex + (m:ℝ) * 2 ∧
      ∀ y : V 4, ContDiffAt ℝ 1 p (0,y) ∧
      ∀ᶠ z in 𝓝 (0,y), grad (t.test r.u) (z.1 • z.2) = z.1 ^ m • p z := by
  let g := grad (t.test r.u)
  have hg : ContDiffAt ℝ ∞ g 0 := (t.cd_test h.1).grad (by simp)
  have hd (y : V 4) : ContDiffAt ℝ 1 (fun z : ℝ × V 4 => z.1 • z.2) (0,y) :=
    contDiffAt_fst.smul contDiffAt_snd
  by_cases hi : (grade t.i).val = 0
  · have hz : g 0 = 0 := by
      ext j
      rw [show g 0 j = _ from t.grad_test ..]
      exact h.word_tip _ _ _ (by simp [l, hi])
    refine ⟨1, fun z => chord g (z.1 • z.2, 0) z.2, ?_, fun y => ?_⟩
    · norm_num [rate, n, hi, weight, Chamber.p]
    have hc : ContDiffAt ℝ 1 (chord g) (0,0) :=
      contDiffAt_chord (by simp; exact hg.of_le (by decide)) (by simp)
    have hm := (hd y).prodMk (contDiffAt_const (c := (0 : V 4)))
    refine ⟨?_, ?_⟩
    · exact (cd_through hm hc (by simp)).clm_apply
        contDiffAt_snd
    · have he := eventually_chord_apply_sub (x := 0) (y := 0) (f := g)
        (by simpa using hg.of_le (show (1:ℕ∞ω) ≤ ∞ by simp))
      filter_upwards [hm.continuousAt.eventually (by simpa using he)] with z he
      rw [map_zero, sub_zero, hz, sub_zero, map_smul] at he
      simpa only [pow_one] using he.symm
  · refine ⟨0, fun z => g (z.1 • z.2), ?_, fun y => ⟨?_, by simp [g]⟩⟩
    · have hi' : 1 ≤ ((grade t.i).val : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hi)
      simp [rate, n, weight, Chamber.p]
      linarith
    · exact cd_through (hd y) (hg.of_le (by simp)) (by simp)

lemma tip_moment (h : r.Vertex) :
    ∃ (m : ℕ) (f : ℝ → ℝ), 0 < t.rate vertex + (m:ℝ) * 2 ∧ ContinuousAt f 0 ∧
      ∀ᶠ z in 𝓝 (0:ℝ), t.moment vertex r z = (z^m)^2 * f z := by
  obtain ⟨m, p, hm, hp⟩ := t.tip_aux h
  let F := fun z x => vertex.S x ⬝ᵥ
    flow (r.principal (z • vertex.X x)) (p (z, vertex.X x))
  have hb : ContDiffAt ℝ 1 r.principal 0 :=
    (h.2.1.matrix_inv h.2.2.1.det_ne).of_le (by simp)
  let G := fun v : ℝ × Space =>
    grad (t.test r.u) (v.1 • vertex.X v.2) = v.1 ^ m • p (v.1, vertex.X v.2)
  have hh (x) (hx : x ∈ vertex.Ω) : ∀ᶠ v in 𝓝 ((0:ℝ),x),
      ContDiffAt ℝ 1 (Function.uncurry F) v ∧ G v := by
    have dx := ((cd_X hx).comp ((0:ℝ),x) contDiffAt_snd).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have dv := contDiffAt_fst.prodMk dx
    have ds := ((cd_S hx).comp ((0:ℝ),x) contDiffAt_snd).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have db := cd_through (contDiffAt_fst.smul dx) hb (by simp)
    have dp := cd_through dv (hp _).1 rfl
    have df : ContDiffAt ℝ 1 (Function.uncurry F) ((0:ℝ),x) :=
      ds.dotProduct (contDiffAt_stress db (contDiffAt_const (c := fiber))
        ((contDiffAt_const (c := (0:ℝ))).prodMk dp))
    exact (df.eventually (by decide)).and (dv.continuousAt.eventually (hp _).2)
  obtain ⟨K, hk, h0, he⟩ := tube hh
  refine ⟨m, fun z => ∫ x in vertex.Ω, F z x, hm, ?_, ?_⟩
  · exact (integrate_cont hk vertex.compact (fun x hx =>
      (he x hx).1.continuousAt.continuousWithinAt)).continuousAt h0
  · filter_upwards [h0] with z hz
    rw [moment, ← integral_const_mul]
    apply setIntegral_congr_fun vertex.meas
    intro x hx
    have hg := (he (z,x) ⟨hz,hx⟩).2
    dsimp only [G] at hg
    dsimp only [F, J, current]
    rw [hg, flow_smul, dotProduct_smul, smul_eq_mul]

lemma continuous_tip (h : r.Vertex) : ContinuousWithinAt (t.termTime vertex r) (Ici 0) 0 := by
  obtain ⟨m, f, hp, hf, he⟩ := t.tip_moment h
  have hc := (continuousAt_id.rpow_const (Or.inr hp.le)).mul hf
  apply hc.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with z hz he
    rw [termTime]
    rcases (show 0 ≤ z from hz).eq_or_lt with rfl|hz
    · simp [Real.zero_rpow hp.ne']
    rw [ite_eq_right hz.ne', sign, one_mul, t.atDepth_moment hz, he]
    simp only [Pi.mul_apply, id_eq, Real.rpow_add hz, Real.rpow_mul hz.le, Real.rpow_natCast,
      Real.rpow_two, mul_assoc]
  · simp [termTime, Real.zero_rpow hp.ne']

end Term

/-! ## Slice estimates -/

lemma Term.flux_le [StressAPI] {c : Chamber} {r : Run} {k} (t : Term k) (hc : c.Valid)
    (h : r.Normalized c) {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ x, rad x = c.rim → |x ⬝ᵥ c.side (t.J r) x| ≤ B) :
    t.flux c r ≤ B * c.area := by
  apply Field.flux hc
  · exact ⟨fun x hx => (cd_side hx (t.cd_J_unit hc h hx)).of_le (by simp)⟩
  · intro x hx
    have hm : x ∈ c.Ω := ⟨hc.low_high.le.trans_eq hx.symm, hx.le⟩
    cases c
    · exact (le_abs_self _).trans (hr x hx)
    · exact (side_exit (J := t.J r) hc hx (h.sliced _ (h.mem ((X_mem hc).mpr hm))) rfl).trans hB
  · intro x hx
    cases c
    · change rad x = -1 at hx
      linarith [rad_nonneg x]
    · exact (neg_le_abs _).trans (hr x hx)

lemma bound_coord {ι : Type} [Fintype ι] (x : Hy (ι → ℝ)) (i) : x i ≲ ‖x‖ :=
  .of_abs_le (.of_forall (by intro; simpa using norm_le_pi_norm x i))

lemma bound_pi {ι : Type} [Fintype ι] {x : Hy (ι → ℝ)} {s : Hy ℝ} (h : ∀ i, x i ≲ s) :
    ‖x‖ ≲ s := by
  apply Bound.trans _ (Bound.sum (s := Finset.univ) fun i _ => (h i).abs)
  apply Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall _)
  intro
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  exact fun i => Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)

lemma bound_entry (b : Hy (Mat 4 4)) (i j) : b i j ≲ ‖b‖ :=
  .of_abs_le (.of_forall (by
    intro; simpa using Matrix.norm_entry_le_entrywise_sup_norm b (i := i) (j := j)))

lemma Scale.dev_gain (s : Scale) : s.dev ≲ s.gain := rpow_mono s.pos s.sized (by norm_num)
lemma Scale.gain_pos (s : Scale) : Ev (0 < s.gain) :=
  s.pos.mono fun h => Real.rpow_pos_of_pos h _

namespace Batch

variable {s : Scale} {r : Hy Run} {k : ℕ} {x : Hy Space} {y : Hy (V 4)}

lemma X_unit (h : Batch s r) (hx : Ev (x ∈ s.c.Ω)) : Ev (s.c.X x ∈ s.c.U) :=
  hx.mono fun hx => (X_mem h.valid).mpr hx

lemma principal (h : Batch s r) (hy : Ev (y ∈ s.c.U)) :
    ∃ g, s.c.Hyperbolic g ∧ Near (𝓝 g⁻¹) (r.principal y) := by
  obtain ⟨g, hg, hn⟩ := h.shadow _ hy
  exact ⟨_, hg, hn.map_nhds ((contDiffAt_id (x := g) (𝕜 := ℝ) (n := 1)).matrix_inv
    hg.1.det_ne).continuousAt⟩

lemma density_compare [StressAPI] (h : Batch s r) (t : Term k) (hx : Ev (x ∈ s.c.Ω)) :
    s.c.density (t.J r) x ≐ ‖grad (t.test r.u) (s.c.X x)‖ ^ 2 := by
  obtain ⟨x₀, hx₀, nx⟩ := s.c.compact.exists_near hx
  obtain ⟨g, hg, hn⟩ := h.principal (h.X_unit hx)
  obtain ⟨h₁,h₂⟩ := flow_compare hn (nx.map_nhds (cd_S hx₀).continuousAt)
    (grad (t.test r.u) (s.c.X x))
  exact ⟨h₁, h₂ (S_pos hx₀ hg)⟩

lemma rim_flux (h : Batch s r) (t : Term k) (hx : Ev (rad x = s.c.rim)) :
    x ⬝ᵥ s.c.side (t.J r) x ≲ s.force ^ 2 := by
  have hm : Ev (x ∈ s.c.Ω) := hx.mono fun e =>
    show rad x ∈ Icc _ _ from e.symm ▸ h.valid.rim_mem
  have he : Ev (s.c.edge (s.c.X x) = 0) := hx.mono fun e => edge_X_zero.mpr e
  have hy := h.X_unit hm
  obtain ⟨g, -, hn⟩ := h.principal hy
  obtain ⟨x₀, hx₀, nx⟩ := s.c.compact.exists_near hm
  have hr : rad x₀ = s.c.rim :=
    (nx.map_nhds continuous_rad.continuousAt).unique ((Near.const _).congr (hx.mono Eq.symm))
  have nk := (nx.map_nhds (cont_X hx₀)).map_nhds
    ((s.c.cd_edge (rim_ne (edge_X_zero.mpr hr))).grad (by decide : 1 + 1 ≤ ∞)).continuousAt
  have hp : ‖grad (t.test r.v) (s.c.X x)‖ ≲ s.force := by
    apply bound_pi; intro j
    simp only [Term.grad_test]
    exact h.word_trace hy he ..
  apply Bound.trans _ (((flow_compare hn nk _).1.trans (hp.pow _)).const_mul
    (s.c.sign * s.c.rim ^ 2))
  apply Bound.of_ev_eq
  filter_upwards [h.good, hm, he] with _ hr hm he using t.rim h.valid hr hm he

variable [StressAPI]

lemma flux (h : Batch s r) (t : Term k) :
    (t.flux s.c r)⁺ ≲ s.gain * s.s t.i ^ 2 := by
  have hf : s.force ^ 2 ≲ s.gain * s.s t.i ^ 2 := by
    simp only [sq]
    apply ((s.force_cost t.i).mul ((s.force_cost t.i).trans (s.cost_s t.i))).trans
    exact .of_ev_eq (.of_forall (by intro; unfold Scale.cost; ring))
  obtain ⟨C, hC, he⟩ := uniformizeBound (fun x => rad x = s.c.rim)
    (fun x => x ⬝ᵥ s.c.side (t.J r) x) (fun _ => s.force ^ 2)
    (fun x => h.rim_flux t (x := x))
  apply Bound.trans _ ((hf.const_mul C).const_mul |s.c.area|)
  apply Bound.of_le (.of_forall (posPart_nonneg _))
  filter_upwards [h.good, he] with _ hr he
  simp only [abs_of_nonneg (sq_nonneg s.force)] at he
  apply max_le _ (by positivity)
  rw [mul_comm |s.c.area|]
  exact (t.flux_le h.valid hr (by positivity) he).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

variable {p : Frequency}

omit [StressAPI] in
lemma grad_bound (hh : Controlled s r k p) (hy : Ev (y ∈ s.c.U)) (t : Term k) :
    ‖grad (t.test r.u) y‖ ≲ s.s t.i * p.D y ^ 2 := by
  apply bound_pi; intro j
  have he := (hh _ hy t.i).bound t.w (j :: t.l) t.length le_rfl
  simp only [Term.grad_test]
  exact (Bound.of_abs_le (.of_forall (by intro; simp))).trans he

lemma energy (h : Batch s r) (hh : Controlled s r k p) (hc : Cheap s.c p) (t : Term k) :
    t.energy s.c r ≲ s.s t.i ^ 2 := by
  have hm := Mass.mul_left hc (.of_forall (sq_nonneg _)) (.refl ((s.s t.i)^2))
  simp only [mul_one] at hm
  refine hm.bound (h.good.mono fun hr => t.cont_density h.valid hr) ?_
  intro x hx
  apply (h.density_compare t hx).1.trans
  simpa only [mul_pow, ← pow_mul] using (grad_bound hh (h.X_unit hx) t).pow 2

lemma bulk_point (h : Batch s r) (hh : Receipt s r k p) (t : Term k)
    (hy : Ev (y ∈ s.c.U)) :
    currentDiv (t.J r) y ≲ (s.gain * s.s t.i ^ 2) * p.D y ^ 4 := by
  obtain ⟨_, _, hn⟩ := h.principal hy
  have hb : box r.principal (t.test r.u) y ≲ s.cost t.i * p.D y ^ 2 :=
    hh.box_word hy t.i t.length _ _
  have he := raw_bound (ν := s.gain) (d := grad r.principal y)
    (fun i j => (bound_entry _ i j).trans hn.boundOne_norm)
    (fun a i j => (bound_entry _ i j).trans ((hh.pd_principal hy a).trans s.dev_gain))
    (fun i => (bound_coord _ i).trans (grad_bound hh.control hy t))
    (hb.trans (.of_ev_eq (.of_forall (by intro; unfold Scale.cost; ring))))
  apply he.congr
  · filter_upwards [h.good, hy] with _ hr hy
    exact (div_current (hr.null_principal.cd _ (hr.mem hy))
      (t.cd_test (hr.smooth _ (hr.mem hy)).1) (wave (hr.sliced _ (hr.mem hy)).1)).symm
  · exact .of_forall (by intro; ring)

lemma bulk (h : Batch s r) (hh : Receipt s r k p) (hc : Cheap s.c p) (t : Term k) :
    t.bulk s.c r ≲ s.gain * s.s t.i ^ 2 := by
  have hm := Mass.mul_left hc (s.gain_pos.mono fun hg => mul_nonneg hg.le (sq_nonneg _))
    (.refl (s.gain * s.s t.i ^ 2))
  simp only [mul_one] at hm
  exact hm.bound (h.good.mono fun hr => t.cont_bulk h.valid hr)
    (fun _ hx => h.bulk_point hh t (h.X_unit hx))

lemma grad_mass (h : Batch s r) (t : Term k)
    (he : t.energy s.c r ≲ s.s t.i ^ 2) (j) :
    Lp s.c 2 (s.s t.i) (fun y => grad (t.test r.u) y j) := by
  have hm : Mass s.c.Ω (s.s t.i ^ 2) (s.c.density (t.J r)) :=
    ⟨s.c.compact, h.good.mono (fun hr => t.cont_density h.valid hr),
      h.good.mono (fun hr _ hx => t.nonneg_density h.valid hr hx), he⟩
  refine hm.control ?_ (.of_forall (fun _ _ => sq_nonneg _)) ?_
  · filter_upwards [h.good] with _ hr x hx
    have hy := hr.mem ((X_mem h.valid).mpr hx)
    have hg : ContinuousAt (grad (t.test r.u)) (s.c.X x) :=
      ((t.cd_test (hr.smooth _ hy).1).grad (by simp : ∞ + 1 ≤ ∞)).continuousAt
    exact (((continuousAt_pi.mp hg j).comp (cont_X hx)).pow 2).continuousWithinAt
  · exact fun _ hx => ((bound_coord _ j).pow _).trans (h.density_compare t hx).2

lemma top (h : Batch s r) (he : ∀ t : Term k, t.energy s.c r ≲ s.s t.i ^ 2) :
    Top s r k := by
  intro w hw i l hl
  obtain ⟨j, a, b, rfl⟩ := List.length_eq_three.mp hl
  let t : Term k := (i, ⟨w,hw⟩, a, b)
  exact h.grad_mass t (he t) j

end Batch

def total (c : Chamber) (r : Run) (k : ℕ) (d : ℝ) :=
  ∑ t : Term k, t.normalized c r d

def rhs (c : Chamber) (r : Run) (k : ℕ) (d : ℝ) :=
  ∑ t : Term k, t.rhs c r d

/-- Energy at physical time. -/
def E (c : Chamber) (r : Run) (k : ℕ) (a : ℝ) :=
  ∑ t : Term k, t.termTime c r a

section
variable {c : Chamber} {r : Run} {k : ℕ} {a d : ℝ}

lemma E_eq (ha : c.sign * a = d) (hd : 0 < d) :
    E c r k a = total c (r.scale d) k d :=
  Finset.sum_congr rfl fun _ _ => Term.term_eq _ ha hd

lemma E_zero : E c r k 0 = 0 := by simp [E, Term.termTime]

lemma E_deriv (ha : c.sign * a = d) (hd : 0 < d) (hc : c.Valid)
    (h : (r.scale d).Normalized c) :
    HasDerivAt (E c r k) (rhs c (r.scale d) k d / d) a := by
  rw [rhs, Finset.sum_div]
  exact HasDerivAt.fun_sum fun _ _ => Term.term_deriv _ ha hd hc h

lemma E_tip (h : r.Vertex) : ContinuousWithinAt (E vertex r k) (Ici 0) 0 :=
  tendsto_finsetSum _ fun _ _ => Term.continuous_tip _ h

lemma Term.factor_pos (t : Term k) (hd : 0 < d) : 0 < t.factorAt c d :=
  Real.rpow_pos_of_pos hd _

variable [StressAPI]

lemma Term.nonneg (t : Term k) (hc : c.Valid) (h : r.Normalized c) (hd : 0 < d) :
    0 ≤ t.normalized c r d :=
  mul_nonneg (t.factor_pos hd).le (t.energy_nonneg hc h)

lemma total_nonneg (hc : c.Valid) (h : r.Normalized c) (hd : 0 < d) : 0 ≤ total c r k d :=
  Finset.sum_nonneg fun _ _ => Term.nonneg _ hc h hd

lemma deficit_le (hc : c.Valid) (h : r.Normalized c) (hd : 0 < d) :
    (rhs c r k d + 0.2 * total c r k d)⁺ ≤
      ∑ t : Term k, t.factorAt c d * (|t.bulk c r| + (t.flux c r)⁺) := by
  apply max_le _ (Finset.sum_nonneg fun t _ => mul_nonneg (t.factor_pos hd).le
    (add_nonneg (abs_nonneg _) (posPart_nonneg _)))
  rw [rhs, total, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_posPart _))
    (t.factor_pos hd).le)
  rw [Term.rhs]
  linarith [mul_le_mul_of_nonneg_right (t.diag_neg c) (t.nonneg hc h hd)]

end

lemma cheap_joint {c : Chamber} {p q : Frequency}
    (hp : Cheap c p) (hq : Cheap c q) :
    ∃ r, Cheap c r ∧ (∀ x : Hy (V 4), p.D x ≲ r.D x) ∧
      (∀ x : Hy (V 4), q.D x ≲ r.D x) := by
  let f : Bool → Frequency
    | true => p
    | false => q
  obtain ⟨r, hr, he⟩ := majorize (c := c) (f := fun i y => (f i).D y ^ 4)
    (by rintro (_|_); exact hq; exact hp) (.of_forall (fun _ _ => by positivity))
  have h (i) (x : Hy (V 4)) : (f i).D x ≲ r.D x := by
    refine .of_le ((f i).one.mono fun h => zero_le_one.trans (h x)) ?_
    filter_upwards [r.one, he] with _ h he
    exact le_of_pow_le_pow_left₀ (by decide) (zero_le_one.trans (h x)) (he i x)
  exact ⟨r, hr, h true, h false⟩

lemma Controlled.mono {s : Scale} {r : Hy Run} {k : ℕ} {p q : Frequency}
    (h : Controlled s r k p) (hp : ∀ x : Hy (V 4), p.D x ≲ q.D x) :
    Controlled s r k q := fun x hx i =>
  ⟨(h x hx i).sm, fun w l hw hl =>
    ((h x hx i).bound w l hw hl).trans (Bound.rfl.mul ((hp x).pow _))⟩

namespace Batch
variable {s : Scale} {r : Hy Run} {k : ℕ}

/-- Cancellation of the weights at one depth. -/
lemma cancel (s : Scale) (t : Term k) :
    Ev (t.factorAt s.c s.d * s.s t.i ^ 2 = s.H ^ 2) := by
  filter_upwards [s.pos] with _ hd
  rw [Scale.s, Term.factorAt, neg_mul, mul_comm 2, Real.rpow_neg hd.le,
    Real.rpow_mul hd.le, Real.rpow_two, mul_pow, mul_left_comm,
    inv_mul_cancel₀ (by positivity), mul_one]

variable [StressAPI]

lemma energy_iff (h : Batch s r) :
    total s.c r k s.d ≲ s.H ^ 2 ↔ Top s r k := by
  constructor
  · intro hb
    apply h.top; intro t
    let f : Hy ℝ := t.factorAt s.c s.d
    have hf : Ev (f ≠ 0) := s.pos.mono fun hd => (t.factor_pos hd).ne'
    have h₁ : t.normalized s.c r s.d ≲ total s.c r k s.d := by
      apply Bound.of_le
      · filter_upwards [s.pos, h.good] with _ hd hr using t.nonneg h.valid hr hd
      · filter_upwards [s.pos, h.good] with _ hd hr
        exact Finset.single_le_sum (f := fun t => t.normalized s.c r s.d)
          (fun t _ => t.nonneg h.valid hr hd) (Finset.mem_univ t)
    apply ((Bound.refl (f⁻¹)).mul (h₁.trans hb)).congr
    · exact hf.mono fun hn => inv_mul_cancel_left₀ hn _
    · filter_upwards [hf, cancel s t] with _ hn he
      rw [← he]
      exact inv_mul_cancel_left₀ hn _
  · intro ht
    obtain ⟨_, hc, hh⟩ := h.frequency ht
    exact Bound.sum fun t _ => (Bound.rfl.mul (h.energy hh hc t)).trans
      (.of_ev_eq (cancel s t))

/-- Integrated energy inequality in differential form on the
normalized slice: `rhs` represents depth times the time derivative. -/
lemma deficit_of (h : Batch s r) {p : Frequency} (hc : Cheap s.c p)
    (hh : Receipt s r k p) :
    (rhs s.c r k s.d + 0.2 * total s.c r k s.d)⁺ ≲ s.gain * s.H ^ 2 := by
  have he : Ev ((rhs s.c r k s.d + 0.2 * total s.c r k s.d)⁺ ≤
      ∑ t : Term k, t.factorAt s.c s.d * (|t.bulk s.c r| + (t.flux s.c r)⁺)) := by
    filter_upwards [s.pos, h.good] with _ hd hr using deficit_le h.valid hr hd
  apply (Bound.of_le (.of_forall (posPart_nonneg _)) he).trans
  refine Bound.sum fun t _ =>
    (Bound.rfl.mul ((h.bulk hh hc t).abs.add (h.flux t))).trans (.of_ev_eq ?_)
  filter_upwards [cancel s t] with _ e
  rw [mul_left_comm, e]

lemma deficit (h : Batch s r) (hs : s.Thin) (hb : total s.c r k s.d ≲ s.H ^ 2) :
    (rhs s.c r k s.d + 0.2 * total s.c r k s.d)⁺ ≲ s.gain * s.H ^ 2 := by
  obtain ⟨_, hc, hh⟩ := h.frequency (h.energy_iff.mp hb)
  exact h.deficit_of hc (hh.receipt h hs)

lemma deficit_next (h : Batch s r) (hs : s.Thin) (R : Rent) (hp : Ev (0 < R.ρ))
    (hk : 2 ≤ k) (hl : total s.c r (k-1) s.d ≲ s.H ^ 2)
    (hb : total s.c r k s.d ≲ (R.ρ * s.H) ^ 2) :
    (rhs s.c r k s.d + 0.2 * total s.c r k s.d)⁺ ≲ s.gain * (R.ρ * s.H) ^ 2 := by
  have h' := h.inflate R hp
  obtain ⟨_, hc, hh⟩ := h.frequency (h.energy_iff.mp hl)
  obtain ⟨_, hc', hh'⟩ := h'.frequency (k := k) (h'.energy_iff.mp hb)
  obtain ⟨_, he, hm, hm'⟩ := cheap_joint hc hc'
  exact h'.deficit_of he (h.receipt hs R (by omega) (hh.mono hm) (hh'.mono hm'))

end Batch

/-! ## Scalar comparison -/

lemma fence {a b : ℝ} {f g : ℝ → ℝ} (hc : ContinuousOn (f-g) (Icc a b)) (ha : f a < g a)
    (h : ∀ x ∈ Ioc a b, f x = g x → ∃ d, d < 0 ∧ HasDerivAt (f-g) d x) :
    ∀ x ∈ Icc a b, f x < g x := by
  intro x hx; by_contra! hbad
  let u := Icc a b ∩ (f-g) ⁻¹' Ici 0
  have hu : IsCompact u := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨m, hm, he⟩ := hu.exists_isLeast ⟨x, hx, sub_nonneg.mpr hbad⟩
  have ham : a < m := hm.1.1.lt_of_ne (by rintro rfl; exact ha.not_ge (sub_nonneg.mp hm.2))
  have hn : ∀ᶠ y in 𝓝[<] m, (f-g) y < 0 := by
    filter_upwards [Ioo_mem_nhdsLT ham] with y hy
    exact lt_of_not_ge (fun hh => hy.2.not_ge
      (he ⟨⟨hy.1.le, hy.2.le.trans hm.1.2⟩, hh⟩))
  have hz : (f-g) m = 0 := by
    refine le_antisymm (le_of_tendsto ((hc m hm.1).mono_left ?_) (hn.mono fun _ hy => hy.le)) hm.2
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset
      (Ioo_mem_nhdsLT ham) (fun _ hy => ⟨hy.1.le, hy.2.le.trans hm.1.2⟩)))
  obtain ⟨d, hd, hd'⟩ := h m ⟨ham,hm.1.2⟩ (sub_eq_zero.mp hz)
  apply hd.not_ge
  have hs : 𝓝[<] m ≤ 𝓝[≠] m := nhdsWithin_mono _ (fun _ hy => ne_of_lt hy)
  apply ge_of_tendsto (hd'.tendsto_slope.mono_left hs)
  filter_upwards [self_mem_nhdsWithin, hn] with y hy hny
  rw [slope_def_field, hz, sub_zero]
  exact (div_pos_of_neg_of_neg hny (sub_neg.mpr hy)).le

lemma barrier {a b ε B C : ℝ} (he : 0 < ε) (hC : 0 ≤ C) (hB : C < B)
    {P : Prop} (ht : P → B * Real.exp ((C+1)*(b-a)) * ε < 1)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) (ha : f a < B * ε^2)
    (hd : ∀ x ∈ Ioc a b, C * ε^2 < f x → (P → f x ≤ ε) →
      ∃ d, d ≤ C * f x ∧ HasDerivAt f d x) (hab : a ≤ b) :
    f b ≤ B * Real.exp ((C+1)*(b-a)) * ε^2 := by
  have bp := hC.trans_lt hB
  let g := fun x => B * Real.exp ((C+1)*(x-a)) * ε^2
  have mono : Monotone g := by intro x y h; unfold g; gcongr
  have dg (x) : HasDerivAt g ((C+1)*g x) x := by
    have d := (((hasDerivAt_id' x).sub_const a).const_mul (C+1)).exp
    convert! (d.const_mul B).mul_const (ε^2) using 1
    dsimp [g]
    ring
  refine (fence (hc.sub (fun x _ => (dg x).continuousAt.continuousWithinAt))
    (by simpa [g]) ?_ b (right_mem_Icc.mpr hab)).le
  intro x hx h
  have hlo : C * ε^2 < g a := by simpa [g] using mul_lt_mul_of_pos_right hB (pow_pos he 2)
  have hhi (hp : P) : g b ≤ ε := by
    unfold g
    rw [sq, ← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right (ht hp).le he.le
  have pos : 0 < g x := by unfold g; positivity
  obtain ⟨d, hle, hd⟩ := hd x hx (by rw [h]; exact hlo.trans_le (mono hx.1.le))
    (fun hp => by rw [h]; exact (mono hx.2).trans (hhi hp))
  rw [h] at hle
  exact ⟨_, by nlinarith, hd.sub (dg x)⟩

lemma uniform_pair {α : Type} (p : Hy (α → Prop)) (f g f' g' : Hy (α → ℝ))
    (h : ∀ x : Hy α, Ev (p x) → f x ≲ g x ∨ f' x ≲ g' x) :
    ∃ C : ℝ, 0 ≤ C ∧
      Ev (∀ x, p x → |f x| ≤ C * |g x| ∨ |f' x| ≤ C * |g' x|) := by
  refine (uniformize
    (fun n x => p x → |f x| ≤ n * |g x| ∨ |f' x| ≤ n * |g' x|) ?_ ?_).elim
      fun n hn => ⟨n, by positivity, hn⟩
  · exact .of_forall (fun _ _ _ _ h hp => (h hp).imp
      (fun hh => hh.trans (by gcongr)) (fun hh => hh.trans (by gcongr)))
  · intro x
    by_cases hp : Ev (p x)
    · rcases h x hp with (⟨C,-,he⟩|⟨C,-,he⟩)
      · exact ⟨⌈C⌉₊, he.mono fun he _ => .inl (he.trans
          (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (abs_nonneg _)))⟩
      · exact ⟨⌈C⌉₊, he.mono fun he _ => .inr (he.trans
          (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (abs_nonneg _)))⟩
    · exact ⟨0, (ev_not.mpr hp).mono fun he h => (he h).elim⟩

/-- Bootstrap a quadratic bound for `f`. We only need a growth
inequality when `f` is strictly larger in order of magnitude; and when
`ε` is infinitesimal we can restrict to `f` infinitesimal. -/
lemma bootstrap {a b ε : Hy ℝ} {f : Hy (ℝ → ℝ)}
    (he : Ev (0 < ε)) (hb : b - a ≲ 1) (hab : Ev (a ≤ b))
    (hc : Ev (ContinuousOn f (Icc a b))) (ha : f a ≲ ε^2)
    (hd : Ev (∀ x ∈ Ioc a b, DifferentiableAt ℝ f x))
    (hp : Ev (0 ≤ f b))
    (h : ∀ x : Hy ℝ, Ev (x ∈ Ioc a b) → Ev (0 < f x) → ε^2 ≺ f x →
      (ε ≺ 1 → f x ≺ 1) → (deriv f x)⁺ ≲ f x) :
    f b ≲ ε^2 := by
  let P := ε ≺ 1
  obtain ⟨C,hC,hbound⟩ := uniform_pair
    (fun x => x ∈ Ioc a b ∧ 0 < f x ∧ (P → f x ≤ ε))
    f (fun _ => ε^2) (fun x => (deriv f x)⁺) f
    (fun x hx => or_iff_not_imp_left.mpr fun hs =>
      h x hx.left hx.right.left hs fun ht =>
        (Bound.of_le (hx.mono fun h => h.2.1.le) (hx.mono fun h => h.2.2 ht)).trans_strict ht)
  obtain ⟨A, hA, ha⟩ := ha
  obtain ⟨l, hl⟩ := hb.shadowOne
  let s : Hy ℝ := (1+A+C) * Real.exp ((C+1)*(b-a))
  have hs : Near (𝓝 _) s := (Near.const _).mul (((Near.const _).mul hl).map_nhds
    Real.continuous_exp.continuousAt)
  have ht : Ev (P → s * ε < 1) := by
    by_cases ht : P
    · exact ((hs.mul (near_zero_iff.mpr ht)).ev_lt (Near.const 1) (by simp)).mono fun h _ => h
    · exact .of_forall fun h => (ht h).elim
  apply Bound.trans _ (coeff hs.boundOne .rfl)
  apply Bound.of_le hp
  filter_upwards [hab, ht, he, hc, hd, ha, hbound] with _ hab ht he hc hd ha hb
  refine barrier he hC (by linarith) ht hc ?_ ?_ hab
  · rw [abs_of_nonneg (sq_nonneg ε)] at ha
    exact (le_abs_self _).trans_lt (ha.trans_lt (by nlinarith))
  · intro y hy hlo hhi
    have fy : 0 < f y := lt_of_le_of_lt (by positivity) hlo
    have hby := hb y ⟨hy,fy,hhi⟩
    rw [abs_of_pos fy, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg (posPart_nonneg _)] at hby
    exact ⟨_, (le_posPart _).trans (hby.resolve_left hlo.not_ge), (hd y hy).hasDerivAt⟩

lemma convert_rate {d F D : Hy ℝ} (hd : Ev (0 < d)) (hb : d ≲ 1)
    (hp : Ev (0 < F)) (h : (D + 0.2 * F)⁺ ≲ d ^ (0.04:ℝ) * F) :
    (D / d)⁺ ≲ F := by
  by_cases hlo : 1 ≲ d
  · have hi := hlo.inv_rev (.of_forall one_ne_zero)
    simp only [inv_one] at hi
    apply Bound.trans _ (coeff hi (h.trans (coeff (rpow_bounded hb (by norm_num)) .rfl)))
    apply Bound.of_le (.of_forall (posPart_nonneg _))
    filter_upwards [hd, hp] with _ hd hp
    rw [div_eq_inv_mul]
    exact max_le (mul_le_mul_of_nonneg_left ((show D ≤ _ from le_add_of_nonneg_right
      (by positivity)).trans (le_posPart _)) (by positivity))
      (mul_nonneg (by positivity) (posPart_nonneg _))
  have hs : d ^ (0.04:ℝ) * F ≺ F := by
    simpa only [one_mul] using (rpow_tiny hlo (by norm_num : (0:ℝ) < 0.04)).mul_bound
      (.refl F) (hp.mono fun h => h.ne')
  have ht := (h.trans_strict hs).lt_mul (by norm_num : (0:ℝ) < 0.2)
  apply Bound.of_le (.of_forall (posPart_nonneg _))
  filter_upwards [ht,hp,hd] with _ ht hp hd
  rw [abs_of_pos hp] at ht
  have hn : D < 0 := by
    linarith [(le_posPart (D + 0.2 * F)).trans (le_abs_self _)]
  exact max_le ((div_neg_of_neg_of_pos hn hd).le.trans hp.le) hp.le

/-! ## A propagation step -/

namespace Run

structure Span (r : Run) (c : Chamber) : Prop where
  valid : c.Valid
  good : r.Good c
  long : r.lo < r.hi
  start : 0 < c.sign * r.lo ∨ (c = .vertex ∧ r.lo = 0 ∧ r.Vertex)

namespace Span
variable {r : Run} {c : Chamber} (h : r.Span c) {a d : ℝ} {k : ℕ}

lemma flip (c : Chamber) (d : ℝ) : c.sign * (d * c.sign) = d := by
  rw [mul_left_comm, ← sq, c.sign_sq, mul_one]

include h

lemma step (hd : r.Time c d) (ha : a ∈ Ioc r.lo (d * c.sign)) :
    r.Time c (c.sign * a) := by
  constructor
  · cases c
    · have hlo : 0 ≤ r.lo := by
        rcases h.start with ht|ht
        · simpa [sign] using ht.le
        · exact ht.2.1.ge
      simpa [sign] using hlo.trans_lt ha.1
    · rw [sign]; linarith [hd.1, show a ≤ d * (-1) from ha.2]
  · rw [mul_right_comm, ← sq, c.sign_sq, one_mul]
    exact ⟨ha.1.le, ha.2.trans hd.2.2⟩

lemma der (ha : r.Time c (c.sign*a)) :
    HasDerivAt (E c r k)
      (rhs c (r.scale (c.sign*a)) k (c.sign*a) / (c.sign*a)) a :=
  E_deriv rfl ha.1 h.valid (h.good.normalized h.long ha)

lemma cont (k) (hd : r.Time c d) : ContinuousOn (E c r k) (Icc r.lo (d*c.sign)) := by
  intro a ha
  rcases ha.1.lt_or_eq with hl|hl
  · exact (h.der (h.step hd ⟨hl,ha.2⟩)).continuousAt.continuousWithinAt
  subst a
  rcases h.start with hp|⟨rfl,he,hv⟩
  · refine (h.der ⟨hp, ?_⟩).continuousAt.continuousWithinAt
    rw [mul_right_comm, ← sq, c.sign_sq, one_mul]; exact left_mem_Icc.mpr h.long.le
  rw [he]
  exact (E_tip hv).mono Icc_subset_Ici_self

end Span
end Run

structure Leg (c : Chamber) (r : Hy Run) (ε : Hy ℝ) : Prop extends Input c r ε where
  span : Ev (r.Span c)
  lo : r.lo ≲ 1
  hi : r.hi ≲ 1
  seed (k : ℕ) : E c r k r.lo ≲ ε^2

def BoundedEnergy (c : Chamber) (r : Hy Run) (ε : Hy ℝ) (k : ℕ) : Prop :=
  ∀ {d : Hy ℝ}, Ev (r.Time c d) → total c (r.scale d) k d ≲ ε^2

namespace Leg

variable {c : Chamber} {r : Hy Run} {ε : Hy ℝ} (h : Leg c r ε) {d : Hy ℝ}

include h

lemma sized (hd : Ev (r.Time c d)) : d ≲ 1 := by
  apply Bound.trans _ (h.lo.abs.add h.hi.abs)
  apply Bound.of_le (hd.mono fun hd => hd.1.le)
  filter_upwards [hd] with _ hd
  obtain ⟨_,hl,hr⟩ := hd
  cases c
  · simp [sign] at hr
    linarith [abs_nonneg r.lo, le_abs_self r.hi]
  · simp [sign] at hl
    linarith [abs_nonneg r.hi, neg_le_abs r.lo]

def scale (hd : Ev (r.Time c d)) (H : Hy ℝ) (he : ε ≲ H) : Scale :=
  ⟨c,d,H,ε,hd.mono fun hd => hd.1, h.sized hd, he⟩

def base (hd : Ev (r.Time c d)) := h.scale hd ε .rfl

lemma batch (hd : Ev (r.Time c d)) : Batch (h.base hd) (r.scale d) :=
  Input.batch (h.base hd) h.toInput h.pos (h.span.mono fun h => h.long) hd

variable [StressAPI]

lemma step {k : ℕ} (hrate : ∀ d : Hy ℝ, Ev (r.Time c d) →
    let F : Hy ℝ := total c (r.scale d) k d
    Ev (0 < F) → ε^2 ≺ F → (ε ≺ 1 → F ≺ 1) → (rhs c (r.scale d) k d / d)⁺ ≲ F) :
    BoundedEnergy c r ε k := by
  intro d hd
  have he : Ev (total c (r.scale d) k d = E c r k (d * c.sign)) :=
    hd.mono fun hd => (E_eq (Run.Span.flip c d) hd.1).symm
  apply (Bound.of_ev_eq he).trans
  refine bootstrap h.pos ((coeff' (h.sized hd) (.const _)).sub h.lo)
    (hd.mono fun hd => hd.2.1) ?_ (h.seed k) ?_ ?_ ?_
  · filter_upwards [h.span, hd] with _ h hd using h.cont k hd
  · filter_upwards [h.span, hd] with _ h hd
    exact fun x hx => (h.der (h.step hd hx)).differentiableAt
  · filter_upwards [hd, he, h.span] with _ hd he h
    rw [← he]
    exact total_nonneg h.valid (h.good.normalized h.long hd) hd.1
  · intro x hx hp hs ht
    have hx' : Ev (r.Time c (c.sign*x)) := by
      filter_upwards [hd,hx,h.span] with _ hd hx h using h.step hd hx
    have he' : Ev (total c (r.scale (c.sign*x)) k (c.sign*x) = E c r k x) :=
      hx'.mono fun hx => (E_eq rfl hx.1).symm
    refine (hrate _ hx' ?_ ?_ ?_).congr ?_ he'
    · filter_upwards [he', hp] with _ he hp using he.symm ▸ hp
    · exact fun h => hs ((Bound.of_ev_eq (he'.mono Eq.symm)).trans h)
    · exact fun he => (Bound.of_ev_eq he').trans_strict (ht he)
    · filter_upwards [hx', h.span] with _ hx h
      rw [(h.der hx).deriv]

omit h [StressAPI] in
lemma sqrt_bound {a F : Hy ℝ} (ha : Ev (0 < a)) (hp : Ev (0 < F)) (hs : a^2 ≺ F) :
    a ≲ √F := by
  apply Bound.of_le (ha.mono fun ha => ha.le)
  filter_upwards [hp, hs.lt] with _ hp hs
  rw [abs_of_pos hp, abs_of_nonneg (sq_nonneg a)] at hs
  exact Real.le_sqrt_of_sq_le hs.le

lemma bound (ht : ε ≺ 1) (k : ℕ) : BoundedEnergy c r ε k := by
  apply h.step
  intro d hd F hp hs hF
  let s := h.scale hd (√F) (sqrt_bound h.pos hp hs)
  have thin : s.Thin := by
    apply s.thin_of_small
    change √F ≺ 1
    apply near_zero_iff.mp
    simpa using (near_zero_iff.mpr (hF ht)).map_nhds Real.continuous_sqrt.continuousAt
  have eq : Ev (s.H ^ 2 = F) := hp.mono fun h => Real.sq_sqrt h.le
  have batch := Input.batch s h.toInput (hp.mono fun h => Real.sqrt_pos.mpr h)
    (h.span.mono fun h => h.long) hd
  apply convert_rate s.pos s.sized hp
  exact (batch.deficit (k := k) thin (Bound.of_ev_eq (eq.mono Eq.symm))).trans
    (Bound.rfl.mul (Bound.of_ev_eq eq))

lemma control (hd : Ev (r.Time c d)) {k} (hb : BoundedEnergy c r ε k) :
    ∃ p, Cheap c p ∧ Controlled (h.base hd) (r.scale d) k p :=
  (h.batch hd).frequency ((h.batch hd).energy_iff.mp (hb hd))

lemma output (hb : ∀ k, BoundedEnergy c r ε k) : Output c r ε := by
  intro d x hp k hk
  obtain ⟨hd,hx⟩ := point_iff.mp hp
  obtain ⟨p,-,hp⟩ := h.control hd (hb k)
  have high : High (p.pitch x) k (ε * d ^ c.p) (zoomW d r.u) x :=
    Cost.pi fun i => (hp _ hx i).mono ((h.base hd).s_le i)
  obtain ⟨y,hy,hn⟩ := h.valid.compact_U.exists_near hx
  refine high.jet hn (hk.imp id fun he => ⟨core_quad_ne h.valid hy.1 ?_, le_rfl⟩)
  intro he'
  exact (near_zero_iff.mp (he' ▸ hn.map_nhds c.continuous_edge.continuousAt)) he.2

lemma out (ht : ε ≺ 1) : Output c r ε := h.output (h.bound ht)

end Leg

lemma vertex_leg {r : Hy Run} {ε : Hy ℝ} (h : Input vertex r ε)
    (hv : Ev (r.lo = 0 ∧ 0 < r.hi ∧ r.Vertex)) (ht : r.hi ≲ 1) :
    Leg vertex r ε where
  toInput := h
  lo := (Bound.of_ev_eq (hv.mono fun h => h.1)).trans Bound.zero
  hi := ht
  span := by
    filter_upwards [hv, h.good] with _ hv hr
    exact ⟨h.valid, hr, hv.1.trans_lt hv.2.1, Or.inr ⟨rfl,hv.1,hv.2.2⟩⟩
  seed k := (Bound.of_ev_eq (hv.mono fun h =>
    show E vertex r k r.lo = 0 by rw [h.1, E_zero])).trans Bound.zero

/-! ## Persistence -/

def Low (c : Chamber) (r : Run) (k : ℕ) : Prop :=
  ∀ d, r.Time c d → |total c (r.scale d) k d| ≤ 1

lemma Low.bound {c : Chamber} {r : Run} {k} (h : Low c r k) : BoundedEnergy c r 1 k :=
  fun hd => Bound.of_abs_le (hd.mono fun hd => by simpa using h _ hd)

lemma Run.Span.tiny {c : Chamber} {r : Run} {k : ℕ} {d : Hy ℝ}
    (h : r.Span c) (hd : Ev (r.Time c d)) (hs : 1 ≺ total c (r.scale d) k d) :
    d ≺ 1 := by
  obtain ⟨a,ha,hn⟩ := isCompact_Icc.exists_near (hd.mono fun hd => hd.2)
  have hn' : Near (𝓝 (c.sign*a)) d :=
    ((Near.const _).mul hn).congr (.of_forall (flip c d))
  rcases ((Near.const 0).le hn' (hd.mono fun h => h.1.le)).eq_or_lt with hz|hp
  · exact near_zero_iff.mp (hz.symm ▸ hn')
  have ha' : r.Time c (c.sign*a) :=
    ⟨hp, by rw [mul_right_comm, ← sq, c.sign_sq, one_mul]; exact ha⟩
  have hf := hn.map_nhds (h.der (k := k) ha').continuousAt
  exact (hs (hf.congr (hd.mono fun h => E_eq (flip c d) h.1)).boundOne).elim

lemma Run.Span.persists [StressAPI] {c : Chamber} {r : Run} (h : r.Span c)
    (h0 : Low c r 0) (h1 : Low c r 1) : Persists c r := by
  intro hr
  have hl : Leg c r 1 :=
    ⟨hr,.of_forall h,.const _,.const _,fun _ => by simpa using Bound.const _⟩
  apply hl.output
  intro k
  induction k with
  | zero => exact h0.bound
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl|hk
    · exact h1.bound
    apply hl.step
    intro d hd F hp hs _
    let s := hl.base hd
    let R : Rent := ⟨√F, Leg.sqrt_bound (.of_forall zero_lt_one) hp hs⟩
    have thin : s.Thin := s.thin_at_end .rfl (h.tiny hd (by show 1 ≺ F; simpa using hs))
    have eq : Ev ((R.ρ * s.H)^2 = F) := hp.mono fun hp => by
      show (√F * 1)^2 = F
      rw [mul_one, Real.sq_sqrt hp.le]
    apply convert_rate s.pos s.sized hp
    exact ((hl.batch hd).deficit_next thin R (hp.mono fun h => Real.sqrt_pos.mpr h)
      (Nat.succ_le_succ hk) (ih hd) (Bound.of_ev_eq (eq.mono Eq.symm))).trans
      (Bound.rfl.mul (Bound.of_ev_eq eq))

lemma Leg.persist [StressAPI] {c : Chamber} {r : Hy Run} {ε : Hy ℝ}
    (h : Leg c r ε) (ht : ε ≺ 1) : Ev (Persists c r) := by
  have ht' : ε^2 ≺ 1 := near_zero_iff.mp (by simpa using (near_zero_iff.mpr ht).pow 2)
  have low (k) : Ev (Low c r k) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hd =>
      ((h.bound ht k hd).trans_strict ht').lt.mono fun h => by simpa using h.le
  filter_upwards [h.span, low 0, low 1] with _ h h0 h1 using h.persists h0 h1

/-! ## The seam -/

structure Link (c b : Chamber) (φ : V 4 → V 4) : Prop where
  valid : c.Valid
  valid' : b.Valid
  maps : MapsTo φ c.U b.U
  inj : InjOn φ c.U
  cd {y} : y ∈ c.U → ContDiffAt ℝ ∞ φ y
  det {y} : y ∈ c.U → (jacmat φ y).det ≠ 0
  germ {y} : y ∈ c.U → ∀ᶠ z in 𝓝 y,
    (c.edge z = 0 ↔ b.edge (φ z) = 0) ∧ (c.time z = c.sign → b.time (φ z) = b.sign)

def route (c : Chamber) (φ : V 4 → V 4) : Space → Space := sp ∘ φ ∘ c.X

lemma inj_der_iff {n : ℕ} (f : V n → V n) (x) :
    Function.Injective (fderiv ℝ f x) ↔ (jacmat f x).det ≠ 0 := by
  rw [← matCL_jacmat]
  exact mulVec_injective_iff_det_ne

def pullFreq (φ : V 4 → V 4) (p : Frequency) : Frequency :=
  ⟨p.D ∘ φ, p.one.mono fun h x => h (φ x)⟩

namespace Link
variable {c b : Chamber} {φ : V 4 → V 4} (h : Link c b φ) {x : Space}
include h

lemma mem (hx : x ∈ c.Ω) : c.X x ∈ c.U := (X_mem h.valid).mpr hx

lemma route_mem (hx : x ∈ c.Ω) : route c φ x ∈ b.Ω :=
  sp_mem h.valid' (h.maps (h.mem hx))

lemma eq (hx : x ∈ c.Ω) : b.X (route c φ x) = φ (c.X x) :=
  X_sp (h.maps (h.mem hx))

lemma transport : Transport c.Ω b.Ω (route c φ) where
  cd x hx := (contDiff_sp.contDiffAt.comp x
    ((h.cd (h.mem hx)).comp x (cd_X hx))).of_le (by simp)
  maps _ := h.route_mem
  inj x hx y hy e := by
    have he := h.inj (h.mem hx) (h.mem hy) (by rw [← h.eq hx, ← h.eq hy, e])
    simpa using congrArg sp he

lemma route_det (hx : x ∈ c.Ω) : detJ (route c φ) x ≠ 0 := by
  have eq : b.X ∘ route c φ =ᶠ[𝓝 x] φ ∘ c.X := by
    filter_upwards [(cont_X hx).eventually (h.germ (h.mem hx))] with y hy
    have ht := hy.2 (time_X _ _)
    unfold Chamber.time at ht
    change tx (b.sign + b.shift (sp (φ (c.X y)))) _ = _
    rw [← ht, sub_add_cancel]
    exact tx_sp _
  have ed := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (diff_X (h.route_mem hx))
      ((h.transport.cd x hx).differentiableAt one_ne_zero),
    fderiv_comp x ((h.cd (h.mem hx)).differentiableAt (by simp)) (diff_X hx)] at ed
  have ei := fderiv_comp x (differentiable_sp (c.X x)) (diff_X hx)
  rw [show sp ∘ c.X = id from funext (sp_X c), fderiv_id] at ei
  apply (inj_der_iff ..).mp
  intro v w e
  have e' : fderiv ℝ c.X x v = fderiv ℝ c.X x w := by
    apply (inj_der_iff _ _).mpr (h.det (h.mem hx))
    simp only [← ContinuousLinearMap.comp_apply, ← ed]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e]
  change ContinuousLinearMap.id ℝ Space v = ContinuousLinearMap.id ℝ Space w
  rw [ei, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e']

lemma cheap {p} (hp : Cheap b p) : Cheap c (pullFreq φ p) := by
  have hd (x : Hy Space) (hx : Ev (x ∈ c.Ω)) : 1 ≲ detJ (route c φ) x := by
    obtain ⟨x₀,hx₀,hn⟩ := c.compact.exists_near hx
    exact ((hn.map_nhds (cont_detJ (h.transport.cd _ hx₀))).orderOne (h.route_det hx₀)).2
  have hm := Mass.pull hp c.compact (.of_forall h.transport) hd
  refine hm.control ?_ (.of_forall (by intros; positivity)) ?_
  · filter_upwards [hm.cont] with _ hc
    exact hc.congr (fun x hx => by simp only [pullFreq, Function.comp_apply, h.eq hx])
  · intro x hx
    apply Bound.of_ev_eq
    filter_upwards [hx] with _ hx
    rw [h.eq hx]; rfl

lemma pull {y : Hy (V 4)} {P : Pitch} {k : ℕ} {s : Hy ℝ} {f : Hy (V 4 → ℝ)}
    (hy : Ev (y ∈ c.U)) (hf : High P k s f (φ y)) : High P k s (f ∘ φ) y := by
  obtain ⟨y₀,hy₀,hn⟩ := h.valid.compact_U.exists_near hy
  exact hf.pull (h.cd hy₀) (spans_change hy₀.1 h.valid' (h.maps hy₀).1
    (h.cd hy₀) (h.det hy₀) ((h.germ hy₀).mono fun _ hz => hz.1)) hn

end Link

def resize (d e : ℝ) (φ : V 4 → V 4) (y : V 4) := d⁻¹ • φ (e • y)

lemma resize_det {d e : ℝ} {φ : V 4 → V 4} {y} (hd : 0 < d) (he : 0 < e)
    (hf : DifferentiableAt ℝ φ (e • y)) (h : (jacmat φ (e • y)).det ≠ 0) :
    (jacmat (resize d e φ) y).det ≠ 0 := by
  have hd' := ((hf.hasFDerivAt).comp y ((hasFDerivAt_id y).const_smul e)).const_smul d⁻¹
  change HasFDerivAt (resize d e φ) _ y at hd'
  rw [← inj_der_iff, hd'.fderiv]
  intro v w eq
  change d⁻¹ • (fderiv ℝ φ (e • y) (e • v)) = d⁻¹ • (fderiv ℝ φ (e • y) (e • w)) at eq
  exact smul_right_injective _ he.ne' ((inj_der_iff ..).mpr h
    (smul_right_injective _ (inv_ne_zero hd.ne') eq))

lemma Seam.link {a d e : ℝ} {φ} (h : Seam a d (-e) φ) (hc : (tail a).Valid)
    (hd : 0 < d) (he : 0 < e) : Link (tail a) vertex (resize d e φ) := by
  have hm {y} (hy : y ∈ (tail a).U) : e • y ∈ (tail a).slice (-e) := by
    refine ⟨core_smul he hy.1, ?_⟩
    change (tail a).time _ = _
    rw [time_smul _ he.le, show (tail a).time y = _ from hy.2, sign, mul_neg_one]
  have hf {y} (hy : y ∈ (tail a).U) := (h.local_map _ (hm hy)).self_of_nhds
  have di := inv_pos.mpr hd
  refine ⟨hc, trivial, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨hz,ht⟩ := h.image (hm hy)
    refine ⟨core_smul di hz, ?_⟩
    change vertex.time _ = _
    rw [resize, time_smul _ di.le, show vertex.time _ = d from ht, inv_mul_cancel₀ hd.ne', sign]
  · intro x hx y hy eq
    exact smul_right_injective _ he.ne' (h.inj (hm hx) (hm hy)
      (smul_right_injective _ di.ne' eq))
  · intro y hy
    exact (contDiffAt_const (c := d⁻¹)).smul
      ((hf hy).1.comp y ((contDiffAt_const (c := e)).smul contDiffAt_id))
  · intro y hy
    exact resize_det hd he ((hf hy).1.differentiableAt (by simp)) (hf hy).2.1
  · intro y hy
    have ct : ContinuousAt (fun z => e • z) y := by fun_prop
    filter_upwards [ct.eventually (h.local_map _ (hm hy))] with z hz
    constructor
    · rw [resize, edge_smul _ di.le, mul_eq_zero_iff_left di.ne', hz.2.2.2, edge_smul _ he.le,
        mul_eq_zero_iff_left he.ne']
    · intro ht
      rw [resize, time_smul _ di.le, hz.2.2.1, time_smul _ he.le, ht, sign, sign, mul_neg_one,
        sub_self, zero_add, inv_mul_cancel₀ hd.ne']

lemma resize_slot {d e : ℝ} (hd : 0 < d) {φ : V 4 → V 4} {u v : WField}
    (h : v = u ∘ φ) (i : Slot) (y) :
    compSlot (zoomW e v) i y =
      ((e/d) ^ (grade i).val) • compSlot (zoomW d u) i (resize d e φ y) := by
  rw [slot_zoom, slot_zoom, scaleFn_apply, scaleFn_apply, resize, smul_eq_mul,
    ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hd.ne', smul_inv_smul₀ hd.ne', h]
  rfl

section
variable [StressAPI] {r q : Hy Run} {a d e : ℝ} {φ : V 4 → V 4} {ε : Hy ℝ}

lemma tail_seed (hε : ε ≺ 1) (seam : Seam a d (-e) φ) (hd : 0 < d) (he : 0 < e)
    (hr : Leg vertex r ε) (ht : Ev (r.Time vertex d))
    (h : Input (tail a) q ε) (hl : Ev (q.lo < q.hi)) (hlo : Ev (q.lo = -e))
    (hu : Ev (q.u = r.u ∘ φ)) (k : ℕ) :
    E (tail a) q k q.lo ≲ ε^2 := by
  let s := hr.base ht
  let s' : Scale := ⟨tail a,e,ε,ε,.of_forall he,.const e,.rfl⟩
  have ht' : Ev (q.Time (tail a) e) := by
    filter_upwards [hl,hlo] with _ hl hlo
    exact ⟨he, by rw [sign, mul_neg_one, ← hlo]; exact left_mem_Icc.mpr hl.le⟩
  have batch := Input.batch s' h h.pos hl ht'
  suffices Top s' (q.scale e) k by
    have hb : total (tail a) (q.scale e) k e ≲ ε^2 := batch.energy_iff.mpr this
    exact hb.congr (hlo.mono fun hlo => (E_eq (by rw [hlo, sign]; ring) he).symm)
      (.of_forall rfl)
  obtain ⟨p,cp,hp⟩ := hr.control ht (hr.bound hε k)
  have link := seam.link h.valid hd he
  apply Controlled.top _ batch (link.cheap cp)
  intro y hy i
  have mono : s.s i ≲ s'.s i := by
    exact Bound.rfl.mul ((Bound.const (d ^ vertex.weight i)).trans
      ((Near.const (e ^ (tail a).weight i)).orderOne (Real.rpow_pos_of_pos he _).ne').2)
  have high := hp _ (hy.mono fun hy => link.maps hy) i
  have hg := ((link.pull hy high).mono mono).const_smul ((e/d) ^ (grade i).val)
  exact hg.congr (hu.mono fun hv => Eventually.of_forall (resize_slot hd hv i))

lemma tail_leg (hε : ε ≺ 1) (seam : Seam a d (-e) φ)
    (hr : Leg vertex r ε) (hd : 0 < d) (ht : Ev (r.Time vertex d))
    (h : Input (tail a) q ε)
    (h0 : Ev (q.lo = -e ∧ q.lo < q.hi ∧ q.hi ≤ 0 ∧ q.u = r.u ∘ φ)) :
    Leg (tail a) q ε := by
  have hlo := h0.mono fun h => h.1
  have he : 0 < e := by
    obtain ⟨_,h⟩ := h0.exists
    linarith [h.1,h.2.1,h.2.2.1]
  have seed := tail_seed hε seam hd he hr ht h (h0.mono fun h => h.2.1) hlo
    (h0.mono fun h => h.2.2.2)
  have blo : q.lo ≲ 1 := (Bound.of_ev_eq hlo).trans (.const _)
  refine ⟨h, ?_, blo, ?_, seed⟩
  · filter_upwards [h.good, h0] with _ hg h0
    exact ⟨h.valid, hg, h0.2.1, .inl (by rw [sign,h0.1]; linarith)⟩
  · apply Bound.trans _ blo
    apply Bound.of_abs_le
    filter_upwards [h0] with _ h0
    rw [abs_of_nonpos h0.2.2.1]
    exact (neg_le_neg h0.2.1.le).trans (neg_le_abs _)

end

theorem makeAPI [StressAPI] : API where
  vertex hε h hv ht := (vertex_leg h hv ht).out hε
  tail {a d b φ ε r q} hε seam h h' h0 := by
    have hd : 0 < d := by
      obtain ⟨_,h⟩ := h0.exists
      exact h.2.2.1
    have hr : Leg vertex r ε := by
      refine vertex_leg h ?_ ((Bound.of_ev_eq (h0.mono fun h => h.2.1)).trans (.const _))
      exact h0.mono fun h => ⟨h.1,h.2.1.symm ▸ hd,h.2.2.2.1⟩
    have ht : Ev (r.Time vertex d) := by
      filter_upwards [h0] with _ h
      exact ⟨hd, by rw [sign, mul_one, h.1, h.2.1]; exact ⟨hd.le, le_rfl⟩⟩
    suffices hl : Leg (tail a) q ε from ⟨hl.out hε, hl.persist hε⟩
    apply tail_leg (e := -b) (φ := φ) hε (by simpa) hr hd ht h'
    filter_upwards [h0] with _ h
    obtain ⟨hlo,hl,hhi,hu⟩ := h.2.2.2.2
    exact ⟨by simpa, hlo.trans_lt hl, hhi, hu⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.CE.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE

module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
import Mathlib.MeasureTheory.Function.Jacobian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChEngineKernel

/-!
# Elementary L² kernel bounds

We work on the pre-Hilbert space `H` of continuous compactly supported vector fields.
We model kernel operators here, and prove the L² estimates and elementary version
of Cotlar that we'll need. We include also the operator-norm estimate by
freezing a matrix on a patch (`Model.Patch.bound`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option autoImplicit false

public section

noncomputable section

open scoped Extensions.Matrix

open MeasureTheory EAlg
open scoped Matrix RealInnerProductSpace
open scoped FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

namespace Rig

theorem compact_of_zero {X E F : Type} [TopologicalSpace X] [R1Space X]
    [Zero E] [Zero F] {f : X → E} {g : X → F}
    (hf : HasCompactSupport f) (h : ∀ x, f x = 0 → g x = 0) :
    HasCompactSupport g :=
  compact_zero hf (fun x hx => h x (image_eq_zero_of_notMem_tsupport hx))

/-- Tensor dimension. -/
def dim : ℝ := Fintype.card SymIx

theorem dim_one : 1 ≤ dim := by
  unfold dim
  exact_mod_cast Fintype.card_pos (α := SymIx)

theorem dim_nonneg : 0 ≤ dim := zero_le_one.trans dim_one

theorem mulVec_bound (A : Mtx) (v : Ten ℂ) :
    ‖A *ᵥ v‖ ≤ dim * ‖A‖ * ‖v‖ := by
  have := dim_nonneg
  rw [mul_assoc]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  change ‖∑ j, A i j * v j‖ ≤ _
  unfold dim
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact norm_sum_le_of_le _ (fun _ _ => (norm_mul_le _ _).trans
    (mul_le_mul (A.norm_entry_le_entrywise_sup_norm) (norm_le_pi_norm v _)
      (norm_nonneg _) (norm_nonneg _)))

section

variable (v w z : Ten ℂ)

def dotR : ℝ := (v ⬝ᵥ star w).re

theorem dotR_comm : dotR v w = dotR w v := by
  simp [dotR, dotProduct, Complex.re_sum, mul_comm]

theorem dotR_add : dotR (v+w) z = dotR v z + dotR w z :=
  congrArg Complex.re (add_dotProduct ..)

theorem dotR_smul (c : ℝ) : dotR (c • v) w = c * dotR v w := by
  rw [dotR, smul_dotProduct, Complex.smul_re]
  rfl

theorem dotR_zero : dotR 0 v = 0 := congrArg Complex.re (zero_dotProduct _)

theorem dotR_mul (A : Mtx) : dotR (A *ᵥ v) w = dotR v (Aᴴ *ᵥ w) := by
  rw [dotR, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, dotR,
    Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

@[expose] def en (v : Ten ℂ) : ℝ := dotR v v

theorem en_sum : en v = ∑ i, ‖v i‖ ^ 2 := by
  simp only [en, dotR, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem en_nonneg : 0 ≤ en v := by rw [en_sum]; positivity

theorem en_smul (c : ℂ) : en (c • v) = ‖c‖ ^ 2 * en v := by
  simp only [en_sum, Pi.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

theorem en_zero : en 0 = 0 := dotR_zero 0

theorem en_le : en v ≤ dim * ‖v‖ ^ 2 := by
  rw [en_sum, dim, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _

theorem le_en : ‖v‖ ^ 2 ≤ en v := by
  rw [← Real.le_sqrt (norm_nonneg _) (en_nonneg v)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    (Real.le_sqrt (norm_nonneg _) (en_nonneg v)).mpr ?_
  rw [en_sum]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)

def dotRL : Ten ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => dotR z v
    map_add' := fun _ _ => dotR_add ..
    map_smul' := fun _ _ => dotR_smul ..
  }

end

theorem ct_dotR {X : Type} [TopologicalSpace X] {f g : X → Ten ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => dotR (f x) (g x)) :=
  Complex.continuous_re.comp (hf.dotProduct hg.star)

theorem ct_en : Continuous en :=
  ct_dotR continuous_id continuous_id

end Rig

open Rig

/-! ## Real pre-Hilbert space -/

@[expose] def ccFields : Submodule ℝ VecFld where
  carrier := {f | Continuous f ∧ HasCompactSupport f}
  zero_mem' := ⟨continuous_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, compact_of_zero hf.2 fun _ h => by
    rw [Pi.smul_apply, h, smul_zero]⟩

@[expose] section

/-- Continuous compact vector fields, equipped with the L² norm. -/
def H := ↥ccFields

namespace H

instance : AddCommGroup H := show AddCommGroup ↥ccFields from inferInstance
instance : Module ℝ H := show Module ℝ ↥ccFields from inferInstance

def val : H →ₗ[ℝ] VecFld := ccFields.subtype

instance : CoeFun H (fun _ => VecFld) := ⟨val⟩

def of (f : VecFld) (hc : Continuous f) (hk : HasCompactSupport f) : H :=
  ⟨f, hc, hk⟩

variable (f g : H)

theorem continuous : Continuous f := f.2.1
theorem compact : HasCompactSupport f := f.2.2

theorem ext {f g : H} (h : ∀ x, f x = g x) : f = g :=
  Subtype.ext (funext h)

theorem add_apply (x : V 3) : (f+g) x = f x + g x := rfl
theorem smul_apply (c : ℝ) (x : V 3) : (c • f) x = c • f x := rfl

theorem compact_dotR : HasCompactSupport (fun x => dotR (f x) (g x)) :=
  compact_of_zero f.compact fun x hx => by rw [hx, dotR_zero]

theorem integrable_dotR : Integrable (fun x => dotR (f x) (g x)) :=
  (ct_dotR f.continuous g.continuous).integrable_of_hasCompactSupport (f.compact_dotR g)

theorem integrable_en : Integrable (fun x => en (f x)) :=
  f.integrable_dotR f

@[instance_reducible] def core : InnerProductSpace.Core ℝ H where
  inner f g := ∫ x, dotR (f x) (g x)
  conj_inner_symm f g := integral_congr_ae (Filter.Eventually.of_forall fun x => dotR_comm ..)
  re_inner_nonneg f := integral_nonneg fun x => en_nonneg (f x)
  add_left f g h := by
    simp only [add_apply, dotR_add]
    exact integral_add (f.integrable_dotR h) (g.integrable_dotR h)
  smul_left f g r := by
    simp only [smul_apply, dotR_smul]
    exact integral_const_mul _ _
  definite f he := by
    change (∫ x, en (f x)) = 0 at he
    refine ext fun x => by_contra fun hn => ?_
    have hp : 0 < en (f x) :=
      lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hn) _) (le_en (f x))
    exact (ct_en.comp f.continuous |>.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (f.compact_dotR f) (fun _ => en_nonneg _) hp.ne').ne' he

instance : NormedAddCommGroup H :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core)

instance : InnerProductSpace ℝ H :=
  .ofCore core.toCore

theorem inner_eq : ⟪f,g⟫ = ∫ x, dotR (f x) (g x) := rfl

theorem sq : ‖f‖ ^ 2 = ∫ x, en (f x) :=
  (real_inner_self_eq_norm_sq f).symm

end H

end

open Real Filter

namespace Rig

theorem l1_le {K : Set (V 3)} (hk : IsCompact K) {f : VecFld} (hc : Continuous f)
    (hi : Integrable (fun x => en (f x))) {B : ℝ} (hB : 0 ≤ B)
    (hb : (∫ x, en (f x)) ≤ B ^ 2) :
    (∫ x in K, ‖f x‖) ≤ √(volume.real K) * B := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  have hm (p : ENNReal) (g : V 3 → ℝ) (hg : Continuous g) :
      MemLp g p (volume.restrict K) := by
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
    exact MemLp.of_bound hg.aestronglyMeasurable C ((ae_restrict_mem hk.measurableSet).mono hC)
  have hs : (∫ x in K, ‖f x‖ ^ 2) ≤ ∫ x in K, en (f x) :=
    integral_mono ((hc.norm.pow 2).continuousOn.integrableOn_compact hk) hi.integrableOn
      (fun x => le_en (f x))
  have hs' := hs.trans (setIntegral_le_integral hi (.of_forall fun _ => en_nonneg _))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg .two_two
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
    (hm _ (fun _ => 1) continuous_const) (hm _ _ hc.norm)
  simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one, rpow_two,
    ← sqrt_eq_rpow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hB,hs'.trans hb⟩)
    (sqrt_nonneg _))

theorem hs_at {K : Set (V 3)} (hk : IsCompact K) {f : VecFld} (hc : Continuous f)
    (hi : Integrable (fun x => en (f x))) {B : ℝ} (hB : 0 ≤ B)
    (hb : (∫ x, en (f x)) ≤ B ^ 2)
    {A : V 3 → Mtx} {R : ℝ} (hR : 0 ≤ R) (h : ∀ x ∈ K, ‖A x‖ ≤ R) :
    ‖∫ x in K, A x *ᵥ f x‖ ≤ dim * R * √(volume.real K) * B := by
  have hi' := hc.norm.continuousOn.integrableOn_compact (μ := volume) hk
  calc
    _ ≤ ∫ x in K, dim * R * ‖f x‖ := by
      refine norm_integral_le_of_norm_le (hi'.integrable.const_mul _) ?_
      filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
      exact (mulVec_bound _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h x hx) dim_nonneg) (norm_nonneg _))
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc (dim*R)]
      exact mul_le_mul_of_nonneg_left (l1_le hk hc hi hB hb) (mul_nonneg dim_nonneg hR)

end Rig

theorem H.bound (f : H) {K : Set (V 3)} (hk : IsCompact K)
    (hz : ∀ x ∉ K, f x = 0) {R : ℝ} (hR : 0 ≤ R) (hb : ∀ x ∈ K, ‖f x‖ ≤ R) :
    ‖f‖ ≤ √dim * √(volume.real K) * R := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [f.sq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
  swap
  · intro x hx; rw [hz x hx, en_zero]
  rw [mul_pow, mul_pow, sq_sqrt dim_nonneg, sq_sqrt measureReal_nonneg,
    mul_right_comm dim]
  refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hk.measure_lt_top ?_)
  intro x hx
  rw [norm_of_nonneg (en_nonneg _)]
  exact (en_le _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hb x hx) _) dim_nonneg)

/-! ## Operators -/

abbrev Op := H →L[ℝ] H

namespace SpK

def edgeIn : ℝ := √dim * √(volume.real disk)

def edgeOut : ℝ := dim * √(volume.real disk)

theorem edgeIn_nonneg : 0 ≤ edgeIn := by unfold edgeIn; positivity

theorem edgeOut_nonneg : 0 ≤ edgeOut := by unfold edgeOut; have := dim_nonneg; positivity

namespace Nice

variable {A B : SpK} (hA : Nice A) (hB : Nice B)

def raw (hA : Nice A) : H →ₗ[ℝ] H where
  toFun f := H.of (A.send f) (hA.continuous_send f.continuous) (hA.compact_send f)
  map_add' f g := Subtype.ext (map_add A.send (H.val f) (H.val g))
  map_smul' c f := Subtype.ext (map_smul (A.send.restrictScalars ℝ) c (H.val f))

include hA

theorem bound_at (x : V 3) {R : ℝ} (hR : 0 ≤ R) (h : ∀ y, ‖A x y‖ ≤ R) (f : H) :
    ‖A.send f x‖ ≤ edgeOut * R * ‖f‖ := by
  rw [hA.send_eq f.continuous,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := disk), edgeOut,
    mul_right_comm dim]
  · exact hs_at compact_disk f.continuous f.integrable_en (norm_nonneg f) f.sq.ge
      hR (fun y _ => h y)
  · intro y hy; rw [hA.right hy, Matrix.zero_mulVec]

theorem raw_bound {R : ℝ} (hR : 0 ≤ R) (h : ∀ x y, ‖A x y‖ ≤ R) (f : H) :
    ‖hA.raw f‖ ≤ edgeIn * edgeOut * R * ‖f‖ := by
  have := edgeOut_nonneg
  rw [mul_assoc edgeIn, mul_assoc edgeIn]
  exact H.bound _ compact_disk (fun _ hx => hA.send_zero f hx) (by positivity)
    (fun x _ => hA.bound_at x hR (h x) f)

theorem bounded : ∃ R, 0 ≤ R ∧ ∀ x y, ‖A x y‖ ≤ R := by
  obtain ⟨R,h⟩ := hA.continuous.bounded_above_of_compact_support hA.compact
  exact ⟨R,(norm_nonneg _).trans (h 0),fun x y => h (x,y)⟩

theorem ct_raw : Continuous hA.raw := by
  obtain ⟨R,hR,h⟩ := hA.bounded
  exact (hA.raw.mkContinuous _ (hA.raw_bound hR h)).continuous

end Nice

/-- Action as an L² operator (zero on non-nice kernels). -/
def op (A : SpK) : Op := by
  classical
  exact if h : Nice A then ⟨h.raw,h.ct_raw⟩ else 0

namespace Nice

variable {A B : SpK} (hA : Nice A) (hB : Nice B)

include hA

theorem op_eq : A.op = ⟨hA.raw,hA.ct_raw⟩ := by
  rw [op, dite_eq_left hA]

theorem op_apply (f : H) : H.val (A.op f) = A.send f := by
  rw [hA.op_eq]; rfl

theorem op_bound {R : ℝ} (hR : 0 ≤ R) (h : ∀ x y, ‖A x y‖ ≤ R) :
    ‖A.op‖ ≤ edgeIn * edgeOut * R := by
  rw [hA.op_eq]
  exact ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg edgeIn_nonneg edgeOut_nonneg) hR) (hA.raw_bound hR h)

include hB

theorem op_add : op (A+B) = A.op + B.op := by
  refine ContinuousLinearMap.ext fun f => H.ext (congrFun ?_)
  rw [(hA.add hB).op_apply, add_send, add_apply A.op,
    map_add, hA.op_apply, hB.op_apply]
  rfl

theorem op_sub : op (A-B) = A.op - B.op := by
  rw [eq_sub_iff_add_eq, ← (hA.sub hB).op_add hB, sub_add_cancel]

theorem op_comp : (A.comp B).op = A.op * B.op := by
  refine ContinuousLinearMap.ext fun f => H.ext (congrFun ?_)
  rw [(hA.comp hB).op_apply, mul_apply_eq_comp, hA.op_apply, hB.op_apply]
  exact hA.send_comp hB f.continuous

end Nice

theorem op_zero : op 0 = 0 := by
  simpa only [sub_self] using Nice.zero.op_sub Nice.zero

theorem Nice.op_sum {ι : Type} {s : Finset ι} {K : ι → SpK}
    (h : ∀ i ∈ s, Nice (K i)) :
    op (∑ i ∈ s, K i) = ∑ i ∈ s, (K i).op := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, op_zero]
  | @insert i s hi ih =>
    have h' : ∀ j ∈ s, Nice (K j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (h i (Finset.mem_insert_self ..)).op_add (.sum h'), ih h']

/-! ### Adjoint -/

@[expose] def adj (A : SpK) : SpK := fun x y => (A y x)ᴴ

theorem adj_adj (A : SpK) : A.adj.adj = A :=
  funext fun _ => funext fun _ => Matrix.conjTranspose_conjTranspose _

namespace Nice

variable {A B : SpK} (hA : Nice A) (hB : Nice B)

include hA

theorem adj : Nice A.adj where
  continuous := (hA.ct continuous_snd continuous_fst).matrix_conjTranspose
  left hx := by rw [SpK.adj, hA.right hx, Matrix.conjTranspose_zero]
  right hx := by rw [SpK.adj, hA.left hx, Matrix.conjTranspose_zero]

theorem op_inner (f g : H) :
    ⟪A.op f,g⟫ = ∫ x, ∫ y, dotR (A x y *ᵥ f y) (g x) := by
  rw [H.inner_eq, hA.op_apply]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [hA.send_eq f.continuous]
  exact (dotRL (g x)).integral_comp_comm (by
    refine ((hA.ct continuous_const continuous_id').matrix_mulVec f.continuous)
      |>.integrable_of_hasCompactSupport (compact_zero compact_disk ?_)
    intro y hy; rw [hA.right hy, Matrix.zero_mulVec]) |>.symm

theorem adjoint (f g : H) : ⟪A.op f,g⟫ = ⟪f,A.adj.op g⟫ := by
  rw [real_inner_comm _ f, hA.op_inner, hA.adj.op_inner, integral_integral_swap]
  · exact integral_congr_ae (.of_forall fun y => integral_congr_ae
      (.of_forall fun x => (dotR_mul _ _ _).trans (dotR_comm ..)))
  · refine (ct_dotR (hA.continuous.matrix_mulVec (f.continuous.comp continuous_snd))
      (g.continuous.comp continuous_fst)).integrable_of_hasCompactSupport
        (compact_zero (compact_disk.prod compact_disk) ?_)
    intro p hp
    change dotR (A p.1 p.2 *ᵥ _) _ = 0
    rw [hA.outside hp, Matrix.zero_mulVec, dotR_zero]

theorem adj_comp_op (hB : Nice B) :
    (A.comp B).adj.op = B.adj.op * A.adj.op := by
  refine ContinuousLinearMap.ext fun g => ext_inner_left ℝ fun f => ?_
  rw [← (hA.comp hB).adjoint, hA.op_comp hB, mul_apply_eq_comp, mul_apply_eq_comp,
    hA.adjoint, hB.adjoint]

end Nice

theorem adj_sum {ι : Type} (s : Finset ι) (K : ι → SpK) :
    adj (∑ i ∈ s, K i) = ∑ i ∈ s, (K i).adj := by
  funext x y
  simp only [adj, Finset.sum_apply, Matrix.conjTranspose_sum]

end SpK

/-! ## Pointwise matrix multiplication -/

namespace Rig

def mulH (A : Mtx) : H →ₗ[ℝ] H where
  toFun f := H.of (fun x => A *ᵥ f x)
    (continuous_const.matrix_mulVec f.continuous)
    (compact_of_zero f.compact (fun x hx => by rw [hx, Matrix.mulVec_zero]))
  map_add' f g := H.ext fun x => Matrix.mulVec_add A (f x) (g x)
  map_smul' c f := H.ext fun x => Matrix.mulVec_smul A c (f x)

def factor : ℝ := √dim * dim

theorem factor_nonneg : 0 ≤ factor := mul_nonneg (sqrt_nonneg _) dim_nonneg

theorem mulH_bound (A : Mtx) (f : H) :
    ‖mulH A f‖ ≤ factor * ‖A‖ * ‖f‖ := by
  have := factor_nonneg
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [H.sq, mul_pow, f.sq, ← integral_const_mul]
  refine integral_mono (mulH A f).integrable_en (f.integrable_en.const_mul _) fun x =>
    (en_le (A *ᵥ f x)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (mulVec_bound A (f x)) _) dim_nonneg).trans ?_
  rw [factor, mul_assoc √dim, mul_pow, mul_pow √dim, sq_sqrt dim_nonneg,
    ← mul_assoc dim]
  exact mul_le_mul_of_nonneg_left (le_en _) (mul_nonneg dim_nonneg (sq_nonneg _))

def actM (A : Mtx) : Op := (mulH A).mkContinuous _ (mulH_bound A)

theorem actM_apply (A : Mtx) (f : H) (x : V 3) :
    actM A f x = A *ᵥ f x := by rfl

theorem actM_bound (A : Mtx) : ‖actM A‖ ≤ factor * ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg factor_nonneg (norm_nonneg _))
    (mulH_bound A)

theorem actM_mul (A B : Mtx) : actM (A * B) = actM A * actM B := by
  refine ContinuousLinearMap.ext fun f => H.ext fun x => ?_
  rw [mul_apply_eq_comp, actM_apply, actM_apply, actM_apply, Matrix.mulVec_mulVec]

end Rig

/-! ## Paying kernel costs only on the outside -/

namespace SpK

namespace Nice

variable {A B C : SpK} (hA : Nice A) (hB : Nice B) (hC : Nice C)
include hA

def col (hA : Nice A) (y : V 3) (j : SymIx) : H :=
  H.of (fun x => fun i => A x y i j)
    (continuous_pi fun i => (hA.ct continuous_id' continuous_const).matrix_elem i j)
    (compact_zero compact_disk fun x hx => by rw [hA.left hx]; rfl)

theorem col_apply (y : V 3) (j : SymIx) (x : V 3) (i : SymIx) :
    hA.col y j x i = A x y i j := by rfl

theorem col_bound {y : V 3} (j : SymIx) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ x, ‖A x y‖ ≤ R) : ‖hA.col y j‖ ≤ edgeIn * R := by
  refine H.bound _ compact_disk ?_ hR ?_
  · intro x hx; funext i
    rw [col_apply, hA.left hx]; rfl
  · intro x _
    exact (pi_norm_le_iff_of_nonneg hR).mpr fun i =>
      (Matrix.norm_entry_le_entrywise_sup_norm (A x y) (i := i) (j := j)).trans (hb x)

include hB

theorem col_comp (y : V 3) (j : SymIx) :
    (hA.comp hB).col y j = A.op (hB.col y j) := by
  let L : Mtx →ₗ[ℂ] Ten ℂ :=
    { toFun := fun M i => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine H.ext fun x => ?_
  rw [hA.op_apply]
  exact map_intV L (fun z => A x z * B z y)

theorem peel_out {x y : V 3} {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hl : ∀ z, ‖A x z‖ ≤ L) (hr : ∀ j, ‖hB.col y j‖ ≤ R) :
    ‖A.comp B x y‖ ≤ edgeOut * L * R := by
  have hh := mul_nonneg edgeOut_nonneg hL
  refine (Matrix.norm_le_iff (mul_nonneg hh hR)).mpr fun i j => ?_
  rw [← (hA.comp hB).col_apply, hA.col_comp hB, hA.op_apply]
  exact ((norm_le_pi_norm _ _).trans (hA.bound_at x hL hl _)).trans
    (mul_le_mul_of_nonneg_left (hr _) hh)

theorem peel_two {x y : V 3} {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hl : ∀ z, ‖A x z‖ ≤ L) (hr : ∀ z, ‖B z y‖ ≤ R) :
    ‖A.comp B x y‖ ≤ edgeOut * L * (edgeIn * R) :=
  hA.peel_out hB hL (mul_nonneg edgeIn_nonneg hR) hl fun j => hB.col_bound j hR hr

include hC

theorem peel {x y : V 3} {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hl : ∀ z, ‖A x z‖ ≤ L) (hr : ∀ z, ‖C z y‖ ≤ R) :
    ‖A.comp (B.comp C) x y‖ ≤ edgeOut * L * (‖B.op‖ * (edgeIn * R)) := by
  have := edgeIn_nonneg
  refine hA.peel_out (hB.comp hC) hL (by positivity) hl fun j => ?_
  rw [hB.col_comp hC]
  exact (B.op.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC.col_bound j hR hr)
    (norm_nonneg _))

end Nice

end SpK

/-! ## Elementary Cotlar -/

namespace Rig

open scoped FastInstances.Normed

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset ι}

theorem adj_norm_le {A B : E →L[ℝ] E} (h : ∀ f g, ⟪A f,g⟫ = ⟪f,B g⟫) :
    ‖B‖ ≤ ‖A‖ := by
  refine B.opNorm_le_bound (norm_nonneg _) fun g => ?_
  rcases (norm_nonneg (B g)).eq_or_lt with he|hp
  · rw [← he]; positivity
  refine le_of_mul_le_mul_left ?_ hp
  rw [← sq, ← real_inner_self_eq_norm_sq, ← h, ← mul_assoc, mul_comm _ ‖A‖]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm _)
    (norm_nonneg _))

private theorem sum_sq_off {v : ι → E} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i,v j⟫ ≤ b) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖ ^ 2) + s.card ^ 2 * b := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner, sq, mul_assoc, ← nsmul_eq_mul,
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [inner_sum, ← nsmul_eq_mul, ← Finset.sum_const,
    ← show (∑ j ∈ s, if i = j then ‖v j‖ ^ 2 else 0) = ‖v i‖ ^ 2 from
      (Finset.sum_ite_eq ..).trans (ite_eq_left hi), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases eq_or_ne i j with rfl|hne
  · rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right hb
  · rw [ite_eq_right hne, zero_add]
    exact h i hi j hj hne

private theorem off_bound {A B C : E →L[ℝ] E} (h : ∀ f g, ⟪A f,g⟫ = ⟪f,B g⟫)
    {δ : ℝ} (hδ : ‖B*C‖ ≤ δ) {f g : E} {r : ℝ} (hf : ‖f‖ ≤ r) (hg : ‖g‖ ≤ r) :
    ⟪A f,C g⟫ ≤ δ * r ^ 2 := by
  rw [h, sq, mul_left_comm, ← mul_apply_eq_comp]
  refine (real_inner_le_norm _ _).trans (mul_le_mul hf ?_ (norm_nonneg _)
    ((norm_nonneg _).trans hf))
  exact ((B*C).le_opNorm g).trans (mul_le_mul hδ hg (norm_nonneg _)
    ((norm_nonneg _).trans hδ))

variable {A B : ι → E →L[ℝ] E} (hadj : ∀ i ∈ s, ∀ f g, ⟪A i f,g⟫ = ⟪f,B i g⟫)
  {M : ℝ} (hb : ∀ i ∈ s, ‖A i‖ ≤ M) {δ : ℝ} (hp : 0 ≤ δ)
  (h₁ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖A i * B j‖ ≤ δ)
  (h₂ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖B i * A j‖ ≤ δ)

include hadj hb hp h₁

private theorem row_bound (v : ι → E) :
    ‖∑ i ∈ s, B i (v i)‖ ^ 2 ≤ (M^2+s.card^2*δ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  let w := ∑ i ∈ s, ‖v i‖ ^ 2
  have hw : 0 ≤ w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv i (hi : i ∈ s) : ‖v i‖ ≤ √w :=
    (le_sqrt (norm_nonneg _) hw).mpr (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) hi)
  rw [add_mul, mul_assoc]
  refine (sum_sq_off (mul_nonneg hp hw) ?_).trans (add_le_add_left ?_ _)
  · intro i hi j hj hn
    rw [← sq_sqrt hw]
    exact off_bound (fun f g => by rw [real_inner_comm, ← hadj i hi, real_inner_comm])
      (h₁ i hi j hj hn) (hv i hi) (hv j hj)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((B i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((adj_norm_le (hadj i hi)).trans (hb i hi))
        (norm_nonneg _))) _

private theorem col_bound (f : E) :
    (∑ i ∈ s, ‖A i f‖ ^ 2) ≤ (M^2+s.card^2*δ) * ‖f‖ ^ 2 := by
  let w := ∑ i ∈ s, ‖A i f‖ ^ 2
  rcases le_or_gt w 0 with he|hw
  · exact he.trans (by positivity)
  have e : ⟪f,∑ i ∈ s, B i (A i f)⟫ = w := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i hi =>
      (hadj i hi _ _).symm.trans (real_inner_self_eq_norm_sq _)
  refine le_of_mul_le_mul_right ?_ hw
  change w * w ≤ _
  rw [← sq]
  refine (pow_le_pow_left₀ hw.le (e ▸ real_inner_le_norm f _) _).trans ?_
  rw [mul_pow, mul_comm _ (‖f‖ ^ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (row_bound hadj hb hp h₁ _) (sq_nonneg _)

include h₂

/-- Cotlar with off-diagonal errors chosen very small compared with family size. -/
theorem cotlar :
    ‖∑ i ∈ s, A i‖ ≤ √(M^2 + 2 * (s.card^2 * δ)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _) fun f => ?_
  rw [sum_apply]
  refine le_of_sq_le_sq ((sum_sq_off (mul_nonneg hp (sq_nonneg ‖f‖)) (fun i hi j hj hn =>
    off_bound (hadj i hi) (h₂ i hi j hj hn) le_rfl le_rfl)).trans ?_) (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), two_mul, ← add_assoc, add_mul, mul_assoc _ δ]
  exact add_le_add_left (col_bound hadj hb hp h₁ f) _

omit hp h₁ h₂

theorem cotlar_color {κ : Type} [Fintype κ] (color : ι → κ) (hm : 0 ≤ M)
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → color i = color j →
      ‖A i * B j‖ ≤ M^2 / (s.card+1 : ℝ)^2 ∧ ‖B i * A j‖ ≤ M^2 / (s.card+1 : ℝ)^2) :
    ‖∑ i ∈ s, A i‖ ≤ (Fintype.card κ * 2 : ℝ) * M := by
  classical
  rw [← Finset.sum_fiberwise s color, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine norm_sum_le_of_le _ fun c _ => ?_
  let t := s.filter fun i => color i = c
  have hs : t ⊆ s := Finset.filter_subset ..
  have hc : ∀ i ∈ t, color i = c := fun i hi => (Finset.mem_filter.mp hi).2
  refine (cotlar (s := t) (fun i hi => hadj i (hs hi)) (fun i hi => hb i (hs hi)) ?_
    (fun i hi j hj hn => (off i (hs hi) j (hs hj) hn ((hc i hi).trans (hc j hj).symm)).1)
    (fun i hi j hj hn => (off i (hs hi) j (hs hj) hn ((hc i hi).trans (hc j hj).symm)).2)).trans ?_
  · positivity
  · have he : t.card ^ 2 * (M ^ 2 / (s.card+1 : ℝ)^2) ≤ M ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ (M ^ 2)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (sq_nonneg _)
      exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (le_add_of_nonneg_right zero_le_one)
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow]
    linarith only [he, sq_nonneg M]

end Rig

theorem SpK.Nice.adj_op_le {A : SpK} (hA : A.Nice) : ‖A.adj.op‖ ≤ ‖A.op‖ :=
  adj_norm_le hA.adjoint

/-! ## Fourier operator bounds -/

namespace Rig

open Micro SpK

@[expose] def mass : ℝ := (2 * π) ^ 3

theorem mass_pos : 0 < mass := by unfold mass; positivity

theorem parseval (f : H) :
    Continuous (ft f) ∧
    Integrable (fun k => en (ft f k)) ∧
    (∫ k, en (ft f k)) = mass * ‖f‖ ^ 2 := by
  have hf := f.continuous.integrable_of_hasCompactSupport (μ := volume) f.compact
  let v (i : SymIx) (x : V 3) := f x i
  have hc (i) : Continuous (v i) := (continuous_apply _).comp f.continuous
  have hk (i) : HasCompactSupport (v i) := compact_of_zero f.compact fun x hx => by
    rw [show v i x = f x i from rfl, hx]; rfl
  have hi (i) : Integrable (fun x => ‖v i x‖ ^ 2) :=
    ((hc i).norm.pow 2).integrable_of_hasCompactSupport (compact_of_zero (hk i)
      fun x hx => by simp [hx])
  have hj (i) := integrable_norm_sq_ft (hc i) (hk i)
  have he (k) (i) : ft f k i = ft (v i) k :=
    ((ContinuousLinearMap.proj i : Ten ℂ →L[ℝ] ℂ).integral_comp_comm
      (integrable_ft_integrand hf k)).symm
  refine ⟨continuous_ft hf, ?_⟩
  simp only [f.sq, en_sum, he]
  refine ⟨integrable_finsetSum _ (fun i _ => hj i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hj i), integral_finsetSum _ (fun i _ => hi i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (inv_mul_eq_iff_eq_mul₀ mass_pos.ne').mp
    (by simpa only [Fintype.card_fin, mass] using integral_norm_sq_ft (hc i) (hk i))

@[expose] section

/-- Left quantization with input aperture. -/
def quant (χ : V 3 → ℝ) (A : SpK) : SpK := fun x y =>
  mass⁻¹ • intV (fun k => cis (-(k ⬝ᵥ y)) • χ y • A x k)

structure Aperture (χ : V 3 → ℝ) : Prop where
  ct : Continuous χ
  bd (y : V 3) : |χ y| ≤ 1
  outside (y : V 3) : y ∉ disk → χ y = 0

structure Coat (X K : Set (V 3)) (A : SpK) : Prop where
  ct : Continuous (Function.uncurry A)
  outside (x k : V 3) : A x k ≠ 0 → x ∈ X ∩ disk ∧ k ∈ K

end

variable {χ : V 3 → ℝ} (hχ : Aperture χ)
  {X K : Set (V 3)} (hX : IsCompact X) (hK : IsCompact K)
  {A : SpK} (hA : Coat X K A)

namespace Coat

include hA

theorem left {x k : V 3} (h : x ∉ X) : A x k = 0 :=
  by_contra fun hn => h (hA.outside x k hn).1.1

theorem right {x k : V 3} (h : k ∉ K) : A x k = 0 :=
  by_contra fun hn => h (hA.outside x k hn).2

theorem sub {B : SpK} (hB : Coat X K B) : Coat X K (A-B) where
  ct := hA.ct.sub hB.ct
  outside x k h := by
    rcases eq_or_ne (A x k) 0 with ha|ha
    · exact hB.outside _ _ fun hb => h (by rw [Pi.sub_apply, Pi.sub_apply, ha, hb, sub_zero])
    exact hA.outside _ _ ha

include hχ hK

theorem nice : (quant χ A).Nice where
  continuous := by
    refine (continuous_intV
      (f := fun (p : V 3 × V 3) k => cis (-(k ⬝ᵥ p.2)) • χ p.2 • A p.1 k) hK ?_
      ((continuous_cis.comp (continuous_snd.dotProduct continuous_fst.snd).neg).smul
        ((hχ.ct.comp continuous_fst.snd).smul
          (hA.ct.comp (continuous_fst.fst.prodMk continuous_snd))))).const_smul mass⁻¹
    intro p k hk
    rw [hA.right hk, smul_zero, smul_zero]
  left {x y} hx := by
    have hz (k) : A x k = 0 := by_contra fun hn => hx (hA.outside x k hn).1.2
    simp only [quant, hz, smul_zero, intV_zero]
  right hy := by simp only [quant, hχ.outside _ hy, zero_smul, smul_zero, intV_zero]

end Coat

theorem quant_sub (χ : V 3 → ℝ) (A B : SpK) :
    quant χ (A-B) = quant χ A - quant χ B := by
  funext x y
  simp only [Pi.sub_apply, quant, smul_sub, intV_sub]

namespace Aperture

def cut (hχ : Aperture χ) (f : H) : H :=
  H.of _ (hχ.ct.smul f.continuous) (compact_of_zero f.compact fun x hx => by
    change χ x • f x = _; rw [hx, smul_zero])

end Aperture

theorem en_smul_le (v : Ten ℂ) {c : ℂ} (hc : ‖c‖ ≤ 1) : en (c • v) ≤ en v := by
  rw [en_smul]
  exact mul_le_of_le_one_left (en_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)

theorem en_real_smul (c : ℝ) (v : Ten ℂ) : en (c • v) = c ^ 2 * en v := by
  rw [← Complex.coe_smul, en_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem Aperture.cut_le (f : H) : ‖hχ.cut f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [H.sq, H.sq]
  refine integral_mono (hχ.cut f).integrable_en f.integrable_en fun x => ?_
  change en (χ x • f x) ≤ en (f x)
  rw [← Complex.coe_smul]
  exact en_smul_le _ (by rw [Complex.norm_real]; exact hχ.bd x)

include hA hχ hK

theorem Coat.send_eq (f : H) (x : V 3) :
    (quant χ A).op f x =
      mass⁻¹ • intV (fun k => A x k *ᵥ ft (hχ.cut f) k) := by
  let g := hχ.cut f
  let u (k y : V 3) := cis (-(k ⬝ᵥ y)) • g y
  have eu (k) : ft (hχ.cut f) k = intV (u k) :=
    (intV_eq (integrable_ft_integrand
      (g.continuous.integrable_of_hasCompactSupport g.compact) k)).symm
  have hi : Integrable (Function.uncurry (fun k y => A x k *ᵥ u k y)) := by
    refine ((hA.ct.comp (continuous_const.prodMk continuous_fst)).matrix_mulVec
      ((continuous_cis.comp (continuous_fst.dotProduct continuous_snd).neg).smul
        (g.continuous.comp continuous_snd))).integrable_of_hasCompactSupport
          (compact_zero (hK.prod g.compact) ?_)
    intro p hp
    change A x p.1 *ᵥ (cis _ • g p.2) = 0
    by_cases h : p.1 ∈ K
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hp ⟨h,h'⟩), smul_zero,
        Matrix.mulVec_zero]
    · rw [hA.right h, Matrix.zero_mulVec]
  rw [(hA.nice hχ hK).op_apply, send_apply]
  simp only [eu, mulVec_intV]
  rw [intV_swap hi, ← intV_smul_real]
  refine intV_congr fun y => ?_
  rw [quant, Matrix.smul_mulVec, intV_mulVec]
  refine congrArg _ (intV_congr fun k => ?_)
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul]
  rfl

omit hA hχ hK

def hsFee : ℝ := √dim * mass⁻¹ * dim * √mass

include hA hχ hK hX

theorem Coat.opHS {R : ℝ} (hR : 0 ≤ R) (hb : ∀ x ∈ X, ∀ k ∈ K, ‖A x k‖ ≤ R) :
    ‖(quant χ A).op‖ ≤ hsFee * √(volume.real X) * √(volume.real K) * R := by
  have := mass_pos
  have := dim_nonneg
  unfold hsFee
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  let g := hχ.cut f
  obtain ⟨hc,hi,he⟩ := parseval g
  have he' : (∫ k, en (ft g k)) ≤ (√mass * ‖f‖)^2 := by
    rw [he, mul_pow, sq_sqrt mass_pos.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hχ.cut_le f) _)
      mass_pos.le
  refine (H.bound _ hX ?_ (R := mass⁻¹ * (dim * R * √(volume.real K) * (√mass * ‖f‖)))
    (by positivity) ?_).trans ?_
  · intro x hx
    simp only [hA.send_eq hχ hK, hA.left hx, Matrix.zero_mulVec, intV_zero, smul_zero]
  · intro x hx
    rw [hA.send_eq hχ hK, norm_smul, norm_of_nonneg (by positivity), intV_setIntegral hK]
    · exact mul_le_mul_of_nonneg_left (hs_at hK hc hi (by positivity) he' hR (hb x hx))
        (by positivity)
    · intro k hk; rw [hA.right hk, Matrix.zero_mulVec]
    · exact ((hA.ct.comp (continuous_const.prodMk continuous_id')).matrix_mulVec hc).continuousOn
  · exact le_of_eq (by ac_rfl)

omit hA hχ hK hX

/-! ### Frozen-matrix model -/

@[expose] section

structure Model where
  a : V 3 → ℂ
  y : V 3 → V 3
  b : V 3 → ℂ

namespace Model

structure Patch (X K : Set (V 3)) (P : Model) : Prop where
  ct_a : Continuous P.a
  ct_b : Continuous P.b
  dy (x) : x ∈ X → DifferentiableAt ℝ P.y x
  inj : Set.InjOn P.y X
  left (x) : P.a x ≠ 0 → x ∈ X ∩ disk
  right (k) : P.b k ≠ 0 → k ∈ K
  bound_a (x) : x ∈ X → ‖P.a x‖ ≤ √|(fderiv ℝ P.y x).det|
  bound_b (k) : ‖P.b k‖ ≤ 1

def scalar (P : Model) (x k : V 3) : ℂ :=
  P.a x * (cis (P.y x ⬝ᵥ k) * P.b k)

def mat (P : Model) (B : Mtx) : SpK := fun x k => P.scalar x k • B

end Model

structure Shrink (U : Op) : Prop where
  small : ‖U‖ ≤ 1
  comm (B : Mtx) : U * actM B = actM B * U

end

namespace Model.Patch

variable {P : Model} (hP : P.Patch X K)

include hP hX

theorem ct_scalar : Continuous (Function.uncurry P.scalar) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hx : p.1 ∈ X
  · exact (hP.ct_a.comp continuous_fst).continuousAt.mul
      ((continuous_cis.continuousAt.comp
        ((continuous_fst.dotProduct continuous_snd).continuousAt.comp
          (((hP.dy _ hx).continuousAt.comp continuous_fst.continuousAt).prodMk
            continuous_snd.continuousAt))).mul (hP.ct_b.comp continuous_snd).continuousAt)
  · refine continuousAt_const (y := (0 : ℂ)) |>.congr ?_
    filter_upwards [continuous_fst.continuousAt (hX.isClosed.isOpen_compl.mem_nhds hx)]
      with q hq
    change 0 = P.a q.1 * _
    rw [show P.a q.1 = 0 from by_contra fun h => hq (hP.left _ h).1, zero_mul]

theorem coat (B : Mtx) : Coat X K (P.mat B) where
  ct := (hP.ct_scalar hX).smul continuous_const
  outside x k h :=
    ⟨hP.left _ (fun e => h (by rw [mat, scalar, e, zero_mul, zero_smul])),
     hP.right _ (fun e => h (by rw [mat, scalar, e, mul_zero, mul_zero, zero_smul]))⟩

include hK hχ

theorem nice (B : Mtx) : (quant χ (P.mat B)).Nice :=
  (hP.coat hX B).nice hχ hK

theorem mul_op (B : Mtx) :
    actM B * (quant χ (P.mat 1)).op = (quant χ (P.mat B)).op := by
  refine ContinuousLinearMap.ext fun f => H.ext fun x => ?_
  rw [mul_apply_eq_comp, actM_apply, (hP.nice hχ hX hK 1).op_apply,
    (hP.nice hχ hX hK B).op_apply, send_apply, send_apply, mulVec_intV]
  refine intV_congr fun y => ?_
  rw [Matrix.mulVec_mulVec, quant, quant, mul_smul_comm, mul_intV]
  simp only [mat, mul_smul_comm, mul_one]

theorem op_mul (B : Mtx) :
    (quant χ (P.mat 1)).op * actM B = (quant χ (P.mat B)).op := by
  refine ContinuousLinearMap.ext fun f => H.ext fun x => ?_
  rw [mul_apply_eq_comp, (hP.nice hχ hX hK 1).op_apply,
    (hP.nice hχ hX hK B).op_apply, send_apply, send_apply]
  refine intV_congr fun y => ?_
  rw [actM_apply, Matrix.mulVec_mulVec, quant, quant, smul_mul_assoc, intV_mul]
  simp only [mat, smul_mul_assoc, one_mul]

theorem formula (f : H) :
    ∃ v : H, ‖v‖ ^ 2 ≤ mass * ‖f‖ ^ 2 ∧
    ∀ x, (quant χ (P.mat 1)).op f x = mass⁻¹ • P.a x • ft v (-P.y x) := by
  let g := hχ.cut f
  obtain ⟨hc,hi,he⟩ := parseval g
  let v : H := H.of _ (hP.ct_b.smul hc) (compact_zero hK fun k hk => by
    change P.b k • ft g k = 0
    rw [show P.b k = 0 from by_contra fun hn => hk (hP.right _ hn), zero_smul])
  have hv (k) : v k = P.b k • ft (hχ.cut f) k := rfl
  refine ⟨v, ?_, fun x => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg g) (hχ.cut_le f) 2) mass_pos.le)
    rw [v.sq, ← he]
    exact integral_mono v.integrable_en hi fun k => en_smul_le _ (hP.bound_b k)
  · have ht := intV_eq (integrable_ft_integrand
      (v.continuous.integrable_of_hasCompactSupport v.compact) (-P.y x))
    rw [(hP.coat hX 1).send_eq hχ hK, ft, ← ht, ← intV_smul]
    refine congrArg _ (intV_congr fun k => ?_)
    rw [hv, neg_dotProduct, neg_neg, mat, Matrix.smul_mulVec, Matrix.one_mulVec,
      scalar, mul_smul, mul_smul]

theorem contract (f : H) :
    ‖(quant χ (P.mat 1)).op f‖ ≤ ‖f‖ := by
  obtain ⟨v,hv,he⟩ := hP.formula hχ hX hK f
  obtain ⟨-,hi,hg⟩ := parseval v
  let w (y : V 3) := mass⁻¹ ^ 2 * en (ft v (-y))
  have hn : MeasurePreserving Neg.neg (volume (α := V 3)) volume := by
    refine ⟨measurable_neg, ?_⟩
    simpa [abs_pow] using Measure.map_addHaar_smul (volume (α := V 3)) (r := -1) (by norm_num)
  have hw : Integrable w :=
    ((hn.integrable_comp hi.aestronglyMeasurable).mpr hi).const_mul _
  have hm : (∫ y, w y) ≤ ‖f‖ ^ 2 := by
    unfold w
    rw [integral_const_mul, hn.integral_comp (Homeomorph.neg _).measurableEmbedding
      (fun y => en (ft v y)), hg, inv_pow, inv_mul_le_iff₀ (pow_pos mass_pos _), sq mass,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left hv mass_pos.le
  have hd (x) (hx : x ∈ X) :=
    (hP.dy _ hx).hasFDerivAt.hasFDerivWithinAt (s := X)
  refine le_of_sq_le_sq (le_trans (b := ∫ y in P.y '' X, w y) ?_ ?_) (norm_nonneg _)
  swap
  · exact (setIntegral_le_integral hw (.of_forall fun _ =>
      mul_nonneg (sq_nonneg _) (en_nonneg _))).trans hm
  rw [H.sq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := X),
    integral_image_eq_integral_abs_det_fderiv_smul volume hX.measurableSet hd hP.inj w]
  · refine setIntegral_mono_on (H.integrable_en _ |>.integrableOn)
      ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hX.measurableSet hd
        hP.inj w).mp hw.integrableOn) hX.measurableSet fun x hx => ?_
    rw [he, en_real_smul, en_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_right ((le_sqrt (norm_nonneg _) (abs_nonneg _)).mp
      (hP.bound_a x hx)) (mul_nonneg (sq_nonneg _) (en_nonneg _))
  · intro x hx
    rw [he, show P.a x = 0 from by_contra fun hn => hx (hP.left x hn).1,
      zero_smul, smul_zero, en_zero]

theorem shrink : Shrink (quant χ (P.mat 1)).op where
  small := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f =>
    (hP.contract hχ hX hK f).trans_eq (one_mul _).symm
  comm B := (hP.op_mul hχ hX hK B).trans (hP.mul_op hχ hX hK B).symm

include hA

theorem bound (B : Mtx) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ x ∈ X, ∀ k ∈ K, ‖A x k - P.mat B x k‖ ≤ R) :
    ∃ U : Op, Shrink U ∧
      ‖(quant χ A).op - actM B * U‖ ≤ hsFee * √(volume.real X) * √(volume.real K) * R := by
  refine ⟨_, hP.shrink hχ hX hK, ?_⟩
  rw [hP.mul_op hχ hX hK, ← (hA.nice hχ hK).op_sub (hP.nice hχ hX hK _), ← quant_sub]
  exact (hA.sub (hP.coat hX B)).opHS hχ hX hK hR hb

end Model.Patch

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Orbit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Horizontal splitting

Curvature in the circular case. First we put the metric in block
form by doing all calculations in the frame of horizontal lifts; this
uses a pointwise coordinate change rule and not any local integration.
See `Placed.split_ricci` below: by stationarity and circularity, the
frame satisfies the same identities relevant here as a Jacobian.

The two diagonal blocks of the Ricci tensor then give `Reduced`:
* Conservation law for the matrix-valued Gram current, weighted by area.
* Equation for the base Ricci curvature in terms of the logarithmic
  area Hessian and the Gram current.

The trace of the conservation law gives harmonicity of area. Taking
another trace we can thus express Gauss curvature using only first
derivatives. We deduce further consequences, including equations in
special isothermal coordinates and some tangent/normal connection
formulas used in computing holonomy. The latter use the curl of
the connection form in an orthonormal frame on the base: the curvature
two-form. Together with `Twist` this verifies `OrbitTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

section

namespace Orbit
open scoped TensorRing.Gen

open Filter Cal EE.Spot
open scoped Matrix

section

variable {F : Type} [Spots F F] {x : Pt F} {a b c d : Pt F → BlockMat F}

theorem nice_block (ha : niceM a x) (hb : niceM b x) (hc : niceM c x) (hd : niceM d x) :
    niceM (fun y => block (a y) (b y) (c y) (d y)) x := by
  intro i j
  cases i using cases4 <;> cases j using cases4 <;>
    simp only [block, Matrix.of_apply, combine_fib, combine_bas]
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _

theorem dm_block (a b c d : Pt F → BlockMat F) (x : Pt F) (i) :
    dm (fun y => block (a y) (b y) (c y) (d y)) x i =
      block (dm a x i) (dm b x i) (dm c x i) (dm d x i) := by
  ext j k
  cases j using cases4 <;> cases k using cases4 <;>
    simp only [dm_apply, block, Matrix.of_apply, combine_fib, combine_bas]

end

theorem block_zero (F : Type) [Zero F] :
    block (0 : BlockMat F) 0 0 0 = 0 := by
  apply block_ext <;> simp [block_ff, block_fb, block_bf, block_bb]

variable {F : Type} [Field F]

theorem shear_sum {M : Type} [AddCommMonoid M] [Module F M] (P : BlockMat F) (u : Fin 4 → M)
    (hu : ∀ i, u (fib i) = 0) (j : Fin 4) :
    ∑ i, shear P i j • u i = u j := by
  rw [sum4]
  simp only [hu, smul_zero, Finset.sum_const_zero, zero_add]
  cases j using cases4 <;>
    simp [shear, block, combine_fib, combine_bas, hu, Matrix.one_apply]

theorem shear_mix (P : BlockMat F) (X : Pt F) (i) :
    (shear P *ᵥ X) (fib i) = X (fib i) + (P *ᵥ (X ∘ bas)) i := by
  rw [Matrix.mulVec, dotProduct, sum4]
  simp only [shear, block, Matrix.of_apply, combine_fib, combine_bas, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] {g : MetricField F} {x : Pt F}

namespace Placed

variable (hg : Placed g x)
include hg

omit [IsStrictOrderedRing F] [City F] in
theorem nice_frame : niceM (frame ∘ g) x :=
  nice_block (niceM.const _) hg.nice_slide.neg (niceM.const _) (niceM.const _)

omit [IsStrictOrderedRing F] [City F] in
theorem dm_frame (i) :
    dm (frame ∘ g) x i = block 0 (-dm (slide ∘ g) x i) 0 0 := by
  change dm (fun y => block 1 (-((slide ∘ g) y)) 0 1) x i = _
  rw [dm_block, dm_const, dm_const, dm_neg hg.nice_slide]
  rfl

theorem station_slide (a) : dm (slide ∘ g) x (fib a) = 0 := by
  have f := hg.mixed_deriv (fib a)
  change (dm g x (fib a)).submatrix fib bas =
    (dm g x (fib a)).submatrix fib fib * _ + _ at f
  rw [hg.station] at f
  change 0 = 0 * slide (g x) + _ at f
  rw [zero_mul, zero_add] at f
  rw [← one_mul (dm _ _ _), ← Matrix.nonsing_inv_mul _ hg.gram_ne.isUnit,
    Matrix.mul_assoc, ← f, mul_zero]

theorem station_frame (a) : dm (frame ∘ g) x (fib a) = 0 := by
  rw [hg.dm_frame, hg.station_slide, neg_zero, block_zero]

theorem dm_frame_symm (hc : Circular g x) (i j k) :
    dm (frame ∘ g) x i k j = dm (frame ∘ g) x j k i := by
  rw [hg.dm_frame, hg.dm_frame]
  cases k using cases4 <;> cases i using cases4 <;> cases j using cases4 <;>
    simp only [block, Matrix.of_apply, combine_fib, combine_bas, hg.station_slide, neg_zero,
      Matrix.zero_apply]
  rename_i k i j
  rw [Matrix.neg_apply, Matrix.neg_apply, neg_inj]
  fin_cases i <;> fin_cases j
  · rfl
  · exact hc k
  · exact (hc k).symm
  · rfl

theorem frame_jac (hc : ∀ᶠ y in hood x, Circular g y) :
    EE.IsJacJet (frame (g x)) (dm (frame ∘ g) x) (ddm (frame ∘ g) x) := by
  refine ⟨shear_unit _, hg.dm_frame_symm (hood_self hc), ?_, ddm_comm hg.nice_frame⟩
  intro a i j k
  exact D_congr (nice_dm hg.nice_frame i k j)
    ((hg.eventually.and hc).mono fun _ h => h.1.dm_frame_symm h.2 i j k) a

omit [Laws F F] in
theorem pull : EE.pull (frame (g x)) (g x) = splitForm (g x) :=
  frame_pull hg.toIsMetricAt.isSymm hg.gram_ne

theorem pullD :
    EE.pullD (frame (g x)) (dm (frame ∘ g) x) (g x) (dm g x) =
      dm (splitForm ∘ g) x := by
  have hn := hg.nice_frame
  have e : (fun y => ((frame ∘ g) y)ᵀ * g y * (frame ∘ g) y) =ᶠ[hood x] splitForm ∘ g :=
    hg.eventually.mono fun _ h => h.pull
  rw [← dm_congr ((hn.transpose.mul hg.nice).mul hn) e]
  funext i
  rw [dm_mul (hn.transpose.mul hg.nice) hn, dm_mul hn.transpose hg.nice,
    EE.pullD, show ∑ a, frame (g x) a i • dm g x a = dm g x i from shear_sum _ _ hg.station i]
  rfl

theorem pullDD :
    EE.pullDD (frame (g x)) (dm (frame ∘ g) x) (ddm (frame ∘ g) x) (g x) (dm g x) (ddm g x) =
      ddm (splitForm ∘ g) x := by
  have hn := hg.nice_frame
  have e : (fun y => ((frame ∘ g) y)ᵀ * g y * (frame ∘ g) y) =ᶠ[hood x] splitForm ∘ g :=
    hg.eventually.mono fun _ h => h.pull
  rw [← ddm_congr ((hn.transpose.mul hg.nice).mul hn) e]
  funext i j
  have h₁ (k) : ∑ a, frame (g x) a k • dm g x a = dm g x k :=
    shear_sum _ _ hg.station _
  have h₂ (b) : ∑ a, frame (g x) a i • ddm g x a b = ddm g x i b :=
    shear_sum _ (fun a => ddm g x a b) (fun _ => hg.ddm_zero _ b) _
  have h₃ : ∑ b, frame (g x) b j • ddm g x i b = ddm g x i j :=
    shear_sum _ _ (fun b => (ddm_comm hg.nice i (fib b)).trans (hg.ddm_zero ..)) j
  have h₄ (b) : dm (frame ∘ g) x i b j • dm g x b = 0 := by
    cases b using cases4
    · rw [hg.station, smul_zero]
    · rw [hg.dm_frame]
      cases j using cases4 <;> simp [block, combine_fib, combine_bas]
  rw [ddm_mul (hn.transpose.mul hg.nice) hn, ddm_mul hn.transpose hg.nice,
    dm_mul hn.transpose hg.nice, dm_mul hn.transpose hg.nice]
  simp only [EE.pullDD, h₁, h₂, h₄, zero_add, h₃]
  rfl

variable [Algebra ℚ F] [EE.Theory]

theorem split_ricci (hc : ∀ᶠ y in hood x, Circular g y) :
    ricci (splitForm ∘ g) x = EE.pull (frame (g x)) (ricci g x) := by
  have h := ((hg.frame_jac hc).pullFacts hg.toIsMetricAt.jet).ricci_pull
  rw [hg.pull, hg.pullD, hg.pullDD] at h
  exact h

theorem split_christ (hc : Circular g x) (i j k) :
    christ (splitForm ∘ g) x (bas i) j k =
      ∑ a, ∑ b, frame (g x) a j * frame (g x) b k * christ g x (bas i) a b := by
  have hJ : EE.IsJacJet (frame (g x)) (dm (frame ∘ g) x) 0 :=
    ⟨shear_unit _, hg.dm_frame_symm hc, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  have h := (hJ.pullFacts hg.toIsMetricAt.jet).christ_pull (bas i) j k
  rw [hg.pull, hg.pullD] at h
  have e (t) : frame (g x) (bas i) t = if bas i = t then 1 else 0 := by
    cases t using cases4 <;>
      simp [frame, shear, block, combine_bas, combine_fib, Matrix.one_apply, bas_inj.eq_iff,
        (fib_ne_bas _ _).symm]
  have d : dm (frame ∘ g) x j (bas i) k = 0 := by
    rw [hg.dm_frame]
    cases k using cases4 <;> simp [block, combine_bas, combine_fib]
  simp only [d, e, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    add_zero] at h
  exact h

end Placed

/-! ### Preliminaries on area, measure, gamma -/

omit [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F] [City F] [Laws F F] in
theorem inv2 (a : BlockMat F) :
    a⁻¹ = a.det⁻¹ • !![a 1 1, -a 0 1; -a 1 0, a 0 0] := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]

theorem d_size {a : Pt F → BlockMat F} (ha : niceM a x) (hd : (a x).det ≠ 0) (i) :
    D i (fun y => rt (a y).det) x = rt (a x).det * ((a x)⁻¹ * dm a x i).trace / 2 := by
  rw [D_rt ha.det hd, div_mul_eq_div_div_swap]
  have e : (fun y => (a y).det) = fun y => a y 0 0 * a y 1 1 - a y 0 1 * a y 1 0 :=
    funext fun _ => Matrix.det_fin_two _
  rw [e, D_sub ((ha _ _).mul (ha _ _)) ((ha _ _).mul (ha _ _)),
    D_mul (ha 0 0) (ha _ _), D_mul (ha _ _) (ha _ _), inv2]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, dm_apply, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  tensor_ring

namespace Placed

variable (hg : Placed g x)
include hg

section
omit [Laws F F]

theorem area_pos : 0 < area (g x) := rt_pos hg.gram_ne

theorem measure_pos : 0 < measureB (g x) := rt_pos hg.base_ne

theorem speed_pos : 0 < speed (g x) := rt_pos hg.ss.ne'

theorem speed_sq : speed (g x) ^ 2 = base (g x) 1 1 := by
  rw [speed, rt_sq, abs_of_pos hg.ss]

theorem gram_symm : (gram (g x)).IsSymm := hg.toIsMetricAt.isSymm.submatrix fib

theorem split_symm : (splitForm (g x)).IsSymm := by
  rw [← hg.pull, EE.pull, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hg.toIsMetricAt.isSymm.eq, Matrix.mul_assoc]

theorem base_symm : (base (g x)).IsSymm := by
  have := hg.split_symm.submatrix bas
  rwa [splitForm, block_bb] at this

end

theorem nice_area : nice (area ∘ g) x := nice_rt hg.nice_gram.det hg.gram_ne

theorem nice_dArea : niceV (dArea g) x := fun i => hg.nice_area.diff (bas i)

theorem nice_measure : nice (measureB ∘ g) x := nice_rt hg.nice_base.det hg.base_ne

theorem nice_speed : nice (speed ∘ g) x := nice_rt (hg.nice_base 1 1) hg.ss.ne'

theorem nice_rate : niceV (rate g) x :=
  fun i => (hg.nice_area.inv hg.area_pos.ne').mul (hg.nice_dArea i)

omit [IsStrictOrderedRing F] [City F] in
theorem nice_current (i) : niceM (fun y => current g y i) x :=
  (hg.nice_gram.inv hg.gram_ne).mul (nice_dm hg.nice_gram (bas i))

theorem dg_symm (i a b) :
    diff (gram ∘ g) x i a b = diff (gram ∘ g) x i b a :=
  (dm_isSymm hg.nice_gram (hg.eventually.mono fun _ h => h.gram_symm) (bas i)).apply b a

theorem db_symm (i j k) :
    diff (base ∘ g) x i j k = diff (base ∘ g) x i k j :=
  (dm_isSymm hg.nice_base (hg.eventually.mono fun _ h => h.base_symm) (bas i)).apply k j

theorem rate_eq (i) : rate g x i = (current g x i).trace / 2 := by
  have e : dArea g x i = area (g x) * (current g x i).trace / 2 :=
    d_size hg.nice_gram hg.gram_ne (bas i)
  rw [rate, Pi.smul_apply, smul_eq_mul, e, ← mul_div_assoc, inv_mul_cancel_left₀ hg.area_pos.ne']

omit [Laws F F] in
theorem d_area (i) : D (bas i) (area ∘ g) x = area (g x) * rate g x i :=
  (mul_inv_cancel_left₀ hg.area_pos.ne' _).symm

section Gamma
variable [Algebra ℚ F]

theorem gamma_symm (i j k) : gamma g x i j k = gamma g x i k j :=
  EE.christ_symm _ (fun a => Matrix.IsSymm.ext (fun j k => hg.db_symm a k j)) i j k

theorem d_measure (i) :
    D (bas i) (measureB ∘ g) x = measureB (g x) * ∑ j, gamma g x j j i := by
  calc
    _ = measureB (g x) * ((base (g x))⁻¹ * diff (base ∘ g) x i).trace / 2 :=
      d_size hg.nice_base hg.base_ne (bas i)
    _ = _ := by
      simp only [gamma, EE.christ, half_eq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      tensor_ring! [hg.base_symm.inv.apply, hg.db_symm]

omit [Algebra ℚ F] [IsStrictOrderedRing F] [City F] [Laws F F] in
theorem base_contract (i j) :
    ∑ k, base (g x) i k * (base (g x))⁻¹ k j = if i = j then 1 else 0 :=
  (congrArg (fun a => a i j) (Matrix.mul_nonsing_inv _ hg.base_ne.isUnit)).trans
    (Matrix.one_apply ..)

theorem compat (i j k) :
    diff (base ∘ g) x i j k = ∑ l,
      (gamma g x l i j * base (g x) l k + gamma g x l i k * base (g x) j l) := by
  simp only [gamma, EE.christ, half_eq]
  tensor_ring! [hg.base_contract, hg.base_symm.apply, hg.db_symm]

theorem compat_inv (i j k) :
    dm (fun y => (base (g y))⁻¹) x (bas i) j k = -∑ l,
      (gamma g x j i l * (base (g x))⁻¹ l k + gamma g x k i l * (base (g x))⁻¹ j l) := by
  change dm (fun y => ((base ∘ g) y)⁻¹) _ _ _ _ = _
  rw [dm_inv hg.nice_base hg.base_ne]
  change EE.linInv (base (g x))⁻¹ (diff (base ∘ g) x i) j k = _
  simp only [EE.linInv, EE.raise, Matrix.neg_apply, Matrix.mul_apply, hg.compat]
  tensor_ring! [hg.base_contract, hg.base_symm.apply, hg.base_symm.inv.apply]

end Gamma

/-! ### Splitting the Christoffel symbols -/

theorem split_metric : IsMetricAt (splitForm ∘ g) x := by
  refine ⟨nice_block hg.nice_gram (niceM.const _) (niceM.const _) hg.nice_base,
    hg.eventually.mono fun _ h => h.split_symm, ?_⟩
  rw [Function.comp_apply, ← hg.pull, EE.pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hf : (frame (g x)).det ≠ 0 := (shear_unit _).ne_zero
  exact mul_ne_zero (mul_ne_zero hf hg.det_ne) hf

theorem split_station (a) : dm (splitForm ∘ g) x (fib a) = 0 := by
  have e : ∑ b, frame (g x) b (fib a) • dm g x b = dm g x (fib a) :=
    shear_sum _ _ hg.station _
  simp [← hg.pullD, EE.pullD, hg.station_frame, e, hg.station]

theorem split_adapted : Adapted (splitForm ∘ g) x :=
  ⟨hg.split_metric, hg.eventually.mono fun _ h => h.split_station⟩

omit [Laws F F] [IsStrictOrderedRing F] [City F] in
theorem split_inv :
    ((splitForm ∘ g) x)⁻¹ = block (gram (g x))⁻¹ 0 0 (base (g x))⁻¹ := by
  apply Matrix.inv_eq_right_inv
  simp [Function.comp, splitForm, block_mul, Matrix.mul_nonsing_inv _ hg.gram_ne.isUnit,
    Matrix.mul_nonsing_inv _ hg.base_ne.isUnit, block_one]

end Placed

/-- Second fundamental form of fibers. -/
def bending (g : MetricField F) (x : Pt F) (i : Fin 2) : BlockMat F :=
  Matrix.of fun a b => -(∑ j, (base (g x))⁻¹ i j * diff (gram ∘ g) x j a b) / 2

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem dm_split (g : MetricField F) (x : Pt F) (i) :
    dm (splitForm ∘ g) x (bas i) =
      block (diff (gram ∘ g) x i) 0 0 (diff (base ∘ g) x i) := by
  unfold splitForm Function.comp
  rw [dm_block, dm_const]
  rfl

variable [Algebra ℚ F]

structure Pattern (g : MetricField F) (x : Pt F) : Prop where
  fff (a b c) : christ (splitForm ∘ g) x (fib a) (fib b) (fib c) = 0
  ffb (a b i) : christ (splitForm ∘ g) x (fib a) (fib b) (bas i) = current g x i a b / 2
  fbf (a i b) : christ (splitForm ∘ g) x (fib a) (bas i) (fib b) = current g x i a b / 2
  fbb (a i j) : christ (splitForm ∘ g) x (fib a) (bas i) (bas j) = 0
  bff (i a b) : christ (splitForm ∘ g) x (bas i) (fib a) (fib b) = bending g x i a b
  bfb (i a j) : christ (splitForm ∘ g) x (bas i) (fib a) (bas j) = 0
  bbf (i j a) : christ (splitForm ∘ g) x (bas i) (bas j) (fib a) = 0
  bbb (i j k) : christ (splitForm ∘ g) x (bas i) (bas j) (bas k) = gamma g x i j k

namespace Placed

variable (hg : Placed g x)
include hg

theorem pattern : Pattern g x := by
  constructor <;> intros <;>
    simp only [christ, gamma, EE.christ, half_eq, sum4, hg.split_inv, hg.split_station,
      dm_split, block, Matrix.of_apply, combine_fib, combine_bas, Matrix.zero_apply,
      bending, current, Matrix.mul_apply] <;>
    tensor_ring! [hg.dg_symm]

theorem nice_gamma (i j k) : nice (fun y => gamma g y i j k) x :=
  (hg.split_metric.nice_christ (bas i) (bas j) (bas k)).congr
    (hg.eventually.mono fun _ h => h.pattern.bbb i j k)

theorem nice_angle : niceV (angle g) x := fun i =>
  ((hg.nice_measure.div hg.nice_speed hg.speed_pos.ne').mul
    (hg.nice_gamma 0 i 1)).div hg.nice_speed hg.speed_pos.ne'

theorem nice_bending (i) : niceM (fun y => bending g y i) x := fun a b =>
  (hg.split_metric.nice_christ (bas i) (fib a) (fib b)).congr
    (hg.eventually.mono fun _ h => h.pattern.bff i a b)

/-! ### Tangential components -/

omit hg [Algebra ℚ F] [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F] [City F] [Laws F F] in
theorem shear_bas (P : BlockMat F) (X : Pt F) (i) :
    (shear P *ᵥ X) (bas i) = X (bas i) := by
  rw [Matrix.mulVec, dotProduct, sum4]
  simp [shear, block, combine_fib, combine_bas, Matrix.one_apply]

theorem projected [EE.Theory] (hc : Circular g x) (X Y : Pt F) (i) :
    ∑ j, ∑ k, christ g x (bas i) j k * X j * Y k =
      (component (g x) X ⬝ᵥ (bending g x i *ᵥ component (g x) Y)) +
      ∑ j, ∑ k, gamma g x i j k * X (bas j) * Y (bas k) := by
  let sh := shear (slide (g x))
  have id (j k) : ∑ a, frame (g x) j a * sh a k = if j = k then 1 else 0 := by
    rw [← Matrix.mul_apply, frame, show sh = shear _ from rfl, shear_mul,
      add_neg_cancel, shear, block_one, Matrix.one_apply]
  calc
    _ = ∑ j, ∑ k, christ (splitForm ∘ g) x (bas i) j k * (sh *ᵥ X) j * (sh *ᵥ Y) k := by
      simp only [hg.split_christ hc, Matrix.mulVec, dotProduct]
      tensor_ring [id]
    _ = _ := by
      have pc (Z : Pt F) (a) : (sh *ᵥ Z) (fib a) = component (g x) Z a := shear_mix ..
      simp only [sum4, hg.pattern.bbb, hg.pattern.bbf, hg.pattern.bfb, hg.pattern.bff, pc]
      simp only [sh, shear_bas]
      simp only [Matrix.mulVec, dotProduct]
      tensor_ring!

theorem tangent_eq [EE.Theory] (c : Circular g x) (X Y : Pt F) (hx : X 2 = 0) (hy : Y 2 = 0) :
    lapse (g x) * (∑ i, ∑ j, christ g x 2 i j * X i * Y j) =
      X 3 * Y 3 * speed (g x) * angle g x 1 +
        (component (g x) X ⬝ᵥ (normalDerivative g x *ᵥ component (g x) Y)) / 2 := by
  have nn : normalDerivative g x = (2 * lapse (g x)) • bending g x 0 := by
    ext a b
    simp only [normalDerivative, normal, Matrix.sum_apply, Matrix.smul_apply, bending,
      Matrix.of_apply]
    tensor_ring! [hg.base_symm.inv.apply]
  rw [show (2 : Fin 4) = bas 0 from rfl, hg.projected c, nn, Matrix.smul_mulVec,
    dotProduct_smul]
  simp only [Fin.sum_univ_two, show bas 0 = 2 from rfl, show bas 1 = 3 from rfl, hx, hy, angle]
  tensor_ring! [mul_inv_cancel₀ hg.speed_pos.ne']

end Placed

/-! ### Fiber Ricci and conservation of the Gram current -/

omit [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [City F] [Laws F F] in
theorem ricci_apply (g : MetricField F) (x : Pt F) (i j) :
    ricci g x i j = ∑ k, riemannUp g x k i k j := rfl

omit [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [City F] [Laws F F] in
theorem up_apply (g : MetricField F) (x : Pt F) (i j k l) :
    riemannUp g x i j k l =
      dChrist g x k i l j - dChrist g x l i k j +
        ∑ a, (christ g x i k a * christ g x a l j - christ g x i l a * christ g x a k j) :=
  rfl

theorem Adapted.dChrist_zero (hg : Adapted g x) (a i j k) :
    dChrist g x (fib a) i j k = 0 := by
  simp [dChrist, EE.dChrist, EE.linChrist, EE.christ, hg.station, hg.ddm_zero,
    EE.linInv, EE.raise]

/-- Densitized current in the base directions. -/
def flow (g : MetricField F) (x : Pt F) (i : Fin 2) : BlockMat F :=
  (area (g x) * measureB (g x)) • ∑ j, (base (g x))⁻¹ i j • current g x j

namespace Placed

variable (hg : Placed g x)
include hg

private theorem d_bff (i j a b) :
    dChrist (splitForm ∘ g) x (bas i) (bas j) (fib a) (fib b) =
      diff (fun y => bending g y j) x i a b := by
  rw [← hg.split_metric.D_christ]
  exact D_congr (hg.split_metric.nice_christ ..)
    (hg.eventually.mono fun _ h => h.pattern.bff j a b) _

omit [Algebra ℚ F] in
private theorem sym_cross (a b) :
    ∑ i, ∑ c, bending g x i a c * current g x i c b =
      ∑ i, ∑ c, current g x i c a * bending g x i c b := by
  simp only [bending, Matrix.of_apply, current, Matrix.mul_apply]
  tensor_ring! [hg.dg_symm, hg.base_symm.inv.apply, hg.gram_symm.inv.apply]

theorem ricci_fiber (a b) :
    ricci (splitForm ∘ g) x (fib b) (fib a) = ∑ i,
      (diff (fun y => bending g y i) x i a b +
       (rate g x i + ∑ j, gamma g x j j i) * bending g x i a b -
       ∑ c, current g x i c a * bending g x i c b) := by
  have p := hg.pattern
  simp only [ricci_apply, up_apply, sum4, hg.split_adapted.dChrist_zero, hg.d_bff,
    p.fff, p.ffb, p.fbf, p.bff, p.bfb, p.bbf, p.bbb,
    hg.rate_eq, Matrix.trace, Matrix.diag_apply]
  tensor_ring! [hg.sym_cross]

omit hg [Algebra ℚ F] [Laws F F] [City F] in
private theorem flow_eq (g : MetricField F) (i) :
    (fun y => flow g y i) =
      fun y => ((area ∘ g) y * (measureB ∘ g) y) •
        ((-2 : F) • (((gram ∘ g) y)⁻¹ * bending g y i)) := by
  ext y a b
  simp only [flow, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, current, bending,
    Matrix.of_apply, Function.comp_apply]
  tensor_ring!

theorem nice_flow (i) : niceM (fun y => flow g y i) x := by
  rw [flow_eq]
  have n := (hg.nice_gram.inv hg.gram_ne).mul (hg.nice_bending i)
  exact fun a b => (hg.nice_area.mul hg.nice_measure).mul ((nice_const _).mul (n a b))

omit [Algebra ℚ F] in
theorem d_gram_inv (i) :
    dm (fun y => ((gram ∘ g) y)⁻¹) x (bas i) =
      -((gram (g x))⁻¹ * (current g x i)ᵀ) := by
  have ds : (diff (gram ∘ g) x i)ᵀ = _ :=
    Matrix.IsSymm.ext (fun a b => hg.dg_symm i b a)
  rw [dm_inv hg.nice_gram hg.gram_ne, current, Matrix.transpose_mul, ds,
    hg.gram_symm.inv.eq, ← Matrix.mul_assoc]
  rfl

theorem flow_div :
    ∑ i, diff (fun y => flow g y i) x i =
      (-2 * area (g x) * measureB (g x)) •
        ((gram (g x))⁻¹ * (gram (ricci (splitForm ∘ g) x))ᵀ) := by
  have ni := hg.nice_gram.inv hg.gram_ne
  have ns (i) : niceM (fun y => (-2 : F) • (((gram ∘ g) y)⁻¹ * bending g y i)) x :=
    fun a b => (nice_const _).mul (ni.mul (hg.nice_bending i) a b)
  have dr (i) : dm (fun y => bending g y i) x (bas i) = diff (fun y => bending g y i) x i :=
    rfl
  have rr (a b) : gram (ricci (splitForm ∘ g) x) a b =
      ricci (splitForm ∘ g) x (fib a) (fib b) := rfl
  change ∑ i, dm (fun y => flow g y i) x (bas i) = _
  simp only [flow_eq, dm_smul (hg.nice_area.mul hg.nice_measure) (ns _),
    D_mul hg.nice_area hg.nice_measure, hg.d_area, hg.d_measure,
    dm_const_smul _ (ni.mul (hg.nice_bending _)), Pi.smul_apply,
    dm_mul ni (hg.nice_bending _), hg.d_gram_inv, dr]
  ext a b
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.neg_apply, Matrix.transpose_apply, rr, hg.ricci_fiber, Function.comp_apply]
  tensor_ring!

end Placed

/-! ### Base Ricci -/

def cases2 {motive : Fin 2 → Sort*} (zero : motive 0) (one : motive 1) (i) : motive i :=
  Fin.cases zero (Fin.cases one (fun i => i.elim0)) i

/-- Gauss curvature of the base (written using the curvature of the split metric). -/
def gauss (g : MetricField F) (x : Pt F) : F :=
  riemann (splitForm ∘ g) x (bas 0) (bas 1) (bas 0) (bas 1) / (base (g x)).det

/-- Base covariant derivative. -/
def cov (g : MetricField F) (w : Pt F → Two F) (x : Pt F) : BlockMat F :=
  Matrix.of fun i j => dv w x (bas i) j - ∑ k, gamma g x k i j * w x k

namespace Placed

variable (hg : Placed g x)
include hg

omit [Laws F F] in
theorem raise_curv (i j k l) :
    riemannUp (splitForm ∘ g) x (bas i) (bas j) (bas k) (bas l) =
      ∑ t, (base (g x))⁻¹ i t * riemann (splitForm ∘ g) x (bas t) (bas j) (bas k) (bas l) := by
  have low (t) : riemann (splitForm ∘ g) x (bas t) (bas j) (bas k) (bas l) =
      ∑ p, base (g x) t p * riemannUp (splitForm ∘ g) x (bas p) (bas j) (bas k) (bas l) := by
    change ∑ a, splitForm (g x) (bas t) a * riemannUp (splitForm ∘ g) x a _ _ _ = _
    rw [sum4]
    simp [splitForm, block, combine_fib, combine_bas]
  simp only [low]
  tensor_ring! [hg.base_contract, hg.base_symm.apply, hg.base_symm.inv.apply]

theorem base_curv (i j) :
    ∑ k, riemannUp (splitForm ∘ g) x (bas k) (bas i) (bas k) (bas j) =
      gauss g x * base (g x) i j := by
  have r := hg.split_metric.riemann_isCurv
  simp only [hg.raise_curv, gauss, inv2, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases i using cases2 <;> cases j using cases2 <;>
    tensor_ring! [r.skew_left, r.skew_right, hg.base_symm.apply]

private theorem d_rate (i j) :
    dv (rate g) x (bas i) j = ∑ a,
      dChrist (splitForm ∘ g) x (bas i) (fib a) (fib a) (bas j) := by
  have eq : (fun y => rate g y j) =ᶠ[hood x]
      fun y => ∑ a, christ (splitForm ∘ g) y (fib a) (fib a) (bas j) := by
    filter_upwards [hg.eventually] with y h
    simp only [h.pattern.ffb, h.rate_eq, Matrix.trace, Matrix.diag_apply,
      div_eq_mul_inv, Finset.sum_mul]
  rw [dv_apply, D_congr (hg.nice_rate j) eq,
    D_sum (fun a => hg.split_metric.nice_christ (fib a) (fib a) (bas j))]
  simp only [hg.split_metric.D_christ]

theorem ricci_base (i j) :
    ricci (splitForm ∘ g) x (bas j) (bas i) =
      gauss g x * base (g x) i j - cov g (rate g) x i j -
      (current g x i * current g x j).trace / 4 := by
  have p := hg.pattern
  rw [ricci_apply, sum4, hg.base_curv, hg.base_symm.apply i j]
  simp only [up_apply, hg.split_adapted.dChrist_zero, sum4,
    p.fff, p.ffb, p.fbf, p.fbb, p.bfb, p.bbb, cov, Matrix.of_apply, hg.d_rate,
    hg.rate_eq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  tensor_ring!

/-! ### Curvature two-form -/

omit [Laws F F] in
theorem angle_eq (j) :
    angle g x j = measureB (g x) / base (g x) 1 1 * gamma g x 0 j 1 := by
  rw [angle, lapse, ← hg.speed_sq]
  ring

private theorem angle_mul (j) :
    base (g x) 1 1 * angle g x j =
      measureB (g x) * christ (splitForm ∘ g) x (bas 0) (bas j) (bas 1) := by
  rw [hg.angle_eq, hg.pattern.bbb]
  tensor_ring [mul_inv_cancel₀ hg.ss.ne']

private theorem d_angle (i j) :
    base (g x) 1 1 * dv (angle g) x (bas i) j =
      measureB (g x) * (∑ k, gamma g x k k i) * gamma g x 0 j 1 +
      measureB (g x) * dChrist (splitForm ∘ g) x (bas i) (bas 0) (bas j) (bas 1) -
      diff (base ∘ g) x i 1 1 * angle g x j := by
  have eq : (fun y => (base ∘ g) y 1 1 * angle g y j) =ᶠ[hood x]
      fun y => (measureB ∘ g) y * christ (splitForm ∘ g) y (bas 0) (bas j) (bas 1) :=
    hg.eventually.mono fun _ h => h.angle_mul j
  have u := D_congr ((hg.nice_base 1 1).mul (hg.nice_angle j)) eq (bas i)
  rw [D_mul (hg.nice_base 1 1) (hg.nice_angle j),
    D_mul hg.nice_measure (hg.split_metric.nice_christ ..),
    hg.d_measure, hg.split_metric.D_christ, hg.pattern.bbb] at u
  exact eq_sub_of_add_eq' u

theorem angle_curl :
    curl (angle g) x = measureB (g x) * gauss g x := by
  apply mul_left_cancel₀ hg.ss.ne'
  change _ * (dv (angle g) x (bas 0) 1 - dv (angle g) x (bas 1) 0) = _
  rw [mul_sub, hg.d_angle, hg.d_angle, mul_left_comm (base (g x) 1 1),
    mul_comm _ (gauss g x), ← hg.base_curv]
  simp only [hg.compat, hg.angle_eq, up_apply, sum4, hg.pattern.bbb, hg.pattern.bbf,
    hg.pattern.fbb, Fin.sum_univ_two]
  tensor_ring! [hg.gamma_symm, mul_inv_cancel₀ hg.ss.ne']

end Placed

/-- The reduced vacuum equations. -/
structure Reduced (g : MetricField F) (x : Pt F) : Prop extends Placed g x where
  conservation : ∑ i, diff (fun y => flow g y i) x i = 0
  constraint (i j) :
    cov g (rate g) x i j =
      gauss g x * base (g x) i j - (current g x i * current g x j).trace / 4

theorem Placed.reduced [EE.Theory] (hg : Placed g x)
    (hc : ∀ᶠ y in hood x, Circular g y) (hr : ricci g x = 0) : Reduced g x := by
  have z : ricci (splitForm ∘ g) x = 0 := by
    rw [hg.split_ricci hc, hr, EE.pull, mul_zero, zero_mul]
  refine ⟨hg, ?_, ?_⟩
  · rw [hg.flow_div, z, show gram (0 : Ten F) = 0 from rfl, Matrix.transpose_zero, mul_zero,
      smul_zero]
  · intro i j
    have h := hg.ricci_base i j
    rw [z, Matrix.zero_apply, sub_right_comm] at h
    exact (sub_eq_zero.mp h.symm).symm

/-! ### Harmonicity of area -/

def btrace (m : Ten F) (T : BlockMat F) : F :=
  ((base m)⁻¹ * T).trace

def sharp (m : Ten F) (w : Two F) : Two F :=
  measureB m • ((base m)⁻¹ *ᵥ w)

namespace Placed

variable (hg : Placed g x) {w : Pt F → Two F}
include hg

section
omit [Algebra ℚ F]

theorem nice_sharp (hw : niceV w x) : niceV (fun y => sharp (g y) (w y)) x :=
  fun i => hg.nice_measure.mul ((hg.nice_base.inv hg.base_ne).mulVec hw i)

omit hg [LinearOrder F] [IsStrictOrderedRing F] [Spots F F] [City F] [Laws F F] in
private theorem star_zero (m : Ten F) (w : Two F) :
    rotate m w 0 = -sharp m w 1 :=
  mul_neg ..

theorem nice_rotate (hw : niceV w x) : niceV (fun y => rotate (g y) (w y)) x := by
  intro i
  cases i using cases2
  · simp only [star_zero]
    exact (hg.nice_sharp hw 1).neg
  · exact hg.nice_sharp hw 0

theorem curl_as_div (hw : niceV w x) :
    curl (fun y => rotate (g y) (w y)) x =
      ∑ i, dv (fun y => sharp (g y) (w y)) x (bas i) i := by
  unfold curl
  simp only [star_zero]
  rw [D_neg (hg.nice_sharp hw 1), sub_neg_eq_add, Fin.sum_univ_two]
  rfl

end

theorem curl_rotate (hw : niceV w x) :
    curl (fun y => rotate (g y) (w y)) x =
      measureB (g x) * btrace (g x) (cov g w x) := by
  rw [hg.curl_as_div hw]
  have n : niceM (fun y => (base (g y))⁻¹) x := hg.nice_base.inv hg.base_ne
  change ∑ i, dv (fun y => (measureB ∘ g) y • ((base (g y))⁻¹ *ᵥ w y)) x (bas i) i = _
  simp only [dv_smul hg.nice_measure (n.mulVec hw), hg.d_measure, dv_mulVec n hw]
  simp only [btrace, cov, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, hg.compat_inv, Function.comp_apply]
  tensor_ring! [hg.base_symm.inv.apply, hg.gamma_symm]

omit [Laws F F] [Algebra ℚ F] in
theorem dArea_apply (i) : dArea g x i = area (g x) * rate g x i :=
  hg.d_area i

omit [Algebra ℚ F] in
theorem sharp_area (i) :
    sharp (g x) (dArea g x) i = (2 : F)⁻¹ * (flow g x i).trace := by
  simp only [sharp, Pi.smul_apply, Matrix.mulVec, dotProduct, hg.dArea_apply, hg.rate_eq,
    flow, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.sum_apply]
  tensor_ring!

theorem curl_area :
    curl (fun y => rotate (g y) (dArea g y)) x =
      (2 : F)⁻¹ * (∑ i, diff (fun y => flow g y i) x i).trace := by
  rw [hg.curl_as_div hg.nice_dArea, Matrix.trace_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq : (fun y => sharp (g y) (dArea g y) i) =ᶠ[hood x]
      fun y => (2 : F)⁻¹ * ∑ a, flow g y i a a :=
    hg.eventually.mono fun _ h => h.sharp_area i
  rw [dv_apply, D_congr (hg.nice_sharp hg.nice_dArea i) eq,
    D_const_mul _ (nice_sum (fun a => hg.nice_flow i a a)),
    D_sum (fun a => hg.nice_flow i a a)]
  rfl

theorem cov_area (i j) :
    cov g (dArea g) x i j =
      area (g x) * (rate g x i * rate g x j + cov g (rate g) x i j) := by
  have eq : (fun y => dArea g y j) =ᶠ[hood x] fun y => (area ∘ g) y * rate g y j :=
    hg.eventually.mono fun _ h => h.dArea_apply j
  simp only [cov, Matrix.of_apply, dv_apply]
  rw [D_congr (hg.nice_dArea j) eq, D_mul hg.nice_area (hg.nice_rate j), hg.d_area]
  simp only [Function.comp_apply, hg.dArea_apply]
  tensor_ring!

theorem norm_deriv (i) :
    db (square g) x i = 2 * (cov g (dArea g) x *ᵥ gradArea g x) i := by
  have n : niceM (fun y => (base (g y))⁻¹) x := hg.nice_base.inv hg.base_ne
  change D (bas i) (fun y => dArea g y ⬝ᵥ ((base (g y))⁻¹ *ᵥ dArea g y)) x = _
  rw [D_dotProduct hg.nice_dArea (n.mulVec hg.nice_dArea), dv_mulVec n hg.nice_dArea]
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply, hg.compat_inv, cov, Matrix.of_apply,
    gradArea]
  tensor_ring! [hg.base_symm.inv.apply]

theorem curl_spin :
    curl (spin g) x = -measureB (g x) *
      (gauss g x + btrace (g x) (cov g (rate g) x) / 2) := by
  have v := hg.nice_rotate hg.nice_rate
  have dvv :
      dv (spin g) x = -dv (angle g) x -
        (2:F)⁻¹ • dv (fun y => rotate (g y) (rate g y)) x := by
    unfold spin
    have n : niceV (fun y => (2:F)⁻¹ • rotate (g y) (rate g y)) x :=
      fun i => (nice_const _).mul (v i)
    rw [dv_sub hg.nice_angle.neg n, dv_neg hg.nice_angle, dv_const_smul _ v]
  calc
    _ = -curl (angle g) x - curl (fun y => rotate (g y) (rate g y)) x / 2 := by
      change dv (spin g) x 2 1 - dv (spin g) x 3 0 = _
      simp only [dvv, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
      simp only [dv_apply, curl]
      tensor_ring!
    _ = _ := by
      rw [hg.angle_curl, hg.curl_rotate hg.nice_rate]
      ring

/-! ### Removing the area factor -/

omit [Algebra ℚ F]

theorem nice_shape : niceM (shape ∘ g) x :=
  hg.nice_gram.smul (hg.nice_area.inv hg.area_pos.ne')

omit [Laws F F] in
theorem shape_det : (shape (g x)).det ≠ 0 := by
  rw [shape, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hg.area_pos.ne')) hg.gram_ne

theorem nice_sCurrent (i) : niceM (fun y => shapeCurrent g y i) x :=
  (hg.nice_shape.inv hg.shape_det).mul (nice_dm hg.nice_shape (bas i))

omit [Laws F F] in
theorem diff_shape (i) :
    diff (shape ∘ g) x i = shape (g x) * shapeCurrent g x i := by
  rw [shapeCurrent, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hg.shape_det.isUnit,
    Matrix.one_mul]

theorem shapeCurrent_eq (i) :
    shapeCurrent g x i = current g x i - rate g x i • (1 : BlockMat F) := by
  have d : diff (shape ∘ g) x i =
      shape (g x) * (current g x i - rate g x i • (1 : BlockMat F)) := by
    have h := hg.area_pos.ne'
    change dm (fun y => ((area ∘ g) y)⁻¹ • (gram ∘ g) y) x (bas i) = _
    rw [dm_smul (hg.nice_area.inv h) hg.nice_gram, D_inv hg.nice_area h, hg.d_area, shape,
      mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, current, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hg.gram_ne.isUnit, Matrix.one_mul]
    simp only [Function.comp_apply, smul_smul]
    rw [sub_eq_neg_add, ← neg_smul,
      show -(area (g x) * rate g x i) / area (g x) ^ 2 =
        -(rate g x i * (area (g x))⁻¹) by field_simp]
    rfl
  rw [shapeCurrent, d, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hg.shape_det.isUnit,
    Matrix.one_mul]

theorem stress_eq (i j) :
    shapeStress g x i j =
      (current g x i * current g x j).trace - 2 * rate g x i * rate g x j := by
  simp only [shapeStress, Matrix.of_apply, hg.shapeCurrent_eq, mul_sub, sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, hg.rate_eq]
  tensor_ring!

end Placed

def boost (g : MetricField F) (x : Pt F) : BlockMat F :=
  Matrix.of fun i j => rate g x i * rate g x j + cov g (rate g) x i j

def rateSq (g : MetricField F) (x : Pt F) : F :=
  rate g x ⬝ᵥ ((base (g x))⁻¹ *ᵥ rate g x)

namespace Reduced

variable (hg : Reduced g x)
include hg

theorem harmonic : curl (fun y => rotate (g y) (dArea g y)) x = 0 := by
  rw [hg.toPlaced.curl_area, hg.conservation, Matrix.trace_zero, mul_zero]

theorem boost_eq (i j) :
    boost g x i j = gauss g x * base (g x) i j +
      rate g x i * rate g x j / 2 - shapeStress g x i j / 4 := by
  rw [boost, Matrix.of_apply, hg.constraint, hg.toPlaced.stress_eq]
  ring

theorem boost_trace : btrace (g x) (boost g x) = 0 := by
  have h : cov g (dArea g) x = area (g x) • boost g x :=
    Matrix.ext (fun i j => hg.toPlaced.cov_area i j)
  have e := hg.harmonic
  rw [hg.toPlaced.curl_rotate hg.toPlaced.nice_dArea, h, btrace, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, mul_eq_zero, mul_eq_zero] at e
  exact (e.resolve_left hg.toPlaced.measure_pos.ne').resolve_left hg.toPlaced.area_pos.ne'

theorem gauss_eq :
    gauss g x = btrace (g x) (shapeStress g x) / 8 - rateSq g x / 4 := by
  calc
    _ = btrace (g x) (shapeStress g x) / 8 - rateSq g x / 4 +
        btrace (g x) (boost g x) / 2 := by
      simp only [btrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hg.boost_eq,
        rateSq, Matrix.mulVec, dotProduct]
      tensor_ring! [hg.toPlaced.base_contract]
    _ = _ := by rw [hg.boost_trace, zero_div, add_zero]

theorem spin_eq :
    curl (spin g) x = -measureB (g x) * btrace (g x) (pressure g x) := by
  rw [hg.toPlaced.curl_spin]
  congr 1
  calc
    _ = btrace (g x) (pressure g x) + btrace (g x) (boost g x) := by
      simp only [btrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, boost,
        pressure, Matrix.of_apply, hg.constraint]
      tensor_ring! [hg.toPlaced.base_contract]
    _ = _ := by rw [hg.boost_trace, add_zero]

theorem hess (i j) :
    cov g (dArea g) x i j = area (g x) * (gauss g x * base (g x) i j +
      rate g x i * rate g x j / 2 - shapeStress g x i j / 4) :=
  (hg.toPlaced.cov_area i j).trans (congrArg (area (g x) * ·) (hg.boost_eq i j))

theorem dSquare (i) :
    db (square g) x i = rate g x i * square g x / 2 -
      area (g x) / 2 * (shapeStress g x *ᵥ gradArea g x) i +
      area (g x) / 4 * dArea g x i * btrace (g x) (shapeStress g x) := by
  rw [hg.toPlaced.norm_deriv]
  simp only [square, gradArea, Matrix.mulVec, dotProduct, hg.hess, hg.gauss_eq,
    rateSq, hg.toPlaced.dArea_apply]
  tensor_ring! [hg.toPlaced.base_contract]

end Reduced

/-! ### Weyl coordinates -/

structure InWeyl (g : MetricField F) (x : Pt F) : Prop extends Placed g x where
  around : ∀ᶠ y in hood x, WeylCoords (g y) y

namespace InWeyl

variable (hg : InWeyl g x)
include hg

section Value
omit [Algebra ℚ F] [Laws F F]

theorem coords : WeylCoords (g x) x :=
  hood_self (p := fun y => WeylCoords (g y) y) hg.around

theorem measure_eq : measureB (g x) = base (g x) 0 0 := by
  have p := hg.ss
  rw [hg.coords.2] at p
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at p
  rw [← sq_eq_sq₀ hg.toPlaced.measure_pos.le p.le, measureB, rt_sq,
    abs_of_pos hg.base_pos]
  conv_lhs => rw [hg.coords.2]
  simp

theorem base_eq : base (g x) = measureB (g x) • (1 : BlockMat F) := by
  rw [hg.measure_eq]
  exact hg.coords.2

theorem inv_eq : (base (g x))⁻¹ = (measureB (g x))⁻¹ • (1 : BlockMat F) := by
  apply Matrix.inv_eq_right_inv
  rw [hg.base_eq, Matrix.smul_mul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ hg.toPlaced.measure_pos.ne', one_smul]

theorem flow_eq (i) : flow g x i = area (g x) • current g x i := by
  ext a b
  simp only [flow, Matrix.smul_apply, Matrix.sum_apply, hg.inv_eq, Matrix.one_apply]
  tensor_ring! [mul_inv_cancel₀ hg.toPlaced.measure_pos.ne']

end Value

omit [Algebra ℚ F] in
theorem eventually : ∀ᶠ y in hood x, InWeyl g y :=
  (hg.toPlaced.eventually.and (hood_hood hg.around)).mono fun _ h => ⟨h.1, h.2⟩

omit [Algebra ℚ F] in
theorem area_diff (i) : dArea g x i = if i = 0 then 1 else 0 := by
  have eq : area ∘ g =ᶠ[hood x] fun y => y (bas 0) := hg.around.mono fun _ h => h.1
  rw [dArea, db, D_congr hg.toPlaced.nice_area eq, D_proj]
  simp only [bas_inj.eq_iff]

theorem hess_zero_head (i) :
    cov g (dArea g) x 0 i = -gamma g x 0 i 0 := by
  have eq : (fun y => dArea g y i) =ᶠ[hood x] fun _ => if i = 0 then 1 else 0 :=
    hg.eventually.mono fun _ h => h.area_diff i
  rw [cov, Matrix.of_apply, dv_apply, D_congr (hg.toPlaced.nice_dArea i) eq, D_const]
  simp [hg.area_diff, hg.toPlaced.gamma_symm 0 0 i]

theorem d_conformal (i) :
    D (bas i) (fun y => base (g y) 0 0) x / (2 * base (g x) 0 0) =
      -cov g (dArea g) x 0 i := by
  change diff (base ∘ g) x i 0 0 / _ = _
  rw [hg.toPlaced.compat, hg.hess_zero_head, ← hg.measure_eq, hg.base_eq,
    div_eq_iff (mul_ne_zero (by norm_num) hg.toPlaced.measure_pos.ne')]
  simp only [Matrix.smul_apply, Matrix.one_apply]
  tensor_ring!

theorem conformal₂ (hr : Reduced g x) :
    D 2 (fun y => base (g y) 0 0) x / (2 * base (g x) 0 0) =
      -1 / (4 * x 2) + x 2 / 8 * (shapeStress g x 0 0 - shapeStress g x 1 1) := by
  refine (hg.d_conformal 0).trans ?_
  rw [hr.hess, hr.gauss_eq, rateSq, rate, btrace, hg.inv_eq, hg.base_eq,
    ← hg.coords.1, div_mul_eq_div_div]
  simp [Matrix.trace_fin_two, Matrix.mulVec, dotProduct, hg.area_diff]
  tensor_ring! [mul_inv_cancel₀ hg.toPlaced.measure_pos.ne',
    mul_inv_cancel₀ hg.toPlaced.area_pos.ne']

theorem conformal₃ (hr : Reduced g x) :
    D 3 (fun y => base (g y) 0 0) x / (2 * base (g x) 0 0) =
      x 2 / 4 * shapeStress g x 0 1 := by
  refine (hg.d_conformal 1).trans ?_
  rw [hr.hess, hg.base_eq, rate, ← hg.coords.1]
  simp [hg.area_diff]
  ring

omit [Algebra ℚ F] in
theorem sc_eq (i) :
    flow g x i - (if i = 0 then 1 else 0) = area (g x) • shapeCurrent g x i := by
  rw [hg.flow_eq, hg.toPlaced.shapeCurrent_eq, smul_sub, smul_smul,
    ← hg.toPlaced.dArea_apply, hg.area_diff]
  split <;> simp

private theorem sc_div (i) :
    (if i = 0 then diff (shape ∘ g) x i else 0) +
      area (g x) • diff (fun y => diff (shape ∘ g) y i) x i =
    area (g x) • (diff (shape ∘ g) x i * shapeCurrent g x i) +
      shape (g x) * diff (fun y => flow g y i) x i := by
  let k : BlockMat F := if i = 0 then 1 else 0
  have eq : (fun y => (area ∘ g) y • diff (shape ∘ g) y i) =ᶠ[hood x]
      fun y => (shape ∘ g) y * (flow g y i - k) := by
    filter_upwards [hg.eventually] with y h
    unfold k
    rw [h.sc_eq, Matrix.mul_smul, h.toPlaced.diff_shape]
    rfl
  have hs := hg.toPlaced.nice_shape
  have hd : niceM (fun y => diff (shape ∘ g) y i) x := nice_dm hs (bas i)
  have hf := hg.toPlaced.nice_flow i
  have e := congrFun (dm_congr (hd.smul hg.toPlaced.nice_area) eq) (bas i)
  rw [dm_smul hg.toPlaced.nice_area hd, dm_mul hs (hf.sub (niceM.const k)),
    dm_sub hf (niceM.const k), dm_const, sub_zero] at e
  have a : D (bas i) (area ∘ g) x = if i = 0 then 1 else 0 := hg.area_diff i
  unfold k at e
  rw [hg.sc_eq, Matrix.mul_smul, a, ite_smul, one_smul, zero_smul] at e
  exact e

theorem equation (hr : Reduced g x) : WeylEquation g x := by
  refine ⟨?_, hg.conformal₂ hr, hg.conformal₃ hr⟩
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hg.sc_div i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _),
    ← Matrix.mul_sum, hr.conservation, mul_zero, add_zero,
    ← Finset.smul_sum, ← Finset.smul_sum, add_comm] at h
  apply (smul_right_inj hg.toPlaced.area_pos.ne').mp
  rw [smul_add, ← hg.coords.1, smul_smul, mul_inv_cancel₀ hg.toPlaced.area_pos.ne', one_smul]
  exact h

end InWeyl

theorem Reduced.facts (hg : Reduced g x) : VacuumFacts g x where
  harmonic := hg.harmonic
  dSquare := hg.dSquare
  weyl hw := InWeyl.equation ⟨hg.toPlaced, hw⟩ hg
  spin_eq := hg.spin_eq

theorem laws [EE.Theory] : LawsFor F where
  placed hg := {
    twist_iff := hg.twist_iff
    rate_eq := hg.rate_eq
    tangent_eq := hg.tangent_eq
    vacuum hc hr := (hg.reduced hc hr).facts
  }
  conserved hg := twist_conserved hg
  covariant := twist_covariant

end Orbit

theorem orbitTheory [EE.Theory] : OrbitTheory where
  laws _ := Orbit.laws

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.orbitTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

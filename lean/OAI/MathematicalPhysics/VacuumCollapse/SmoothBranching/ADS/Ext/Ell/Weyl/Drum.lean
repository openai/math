module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Orbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cylindrical coordinates for toric metrics

Over either field. `Drum` namespace.

* `slice g`: meridian values with axes **reordered** as (time, angle, p, z);
  this is in a smooth frame and extends right through p=0.
* `column` forms the metric in cylindrical coordinates (out of a metric
  given over the meridian); degenerates at p=0.
* `charged` is the pair of twists in Cartesian coordinates. We prove
  conservation by passing to the cylindrical chart and using the
  conservation law in adapted coordinates. This is particularly useful
  since this version vanishes trivially on axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Drum

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Orbit EE.Spot Filter Cal
open scoped Matrix

class Trig (F : Type) where
  C : F → F
  S : F → F

export Trig (C S)

variable {F : Type} [Field F]

section

/-- Include the meridian into Cartesian space-time. -/
def edge (x : Two F) : Pt F := vec4 0 (x 0) 0 (x 1)

/-- Projection from cylindrical coordinates. -/
def project (y : Pt F) : Two F := y ∘ bas

def angular (p : F) : BlockMat F :=
  Matrix.diagonal ![1, p]

end

section Pull

variable {ι : Type} [Fintype ι]
variable (A B T : Matrix ι ι F)

lemma pull_mul : EE.pull (A * B) T = EE.pull B (EE.pull A T) := by
  simp only [EE.pull, Matrix.transpose_mul, Matrix.mul_assoc]

lemma pull_one [DecidableEq ι] : EE.pull 1 T = T := by simp [EE.pull]

lemma pull_symm {M : Matrix ι ι F} (h : M.IsSymm) : (EE.pull A M).IsSymm := by
  rw [Matrix.IsSymm, EE.pull, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, h.eq, Matrix.mul_assoc]

lemma pull_det' [DecidableEq ι] : (EE.pull A T).det = A.det^2 * T.det := by
  rw [EE.pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

lemma pull_inv [DecidableEq ι] (hd : A.det ≠ 0) :
    EE.pull A⁻¹ (EE.pull A T) = T := by
  rw [← pull_mul, Matrix.mul_nonsing_inv _ hd.isUnit, pull_one]

end Pull

/-! ### Block algebra -/

def double (A B : BlockMat F) := block A 0 0 B

section Block

variable (A B A' B' : BlockMat F) (T : Ten F)

lemma double_mul : double A B * double A' B' = double (A*A') (B*B') := by
  simp [double, block_mul]

lemma double_one : double 1 1 = (1 : Ten F) := block_one

lemma double_transpose : (double A B)ᵀ = double Aᵀ Bᵀ := by simp [double, transpose_block]

lemma block_det : (block A B 0 A').det = A.det * A'.det := by
  rw [← Matrix.det_submatrix_equiv_self
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (block A B 0 A'),
    ← Matrix.det_fromBlocks_zero₂₁ A B A']
  congr 1
  ext i j
  cases i <;> cases j <;> rename_i i j
  · exact congrArg (fun m => m i j) (block_ff _ _ _ _)
  · exact congrArg (fun m => m i j) (block_fb _ _ _ _)
  · exact congrArg (fun m => m i j) (block_bf _ _ _ _)
  · exact congrArg (fun m => m i j) (block_bb _ _ _ _)

lemma double_det : (double A B).det = A.det * B.det := block_det ..

lemma double_pull : EE.pull (double A B) (double A' B') =
    double (EE.pull A A') (EE.pull B B') := by
  rw [EE.pull, double_transpose, double_mul, double_mul]; rfl

lemma double_gram : gram (EE.pull (double A B) T) = EE.pull A (gram T) := by
  simp [gram, EE.pull, split_mul, double, transpose_block, block_ff, block_bf, block_fb]

lemma double_mixed :
    mixed (EE.pull (double A B) T) = Aᵀ * mixed T * B := by
  simp [mixed, EE.pull, split_mul, double, transpose_block, block_ff, block_fb, block_bb]

lemma double_slide (ha : A.det ≠ 0) :
    slide (EE.pull (double A B) T) = A⁻¹ * slide T * B := by
  have ht : (Aᵀ).det ≠ 0 := by simpa using ha
  rw [slide, double_gram, double_mixed, EE.pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev, slide]
  simp only [mul_assoc]
  rw [← mul_assoc _ Aᵀ, Matrix.nonsing_inv_mul _ ht.isUnit, one_mul]

lemma double_base (ha : A.det ≠ 0) :
    base (EE.pull (double A B) T) = EE.pull B (base T) := by
  have e : (EE.pull (double A B) T).submatrix bas bas = EE.pull B (T.submatrix bas bas) := by
    simp [EE.pull, split_mul, double, transpose_block, block_bf, block_fb, block_bb]
  rw [base, e, double_mixed, double_slide _ _ _ ha, base, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, EE.pull, EE.pull, mul_sub, sub_mul]
  simp only [mul_assoc]
  rw [← mul_assoc A, Matrix.mul_nonsing_inv _ ha.isUnit, one_mul]

lemma double_split (ha : A.det ≠ 0) :
    splitForm (EE.pull (double A B) T) = EE.pull (double A B) (splitForm T) := by
  simp only [splitForm, double_gram, double_base _ _ _ ha]
  exact (double_pull ..).symm

lemma det_blocks (hs : T.IsSymm) (hd : (gram T).det ≠ 0) :
    T.det = (gram T).det * (base T).det := by
  have e : (frame T).det = 1 := by simp [frame, shear, block_det]
  rw [← block_det _ 0, ← splitForm, ← frame_pull hs hd, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, e, one_mul, mul_one]

end Block

def notch (p : F) := double (angular p) 1

lemma angular_det (p : F) : (angular p).det = p := by
  rw [angular, Matrix.det_diagonal, Fin.prod_univ_two]
  exact one_mul p

lemma angular_mul (p q : F) : angular p * angular q = angular (p*q) := by
  rw [angular, angular, Matrix.diagonal_mul_diagonal, angular]
  congr 1; ext i; fin_cases i
  · exact one_mul _
  · rfl

lemma notch_det (p : F) : (notch p).det = p := by simp [notch, double_det, angular_det]

lemma notch_base {p : F} (hp : p ≠ 0) (T : Ten F) :
    base (EE.pull (notch p) T) = base T := by
  rw [notch, double_base _ _ _ ((angular_det _).trans_ne hp), pull_one]

def switch : Fin 4 → Fin 4 := vec4 0 2 1 3

def swap : Ten F := (1 : Ten F).submatrix switch id

lemma switch_sq (i) : switch (switch i) = i := by fin_cases i <;> rfl

lemma swap_mul (T : Ten F) (i) : ((swap : Ten F) * T) i = T (switch i) := by
  ext j
  simp [swap, Matrix.mul_apply, Matrix.one_apply]

lemma swap_transpose : (swap : Ten F)ᵀ = swap := by
  ext i j
  simp only [Matrix.transpose_apply, swap, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
  simp only [show switch j = i ↔ switch i = j from ⟨by rintro rfl; exact switch_sq _,
    by rintro rfl; exact switch_sq _⟩]

lemma swap_sq : swap * swap = (1 : Ten F) := by
  ext i j; rw [swap_mul]; change (1 : Ten F) (switch (switch i)) j = _; rw [switch_sq]

lemma pull_swap (T : Ten F) (i j) : EE.pull swap T i j = T (switch i) (switch j) := by
  rw [EE.pull, swap_transpose, mul_assoc, swap_mul,
    ← Matrix.transpose_apply (T * swap : Ten F), Matrix.transpose_mul, swap_transpose, swap_mul]
  rfl

/-- Meridional data. -/
def slice (g : MetricField F) (x : Two F) : Ten F := EE.pull swap (g (edge x))

/-- Cylindrical column. -/
def column (m : Two F → Ten F) (y : Pt F) := EE.pull (notch (y 2)) (m (project y))

def body (g : MetricField F) := column (slice g)

/-- Cartesian Killing pair. -/
def dyad : DuoField F :=
  fun i x => bif i.val == 0 then vec4 1 0 0 0 else vec4 0 (-x 2) (x 1) 0

section Cyl

variable [Trig F]

def R (t : F) (x : Pt F) : Pt F :=
  vec4 (x 0) (C t * x 1 - S t * x 2) (S t * x 1 + C t * x 2) (x 3)

def rot (t : F) : Ten F :=
  rows4
    (vec4 1 0 0 0)
    (vec4 0 (C t) (-S t) 0)
    (vec4 0 (S t) (C t) 0)
    (vec4 0 0 0 1)

/-- Pointwise toric symmetry (joint continuity not assumed). -/
structure Torus (g : MetricField F) (x : Pt F) : Prop where
  time (s) : g (vec4 s (x 1) (x 2) (x 3)) = g x
  axial (t) : g (R t x) = rot t * g x * (rot t)ᵀ

def cyl (y : Pt F) : Pt F :=
  vec4 (y 0) (C (y 1) * y 2) (S (y 1) * y 2) (y 3)

omit [Trig F] in
def dock (x : Two F) : Pt F := vec4 0 0 (x 0) (x 1)

omit [Trig F] in
lemma dock_project (x : Two F) : project (dock x) = x := by ext i; fin_cases i <;> rfl

lemma rot_vec (t : F) (x) : rot t *ᵥ x = R t x := by
  apply ext4 <;> simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, R, sub_eq_add_neg]

end Cyl

class Harmonic (F : Type) [Field F] [Trig F] : Prop where
  S_zero : S (0 : F) = 0
  C_zero : C (0 : F) = 1
  S_add (t s : F) : S (t+s) = S t * C s + C t * S s
  C_add (t s : F) : C (t+s) = C t * C s - S t * S s
  S_neg (t : F) : S (-t) = -S t
  C_neg (t : F) : C (-t) = C t
  half : ∃ t : F, C t = -1 ∧ S t = 0
  polar (a b : F) : ∃ t p, C t * p = a ∧ S t * p = b

section Angles

variable [Trig F] [Harmonic F]

lemma cyl_dock (x : Two F) : cyl (dock x) = edge x := by
  simp [cyl, dock, edge, Harmonic.S_zero, Harmonic.C_zero]

lemma cyl_rot (t s φ p z : F) :
    cyl (vec4 s (t+φ) p z) = R t (cyl (vec4 s φ p z)) := by
  simp only [cyl, R, vec4_0, vec4_1, vec4_2, vec4_3, Harmonic.C_add, Harmonic.S_add]
  congr 1 <;> ring

lemma cyl_surj (x : Pt F) : ∃ y, cyl y = x := by
  obtain ⟨t,p,ha,hb⟩ := Harmonic.polar (x 1) (x 2)
  exact ⟨vec4 (x 0) t p (x 3), ext4 rfl ha hb rfl⟩

lemma rot_zero : rot (0 : F) = 1 := by
  apply Matrix.ext_of_mulVec_single; intro
  rw [rot_vec, Matrix.one_mulVec, R, Harmonic.C_zero, Harmonic.S_zero]
  rw [one_mul, one_mul, zero_mul, zero_mul, sub_zero, zero_add, vec4_eta]

lemma rot_add (t s : F) : rot (t+s) = rot t * rot s := by
  apply Matrix.ext_of_mulVec_single; intro
  rw [← Matrix.mulVec_mulVec, rot_vec, rot_vec, rot_vec]
  simp only [R, vec4_0, vec4_1, vec4_2, vec4_3, Harmonic.C_add, Harmonic.S_add]
  congr 1 <;> ring

lemma rot_neg (t : F) : rot (-t) = (rot t)ᵀ := by
  rw [rot, Harmonic.C_neg, Harmonic.S_neg, neg_neg]
  apply ext4 <;> apply ext4 <;> rfl

lemma rot_orth (t : F) : (rot t)ᵀ * rot t = 1 := by
  rw [← rot_neg, ← rot_add, neg_add_cancel, rot_zero]

lemma Torus.pull {g : MetricField F} {x} (h : Torus g x) (t : F) :
    EE.pull (rot t) (g (R t x)) = g x := by
  have : g (R t x) = EE.pull (rot t)ᵀ (g x) := by
    rw [h.axial, EE.pull, Matrix.transpose_transpose]
  rw [this, ← pull_mul, rot_orth, pull_one]

end Angles

class Winding (F : Type) [Field F] [Trig F] [Spots F F] : Prop where
  nice_S (t : F) : niceAt S t
  nice_C (t : F) : niceAt C t
  dot_S (t : F) : dot S t = C t
  dot_C (t : F) : dot C t = -S t

-- Columns of the unit frame scaling

lemma notch_diag (p : F) :
    notch p = Matrix.diagonal (vec4 1 p 1 1) := by
  apply ext4 <;> apply ext4 <;> rfl

lemma col_notch (T : Ten F) (p) (i j) :
    (T * notch p) i j = T i j * vec4 1 p 1 1 j := by
  rw [notch_diag, Matrix.mul_diagonal]

lemma col_swap (T : Ten F) (i j) : (T * swap : Ten F) i j = T i (switch j) := by
  rw [← Matrix.transpose_apply (T * swap : Ten F), Matrix.transpose_mul, swap_transpose,
    swap_mul]
  rfl

variable [Streets F] [Spots F F] [LinearOrder F] [IsStrictOrderedRing F]
  [Laws F F] [City F]

omit [Field F] [Streets F] [LinearOrder F] [IsStrictOrderedRing F] [Laws F F] [City F] in
lemma nice_four {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {a b c d : (ι → F) → F}
    (ha : nice a x) (hb : nice b x) (hc : nice c x) (hd : nice d x) :
    niceV (fun y => vec4 (a y) (b y) (c y) (d y)) x := by
  intro i; fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

lemma nice_dyad (i) (x : Pt F) : niceV (dyad i) x := by
  fin_cases i
  · exact niceV.const _
  · exact nice_four (nice_const _) (nice_proj 2).neg (nice_proj 1) (nice_const _)

lemma nice_edge (x : Two F) : niceV edge x :=
  nice_four (nice_const _) (nice_proj 0) (nice_const _) (nice_proj 1)

section Jacobian

variable [Trig F] [Winding F]

lemma nice_cyl (y : Pt F) : niceV cyl y :=
  nice_four (nice_proj 0)
    (((Winding.nice_C _).comp_spatial (nice_proj 1)).mul (nice_proj 2))
    (((Winding.nice_S _).comp_spatial (nice_proj 1)).mul (nice_proj 2)) (nice_proj 3)

lemma cyl_jac (y : Pt F) :
    Jac cyl y = rot (y 1) * swap * notch (y 2) := by
  have aux {f : F → F} (hf : niceAt f (y 1)) (j) :
      D j (fun v : Pt F => f (v 1) * v 2) y =
        (if j = 1 then dot f (y 1) * y 2 else 0) +
          (if j = 2 then f (y 1) else 0) := by
    rw [D_mul (hf.comp_spatial (nice_proj 1)) (nice_proj 2),
      D_comp_scalar hf (nice_proj 1), D_proj, D_proj]
    simp [ite_mul, mul_ite]
  apply ext4 <;> funext j <;> rw [col_notch, col_swap, Jac, Matrix.of_apply]
  all_goals
    simp only [cyl, vec4_0, vec4_1, vec4_2, vec4_3, D_proj,
      aux (Winding.nice_S _), aux (Winding.nice_C _), Winding.dot_S, Winding.dot_C]
    fin_cases j <;> simp [rot, switch]

lemma cyl_push (y : Pt F) (i) :
    Jac cyl y *ᵥ generators i y = dyad i (cyl y) := by
  ext j
  rw [cyl_jac, generators, Matrix.mulVec_single_one, Matrix.col_apply, col_notch, col_swap]
  fin_cases i
  · change rot (y 1) j 0 * 1 = _
    rw [mul_one]
    fin_cases j <;> rfl
  · change rot (y 1) j 2 * y 2 =
      vec4 0 (-(S (y 1) * y 2)) (C (y 1) * y 2) 0 j
    fin_cases j <;> simp [rot]

lemma cyl_chart [Harmonic F] {y : Pt F} (hy : y 2 ≠ 0) : IsChartAt cyl y := by
  refine ⟨nice_cyl y, ?_⟩
  rw [cyl_jac, Matrix.det_mul, Matrix.det_mul, notch_det]
  have nr := congrArg Matrix.det (rot_orth (y 1))
  have ns := congrArg Matrix.det (swap_sq (F := F))
  rw [Matrix.det_mul, Matrix.det_one] at nr ns
  exact mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul (nr.trans_ne one_ne_zero))
    (right_ne_zero_of_mul (ns.trans_ne one_ne_zero))) hy

variable {g : MetricField F} {y : Pt F}

lemma cyl_time (h : Torus g (cyl y)) (t : F) :
    pull cyl g (vec4 t (y 1) (y 2) (y 3)) = pull cyl g y := by
  rw [pull, pull, jac_self, jac_self, cyl_jac, cyl_jac]
  exact congrArg (EE.pull _) (h.time t)

variable [Harmonic F]

lemma cyl_angle (h : Torus g (cyl y)) (φ : F) :
    pull cyl g (vec4 (y 0) φ (y 2) (y 3)) = pull cyl g y := by
  rw [pull, pull, jac_self, jac_self, cyl_jac, cyl_jac, vec4_1, vec4_2]
  rw [← sub_add_cancel φ (y 1), rot_add, cyl_rot, vec4_eta]
  rw [mul_assoc (rot _), mul_assoc (rot _), pull_mul, h.pull]

lemma cyl_meridian (g : MetricField F) (x : Two F) :
    pull cyl g (dock x) = EE.pull (notch (x 0)) (slice g x) := by
  rw [pull, jac_self, cyl_jac, cyl_dock, dock, vec4_1, vec4_2, rot_zero, one_mul, pull_mul, slice]

lemma cyl_body (h : Torus g (cyl y)) (h' : Torus g (edge (project y))) :
    pull cyl g y = body g y := by
  rw [← cyl_time h 0, body, column]
  rw [← cyl_dock] at h'
  exact (cyl_angle h' (y 1)).trans (cyl_meridian _ _)

end Jacobian

section Continuation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → F}

lemma axis_line (hf : nice f x) (k : ι) (h : ∀ t, f (Function.update x k t) = f x) :
    D k f x = 0 := by
  let l := Function.update x k
  have e : l (x k) = x := Function.update_eq_self _ _
  have hl (j : ι) : niceAt (fun t => l t j) (x k) ∧
      dot (fun t => l t j) (x k) = if j = k then 1 else 0 := by
    by_cases hj : j = k
    · subst j
      simp only [l, Function.update_self, ite_true]
      exact ⟨.id, dot_id⟩
    · simp only [l, Function.update_of_ne hj, ite_eq_right hj]
      exact ⟨.const _, dot_const _⟩
  have w := dot_compV (g := l) (t := x k) (f := f) (by rwa [e]) (fun j => (hl j).1)
  rw [show (fun s => f (l s)) = fun _ => f x from funext h, dot_const, e] at w
  simpa only [fun j => (hl j).2, smul_eq_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using w.symm

lemma off_frequently (k : ι) : ∃ᶠ y in hood x, y k ≠ 0 := by
  by_contra! he
  have h := D_congr (nice_proj k) (g := fun _ => 0) he k
  rw [D_proj, ite_eq_left rfl, D_const] at h
  exact one_ne_zero h

lemma zero_through (hf : nice f x) (k : ι)
    (h : ∀ᶠ y in hood x, y k ≠ 0 → f y = 0) :
    f x = 0 := by
  by_contra hn
  exact off_frequently (x := x) k ((hf.eventually_ne hn).mp (h.mono fun _ hy => mt hy))

end Continuation

/-- Vacuum at a point (Ricci-flat, metric in the local calculus). -/
structure Quiet [Algebra ℚ F] (g : MetricField F) (x : Pt F) : Prop
    extends IsMetricAt g x where
  vac : ricci g x = 0

variable {g h : MetricField F} {x y : Pt F}

section

variable [Algebra ℚ F]

lemma Quiet.congr (hg : Quiet g x) (he : g =ᶠ[hood x] h) : Quiet h x := by
  refine ⟨hg.toIsMetricAt.congr he, ?_⟩
  rw [ricci, ← dm_congr hg.nice he, ← ddm_congr hg.nice he, ← hood_self he]
  exact hg.vac

lemma Quiet.pull [EE.Theory] {f : Pt F → Pt F} (hg : Quiet g (f x)) (hf : IsChartAt f x) :
    Quiet (pull f g) x := by
  refine ⟨hg.toIsMetricAt.pull hf, ?_⟩
  rw [hf.ricci_pull hg.toIsMetricAt, EE.Spot.pull, hg.vac, EE.pull, mul_zero, zero_mul]

lemma Quiet.image [EE.Theory] {f : Pt F → Pt F} (h : Quiet (EE.Spot.pull f g) x)
    (hg : IsMetricAt g (f x)) (hf : IsChartAt f x) : Quiet g (f x) := by
  refine ⟨hg, ?_⟩
  have hv := h.vac
  rw [hf.ricci_pull hg, EE.Spot.pull, jac_self] at hv
  rw [← pull_inv (Jac f x) (ricci g (f x)) hf.det_ne, hv, EE.pull, mul_zero, zero_mul]

end

/-- Charge pair in Cartesian coordinates. -/
def charged (g : MetricField F) := twist g dyad

lemma nice_twist {X : DuoField F} (hg : IsMetricAt g x) (hn : ∀ i, niceV (X i) x) :
    niceV (twist g X) x := by
  intro a
  have hi := hg.nice.inv hg.det_ne
  refine hg.nice_vol.mul (nice_sum fun i => nice_sum fun j =>
    Laws.mul ?_ (((hi.mul (hg.nice.mulVec (hn a)).jac.transpose).mul hi) i j))
  unfold detRows
  apply niceM.det
  intro k l; fin_cases k
  · exact hn 0 l
  · exact hn 1 l
  · exact nice_const _
  · exact nice_const _

lemma nice_charged (hg : IsMetricAt g x) : niceV (charged g) x :=
  nice_twist hg fun _ => nice_dyad _ _

omit [LinearOrder F] [IsStrictOrderedRing F] [Laws F F] [City F] in
lemma axis_charged (g : MetricField F) (h₁ : x 1 = 0) (h₂ : x 2 = 0) :
    charged g x = 0 := by
  have he : dyad 1 x = 0 := by
    change vec4 _ _ _ _ = _
    rw [h₁, h₂, neg_zero]
    exact ext4 rfl rfl rfl rfl
  ext a; unfold charged twist; rw [Pi.zero_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    mul_eq_zero_of_left ?_ _)
  exact Matrix.det_eq_zero_of_row_eq_zero 1 (fun k => congrFun he k)

variable [Trig F] [Harmonic F] [Winding F]

lemma cyl_match (hy : y 2 ≠ 0) (hg : IsMetricAt g (cyl y))
    (he : pull cyl g =ᶠ[hood y] h) :
    Match h generators g dyad cyl 1 1 y where
  here := (hg.pull (cyl_chart hy)).congr he
  there := hg
  hereX i := niceV.const _
  thereY i := nice_dyad _ _
  nice := nice_cyl _
  det := (cyl_chart hy).det_ne
  r_ne := one_ne_zero
  B_det := by simp
  fits := by
    filter_upwards [he] with z hz
    refine ⟨?_, fun i => ?_⟩
    · rw [← hz, pull, jac_self, one_smul, EE.pull]
    · rw [cyl_push]
      simp [Matrix.one_apply]

private lemma cyl_twist_eq (hy : y 2 ≠ 0) (hg : IsMetricAt g (cyl y)) (a : Fin 2) :
    (Jac cyl y).det * twist (pull cyl g) generators y a =
      |(Jac cyl y).det| * charged g (cyl y) a := by
  have h := congrFun (cyl_match hy hg .rfl).twist_push a
  rw [vol_pull, Matrix.det_one, mul_one, div_one, Matrix.one_mulVec] at h
  rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at h
  rw [charged]
  apply mul_left_cancel₀ hg.vol_ne
  linear_combination h

private lemma cyl_twist (hy : y 2 ≠ 0) (hg : IsMetricAt g (cyl y)) :
    ∃ c : F, ∀ᶠ z in hood y, charged g (cyl z) = c • twist (pull cyl g) generators z := by
  obtain ⟨c,hc⟩ : ∃ c : F, ∀ᶠ z in hood y, (Jac cyl z).det = |(Jac cyl z).det| * c := by
    have h := (nice_cyl y).jac.det
    rcases (cyl_chart hy).det_ne.lt_or_gt with hn | hp
    · exact ⟨-1, (h.neg.eventually_pos (neg_pos.mpr hn)).mono fun _ he => by
        rw [abs_of_neg (neg_pos.mp he), mul_neg_one, neg_neg]⟩
    · exact ⟨1, (h.eventually_pos hp).mono fun _ he => by rw [abs_of_pos he, mul_one]⟩
  refine ⟨c, ?_⟩
  filter_upwards [hc, (nice_proj 2).eventually_ne hy,
    (tendsto_hood (nice_cyl y)).eventually hg.eventually] with z hc hz hg
  ext a
  apply mul_left_cancel₀ (abs_ne_zero.mpr (cyl_chart hz).det_ne)
  rw [← cyl_twist_eq hz hg, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← hc]

lemma cyl_adapt (hy : y 2 ≠ 0) (hg : IsMetricAt g (cyl y))
    (ht : ∀ᶠ x in hood (cyl y), Torus g x) :
    Adapted (pull cyl g) y := by
  have hp := hg.pull (cyl_chart hy)
  refine ⟨hp, ?_⟩
  filter_upwards [hp.eventually, (tendsto_hood (nice_cyl y)).eventually ht] with z hp ht a
  ext i j
  apply axis_line (hp.nice i j)
  intro s
  refine congrArg (fun t : Ten F => t i j) ?_
  fin_cases a
  · rw [show Function.update z (fib (⟨0, by decide⟩)) s =
        vec4 s (z 1) (z 2) (z 3) from ext4 rfl rfl rfl rfl]
    exact cyl_time ht s
  · rw [show Function.update z (fib (⟨1, by decide⟩)) s =
        vec4 (z 0) s (z 2) (z 3) from ext4 rfl rfl rfl rfl]
    exact cyl_angle ht s

section

variable [Algebra ℚ F] [EE.Theory] {Λ : F}

private lemma cyl_zero (hy : y 2 ≠ 0) (hg : IsMetricAt g (cyl y))
    (hr : ricci g (cyl y) = Λ • g (cyl y)) (ht : ∀ᶠ x in hood (cyl y), Torus g x) :
    Jac (charged g) (cyl y) = 0 := by
  have ha := cyl_adapt hy hg ht
  have hv : ricci (pull cyl g) y = Λ • pull cyl g y := by
    rw [(cyl_chart hy).ricci_pull hg, pull, hr, EE.pull, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have hz : Jac (charged g) (cyl y) * Jac cyl y = 0 := by
    rw [← Jac_comp (nice_charged hg) (nice_cyl y)]
    ext a i
    obtain ⟨c,hc⟩ := cyl_twist hy hg
    rw [Jac, Matrix.of_apply]
    have hn := nice_twist (X := generators) ha.toIsMetricAt (fun _ => .const _) a
    have ht' : (fun z => charged g (cyl z) a) =ᶠ[hood y]
        (fun z => c * twist (pull cyl g) generators z a) := hc.mono fun _ h => congrFun h a
    rw [← D_congr ((nice_const c).mul hn) ht'.symm, D_const_mul _ hn,
      twist_conserved ha hv, mul_zero, Matrix.zero_apply]
  have ht' := congrArg (· * (Jac cyl y)⁻¹) hz
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (cyl_chart hy).det_ne.isUnit,
    Matrix.mul_one, Matrix.zero_mul] at ht'

/-- Conservation through the axis. -/
lemma conserved (hg : IsMetricAt g x)
    (he : ∀ᶠ z in hood x, Torus g z ∧ ricci g z = Λ • g z) :
    Jac (charged g) x = 0 := by
  ext a i
  apply zero_through ((nice_charged hg).jac a i) 1
  filter_upwards [hg.eventually, hood_hood he] with z hz hv hp
  obtain ⟨t,rfl⟩ := cyl_surj z
  have ht : t 2 ≠ 0 := right_ne_zero_of_mul (show C (t 1) * t 2 ≠ 0 from hp)
  rw [cyl_zero ht hz (hood_self hv).2 (eventually_and.mp hv).1, Matrix.zero_apply]

end

end

section

open Orbit EE.Spot Filter Cal
open scoped Matrix

variable {F : Type} [Field F] [LinearOrder F]

structure Firm (T : Ten F) : Prop where
  symm : T.IsSymm
  tt : T 0 0 < 0
  gram_neg : (gram T).det < 0
  base_pos : 0 < (base T).det
  ss : 0 < base T 1 1

variable {T : Ten F}

lemma Firm.det [IsStrictOrderedRing F] (h : Firm T) : T.det < 0 := by
  rw [det_blocks _ h.symm h.gram_neg.ne]
  exact mul_neg_of_neg_of_pos h.gram_neg h.base_pos

omit [LinearOrder F] in
lemma pull_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → F)
    (A : Matrix ι ι F) (i j) :
    EE.pull (Matrix.diagonal d) A i j = d i * A i j * d j := by
  rw [EE.pull, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma Firm.pull_notch [IsStrictOrderedRing F] (h : Firm T) {p} (hp : p ≠ 0) :
    Firm (EE.pull (notch p) T) where
  symm := pull_symm _ h.symm
  tt := by rw [notch_diag, pull_diag, vec4_0, one_mul, mul_one]; exact h.tt
  gram_neg := by
    rw [notch, double_gram, pull_det', angular_det]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hp) h.gram_neg
  base_pos := by rw [notch_base hp]; exact h.base_pos
  ss := by rw [notch_base hp]; exact h.ss

lemma Firm.base_symm (h : Firm T) : (base T).IsSymm := by
  have hx := pull_symm (frame T) h.symm
  rw [EE.pull, frame_pull h.symm h.gram_neg.ne] at hx
  simpa only [splitForm, block_bb] using hx.submatrix bas

omit [LinearOrder F] in
lemma base_double (A B : BlockMat F) : base (double A B) = B := by
  simp [base, mixed, double, block_bb, block_fb]

section
omit [LinearOrder F]

lemma gram_double (A B : BlockMat F) : gram (double A B) = A :=
  block_ff ..

lemma double_symm {A B : BlockMat F} (ha : A.IsSymm) (hb : B.IsSymm) :
    (double A B).IsSymm := by rw [Matrix.IsSymm, double_transpose, ha.eq, hb.eq]

/-- Extend a meridian coordinate change by the identity on fibers. -/
def plane (f : Two F → Two F) (y : Pt F) : Pt F :=
  combine (y ∘ fib) (f (project y))

omit [Field F] in
lemma project_plane (f : Two F → Two F) (y) : project (plane f y) = f (project y) :=
  funext (fun i => combine_bas _ _ i)

end

variable [Streets F] [Spots F F] [IsStrictOrderedRing F] [Laws F F] [City F]
variable {f : Two F → Two F} {y : Pt F}

omit [Laws F F] in
lemma nice_project (y : Pt F) : niceV project y := fun i => nice_proj (bas i)

lemma nice_plane (h : niceV f (project y)) : niceV (plane f) y := by
  intro i
  cases i using cases4 <;> rename_i i
  · simp only [plane, combine_fib, Function.comp_apply]; exact nice_proj _
  · simp only [plane, combine_bas]; exact h.comp (nice_project _) i

lemma D_project_bas {g : Two F → F} (h : nice g (project y)) (i) :
    D (bas i) (fun z => g (project z)) y = D i g (project y) := by
  rw [D_comp h (nice_project _)]
  simp [project, D_proj, bas_inj.eq_iff]

lemma D_project_fib {g : Two F → F} (h : nice g (project y)) (i) :
    D (fib i) (fun z => g (project z)) y = 0 := by
  rw [D_comp h (nice_project _)]
  simp [project, D_proj, fib_ne_bas]

lemma plane_jac (h : niceV f (project y)) : Jac (plane f) y = double 1 (Jac f (project y)) := by
  apply block_ext <;> simp only [double, block_ff, block_fb, block_bf, block_bb] <;>
    ext i j <;>
    simp only [Matrix.submatrix_apply, Jac, Matrix.of_apply, plane, combine_fib,
      combine_bas, Function.comp_apply, D_proj]
  · simp [Matrix.one_apply, fib_inj.eq_iff, eq_comm]
  · rw [ite_eq_right (fib_ne_bas _ _).symm, Matrix.zero_apply]
  · exact D_project_fib (h i) j
  · exact D_project_bas (h i) j

lemma plane_chart (h : IsChartAt f (project y)) : IsChartAt (plane f) y :=
  ⟨nice_plane h.nice, by
    rw [plane_jac h.nice, double_det, Matrix.det_one, one_mul]
    exact h.det_ne⟩

lemma plane_pull (h : niceV f (project y)) (m : Two F → Ten F) :
    pull (plane f) (column m) y =
      EE.pull (double (angular (f (project y) 0)) (Jac f (project y))) (m (f (project y))) := by
  rw [pull, jac_self, plane_jac h, column, ← pull_mul, notch, double_mul, mul_one, one_mul]
  change EE.pull (double (angular (project (plane f y) 0)) _) _ = _
  rw [project_plane]

lemma plane_pull_eq (h : niceV f (project y)) {r : F}
    (hr : f (project y) 0 = r * y 2) (m n : Two F → Ten F)
    (hm : EE.pull (double (angular r) (Jac f (project y))) (m (f (project y))) =
      n (project y)) :
    pull (plane f) (column m) y = column n y := by
  rw [plane_pull h, hr, column, ← hm, ← pull_mul, notch, double_mul, angular_mul, mul_one]

lemma column_placed {m : Two F → Ten F} (hy : y 2 ≠ 0) (hf : Firm (m (project y)))
    (hn : IsMetricAt (column m) y) : Placed (column m) y := by
  have hg : Firm (column m y) := hf.pull_notch hy
  refine ⟨⟨hn, ?_⟩, hg.gram_neg, hg.base_pos, hg.ss⟩
  filter_upwards [hn.eventually] with z hz i
  ext j k
  apply axis_line (hz.nice j k)
  intro t
  have e : project (Function.update z (fib i) t) = project z :=
    funext fun a => Function.update_of_ne (fib_ne_bas i a).symm _ _
  have ne : 2 ≠ fib i := (fib_ne_bas i 0).symm
  rw [column, column, e, Function.update_of_ne ne]

lemma body_circular [Trig F] [Harmonic F] [Winding F] {g : MetricField F}
    (hy : y 2 ≠ 0) (hg : IsMetricAt g (cyl y)) (hf : Firm (slice g (project y)))
    (he : pull cyl g =ᶠ[hood y] body g)
    (hz : charged g (cyl y) = 0) : Circular (body g) y :=
  have h := cyl_match hy hg he
  (column_placed hy hf h.here).twist_iff.mp (h.twist_iff.mpr hz)

end

open Orbit EE.Spot Filter Cal
open scoped Matrix

/-! ### Reflections

The p-reflection is a rotation by half a turn. The z-reflection
must initially be accompanied by time-azimuth reversal. This distinction
disappears for block-diagonal metrics.
-/

structure Flip (F : Type) [Field F] where
  p : F
  z : F
  p2 : p*p = 1
  z2 : z*z = 1

namespace Flip

variable {F : Type} [Field F]
variable (f : Flip F)

/-- On the meridian. -/
def run (x : Two F) : Two F := ![f.p * x 0, f.z * x 1]

def plate : BlockMat F := Matrix.diagonal ![f.p, f.z]

/-- On the fiber (time and **unit** azimuth). -/
def hat : BlockMat F := Matrix.diagonal ![f.z, f.z*f.p]

def robe : Ten F := double f.hat f.plate

lemma robe_diag : f.robe = Matrix.diagonal (vec4 f.z (f.z*f.p) f.p f.z) := by
  apply ext4 <;> apply ext4 <;> rfl

lemma p_ne : f.p ≠ 0 := left_ne_zero_of_mul (f.p2.trans_ne one_ne_zero)
lemma z_ne : f.z ≠ 0 := left_ne_zero_of_mul (f.z2.trans_ne one_ne_zero)

@[simp] lemma run_p (x) : f.run x 0 = f.p * x 0 := rfl
@[simp] lemma run_z (x) : f.run x 1 = f.z * x 1 := rfl

lemma plate_vec (x) : f.plate *ᵥ x = f.run x := by
  ext i; rw [plate, Matrix.mulVec_diagonal]; fin_cases i <;> rfl

@[simp] lemma plate_transpose : f.plateᵀ = f.plate := Matrix.diagonal_transpose _
@[simp] lemma hat_transpose : f.hatᵀ = f.hat := Matrix.diagonal_transpose _

@[simp] lemma plate_sq : f.plate*f.plate = 1 := by
  rw [plate, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i
  · exact f.p2
  · exact f.z2

@[simp] lemma run_sq (x) : f.run (f.run x) = x := by
  rw [← plate_vec, ← plate_vec, Matrix.mulVec_mulVec, plate_sq, Matrix.one_mulVec]

lemma spread : (f.p*f.z)^2 = 1 := by rw [mul_pow, sq, sq, f.p2, f.z2, one_mul]

@[simp] lemma hat_sq : f.hat*f.hat = 1 := by
  rw [hat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i
  · exact f.z2
  · change f.z*f.p*(f.z*f.p) = 1; rw [← sq, mul_comm, spread]

lemma plate_det : f.plate.det = f.p*f.z := by
  rw [plate, Matrix.det_diagonal, Fin.prod_univ_two]; rfl

lemma hat_det : f.hat.det = f.p := by
  rw [hat, Matrix.det_diagonal, Fin.prod_univ_two]
  change f.z*(f.z*f.p) = f.p
  rw [← mul_assoc, f.z2, one_mul]

lemma gram_action (T : Ten F) :
    gram (EE.pull f.robe T) = EE.pull f.hat (gram T) := double_gram ..

lemma base_action (T : Ten F) :
    base (EE.pull f.robe T) = EE.pull f.plate (base T) :=
  double_base _ _ _ (f.hat_det.trans_ne f.p_ne)

lemma area_action [Streets F] (T : Ten F) : area (EE.pull f.robe T) = area T := by
  rw [area, area, gram_action, pull_det', hat_det, sq, f.p2, one_mul]

lemma hat_p (A : BlockMat F) :
    EE.pull f.hat A = EE.pull (angular f.p) A := by
  ext i j
  rw [hat, pull_diag, angular, pull_diag]
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination A 0 0 * f.z2
  · linear_combination A 0 1 * f.p * f.z2
  · linear_combination A 1 0 * f.p * f.z2
  · linear_combination A 1 1 * f.p^2 * f.z2

def west : Flip F := ⟨-1,1,by simp,by simp⟩
def south : Flip F := ⟨1,-1,by simp,by simp⟩
def opposite : Flip F := ⟨-1,-1,by simp,by simp⟩

lemma antipode (x : Two F) : opposite.run x = -x := by
  ext i; fin_cases i <;> exact neg_one_mul _

/-- In Cartesian axes. -/
def suit : Ten F := Matrix.diagonal (vec4 f.z f.p (f.z*f.p) f.z)

lemma suit_swap : f.suit * swap = (swap : Ten F) * f.robe := by
  ext i j
  rw [col_swap, swap_mul, suit, robe_diag]
  fin_cases i <;> fin_cases j <;> rfl

def across : Flip F := ⟨1, f.z, by simp, f.z2⟩

lemma across_run (x) : f.across.run x = ![x 0, f.z * x 1] := by simp [across, run]

private lemma either (x : F) (h : x*x = 1) : x = 1 ∨ x = -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq, h, one_pow])

def mirror : Ten F := Matrix.diagonal (vec4 (-1) 1 (-1) (-1))

private lemma across_pull {g : MetricField F} {x : Two F}
    (hs : g (edge (south.run x)) = mirror * g (edge x) * mirror) :
    g (edge (f.across.run x)) = EE.pull f.across.suit (g (edge x)) := by
  rw [across_run, suit]
  change _ = EE.pull (Matrix.diagonal (vec4 f.z 1 (f.z*1) f.z)) _
  rw [mul_one]
  rcases either _ f.z2 with e|e
  · rw [e, one_mul]
    have hx : ![x 0,x 1] = x := by ext i; fin_cases i <;> rfl
    have ho : vec4 (1:F) 1 1 1 = (fun _ => 1) := ext4 rfl rfl rfl rfl
    rw [hx, ho, Matrix.diagonal_one, pull_one]
  · rw [e, EE.pull, Matrix.diagonal_transpose]
    rw [run] at hs
    simpa only [south, one_mul, mirror] using hs

lemma slice_run [Trig F] [Harmonic F] {g : MetricField F} {x : Two F}
    (hs : g (edge (south.run x)) = mirror * g (edge x) * mirror)
    (ht : Torus g (edge (f.across.run x))) :
    slice g (f.run x) = EE.pull f.robe (slice g x) := by
  obtain ⟨t,hc,hz⟩ : ∃ t, C t = f.p ∧ S t = 0 := by
    rcases either _ f.p2 with h|h
    · exact ⟨0, Harmonic.C_zero.trans h.symm, Harmonic.S_zero⟩
    · rw [h]; exact Harmonic.half
  have he : R t (edge (f.across.run x)) = edge (f.run x) := by
    simp [R, edge, hc, hz, across]
  have hd : rot t = Matrix.diagonal (vec4 1 f.p f.p 1) := by
    rw [rot, hc, hz, neg_zero]
    apply ext4 <;> apply ext4 <;> rfl
  have hw : f.across.suit * (rot t)ᵀ = f.suit := by
    rw [hd, Matrix.diagonal_transpose, suit, suit, Matrix.diagonal_mul_diagonal]
    congr 1
    apply ext4 <;> simp [across]
  have hg : g (edge (f.run x)) = EE.pull f.suit (g (edge x)) := by
    rw [← he, ht.axial, across_pull f hs, ← hw, pull_mul]
    simp only [EE.pull, Matrix.transpose_transpose]
  rw [slice, hg, ← pull_mul, suit_swap, slice, pull_mul]

end Flip
/-! ### Real case -/

open scoped Real ContDiff

instance : Trig ℝ := ⟨Real.cos, Real.sin⟩

private lemma polar_pair (z : ℂ) :
    ∃ t p, Real.cos t * p = z.re ∧ Real.sin t * p = z.im := by
  by_cases h : z = 0
  · exact ⟨0,0,by simp [h]⟩
  · refine ⟨z.arg,‖z‖, ?_⟩
    rw [Complex.cos_arg h, Complex.sin_arg]
    exact ⟨div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)⟩

instance : Harmonic ℝ where
  S_zero := Real.sin_zero
  C_zero := Real.cos_zero
  S_add := Real.sin_add
  C_add := Real.cos_add
  S_neg := Real.sin_neg
  C_neg := Real.cos_neg
  half := ⟨π,Real.cos_pi,Real.sin_pi⟩
  polar a b := polar_pair ⟨a,b⟩

instance : Winding ℝ where
  nice_S _ := niceAt_real.mpr (SmoothNear.of_contDiff Real.contDiff_sin)
  nice_C _ := niceAt_real.mpr (SmoothNear.of_contDiff Real.contDiff_cos)
  dot_S t := by rw [dot_real]; exact (Real.hasDerivAt_sin t).deriv
  dot_C t := by rw [dot_real]; exact (Real.hasDerivAt_cos t).deriv

lemma torus_real (g : MetricField ℝ) (x) : Torus g x ↔ Ax.ToricAt g x := by
  have e (t) : Ax.shiftT t x = vec4 (x 0 + t) (x 1) (x 2) (x 3) := ext4 rfl rfl rfl rfl
  constructor
  · exact fun h => ⟨fun t => by rw [e, h.time], h.axial⟩
  · intro h
    refine ⟨fun s => ?_, h.axial⟩
    have w := h.time (s-x 0)
    rwa [e, add_sub_cancel] at w

lemma south_real {g : MetricField ℝ} {x}
    (hr : Ax.ReversibleAt g (edge x)) :
    g (edge (Flip.south.run x)) = Flip.mirror * g (edge x) * Flip.mirror := by
  have e : Ax.rev (edge x) = edge (Flip.south.run x) := by
    simp [Ax.rev, edge, Flip.south]
  rw [← e]; exact hr

lemma rad_edge (x : Two ℝ) : Ax.srad (edge x) = rad x := by
  rw [← sq_eq_sq₀ (Ax.srad_nonneg _) (rad_nonneg _), Ax.srad_sq, rad_sq,
    dotProduct, Fin.sum_univ_two]
  simp [edge, sq]

lemma rad_cyl (y : Pt ℝ) : Ax.srad (cyl y) = rad (project y) := by
  have e : cyl y = Ax.rot (y 1) (Ax.shiftT (y 0) (edge (project y))) := by
    change cyl y = vec4 (0 + y 0) (_ - _ * 0) (_ + _ * 0) _
    rw [zero_add, mul_zero, mul_zero, add_zero, sub_zero]
    rfl
  rw [e, Ax.srad_rot, Ax.srad_shiftT, rad_edge]

lemma Flip.rad_run (f : Flip ℝ) (x) : rad (f.run x) = rad x := by
  rw [← sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _), rad_sq, rad_sq]
  simp [dotProduct, Fin.sum_univ_two, ← sq, mul_pow,
    show f.p^2 = 1 by rw [sq, f.p2], show f.z^2 = 1 by rw [sq, f.z2]]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Drum

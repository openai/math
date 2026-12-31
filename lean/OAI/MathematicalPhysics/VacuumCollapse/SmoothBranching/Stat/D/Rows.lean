module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDECholesky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LinePoly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Quad

/-!
# Vertices for the statistical construction (V.D)

Rows in the normalized Cartesian prescription and their physical operators.
Exact additivity, reality and echo covariance. Global equations include the
useful convention that operators vanish exactly at the origin.

We work over ℝ or ℂ, with real coefficients and complex multilinear extension
(even on nonsmooth fields). This suits literal polynomial constructions and
charge/Wick expansions.

Also the principal symbol, half-wave polarization amplitudes and splitting
terms, and the algebra of their homogeneities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg WJ Render Render.Gravity Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "G" => Ten ℝ

@[expose] public section

/-- Normalized background row: jet of metric, jet of gauge, radial gradient,
cap stress. -/
abbrev RowArg := Jets ℝ × Jet2 Block × T × G

namespace RowArg

abbrev g (r : RowArg) := r.1
abbrev b (r : RowArg) := r.2.1
abbrev η (r : RowArg) := r.2.2.1
abbrev s (r : RowArg) := r.2.2.2
abbrev g0 (r : RowArg) := r.g.part .val
abbrev b0 (r : RowArg) := r.b.1.1

def Regular (r : RowArg) : Prop := r.g.Regular

structure Admissible (r : RowArg) : Prop where
  sliced : Sliced (mat r.g0)
  pos : r.b0.Pos

variable {r : RowArg}

theorem Regular.reg (hr : r.Regular) : r.g.Regular := hr

theorem isOpen_regular : IsOpen {r : RowArg | r.Regular} :=
  isOpen_iff_mem_nhds.mpr fun _ hr => continuous_fst.continuousAt (Jets.Regular.eventually hr)

theorem Admissible.regular (hr : r.Admissible) : r.Regular := by
  change (mat r.g0).det ≠ 0
  intro h
  have i := hr.sliced.inv_neg
  rw [Matrix.nonsing_inv_apply_not_isUnit _ (fun hu => hu.ne_zero h)] at i
  exact lt_irrefl _ i

def scale (ε : ℝ) (r : RowArg) : RowArg :=
  (r.g.scale ε, scaleBlock2 ε r.b, ε • r.η, ε ^ 2 • r.s)

def A (r : RowArg) : Ix → Ix → Mat 10 10 :=
  linA r.g0 r.b0

def B (r : RowArg) : Ix → Mat 10 10 :=
  linB r.g.toWJ.1 r.b.1

/-- Includes stress correction. -/
def C (r : RowArg) : Mat 10 10 :=
  linC r.η r.g.toWJ r.b + stressJ r.g0 r.s

end RowArg

/-- Reduced linearization, including subtraction of stress correction. -/
def lin (r : RowArg) : C1 :=
  C1.build fun
    | .val => -r.C
    | .grad i => -r.B i
    | .hess i j => -r.A i j

theorem slot_lin_val (r : RowArg) : (lin r).slot .val = -r.C := rfl

theorem slot_lin_grad (r : RowArg) (i : Ix) : (lin r).slot (.grad i) = -r.B i := rfl

theorem slot_lin_hess (r : RowArg) (i j : Ix) :
    (lin r).slot (.hess i j) = -r.A i j := rfl

attribute [irreducible] lin

theorem act_lin (r : RowArg) (u : Jets ℝ) :
    act₁ (lin r) u = -((r.C *ᵥ u.part .val) + (∑ i, r.B i *ᵥ u.part (.grad i)) +
      ∑ i, ∑ j, r.A i j *ᵥ u.part (.hess i j)) := by
  rw [act₁_slots_real, DiffSlot.sum_split]
  simp only [slot_lin_val, slot_lin_grad, slot_lin_hess, neg_mulVec,
    Finset.sum_neg_distrib, neg_add]

/-- Quadratic insertion in the linearized stencil. -/
def insertLin (r : RowArg) (w : Jets ℝ) : C1 :=
  lin r + (2 : ℝ) • contract (quad r.g) w +
    (3 : ℝ) • contract (contract (cubic r.g) w) w

variable {K : Type} [RCLike K]

theorem insertLin_zero (r : RowArg) : insertLin r 0 = lin r := by
  simp only [insertLin, contract_zero, smul_zero, add_zero]

theorem act_insertLin (r : RowArg) (w : Jets ℝ) (u : Jets K) :
    act₁ (insertLin r w) u = act₁ (lin r) u +
      (2 : ℝ) • act₂ (quad r.g) (injectVec K w) u +
      (3 : ℝ) • act₃ (cubic r.g) (injectVec K w) (injectVec K w) u := by
  simp only [insertLin, add_act₁, smul_act₁, act₃_injectVec_left, act₂_injectVec_left]

theorem Graded₃.contract_left {c : C3} (h : Graded₃ c) (w : Jets ℝ) :
    Graded₂ (contract c w) := by
  intro i j hij
  rw [contract_apply, contract_apply, contract_eq_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [h _ _ _ (by omega), smul_zero]

private theorem term {a b : ℕ} (ε v : ℝ) (u : G) (h : 2 < a + b → u = 0) :
    ε ^ (2 - b) • v • u = (ε ^ a • v) • ε ^ (2 - (a+b)) • u := by
  by_cases hab : 2 < a + b
  · simp only [h hab, smul_zero]
  rw [show 2 - b = a + (2 - (a + b)) by omega, pow_add, mul_smul,
    smul_comm _ v, smul_eq_mul _ v, mul_smul]

theorem Graded₂.weight_contract {c : C2} (h : Graded₂ c) (w : Jets ℝ) (ε : ℝ) :
    weight₁ ε (contract c w) = contract (weight₂ ε c) (w.scale ε) := by
  funext i
  simp only [weight₁, contract_apply]
  simp only [contract_eq_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => term _ _ _ (h k i)

theorem Graded₃.weight_contract {c : C3} (h : Graded₃ c) (w : Jets ℝ) (ε : ℝ) :
    weight₂ ε (contract c w) = contract (weight₃ ε c) (w.scale ε) := by
  funext i j
  simp only [weight₂, contract_apply]
  simp only [contract_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weight₃, add_assoc]
  exact term _ _ _ fun h' => h k i j (by rwa [add_assoc])

theorem weight₁_add (ε : ℝ) (a b : C1) : weight₁ ε (a+b) = weight₁ ε a + weight₁ ε b :=
  funext fun _ => smul_add ..

theorem weight₁_smul (ε t : ℝ) (a : C1) : weight₁ ε (t • a) = t • weight₁ ε a :=
  funext fun i => smul_comm (ε ^ (2 - i.1.order)) t (a i)

theorem weight_insertLin_of (r : RowArg) (w : Jets ℝ) (ε : ℝ)
    (h : weight₁ ε (lin r) = lin (r.scale ε)) :
    weight₁ ε (insertLin r w) = insertLin (r.scale ε) (w.scale ε) := by
  unfold insertLin
  rw [weight₁_add, weight₁_add, h, weight₁_smul, weight₁_smul,
    (quad_graded _).weight_contract, weight_quad,
    ((cubic_graded _).contract_left w).weight_contract, (cubic_graded _).weight_contract,
    weight_cubic]
  rfl

attribute [irreducible] insertLin

/-! ## Cylinder implementation -/

def Core.row (d : Core) (x : T) : RowArg :=
  (Jets.ofWJ (rj2 d.g x), rj2 d.block x, dir x, d.stress x)

theorem Core.row_g (d : Core) (x : T) : (d.row x).g = Jets.ofWJ (rj2 d.g x) := rfl

theorem Core.row_g0 (d : Core) (x : T) : (d.row x).g0 = d.g x := rfl

theorem Core.row_b (d : Core) (x : T) : (d.row x).b = rj2 d.block x := rfl

theorem Core.row_b0 (d : Core) (x : T) : (d.row x).b0 = d.block x := rfl

theorem Core.row_η (d : Core) (x : T) : (d.row x).η = dir x := rfl

theorem Core.row_s (d : Core) (x : T) : (d.row x).s = d.stress x := rfl

local notation "U" => T → Ten K

theorem jPhys_toWJ {f : U} {x : T} (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f x) :
    (jPhys f x).toWJ = rj2 f x := by
  rw [jPhys_pos _ hx, jham_ofWJ _ hf, Jets.toWJ_scale, Jets.toWJ_ofWJ]
  rfl

theorem Core.row_g_phys (d : Core) {x : T} (hx : x ≠ 0) (hd : ContDiffAt ℝ 2 d.g x) :
    (d.row x).g = jPhys d.g x := by
  rw [Core.row_g, ← jPhys_toWJ hx hd, Jets.ofWJ_toWJ]

theorem jPhys_congr {f g : U} {x : T} (h : f =ᶠ[𝓝 x] g) :
    jPhys f x = jPhys g x := by
  by_cases hx : x = 0
  · rw [hx, jPhys_origin, jPhys_origin]
  rw [jPhys_pos _ hx, jPhys_pos _ hx, jham_congr _ h]

private theorem rd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : T → E) {a : ℝ} (ha : 0 < a) (x : T) :
    rj2 (dilate a f) x = rj2 f (a • x) := by
  have s : rad (a • x) = rad x * a := by rw [rad_smul, abs_of_pos ha, mul_comm]
  have d (g : T → E) (i : Ix) (y : T) :
      pd i (dilate a g) y = a • pd i g (a • y) := by
    change fderiv ℝ (fun z => g (a • z)) y _ = _
    rw [fderiv_comp_smul]
    rfl
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · change rad x • pd i (dilate a f) x = rad (a • x) • pd i f (a • x)
    rw [d, s, mul_smul]
  · change rad x ^ 2 • pd i (pd j (dilate a f)) x =
      rad (a • x) ^ 2 • pd i (pd j f) (a • x)
    have e : pd j (dilate a f) = a • dilate a (pd j f) := funext (d f j)
    rw [e, pd_const_smul, d, s, mul_pow, mul_smul, sq a, mul_smul]

theorem Core.row_dilate (d : Core) {a : ℝ} (ha : 0 < a) :
    Core.row (dilate a d) = dilate a d.row := by
  funext x
  rw [dilate_apply]
  refine Prod.ext (congrArg Jets.ofWJ (rd d.g ha x))
    (Prod.ext (rd d.block ha x) (Prod.ext (dir_smul ha x).symm rfl))

theorem Core.row_scroll (d : Core) (j : ℤ) :
    Core.row (scroll j d) = scroll j d.row :=
  d.row_dilate (zpow_pos (by norm_num) _)

attribute [irreducible] Core.row

theorem jPhys_dilate_apply (f : U) {a : ℝ} (ha : 0 < a) (x : T) :
    jPhys (dilate a f) x = jPhys f (a • x) :=
  jPhys_dilate f ha x

theorem jPhys_scroll (f : U) (j : ℤ) :
    jPhys (scroll j f) = scroll j (jPhys f) :=
  funext (jPhys_dilate f (zpow_pos (by norm_num) _))

variable (S : Type*) [CommSemiring S] [Algebra S K]

def jPhysL : (U) →ₗ[S] T → Jets K where
  toFun := jPhys
  map_add' f g := funext (jPhys_add f g)
  map_smul' s f := funext (jPhys_smul s f)

variable (K) in
/-- Real inclusion for fields. -/
def injectField {ι : Type} {X : Type*} :
    (X → ι → ℝ) →ₗ[ℝ] (X → ι → K) := (injectVec K).compLeft _

theorem jPhys_injectField (K : Type) [RCLike K] (f : Tensor) :
    jPhys (injectField K f) = injectField K (jPhys f) :=
  funext (jPhys_injectVec K f)

variable (d : Core) {S}

/-! ### Left-hand side of the reduced equation -/

/-- Left-hand side of the reduced equation. -/
def lhs (d : Core) (u : U) (x : T) : Ten K :=
  act₁ (lin (d.row x)) (jPhys u x)

theorem lhs_apply (u : U) (x : T) :
    lhs d u x = act₁ (lin (d.row x)) (jPhys u x) := rfl

attribute [irreducible] lhs

theorem lhs_origin (u : U) : lhs d u 0 = 0 := by
  rw [lhs_apply, jPhys_origin, act₁_zero]

theorem lhs_dilate (u : U) {a : ℝ} (ha : 0 < a) :
    lhs (dilate a d) (dilate a u) = dilate a (lhs d u) := by
  funext x
  simp only [dilate_apply, lhs_apply, Core.row_dilate _ ha, jPhys_dilate_apply _ ha]

theorem lhs_scroll (u : U) (j : ℤ) :
    lhs (scroll j d) (scroll j u) = scroll j (lhs d u) :=
  lhs_dilate _ u (zpow_pos (by norm_num) _)

theorem star_lhs (u : U) :
    star (lhs d u) = lhs d (star u) := by
  funext x
  simp only [Pi.star_apply, lhs_apply, jPhys_star, star_act₁]

variable (K) in
theorem injectField_lhs (u : Tensor) :
    injectField K (lhs d u) =
      lhs d (injectField K u) := by
  funext x
  change injectVec K (lhs d u x) = _
  simp only [lhs_apply, jPhys_injectField, injectVec_act₁]
  rfl

theorem lhs_add (u u' : U) :
    lhs d (u + u') = lhs d u + lhs d u' := by
  funext x
  rw [Pi.add_apply, lhs_apply, jPhys_add, act₁_add, lhs_apply, lhs_apply]

theorem lhs_smul (s : S) (u : U) :
    lhs d (s • u) = s • lhs d u := by
  funext x
  rw [Pi.smul_apply, lhs_apply, jPhys_smul, act₁_smul, lhs_apply]

theorem lhs_zero : lhs d (0 : U) = 0 := by
  funext x
  rw [lhs_apply, jPhys_zero, act₁_zero]
  rfl

/-! ### Quadratic vertex -/

/-- Quadratic vertex. -/
def quadOp (d : Core) (u v : U) (x : T) : Ten K :=
  act₂ (quad (d.row x).g) (jPhys u x) (jPhys v x)

theorem quadOp_apply (u v : U) (x : T) :
    quadOp d u v x = act₂ (quad (d.row x).g) (jPhys u x) (jPhys v x) := rfl

attribute [irreducible] quadOp

theorem quadOp_origin (u v : U) : quadOp d u v 0 = 0 := by
  rw [quadOp_apply, jPhys_origin, act₂_zero_left]

theorem quadOp_dilate (u v : U) {a : ℝ} (ha : 0 < a) :
    quadOp (dilate a d) (dilate a u) (dilate a v) = dilate a (quadOp d u v) := by
  funext x
  simp only [dilate_apply, quadOp_apply, Core.row_dilate _ ha, jPhys_dilate_apply _ ha]

theorem quadOp_scroll (u v : U) (j : ℤ) :
    quadOp (scroll j d) (scroll j u) (scroll j v) = scroll j (quadOp d u v) :=
  quadOp_dilate _ u v (zpow_pos (by norm_num) _)

theorem star_quadOp (u v : U) :
    star (quadOp d u v) = quadOp d (star u) (star v) := by
  funext x
  simp only [Pi.star_apply, quadOp_apply, jPhys_star, star_act₂]

variable (K) in
theorem injectField_quadOp (u v : Tensor) :
    injectField K (quadOp d u v) =
      quadOp d (injectField K u) (injectField K v) := by
  funext x
  change injectVec K (quadOp d u v x) = _
  simp only [quadOp_apply, jPhys_injectField, injectVec_act₂]
  rfl

theorem quadOp_add_left (u u' v : U) :
    quadOp d (u + u') v = quadOp d u v + quadOp d u' v := by
  funext x
  rw [Pi.add_apply, quadOp_apply, jPhys_add, act₂_add_left, quadOp_apply, quadOp_apply]

theorem quadOp_smul_left (s : S) (u v : U) :
    quadOp d (s • u) v = s • quadOp d u v := by
  funext x
  rw [Pi.smul_apply, quadOp_apply, jPhys_smul, act₂_smul_left, quadOp_apply]

theorem quadOp_zero_left (v : U) : quadOp d 0 v = 0 := by
  funext x
  rw [quadOp_apply, jPhys_zero, act₂_zero_left]
  rfl

theorem quadOp_add_right (u v v' : U) :
    quadOp d u (v + v') = quadOp d u v + quadOp d u v' := by
  funext x
  rw [Pi.add_apply, quadOp_apply, jPhys_add, act₂_add_right, quadOp_apply, quadOp_apply]

theorem quadOp_smul_right (s : S) (u v : U) :
    quadOp d u (s • v) = s • quadOp d u v := by
  funext x
  rw [Pi.smul_apply, quadOp_apply, jPhys_smul, act₂_smul_right, quadOp_apply]

theorem quadOp_zero_right (u : U) : quadOp d u 0 = 0 := by
  funext x
  rw [quadOp_apply, jPhys_zero, act₂_zero_right]
  rfl

/-! ### Cubic vertex -/

/-- Cubic vertex. -/
def cubicOp (d : Core) (u v w : U) (x : T) : Ten K :=
  act₃ (cubic (d.row x).g) (jPhys u x) (jPhys v x) (jPhys w x)

theorem cubicOp_apply (u v w : U) (x : T) :
    cubicOp d u v w x = act₃ (cubic (d.row x).g) (jPhys u x) (jPhys v x) (jPhys w x) := rfl

attribute [irreducible] cubicOp

theorem cubicOp_origin (u v w : U) : cubicOp d u v w 0 = 0 := by
  rw [cubicOp_apply, jPhys_origin, act₃_zero_left]

theorem cubicOp_dilate (u v w : U) {a : ℝ} (ha : 0 < a) :
    cubicOp (dilate a d) (dilate a u) (dilate a v) (dilate a w) = dilate a (cubicOp d u v w) := by
  funext x
  simp only [dilate_apply, cubicOp_apply, Core.row_dilate _ ha, jPhys_dilate_apply _ ha]

theorem cubicOp_scroll (u v w : U) (j : ℤ) :
    cubicOp (scroll j d) (scroll j u) (scroll j v) (scroll j w) = scroll j (cubicOp d u v w) :=
  cubicOp_dilate _ u v w (zpow_pos (by norm_num) _)

theorem star_cubicOp (u v w : U) :
    star (cubicOp d u v w) = cubicOp d (star u) (star v) (star w) := by
  funext x
  simp only [Pi.star_apply, cubicOp_apply, jPhys_star, star_act₃]

variable (K) in
theorem injectField_cubicOp (u v w : Tensor) :
    injectField K (cubicOp d u v w) =
      cubicOp d (injectField K u) (injectField K v) (injectField K w) := by
  funext x
  change injectVec K (cubicOp d u v w x) = _
  simp only [cubicOp_apply, jPhys_injectField, injectVec_act₃]
  rfl

theorem cubicOp_add_left (u u' v w : U) :
    cubicOp d (u + u') v w = cubicOp d u v w + cubicOp d u' v w := by
  funext x
  rw [Pi.add_apply, cubicOp_apply, jPhys_add, act₃_add_left, cubicOp_apply, cubicOp_apply]

theorem cubicOp_smul_left (s : S) (u v w : U) :
    cubicOp d (s • u) v w = s • cubicOp d u v w := by
  funext x
  rw [Pi.smul_apply, cubicOp_apply, jPhys_smul, act₃_smul_left, cubicOp_apply]

theorem cubicOp_zero_left (v w : U) : cubicOp d 0 v w = 0 := by
  funext x
  rw [cubicOp_apply, jPhys_zero, act₃_zero_left]
  rfl

theorem cubicOp_add_mid (u v v' w : U) :
    cubicOp d u (v + v') w = cubicOp d u v w + cubicOp d u v' w := by
  funext x
  rw [Pi.add_apply, cubicOp_apply, jPhys_add, act₃_add_mid, cubicOp_apply, cubicOp_apply]

theorem cubicOp_smul_mid (s : S) (u v w : U) :
    cubicOp d u (s • v) w = s • cubicOp d u v w := by
  funext x
  rw [Pi.smul_apply, cubicOp_apply, jPhys_smul, act₃_smul_mid, cubicOp_apply]

theorem cubicOp_zero_mid (u w : U) : cubicOp d u 0 w = 0 := by
  funext x
  rw [cubicOp_apply, jPhys_zero, act₃_zero_mid]
  rfl

theorem cubicOp_add_right (u v w w' : U) :
    cubicOp d u v (w + w') = cubicOp d u v w + cubicOp d u v w' := by
  funext x
  rw [Pi.add_apply, cubicOp_apply, jPhys_add, act₃_add_right, cubicOp_apply, cubicOp_apply]

theorem cubicOp_smul_right (s : S) (u v w : U) :
    cubicOp d u v (s • w) = s • cubicOp d u v w := by
  funext x
  rw [Pi.smul_apply, cubicOp_apply, jPhys_smul, act₃_smul_right, cubicOp_apply]

theorem cubicOp_zero_right (u v : U) : cubicOp d u v 0 = 0 := by
  funext x
  rw [cubicOp_apply, jPhys_zero, act₃_zero_right]
  rfl

/-! ### Symmetry and bundling -/

theorem quadOp_comm (u v : U) : quadOp d u v = quadOp d v u := by
  funext x
  rw [quadOp_apply, quadOp_apply]
  exact (quad_symmetric _).act ..

theorem cubicOp_comm_left (u v w : U) : cubicOp d u v w = cubicOp d v u w := by
  funext x
  rw [cubicOp_apply, cubicOp_apply]
  exact (cubic_symmetric _).act_left ..

theorem cubicOp_comm_right (u v w : U) : cubicOp d u v w = cubicOp d u w v := by
  funext x
  rw [cubicOp_apply, cubicOp_apply]
  exact (cubic_symmetric _).act_right ..

variable (S)

def lhsL (d : Core) : (U) →ₗ[S] U where
  toFun := lhs d
  map_add' := lhs_add d
  map_smul' := lhs_smul d

def quadOpL (d : Core) : (U) →ₗ[S] (U) →ₗ[S] U :=
  LinearMap.mk₂ S (quadOp d) (quadOp_add_left d) (quadOp_smul_left d)
    (quadOp_add_right d) (quadOp_smul_right d)

def cubicOpL (d : Core) : (U) →ₗ[S] (U) →ₗ[S] (U) →ₗ[S] U where
  toFun u := LinearMap.mk₂ S (cubicOp d u) (cubicOp_add_mid d u)
    (fun s => cubicOp_smul_mid d s u) (cubicOp_add_right d u)
    (fun s => cubicOp_smul_right d s u)
  map_add' u u' := LinearMap.ext fun _ => LinearMap.ext fun _ => cubicOp_add_left d u u' _ _
  map_smul' s u := LinearMap.ext fun _ => LinearMap.ext fun _ => cubicOp_smul_left d s u _ _

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n m p : ℕ}
  {u v w : E → T → Ten K}

theorem poly_lhs (hu : LinePoly n u) : LinePoly n (fun x => lhs d (u x)) :=
  hu.map (lhsL ℝ d)

theorem poly_quadOp (hu : LinePoly n u) (hv : LinePoly m v) :
    LinePoly (n+m) (fun x => quadOp d (u x) (v x)) :=
  hu.map₂ hv (quadOpL ℝ d)

theorem poly_cubicOp (hu : LinePoly n u) (hv : LinePoly m v) (hw : LinePoly p w) :
    LinePoly (n+m+p) (fun x => cubicOp d (u x) (v x) (w x)) :=
  (hu.map₂ hv (cubicOpL ℝ d)).map₂ hw LinearMap.id

theorem diff_lhs (hu : LinePoly n u) (x h : E) :
    linDiff (fun y => lhs d (u y)) x h = lhs d (linDiff u x h) :=
  hu.diff_map (lhsL ℝ d) x h

theorem diff_quadOp (hu : LinePoly n u) (hv : LinePoly m v) (x h : E) :
    linDiff (fun y => quadOp d (u y) (v y)) x h =
      quadOp d (linDiff u x h) (v x) + quadOp d (u x) (linDiff v x h) :=
  hu.diff_map₂ hv (quadOpL ℝ d) x h

theorem diff_cubicOp (hu : LinePoly n u) (hv : LinePoly m v) (hw : LinePoly p w) (x h : E) :
    linDiff (fun y => cubicOp d (u y) (v y) (w y)) x h =
      cubicOp d (linDiff u x h) (v x) (w x) +
      cubicOp d (u x) (linDiff v x h) (w x) +
      cubicOp d (u x) (v x) (linDiff w x h) := by
  refine ((hu.map₂ hv (cubicOpL ℝ d)).diff_map₂ hw LinearMap.id x h).trans ?_
  rw [hu.diff_map₂ hv]
  rfl

end

/-! ## Insertion -/

/-- Quadratically inserted operator. -/
def insertOp (d : Core) (w u : U) : U :=
  lhs d u + (2 : ℝ) • quadOp d w u + (3 : ℝ) • cubicOp d w w u

theorem insertOp_zero (u : U) : insertOp d 0 u = lhs d u := by
  simp only [insertOp, quadOp_zero_left, cubicOp_zero_left, smul_zero, add_zero]

theorem insertOp_act (w : Tensor) (u : U) (x : T) :
    insertOp d (injectField K w) u x =
      act₁ (insertLin (d.row x) (jPhys w x)) (jPhys u x) := by
  simp only [act_insertLin, insertOp, Pi.add_apply, Pi.smul_apply, quadOp_apply,
    cubicOp_apply, lhs_apply, jPhys_injectField]
  rfl

def insertOpL (d : Core) (w : U) : (U) →ₗ[S] U :=
  lhsL S d + (2 : ℝ) • quadOpL S d w + (3 : ℝ) • cubicOpL S d w w

theorem insertOpL_apply (w u : U) : insertOpL S d w u = insertOp d w u := rfl

end

/-! ## Half-wave data -/

namespace Wave

open Bichar

local notation "N" => Mat 10 10

@[expose] public section

variable (g : G) (b : Block)

/-- Principal symbol of the reduced equation. -/
def sym (ζ : T) : N :=
  ∑ i, ∑ j, (ζ i * ζ j) • linA g b i j

/-- Derivative of `sym` in the covector slot. -/
def flux (ζ n : T) : N :=
  ∑ i, ∑ j, (ζ i * n j + n i * ζ j) • linA g b i j

/-- Regular numerator of the inverse symbol. -/
def res (ζ : T) : N :=
  TT.residue g ζ (gaugeSymbol b ζ) b.A

/-- Characteristic crossing derivative. -/
def crossing (ζ n : T) : ℝ :=
  2 * (n ⬝ᵥ ((mat g)⁻¹ *ᵥ ζ))

def fluxSec (ζ n : T) (t : ℝ) : N :=
  flux g b ζ n + t • sym g b n

def crossingSec (ζ n : T) (t : ℝ) : ℝ :=
  crossing g ζ n + t * quadChar g n

/-- Elliptic complement for splitting at crossing. -/
def complement (ζ n : T) : N :=
  (crossing g ζ n)⁻¹ • fderiv ℝ (res g b) ζ n

/-- Complement along transverse line. -/
def split (ζ n : T) (t : ℝ) : N :=
  complement g b ζ n - (crossingSec g ζ n t)⁻¹ •
    (res g b (ζ + t • n) *
      ((crossing g ζ n)⁻¹ • (sym g b n * res g b ζ) +
        fluxSec g b ζ n t * complement g b ζ n))

def carrier (ζ : T) : N :=
  let s := dewitt g
  let v := res g b ζ
  let d := 1 - v * s
  s * v * s + dᵀ * d

/-- Polarization. At a characteristic, the residue factors as raw × rawᵀ.
This gives a smooth redundant system instead of a basis for the TT fiber. -/
def raw (ζ : T) : N :=
  res g b ζ * (cholesky (carrier g b ζ))ᵀ

/-- Polarization normalized for undamped half-wave transport. Spatial
frequency in punctured physical coordinates. -/
def amplitude (ξ : V 3) : N :=
  (√(-2 * aff (mat g) ξ))⁻¹ • raw g b (wav (mat g) ξ)

attribute [irreducible] sym flux res complement split carrier raw amplitude

theorem sym_eq (ζ : T) :
    sym g b ζ = ∑ i, ∑ j, (ζ i * ζ j) • linA g b i j := by unfold sym; rfl

theorem flux_eq (ζ n : T) :
    flux g b ζ n = ∑ i, ∑ j, (ζ i * n j + n i * ζ j) • linA g b i j := by unfold flux; rfl

theorem sym_smul (r : ℝ) (ζ : T) : sym g b (r • ζ) = r ^ 2 • sym g b ζ := by
  simp only [sym_eq, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, ← mul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_mul_mul_comm r, sq]

theorem flux_comm (ζ n : T) : flux g b ζ n = flux g b n ζ := by
  simp only [flux_eq]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [add_comm]

theorem flux_smul (r : ℝ) (ζ n : T) : flux g b ζ (r • n) = r • flux g b ζ n := by
  simp only [flux_eq, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, ← mul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_left_comm _ r, mul_assoc, ← mul_add]

theorem flux_add (ζ n m : T) : flux g b ζ (n + m) = flux g b ζ n + flux g b ζ m := by
  simp only [flux_eq, Pi.add_apply, ← Finset.sum_add_distrib, ← add_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [mul_add, add_mul, add_add_add_comm]

theorem sym_add (ζ n : T) : sym g b (ζ + n) = sym g b ζ + flux g b ζ n + sym g b n := by
  simp only [sym_eq, flux_eq, Pi.add_apply, ← Finset.sum_add_distrib, ← add_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [add_mul]
    simp only [mul_add, add_assoc]

theorem sym_sec (ζ n : T) (t : ℝ) :
    sym g b (ζ + t • n) = sym g b ζ + t • fluxSec g b ζ n t := by
  rw [sym_add, flux_smul, sym_smul, sq, mul_smul, add_assoc, ← smul_add]
  rfl

theorem sym_hasDeriv (ζ n : T) :
    HasDerivAt (fun t : ℝ => sym g b (ζ + t • n)) (flux g b ζ n) 0 := by
  simp only [sym_sec, fluxSec]
  have h := hasDerivAt_id' (0 : ℝ)
  simpa only [zero_smul, add_zero, one_smul, zero_add] using!
    (h.smul ((h.smul_const (sym g b n)).const_add (flux g b ζ n))).const_add (sym g b ζ)

theorem crossing_comm (ζ n : T) : crossing g ζ n = crossing g n ζ := by
  rw [crossing, crossing, dotProduct_mulVec, ← mulVec_transpose,
    transpose_nonsing_inv, (isSymm_mat g).eq, dotProduct_comm]

theorem crossing_smul (ζ n : T) (t : ℝ) : crossing g ζ (t • n) = t * crossing g ζ n := by
  rw [crossing, crossing, smul_dotProduct, smul_eq_mul, mul_left_comm]

theorem crossing_aff (ξ : V 3) :
    crossing g (wav (mat g) ξ) (Pi.single 0 1) = 2 * aff (mat g) ξ := by
  rw [crossing, single_dotProduct, one_mul]
  rfl

theorem quadChar_add (ζ n : T) :
    quadChar g (ζ + n) = quadChar g ζ + crossing g ζ n + quadChar g n := by
  have h : ζ ⬝ᵥ ((mat g)⁻¹ *ᵥ n) = n ⬝ᵥ ((mat g)⁻¹ *ᵥ ζ) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_mat g).inv.eq, dotProduct_comm]
  simp only [quadChar, mulVec_add, add_dotProduct, dotProduct_add, h, crossing,
    two_mul, add_assoc]

theorem quadChar_smul (r : ℝ) (ζ : T) : quadChar g (r • ζ) = r ^ 2 * quadChar g ζ := by
  rw [quadChar, quadChar, smul_dotProduct, mulVec_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, sq, mul_assoc]

theorem quadChar_sec (ζ n : T) (t : ℝ) :
    quadChar g (ζ + t • n) = quadChar g ζ + t * crossingSec g ζ n t := by
  rw [quadChar_add, quadChar_smul, crossing_smul, add_assoc, sq, mul_assoc, ← mul_add]
  rfl

theorem quadChar_hasDeriv (ζ n : T) :
    HasDerivAt (fun t : ℝ => quadChar g (ζ + t • n)) (crossing g ζ n) 0 := by
  simp only [quadChar_sec, crossingSec]
  have h := hasDerivAt_id' (0 : ℝ)
  simpa only [zero_mul, add_zero, one_mul] using!
    (h.mul ((h.mul_const (quadChar g n)).const_add (crossing g ζ n))).const_add (quadChar g ζ)

private theorem inv_smul {r : ℝ} (hr : r ≠ 0) (a : Mat 4 4) :
    (r • a)⁻¹ = r⁻¹ • a⁻¹ := by
  have h : (r • (1 : Mat 4 4))⁻¹ = r⁻¹ • (1 : Mat 4 4) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hr, one_smul])
  calc
    _ = ((r • (1 : Mat 4 4)) * a)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_inv_rev, h, Matrix.mul_smul, Matrix.mul_one]

theorem res_smul {r : ℝ} (hr : r ≠ 0) (ζ : T) :
    res g b (r • ζ) = res g b ζ := by
  let c := gaugeSymbol b ζ
  have cg : gaugeSymbol b (r • ζ) = r • c := by
    simp only [c, gaugeSymbol, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have gf : TT.gaugeFix (r • ζ) (r • c) = r⁻¹ • TT.gaugeFix ζ c := by
    rw [TT.gaugeFix, TT.gaugeFix, symGauge_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, inv_smul hr, inv_smul hr, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul r, mul_inv_cancel₀ hr, one_smul]
  have pj : TT.proj (r • ζ) (r • c) = TT.proj ζ c := by
    rw [TT.proj, TT.proj, gf, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr,
      one_smul]
  rw [res, res, cg, TT.residue, TT.residue, pj, quadChar_smul, gf, transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul r⁻¹, ← sq, inv_pow, smul_smul,
    mul_comm (r^2), mul_assoc (quadChar g ζ), mul_inv_cancel₀ (pow_ne_zero _ hr), mul_one]

theorem carrier_smul {r : ℝ} (hr : r ≠ 0) (ζ : T) :
    carrier g b (r • ζ) = carrier g b ζ := by
  rw [carrier, carrier, res_smul g b hr]

theorem raw_smul {r : ℝ} (hr : r ≠ 0) (ζ : T) :
    raw g b (r • ζ) = raw g b ζ := by
  rw [raw, raw, res_smul g b hr, carrier_smul g b hr]

theorem amplitude_eq (ξ : V 3) :
    amplitude g b ξ = (√(-2 * aff (mat g) ξ))⁻¹ • raw g b (wav (mat g) ξ) := by
  rw [amplitude]

theorem amplitude_smul_of {r : ℝ} (hr : 0 < r) (ξ : V 3)
    (h : wav (mat g) (r • ξ) = r • wav (mat g) ξ) :
    amplitude g b (r • ξ) = (√r)⁻¹ • amplitude g b ξ := by
  have ha : aff (mat g) (r • ξ) = r * aff (mat g) ξ := by
    rw [aff, h, mulVec_smul]; rfl
  rw [amplitude_eq, h, ha, mul_left_comm (-2) r, Real.sqrt_mul hr.le, mul_inv, mul_smul,
    raw_smul g b hr.ne', amplitude_eq]

theorem fluxSec_smul (r : ℝ) (ζ n : T) (t : ℝ) :
    fluxSec g b (r • ζ) n (r * t) = r • fluxSec g b ζ n t := by
  rw [fluxSec, flux_comm, flux_smul, flux_comm, mul_smul, ← smul_add]
  rfl

theorem crossingSec_smul (r : ℝ) (ζ n : T) (t : ℝ) :
    crossingSec g (r • ζ) n (r * t) = r * crossingSec g ζ n t := by
  rw [crossingSec, crossing_comm, crossing_smul, crossing_comm, mul_assoc, ← mul_add]
  rfl

theorem complement_smul {r : ℝ} (hr : r ≠ 0) (ζ n : T) :
    complement g b (r • ζ) n = (r ^ 2)⁻¹ • complement g b ζ n := by
  have d : fderiv ℝ (res g b) ζ = r • fderiv ℝ (res g b) (r • ζ) := by
    rw [← fderiv_comp_smul, funext (res_smul g b hr)]
  rw [complement, complement, d, _root_.smul_apply, crossing_comm, crossing_smul,
    crossing_comm, smul_comm _ r, ← mul_smul _ r, sq, mul_inv, mul_inv, mul_assoc _ _ r,
    inv_mul_cancel₀ hr, mul_one, mul_smul]

theorem split_smul {r : ℝ} (hr : r ≠ 0) (ζ n : T) (t : ℝ) :
    split g b (r • ζ) n (r * t) = (r ^ 2)⁻¹ • split g b ζ n t := by
  have e : r * (r ^ 2)⁻¹ = r⁻¹ := by
    rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  rw [split, split, fluxSec_smul, complement_smul _ _ hr, crossingSec_smul, mul_smul r t,
    ← smul_add, res_smul _ _ hr, res_smul _ _ hr, crossing_comm g (r • ζ), crossing_smul,
    crossing_comm g n, Matrix.smul_mul, Matrix.mul_smul, ← mul_smul r, e, mul_inv, mul_inv,
    mul_smul r⁻¹ (crossing g ζ n)⁻¹, ← smul_add, Matrix.mul_smul, ← mul_smul _ r⁻¹,
    mul_comm _ r⁻¹, ← mul_assoc r⁻¹, ← sq, inv_pow, mul_smul (r^2)⁻¹, ← smul_sub]

/-! ### Principal plane test -/

theorem act_lin_weight (r : RowArg) (ε : ℝ) (u : Jets ℝ) :
    act₁ (weight₁ ε (lin r)) u =
      -((ε ^ 2 • (r.C *ᵥ u.part .val)) +
        ε • (∑ i, r.B i *ᵥ u.part (.grad i)) +
        ∑ i, ∑ j, r.A i j *ᵥ u.part (.hess i j)) := by
  have hg (i) : ε ^ (2 - (DiffSlot.grad i).order) = ε := pow_one _
  have hh (i j) : ε ^ (2 - (DiffSlot.hess i j).order) = 1 := pow_zero _
  rw [act₁_slots_real, DiffSlot.sum_split]
  simp only [C1.slot_weight, hg, hh, one_smul, slot_lin_val, slot_lin_grad, slot_lin_hess,
    smul_mulVec, neg_mulVec, Finset.smul_sum, smul_neg, neg_add, Finset.sum_neg_distrib]
  rfl

theorem sym_plane (r : RowArg) (ζ : T) (u : G) :
    act₁ (weight₁ 0 (lin r)) (Jets.plane ζ u) = -(sym r.g0 r.b0 ζ *ᵥ u) := by
  rw [act_lin_weight, sym_eq, sq, zero_mul, zero_smul, zero_smul, add_zero, zero_add]
  simp only [Jets.part_plane, mulVec_smul, sum_mulVec, smul_mulVec]
  rfl

end
end Wave

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

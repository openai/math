module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Optimize
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Quadratic

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss Room Arena.Valid

universe u v w

section algebra

variable {E F G : Type*}
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
  (q : QuadraticMap ℝ E F)

theorem quad_scale (t : ℝ) (x : E) : q (t • x) = t^2 • q x := by
  rw [q.map_smul, sq]

theorem pol_formula (x y : E) :
    q.associated x y = (2⁻¹ : ℝ) • (q (x+y) - q x - q y) := by
  rw [← invOf_eq_inv]
  exact QuadraticMap.associated_apply ℝ q x y

theorem pol_comp (l : G →ₗ[ℝ] E) (x y : G) :
    (q.comp l).associated x y = q.associated (l x) (l y) := by
  unfold QuadraticMap.associated
  rw [QuadraticMap.associated_comp]
  rfl

theorem pol_map (l : F →ₗ[ℝ] G) (x y : E) :
    (l.compQuadraticMap q).associated x y = l (q.associated x y) := by
  rw [pol_formula, pol_formula, map_smul, map_sub, map_sub]
  rfl

end algebra

variable {κ : Bool → ℝ}

structure Shape (A : Arena κ) (m : ℕ) where
  x : Half m →ₗ[ℝ] Half A.r
  y : Half m →ₗ[ℝ] Half A.r

structure Plan (A : Arena κ) (m : ℕ) extends Shape A m where
  h : A.Grade

variable {A : Arena κ} {m : ℕ}

-- Cached TC proofs for frequent spaces, to keep rebuild times down.
namespace Fast
variable {l : ℕ}

scoped instance (priority := high) : Nice (gauss (Half m)) := inferInstance
scoped instance (priority := high) : FiniteDimensional ℝ (Half m) := inferInstance
scoped instance (priority := high) : BorelSpace (Half m) := inferInstance
scoped instance (priority := high) : Centered (gauss (Half m)) := inferInstance

scoped instance (priority := high) : Nice (gauss (Param m)) := inferInstance
scoped instance (priority := high) : FiniteDimensional ℝ (Param m) := inferInstance
scoped instance (priority := high) : BorelSpace (Param m) := inferInstance
scoped instance (priority := high) : Centered (gauss (Param m)) := inferInstance

scoped instance (priority := high) : Nice (gauss (Col m l)) := inferInstance
scoped instance (priority := high) : FiniteDimensional ℝ (Col m l) := inferInstance
scoped instance (priority := high) : BorelSpace (Col m l) := inferInstance
scoped instance (priority := high) : Centered (gauss (Col m l)) := inferInstance

scoped instance (priority := high) : Nice (gauss (Param m × Param l)) := inferInstance
scoped instance (priority := high) : FiniteDimensional ℝ (Param m × Param l) := inferInstance
scoped instance (priority := high) : BorelSpace (Param m × Param l) := inferInstance
scoped instance (priority := high) : Centered (gauss (Param m × Param l)) := inferInstance

end Fast

open scoped Fast

namespace Shape

variable (w : Shape A m)

def L : Param m →ₗ[ℝ] Param A.r := w.x.prodMap w.y

def cxy : Half m →ₗ[ℝ] Half m →ₗ[ℝ] A.U := A.cxy.compl₁₂ w.x w.y

def c : QuadraticMap ℝ (Param m) A.U :=
  LinearMap.BilinMap.toQuadraticMap
    (w.cxy.compl₁₂ (LinearMap.fst ..) (LinearMap.snd ..))

def test (i : Bool) : QuadraticMap ℝ (Param m) A.T := (A.test i).comp w.L

def err (i j : Bool) (z z' : Param m) := A.err i j (w.L z) (w.L z')

def T (i : Bool) := avg (gauss _) (fun z => w.test i z)

def K := w.T false + w.T true

theorem L_apply (z) : w.L z = (w.x z.1, w.y z.2) := rfl

theorem c_apply (z) : w.c z = A.c (w.L z) := rfl

theorem c_xy (z) : w.c z = w.cxy z.1 z.2 := rfl

theorem test_apply (i z) : w.test i z = A.test i (w.L z) := rfl

theorem pol_xy (z z') :
    w.c.associated z z' = (2⁻¹ : ℝ) • (w.cxy z.1 z'.2 + w.cxy z'.1 z.2) := by
  unfold QuadraticMap.associated c
  rw [QuadraticMap.associated_toQuadraticMap, ← invOf_eq_inv]
  rfl

theorem pol_c (z z') :
    w.c.associated z z' = A.cpolar (w.L z) (w.L z') := w.pol_xy z z'

theorem pol_test (i z z') :
    (w.test i).associated z z' = (A.test i).associated (w.L z) (w.L z') := pol_comp ..

theorem err_formula (i j z z') :
    w.err i j z z' = A.e (w.test i z) (w.test j z') -
      (⟪w.c z, w.c z'⟫ - kij κ i j * ‖w.c.associated z z'‖ ^ 2) := by
  rw [pol_c]; rfl

@[fun_prop] theorem ple_err (i j) :
    Pleasant (fun z : Param m × Param m => w.err i j z.1 z.2) := by
  simp only [w.err_formula]; fun_prop

theorem c_scale (a b : ℝ) (x y : Half m) :
    w.c (a • x, b • y) = (a*b) • w.c (x,y) := by
  simp only [c_xy, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

@[simp] theorem c_x (x : Half m) : w.c (x,0) = 0 := map_zero (w.cxy x)
@[simp] theorem c_y (y : Half m) : w.c (0,y) = 0 := by simp [c_xy]
theorem c_neg (x y : Half m) : w.c (x,-y) = -w.c (x,y) := map_neg (w.cxy x) y

theorem avg_c : avg (gauss _) (fun z => w.c z) = 0 := by
  rw [gauss_quad_prod]; simp only [c_x, c_y, avg_zero, add_zero]

end Shape

theorem Arena.good_sum [A.Valid] {ι : Type*} (s : Finset ι) (f : ι → A.T)
    (h : ∀ i, A.good (f i)) : A.good (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using good_zero (A := A)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact good_add (h i) ih

theorem quad_param {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticMap ℝ (Param m) V) :
    avg (gauss _) (fun z => q z) =
      (∑ i : Fin m, q (Pi.single i 1,0)) + ∑ i : Fin m, q (0,Pi.single i 1) := by
  rw [gauss_quad_prod]
  exact congrArg₂ _ (gauss_quad_pi (q.comp (LinearMap.inl ..)))
    (gauss_quad_pi (q.comp (LinearMap.inr ..)))

namespace Shape

variable (w : Shape A m) [A.Valid]

theorem good_test (i z) : A.good (w.test i z) := Arena.Valid.good_test i (w.L z)

theorem good_T (i) : A.good (w.T i) := by
  rw [T, quad_param]
  exact good_add (Arena.good_sum _ _ fun _ => w.good_test i _)
    (Arena.good_sum _ _ fun _ => w.good_test i _)

theorem good_K : A.good w.K := good_add (w.good_T _) (w.good_T _)

end Shape

/-! ## The grading-dependent quantities -/

namespace Plan

variable (p : Plan A m)

abbrev R := A.room p.h

def g (i : Bool) : QuadraticMap ℝ (Param m) p.R.Z :=
  (A.g p.h).compQuadraticMap (p.test i)

def G (i : Bool) (z : Param m) : p.R.F := A.G p.h (p.test i z)

def pc (z : Param m) : p.R.F := A.p p.h (p.c z)

def center (i : Bool) (z : Param m) : p.R.F := p.R.embed (p.g i z)

theorem g_apply (i z) : p.g i z = A.g p.h (p.test i z) := rfl

theorem avg_g (i) : avg (gauss _) (fun z => p.g i z) = A.g p.h (p.T i) :=
  avg_linear _ _ _

@[fun_prop] theorem ple_center (i) : Pleasant (p.center i) := by unfold center; fun_prop

@[simp] theorem norm_center (i z) : ‖p.center i z‖ = ‖p.g i z‖ := norm_embed _

theorem center_scale (i) (a : ℝ) (z : Param m) :
    p.center i (a • z) = p.R.scale (a^2) (p.center i z) := by
  rw [center, quad_scale, embed_scale (sq_nonneg _)]; rfl

variable [A.Valid]

@[fun_prop] theorem ple_pc : Pleasant p.pc := by unfold pc; fun_prop

@[simp] theorem norm_pc (z) : ‖p.pc z‖ = ‖p.c z‖ := norm_p ..

theorem pc_scale (a : ℝ) (z : Param m) :
    p.pc (a • z) = p.R.scale (a^2) (p.pc z) := by
  rw [pc, quad_scale, A.p_scale _ (sq_nonneg _)]; rfl

theorem proj_G (i z) : p.R.proj (p.G i z) = p.g i z :=
  A.proj_G _ (p.good_test i z)

theorem norm_g (i z) : ‖p.g i z‖ ≤ ‖p.G i z‖ :=
  A.norm_g _ (p.good_test i z)

theorem G_scale (i) (a : ℝ) (z : Param m) :
    p.G i (a • z) = p.R.scale (a^2) (p.G i z) := by
  rw [G, quad_scale]
  exact A.G_smul _ (p.good_test i z) (sq_nonneg _)

@[fun_prop] theorem cont_G (i) : Continuous (p.G i) :=
  (cont_probe p.h i).comp p.L.continuous_of_finiteDimensional

theorem d_p (i z v) : ⟪p.c z, v⟫ ≤ A.d p.h (A.p p.h v) (p.test i z) :=
  Arena.Valid.d_p p.h i (p.L z) v

theorem dot_pc (i z z') : ⟪p.c z, p.c z'⟫ ≤ p.G i z ⬝ p.pc z' :=
  (p.d_p i z _).trans (A.d_le _ (p.good_test i z) _)

theorem d_T (i v) : 0 ≤ A.d p.h (A.p p.h v) (p.T i) := by
  have h : avg (gauss _) (fun z => ⟪p.c z, v⟫) ≤
      avg (gauss _) (fun z => A.d p.h (A.p p.h v) (p.test i z)) :=
    avg_mono (by fun_prop) (by fun_prop) fun z => p.d_p i z v
  simpa only [avg_pull, p.avg_c, inner_zero_left, Shape.T] using h

theorem d_K (v) : 0 ≤ A.d p.h (A.p p.h v) p.K := by
  rw [Shape.K, map_add]
  exact add_nonneg (p.d_T ..) (p.d_T ..)

theorem b_test (i j z z') : A.b p.h (p.test i z) (p.test j z') =
    A.e (p.test i z) (p.test j z') + kij κ i j * ‖(p.g i).associated z z'‖ ^ 2 := by
  rw [g, pol_map, Shape.pol_test]
  exact Arena.Valid.b_test _ _ _ _ _

end Plan

/-! ## Pleasantness by homogeneity -/

theorem ple_hom {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [PseudoMetricSpace Y] [Zero Y]
    {f : X → Y} (hf : Continuous f) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (x : X) (t : ℝ), 0 ≤ t → dist (f (t • x)) 0 ≤ (B * t^n) * dist (f x) 0) :
    Pleasant f := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X) 1).bddAbove_image
    (hf.dist (continuous_const (y := 0))).continuousOn
  refine Pleasant.of_continuous hf (B * max C 0) n (by positivity) fun x => ?_
  rw [dist_zero_right]
  let t := 1 + ‖x‖
  have ht : 0 < t := by unfold t; positivity
  let y := t⁻¹ • x
  have hy : y ∈ Metric.closedBall (0 : X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    unfold y
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ ht]
    simp [t]
  have hy' : dist (f y) 0 ≤ max C 0 :=
    (hC (Set.mem_image_of_mem _ hy)).trans (le_max_left ..)
  calc
    _ = dist (f (t • y)) 0 := by rw [smul_inv_smul₀ ht.ne']
    _ ≤ _ := h y t ht.le
    _ ≤ _ := by
      rw [mul_right_comm B (max C 0)]
      exact mul_le_mul_of_nonneg_left hy' (by positivity)

@[fun_prop] theorem Plan.ple_G (p : Plan A m) [A.Valid] (i) : Pleasant (p.G i) := by
  apply ple_hom (p.cont_G i) 2 (B := 1) zero_le_one
  intro x t _
  rw [Room.dist_zero, Room.dist_zero, p.G_scale, norm_scale (sq_nonneg _), one_mul]

namespace Arena

variable (A) [A.Valid]

@[fun_prop] theorem ple_moment (j) : Pleasant (A.moment j) := by
  apply ple_hom (cont_moment j) (2*j+2) (B := 1) zero_le_one
  intro x t ht
  rw [dist_zero_right, dist_zero_right, Real.norm_of_nonneg (moment_nonneg ..),
    Real.norm_of_nonneg (moment_nonneg ..), moment_smul _ ht, one_mul]

@[fun_prop] theorem ple_env : Pleasant A.env := by
  apply ple_hom cont_env 4 (B := 2) (by norm_num)
  intro z t ht
  rw [dist_zero_right, dist_zero_right, Real.norm_of_nonneg (env_nonneg ..),
    Real.norm_of_nonneg (env_nonneg ..), two_mul]
  exact env_scale ht ht z.1 z.2

end Arena

/-! ## Changing plans -/

def Shape.pre {l : ℕ} (w : Shape A m) (x y : Half l →ₗ[ℝ] Half m) : Shape A l :=
  ⟨w.x.comp x, w.y.comp y⟩

namespace Plan

variable (p : Plan A m)

def init (A : Arena κ) (h : A.Grade) : Plan A A.r := ⟨⟨.id, .id⟩, h⟩

abbrev grade (h : A.Grade) : Plan A m := ⟨p.toShape, h⟩

abbrev pre {l : ℕ} (x y : Half l →ₗ[ℝ] Half m) : Plan A l :=
  ⟨p.toShape.pre x y, p.h⟩

end Plan

end OAI.NumberTheory.BSD.RADCOM.Frames

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticalBand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmoothStep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality

/-!
# Calculus helpers for the reference construction

This file begins the internal part of the proof of `Q.reference`; we'll
freely use implementation lemmas and `est` rules throughout.
See `Calc.Moves` for `variation`: differentiating identities on both sides
can now look very nearly like doing it on paper.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref

set_option autoImplicit false
open scoped Accelerate
open SmoothStep

open scoped Est

open Set Filter Topology

/-- The joining cut in DN coordinates. -/
def cut (n : X 3) : X 4 := projectBasic (-1) 1 n

/-- Tangent injectivity on S². -/
def AngleRank (b : X 3 → X 3) (n : X 3) : Prop :=
  ∀ v, n ⬝ᵥ v = 0 → fderiv ℝ b n v = 0 → v = 0

/-- Path back to identity through angular local diffeomorphisms. -/
structure AnglePath where
  beta : ℝ × X 3 → X 3
  beta_reg {s n} : s ∈ Icc 0 1 → len n = 1 → CAt 4000 beta (s, n)
  beta_unit {s n} : s ∈ Icc 0 1 → len n = 1 → len (beta (s, n)) = 1
  beta_rank {s n} : s ∈ Icc 0 1 → len n = 1 → AngleRank (fun z => beta (s, z)) n
  beta_one {n} : len n = 1 → beta (1, n) = n

/-! ## Metric pullback -/

section
variable {p v : X 4}

lemma det_of_kernel {F : X 4 → X 4} (h : ∀ v, fderiv ℝ F p v = 0 → v = 0) :
    (jac F p).det ≠ 0 := by
  refine Mat.det_ne_of_ker ?_
  simpa only [jac_mv] using h

lemma kernel_of_det {F : X 4 → X 4} (h : (jac F p).det ≠ 0)
    (hv : fderiv ℝ F p v = 0) : v = 0 :=
  Mat.mv_injective h ((jac_mv ..).trans (hv.trans (Mat.mv_zero _).symm))

lemma surj_of_det {F : X 4 → X 4} (h : (jac F p).det ≠ 0) :
    Function.Surjective (fderiv ℝ F p) := by
  simpa only [Function.Surjective, jac_mv] using Mat.mv_surjective h

variable {g : X 4 → Mat 4} {x : X 4} {f : X 4 → X 4}

lemma gradCov_dot (f : X 4 → ℝ) (x v : X 4) : gradCov f x ⬝ᵥ v = fderiv ℝ f x v :=
  (dotProduct_comm ..).trans (fderiv_eq_sum f x v).symm

lemma vac_congr {g' : X 4 → Mat 4} (he : g' =ᶠ[𝓝 x] g) (h : ric g x = 0) : ric g' x = 0 :=
  (ric_congr he).trans h

lemma vac_pull (hg : MetricAt 2 g (f x)) (hf : CAt 3 f x) (hd : (jac f x).det ≠ 0)
    (hv : ric g (f x) = 0) : ric (pullMetric f g) x = 0 := by
  rw [ric_pull hg hf hd, hv, Mat.zero_pull]

end

/-! ## Automation -/

attribute [scoped estimate f] DifferentiableAt ContinuousAt

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

attribute [scoped est] CAt.diff1

@[scoped est] lemma cont0 (h : CAt 0 f x) : ContinuousAt f x := h.continuousAt

lemma smooth (k : ℕ∞) (f : E → F) (x : E) (h : CAt k f x := by est) :
    CAt k f x := h

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma near (f : E → F) (x : E) (h : ContinuousAt f x := by est) :
    Tendsto f (𝓝 x) (𝓝 (f x)) := h

end

variable {k : ℕ∞} {x : X 4}

/-! ## Smooth profiles -/

@[scoped est] lemma step_C (a b t : ℝ) : CAt k (step a b) t :=
  (step_contDiff a b).contDiffAt

variable {a b t : ℝ}

lemma step_deriv (hab : a < b) (t : ℝ) : 0 ≤ deriv (step a b) t :=
  (step_mono hab).deriv_nonneg

@[scoped est] lemma step_moves (a b t v : ℝ) :
    Moves (step a b) t v (step a b t) (v * deriv (step a b) t) :=
  Moves.of_has (step_C a b t).diff1.hasDerivAt.hasFDerivAt

@[scoped est] lemma exp_moves (t v : ℝ) :
    Moves Real.exp t v (Real.exp t) (v * Real.exp t) :=
  Moves.of_has (Real.hasDerivAt_exp t).hasFDerivAt

/-! ## Radii and angles -/

@[scoped est] lemma ang_C {d : ℕ} {x : X d} (h : x ≠ 0) : CAt k ang x :=
  contDiffAt_ang h

@[scoped est] lemma ret_C (hx : ret x < 0) : CAt k ret x := Opt.contDiffAt_ret hx
@[scoped est] lemma uncY_C (hx : ret x < 0) : CAt k uncY x := Opt.contDiffAt_uncY hx

lemma phys_metric {g : X 4 → Mat 4} (hx : ret x < 0) (hy : 0 < uncY x) (h : MetricAt k g x) :
    MetricAt k (Opt.phys g) x :=
  h.conformal (f := fun y => (uncY y)⁻¹ ^ 2)
    (((uncY_C hx).inv hy.ne').pow 2) (by positivity)

@[scoped est] lemma ret_moves (hx : ret x < 0) (v : X 4) :
    Moves ret x v (ret x) (Opt.du x ⬝ᵥ v) :=
  ⟨(ret_C hx).diff1, rfl, Opt.fderiv_ret ..⟩

@[scoped est] lemma uncY_moves (hx : ret x < 0) (v : X 4) :
    Moves uncY x v (uncY x) (Opt.dy x ⬝ᵥ v) :=
  ⟨(uncY_C hx).diff1, rfl, Opt.fderiv_uncY ..⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R : ℝ} {n : X 3}
variable {f g : E → ℝ} {b : E → X 3} {x v : E}

@[scoped est] lemma project_C (hf : CAt k f x) (hg : CAt k g x) (hb : CAt k b x) :
    CAt k (fun y => projectBasic (f y) (g y) (b y)) x := by
  unfold projectBasic; est

@[scoped est] lemma project_moves {u w : ℝ} {d : X 3}
    (hf : Moves f x v t u) (hg : Moves g x v R w) (hb : Moves b x v n d) :
    Moves (fun y => projectBasic (f y) (g y) (b y)) x v (projectBasic t R n)
      (X.cons (t*w + u*R) (-t • d + -u • n)) :=
  (hf.mul hg).cons (hf.neg.smul hb)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref

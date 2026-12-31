module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Stencil

/-!
# Basic tools on the cores

Preliminaries for the Slab functional reduction (gsoft), including:

* `yValid`, `hValid`: pre-Hilbert rules.
* `y_pool`, `h_pool`, `cost_pool`: L² envelopes.
* Geometry including NSA estimates such as `local_bound` for use with
  `ugrow` or `slab_bound`.
* `penalty_rule`, `symp_rule`, `incl_rule` and estimates.
* `ibp` using a compactly supported flux.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Dot product dominating the square of the norm (sup norms in our examples). -/
structure Dot (p : A → A → ℝ) : Prop where
  left (c : ℝ) (x y z : A) : p (c • x + y) z = c * p x z + p y z
  symm (x y : A) : p x y = p y x
  lower (x : A) : ‖x‖^2 ≤ p x x

namespace Dot

variable {p : A → A → ℝ} (h : Dot p)

include h

theorem right (c : ℝ) (x y z : A) : p x (c • y + z) = c * p x y + p x z := by
  rw [h.symm, h.left, h.symm y, h.symm z]

theorem nonneg (x : A) : 0 ≤ p x x := (sq_nonneg _).trans (h.lower x)

theorem prod {q : B → B → ℝ} (k : Dot q) :
    Dot (fun a b : A × B => p a.1 b.1 + q a.2 b.2) where
  left c x y z := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, h.left, k.left]
    ring
  symm x y := congrArg₂ _ (h.symm ..) (k.symm ..)
  lower x := by
    rw [Prod.norm_def]
    rcases max_choice ‖x.1‖ ‖x.2‖ with e|e <;> rw [e]
    · exact (h.lower _).trans (le_add_of_nonneg_right (k.nonneg _))
    · exact (k.lower _).trans (le_add_of_nonneg_left (h.nonneg _))

theorem pi (ι : Type) [Fintype ι] [Nonempty ι] :
    Dot (fun a b : ι → A => ∑ i, p (a i) (b i)) where
  left c x y z := by
    simp only [Pi.add_apply, Pi.smul_apply, h.left, Finset.sum_add_distrib, Finset.mul_sum]
  symm x y := Finset.sum_congr rfl fun _ _ => h.symm ..
  lower x := by
    rw [Probe.pi x]
    exact (h.lower _).trans (Finset.single_le_sum (f := fun i => p (x i) (x i))
      (fun _ _ => h.nonneg _) (Finset.mem_univ _))

theorem line (x : A) : Line (fun _ => True) (p x) :=
  fun c _ _ _ _ => h.right c x ..

theorem line' (y : A) : Line (fun _ => True) (fun x => p x y) :=
  fun c _ _ _ _ => h.left c ..

theorem zero_left (x : A) : p 0 x = 0 := (h.line' x).zero trivial

theorem zero_right (x : A) : p x 0 = 0 := (h.line x).zero trivial

variable [FiniteDimensional ℝ A]

def clm (h : Dot p) : A →L[ℝ] A →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mk₂ ℝ p
      (fun _ _ n => (h.line' n).add trivial trivial)
      (fun c _ n => (h.line' n).smul trivial c trivial)
      (fun m _ _ => (h.line m).add trivial trivial)
      (fun c m _ => (h.line m).smul trivial c trivial)))

theorem bound (x y : Hy A) : p x y ≲ ‖x‖ * ‖y‖ := by
  have e : Ev (|p x y| ≤ ‖clm h‖ * ‖x‖ * ‖y‖) :=
    .of_forall ((clm h).le_opNorm₂ x y)
  ugrow [e]

theorem size (x : Hy A) : p x x ≐ ‖x‖^2 := by
  have e : Ev (‖x‖^2 ≤ p x x) := .of_forall (h.lower _)
  ugrow [e, h.bound x x]

theorem test {f g : X3 → A} {U : Set X3} (hf : Test U f) (hg : Test U g) :
    Test U (fun x => p (f x) (g x)) := by
  refine hf.via (.of (((clm h).contDiff.comp hf.smooth).clm_apply hg.smooth)) ?_
  intro x hx
  rw [hx]
  exact h.zero_left _

end Dot

theorem dot_real : Dot (fun x y : ℝ => x * y) where
  left _ _ _ _ := by rw [smul_eq_mul]; ring
  symm := mul_comm
  lower x := le_of_eq ((sq_abs x).trans (sq x))

theorem dotX : Dot (fun x y : X3 => x ⬝ᵥ y) := dot_real.pi I3

theorem dotSmear : Dot smearDot := dot_real.prod dotX

theorem dotM : Dot mdot := dotX.pi I3

theorem dotY : Dot ydot := by
  unfold ydot
  simp only [add_assoc]
  exact dotM.prod ((dotM.pi I3).prod dotM)

theorem dotH : Dot hdot := dotSmear.prod (dotSmear.pi I3)

variable {U : Set X3} {f : X3 → A}

theorem Test.norm_sq (h : Test U f) : Integrable (fun x => ‖f x‖^2) := by
  have c : Continuous (fun x => ‖f x‖^2) := h.smooth.continuous.norm.pow 2
  exact c.integrable_of_hasCompactSupport (h.cpt.comp_left (g := fun x => ‖x‖^2) (by simp))

variable [FiniteDimensional ℝ A] {p : A → A → ℝ}

theorem Dot.integral_size (h : Dot p) {U : Hy (Set X3)} {f : Hy (X3 → A)}
    (hf : Ev (Test U f)) :
    (∫ x, p (f x) (f x)) ≐ ltwo f ^ 2 := by
  constructor
  · apply Pool.integral
    pool_with [Pool.ltwo_bound (hf.mono fun hi => hi.norm_sq)]
    intro x t k
    ugrow [k, h.size (f x)]
  · apply Bound.of_le (.of_forall (sq_nonneg _))
    filter_upwards [hf] with i hi
    rw [ltwo, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact integral_mono hi.norm_sq (h.test hi hi).integrable (fun x => h.lower _)

variable {α : Type} [AddCommGroup α] [Module ℝ α]

theorem Core.valid_integral (c : Core α) (d : LinearDomain c.ok) (v : α → X3 → A)
    (h : Dot p) (t : ∀ ⦃u⦄, c.ok u → Test U (v u))
    (l : Line c.ok v) (e : c.dot = fun u w => ∫ x, p (v u x) (v w x)) : c.Valid := by
  refine c.valid d ?_ ?_ ?_
  · intro u w _ _
    rw [e]
    exact integral_congr_ae (.of_forall fun x => h.symm ..)
  · intro u _
    rw [e]
    exact integral_nonneg fun _ => h.nonneg _
  · intro w hw a u₁ u₂ h₁ h₂
    simp only [e, l a h₁ h₂, Pi.add_apply, Pi.smul_apply, h.left]
    rw [integral_add ((h.test (t h₁) (t hw)).integrable.const_mul a)
      (h.test (t h₂) (t hw)).integrable, integral_const_mul, smul_eq_mul]

theorem Dot.ι_size (h : Dot p) {c : Hy (Core α)} (hc : Ev c.Valid)
    {u : Hy α} (hu : Ev (c.ok u)) {U : Hy (Set X3)} {f : Hy (X3 → A)}
    (hf : Ev (Test U f)) (e : Ev (c.dot u u = ∫ x, p (f x) (f x))) :
    ‖c.ι u‖ ≐ ltwo f := by
  have k : Ev (‖c.ι u‖^2 = c.dot u u) := by
    filter_upwards [hc, hu] with i hi ui
    rw [← hi.inner ui ui, real_inner_self_eq_norm_sq]
  ugrow [k, e, h.integral_size hf]

end

/-! ## Geometry of the ball -/

section

variable (x : X3) (m : ℝ)

theorem rad_nonneg : 0 ≤ rad x := Real.sqrt_nonneg _

theorem rad_sq : rad x ^ 2 = x ⬝ᵥ x := Real.sq_sqrt (dotX.nonneg _)

theorem norm_le_rad : ‖x‖ ≤ rad x := Real.le_sqrt_of_sq_le (dotX.lower x)

theorem R_pos : 0 < R x := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (dotX.nonneg _))

theorem R_sq : R x ^ 2 = 1 + x ⬝ᵥ x :=
  Real.sq_sqrt (add_nonneg zero_le_one (dotX.nonneg _))

theorem one_le_R : 1 ≤ R x := Real.le_sqrt_of_sq_le (by
  rw [one_pow]
  exact le_add_of_nonneg_right (dotX.nonneg _))

theorem rad_le_R : rad x ≤ R x :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)

theorem z_le_one : z m x ≤ 1 :=
  sub_le_self 1 (mul_nonneg (by positivity) (dotX.nonneg _))

theorem ℓ_le : ℓ m x ≤ R x := mul_le_of_le_one_right (R_pos x).le (z_le_one x m)

variable {x m}

theorem rad_pos (hx : x ≠ 0) : 0 < rad x := (norm_pos_iff.mpr hx).trans_le (norm_le_rad x)

theorem z_pos (hx : x ∈ ball m) : 0 < z m x := hx

theorem ℓ_pos (hx : x ∈ ball m) : 0 < ℓ m x := mul_pos (R_pos _) (z_pos hx)

theorem rad_zero : rad 0 = 0 := by simp [rad]

private theorem smooth_dot : ContDiff ℝ ∞ (fun x : X3 => x ⬝ᵥ x) :=
  ((Dot.clm dotX).contDiff.clm_apply contDiff_id)

theorem rad_cont : Continuous rad := smooth_dot.continuous.sqrt

theorem smooth_rad (h : 0 < rad x) : ContDiffAt ℝ ∞ rad x :=
  smooth_dot.contDiffAt.sqrt ((rad_sq x).symm ▸ (pow_pos h 2).ne')

theorem smooth_R : ContDiff ℝ ∞ R :=
  (contDiff_const.add smooth_dot).sqrt fun x => (Real.sqrt_pos.mp (R_pos x)).ne'

theorem smooth_z (m : ℝ) : ContDiff ℝ ∞ (z m) :=
  contDiff_const.sub (contDiff_const.mul smooth_dot)

theorem smooth_ℓ (m : ℝ) : ContDiff ℝ ∞ (ℓ m) :=
  smooth_R.mul (smooth_z m)

theorem fine_ℓ_inv (m : ℝ) : Fine (ball m) (fun x => (ℓ m x)⁻¹) :=
  fun _ hx => (smooth_ℓ m).contDiffAt.inv (ℓ_pos hx).ne'

theorem compact_rad_le (t : ℝ) : IsCompact {x | rad x ≤ t} :=
  (isCompact_closedBall (0 : X3) t).of_isClosed_subset
    (isClosed_le rad_cont continuous_const)
    fun x hx => Metric.mem_closedBall.mpr ((dist_zero_right x).le.trans ((norm_le_rad x).trans hx))

theorem fill_compact : IsCompact fill := compact_rad_le _

theorem probeBall_compact : IsCompact probeBall := compact_rad_le _

theorem ball_open (m : ℝ) : IsOpen (ball m) :=
  isOpen_lt continuous_const (smooth_z m).continuous

theorem exterior_open (m : ℝ) : IsOpen (exterior m) :=
  (ball_open m).sdiff fill_compact.isClosed

theorem exterior_sub (m : ℝ) : exterior m ⊆ ball m := Set.sdiff_subset

private theorem soft_eq_one (hx : rad x ≤ 1) : softRad x = 1 := by
  rw [softRad, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem softRad_ge (x : X3) : 1 ≤ softRad x := by
  rcases le_total (rad x) 1 with h|h
  · exact (soft_eq_one h).ge
  · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr h))

theorem softRad_eq (hx : 1.5 ≤ rad x) : softRad x = rad x := by
  rw [softRad, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem soft_pos (x : X3) : 0 < 2 * softRad x :=
  mul_pos (by norm_num) (one_pos.trans_le (softRad_ge x))

theorem ψ_ge (x : X3) : 1 ≤ ψ x := le_add_of_nonneg_right (one_div_nonneg.mpr (soft_pos _).le)

theorem ψ_pos (x : X3) : 0 < ψ x := one_pos.trans_le (ψ_ge x)

theorem smooth_softRad : ContDiff ℝ ∞ softRad := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : rad x < 1
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((rad_cont.continuousAt.eventually (gt_mem_nhds h)).mono
        fun _ hy => soft_eq_one (le_of_lt hy))
  have hi := (smooth_rad (one_pos.trans_le (not_lt.mp h))).sub (contDiffAt_const (c := (1:ℝ)))
  exact contDiffAt_const.add ((Real.smoothTransition.contDiff.contDiffAt.comp _
    (contDiffAt_const.mul hi)).mul hi)

theorem smooth_ψ : ContDiff ℝ ∞ ψ := contDiff_const.add (contDiff_const.div
  (contDiff_const.mul smooth_softRad) fun x => (soft_pos x).ne')

variable (U : Set X3)

private theorem dot_stencil :
    Stencil U (fun x => x ⬝ᵥ x) false (fun x i => 2 * x i) := by
  apply usingStencil U (fun x => x ⬝ᵥ x)
  · unfold dotProduct
    stencil []
  · simp only [Finset.sum_add_distrib, Pi.single_apply]
    intro h
    simpa only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, two_mul, Bool.or_false] using h

theorem stencil_z (m : ℝ) :
    Stencil U (z m) false (fun x i => -m^2 / 2 * x i) := by
  apply usingStencil U (z m)
  · unfold z
    stencil [dot_stencil U]
  · intro h
    refine ⟨h.fine, fun x hx i => ?_, by simp⟩
    rw [h.pd_eq hx]
    ring

theorem stencil_R :
    Stencil U R false (fun x i => x i / R x) := by
  have e := (Stencil.of_global U smooth_R).square
  refine ⟨.of smooth_R, fun x hx i => ?_, by simp⟩
  have f := e.eval hx
  rw [show (fun x => R x ^ 2) = _ from funext R_sq,
    ((Stencil.const U (1:ℝ)).add (dot_stencil U)).eval hx] at f
  have k := congrFun f i
  apply (eq_div_iff (R_pos x).ne').mpr
  change D R x i * R x = _
  linarith

variable {U}

theorem Stencil.inv {f : X3 → ℝ} {d} (h : Stencil U f false d)
    (nz : ∀ x ∈ U, f x ≠ 0) :
    Stencil U (fun x => (f x)⁻¹) false (fun x i => -((f x)^2)⁻¹ * d x i) := by
  refine ⟨fun x hx => (h.fine x hx).inv (nz x hx), fun x hx i => ?_, by simp⟩
  unfold pd
  have e := ((hasDerivAt_inv (nz x hx)).comp_hasFDerivAt x (h.diff hx).hasFDerivAt).fderiv
  rw [Function.comp_def] at e
  rw [e, ← h.pd_eq hx]
  rfl

theorem stencil_lead (hu : U ⊆ ball m) :
    Stencil U (lead m) false (fun x i =>
      -lead m x i • lead m x + (-m^2 / 2 / z m x) • Pi.single i 1) := by
  apply usingStencil U (fun x => (-m^2 / 2 * (z m x)⁻¹) • x)
  · stencil [(stencil_z U m).inv fun _ hx => (z_pos (hu hx)).ne']
  · unfold lead
    simp only [div_eq_mul_inv]
    intro h
    refine ⟨h.fine, fun x hx i => ?_, by simp⟩
    rw [h.pd_eq hx, Pi.smul_apply, smul_eq_mul, smul_smul, ← inv_pow]
    ring_nf

theorem stencil_rad (hu : ∀ x ∈ U, 0 < rad x) :
    Stencil U rad false (fun x i => x i / rad x) := by
  have k : Fine U rad := fun x hx => smooth_rad (hu x hx)
  refine ⟨k, fun x hx i => ?_, by simp⟩
  have f := (Stencil.of_fine k).square.eval hx
  rw [show (fun x => rad x ^ 2) = _ from funext rad_sq, (dot_stencil U).eval hx] at f
  have e := congrFun f i
  apply (eq_div_iff (hu x hx).ne').mpr
  change D rad x i * rad x = _
  linarith

theorem D_ψ (hx : 1.5 < rad x) :
    D ψ x = fun i => - x i / (2 * rad x ^ 3) := by
  let u := {x | 1.5 < rad x}
  have hr : ∀ x ∈ u, 0 < rad x := fun _ h => (by norm_num : (0:ℝ) < 1.5).trans h
  have e : ψ =ᶠ[𝓝 x] (fun y => 1 + (2 * rad y)⁻¹) :=
    (rad_cont.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => by
      simp only [ψ, softRad_eq (le_of_lt hy), one_div]
  have s := ((Stencil.const u (1:ℝ)).add
    (((Stencil.const u (2:ℝ)).mul (stencil_rad hr)).inv
      fun y hy => (mul_pos (by norm_num) (hr y hy)).ne'))
  rw [D_congr e, s.eval hx]
  funext i
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

end

section

variable (x : Hy X3)

theorem rad_bound :
    (rad x ≐ ‖x‖) ∧ (R x ≐ 1 + rad x) ∧ Ev (0 ≤ rad x) := by
  have h : Ev (0 ≤ rad x) := .of_forall (rad_nonneg x)
  have k : Ev (rad x ^ 2 = x ⬝ᵥ x) := .of_forall (rad_sq x)
  have j : Ev (R x ^ 2 = 1 + x ⬝ᵥ x) := .of_forall (R_sq x)
  ugrow [dotX.size x, h, k, j]

theorem ψ_bound : ψ x ≐ 1 := by
  have h : Ev (1 ≤ softRad x) := .of_forall (softRad_ge x)
  unfold ψ
  ugrow [h]

theorem Dψ_bound : ‖D ψ x‖ ≲ 1 / R x ^ 2 := by
  by_cases hx : Ev (rad x ≤ 1.5)
  · obtain ⟨C, hC⟩ := (compact_rad_le 1.5).exists_bound_of_continuousOn (f := D ψ)
      (fun _ _ => (smoothAt_D smooth_ψ.contDiffAt).continuousAt.continuousWithinAt)
    have k : Ev (‖D ψ x‖ ≤ C) := hx.mono (hC x)
    ugrow [rad_bound x, hx, k]
  · have k : Ev (1.5 < rad x) := by ugrow [hx]
    have e : Ev (D ψ x = fun i => -x i / (2 * rad x ^ 3)) := k.mono D_ψ
    slab_bound [e, k, rad_bound x]

variable {x} {m : Hy ℝ}

theorem in_ball (hm : m * rad x ≺ 1) : Ev (x ∈ ball m) ∧ (z m x ≐ 1) := by
  have k : Ev (rad x ^ 2 = x ⬝ᵥ x) := .of_forall (rad_sq x)
  change Ev (0 < z m x) ∧ _
  unfold z
  ugrow [hm, k]

theorem local_bound (hm : m ≲ 1) (hx : Ev (x ∈ ball m)) :
    (m * R x ≲ 1) ∧ (1 ≲ R x) ∧ (‖x‖ ≲ R x) ∧ Ev (0 < z m x) ∧ (z m x ≲ 1) ∧
      Ev (ℓ m x = R x * z m x) := by
  have k : Ev (rad x ^ 2 = x ⬝ᵥ x) := .of_forall (rad_sq x)
  have e : Ev (ℓ m x = R x * z m x) := .of_forall rfl
  have ez : Ev (z m x = 1 - (m^2 / 4) * (x ⬝ᵥ x)) := .of_forall rfl
  change Ev (0 < z m x) at hx
  ugrow [rad_bound x, hm, hx, k, e, ez]

theorem lead_bound (hm : m ≲ 1) (hx : Ev (x ∈ ball m)) : ‖lead m x‖ ≲ 1 / ℓ m x := by
  unfold lead
  vgrow [local_bound hm hx]

theorem Dlead_bound (hm : m ≲ 1) (hx : Ev (x ∈ ball m)) :
    ‖D (lead m) x‖ ≲ 1 / ℓ m x ^ 2 := by
  have e := hx.mono fun k => (stencil_lead (Set.Subset.refl _)).eval k
  have s (i : I3) : (Pi.single i 1 : X3) = fun j => if j = i then 1 else 0 :=
    funext fun _ => Pi.single_apply ..
  simp only [s] at e
  slab_bound [e, local_bound hm hx, lead_bound hm hx]

end

/-! ## Phase and smearing cores -/

section

variable {U V : Set X3} {m : ℝ}

namespace PairTest

variable {u v : FieldPair}

theorem mono (h : PairTest U u) (hv : U ⊆ V) : PairTest V u := ⟨h.toTest.mono hv, h.sym⟩

theorem zero : PairTest U 0 := ⟨.zero, fun _ => ⟨Matrix.isSymm_zero, Matrix.isSymm_zero⟩⟩

theorem add (h : PairTest U u) (k : PairTest U v) : PairTest U (u + v) :=
  ⟨h.toTest.add k.toTest, fun x =>
    ⟨(h.sym x).1.add (k.sym x).1, (h.sym x).2.add (k.sym x).2⟩⟩

theorem smul (h : PairTest U u) (c : ℝ) : PairTest U (c • u) :=
  ⟨h.toTest.smul c, fun x => ⟨(h.sym x).1.smul c, (h.sym x).2.smul c⟩⟩

theorem mix (h : PairTest U u) (c : ℝ) (k : PairTest U v) : PairTest U (c • u + v) :=
  (h.smul c).add k

theorem domain : LinearDomain (PairTest U) := ⟨zero, fun c _ _ h k => mix h c k⟩

end PairTest

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem line_D (U : Set X3) : Line (Test (A := A) U) D := by
  intro c f g hf hg
  funext x i
  exact (pd_add ((hf.smul c).diff x) (hg.diff x)).trans (congrArg (· + _) (pd_const_smul c))

theorem Test.full {f : X3 → A} (h : Test (exterior m) f) : Test (ball m) f :=
  h.mono (exterior_sub m)

theorem PairTest.full {u} (h : PairTest (exterior m) u) : PairTest (ball m) u :=
  h.mono (exterior_sub m)

theorem test_yval_sub (hU : U ⊆ ball m) {u : FieldPair} (h : Test U u) :
    Test U (yval m u) := by
  unfold yval
  stencil [h, (fine_ℓ_inv m).mono hU]

theorem test_hval_sub (hU : U ⊆ ball m) {ξ : Smearing} (h : Test U ξ) :
    Test U (hval m ξ) := by
  unfold hval
  stencil [h, (fine_ℓ_inv m).mono hU]

theorem test_yval {u} (h : Test (ball m) u) : Test (ball m) (yval m u) := test_yval_sub .rfl h

theorem test_hval {ξ} (h : Test (ball m) ξ) : Test (ball m) (hval m ξ) := test_hval_sub .rfl h

theorem line_yval (m : ℝ) (U : Set X3) : Line (Test U) (yval m) := by
  intro c u v hu hv
  funext x
  unfold yval
  refine Prod.ext ?_ (Prod.ext (congrFun (line_D U c hu.fst hv.fst) x) rfl)
  exact (smul_add _ _ _).trans (congrArg (· + _) (smul_comm _ c _))

theorem line_hval (m : ℝ) (U : Set X3) : Line (Test U) (hval m) := by
  intro c ξ η hξ hη
  funext x
  unfold hval
  refine Prod.ext ?_ (congrFun (line_D U c hξ hη) x)
  exact (smul_add _ _ _).trans (congrArg (· + _) (smul_comm _ c _))

theorem yValid (m : ℝ) : (yCore m).Valid :=
  (yCore m).valid_integral PairTest.domain (yval m) dotY
    (fun _ h => test_yval (PairTest.toTest h))
    (fun c _ _ h k => line_yval _ _ c (PairTest.toTest h) (PairTest.toTest k)) rfl

theorem hValid (m : ℝ) : (hCore m).Valid :=
  (hCore m).valid_integral Test.domain (hval m) dotH (fun _ => test_hval) (line_hval _ _) rfl

theorem eValid (m : ℝ) : (eCore m).Valid :=
  (eCore m).valid_integral Test.domain (hval m) dotH
    (fun _ h => test_hval (Test.full h)) (line_hval _ _) rfl

variable {ξ : Smearing}

theorem e_norm (h : Test (exterior m) ξ) : ‖(eCore m).ι ξ‖ = ‖(hCore m).ι ξ‖ := by
  rw [(eValid m).norm h, (hValid m).norm h.full]; rfl

theorem incl_rule (h : Test (exterior m) ξ) : incl m ((eCore m).ι ξ) = (hCore m).ι ξ :=
  (eValid m).map_rule (fun c _ _ k l => (hValid m).lin c (Test.full k) (Test.full l))
    (K := 1) (fun _ k => by rw [one_mul, e_norm k]) h

theorem incl_norm (x : He m) : ‖incl m x‖ = ‖x‖ :=
  (eValid m).induct (isClosed_eq (incl m).continuous.norm continuous_id.norm)
    (fun _ h => by rw [incl_rule h, id_eq, e_norm h]) x

theorem norm_incl (m : ℝ) : ‖incl m‖ ≤ 1 :=
  (incl m).opNorm_le_bound zero_le_one fun x => by rw [incl_norm, one_mul]

end

section

variable {m : Hy ℝ} {u : Hy FieldPair} {ξ : Hy Smearing}

theorem y_size (h : Ev (PairTest (ball m) u)) : ‖(yCore m).ι u‖ ≐ ltwo (yval m u) :=
  dotY.ι_size (.of_forall (yValid m)) h (h.mono fun k => test_yval k.toTest) (.of_forall rfl)

theorem h_size (h : Ev (Test (ball m) ξ)) : ‖(hCore m).ι ξ‖ ≐ ltwo (hval m ξ) :=
  dotH.ι_size (.of_forall (hValid m)) h (h.mono test_hval) (.of_forall rfl)

theorem y_pool (h : Ev (PairTest (ball m) u)) :
    Pool fun x t => ‖yval m u x‖ ≲ ‖(yCore m).ι u‖ * t := by
  pool_with [Pool.ltwo_bound (h.mono fun k => (test_yval k.toTest).norm_sq)]
  intro x t k; ugrow [k, y_size h]

theorem h_pool (h : Ev (Test (ball m) ξ)) :
    Pool fun x t => ‖hval m ξ x‖ ≲ ‖(hCore m).ι ξ‖ * t := by
  pool_with [Pool.ltwo_bound (h.mono fun k => (test_hval k).norm_sq)]
  intro x t k; ugrow [k, h_size h]

end

/-! ### The weighted norms -/

section

variable {m : ℝ} {ξ : Smearing} {x : X3}

theorem size2_off (h : Test (ball m) ξ) (hx : x ∉ ball m) : size2 m ξ x = 0 := by
  rw [size2, (test_hval h).eq_zero hx, h.der.der.eq_zero hx,
    norm_zero, norm_zero, mul_zero, add_zero]

theorem size2_cont (h : Test (ball m) ξ) : Continuous (size2 m ξ) := by
  have k := (test_hval h).smooth.continuous
  apply Continuous.add _ h.der.der.smooth.continuous.norm
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ ball m
  · exact ((fine_ℓ_inv m) _ hp).continuousAt.mul k.continuousAt.norm
  · apply continuousAt_const (y := (0:ℝ)) |>.congr
    exact ((test_hval h).off hp).mono fun y hy => by simp [hy]

theorem size2_cpt (h : Test (ball m) ξ) : HasCompactSupport (size2 m ξ) :=
  ((test_hval h).cpt.norm.mul_left).add h.der.der.cpt.norm

theorem mul_norm_sq {f g : X3 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : HasCompactSupport g) : Integrable (fun x => ‖f x * g x‖^2) := by
  have c : Continuous (fun x => ‖f x * g x‖^2) := (hf.mul hg).norm.pow 2
  apply c.integrable_of_hasCompactSupport
  have k : HasCompactSupport (f * g) := h.mul_left
  exact k.comp_left (g := fun y => ‖y‖^2) (by simp)

theorem cost_sq (h : Test (ball m) ξ) :
    Integrable (fun x => ‖R x * size2 m ξ x‖^2) :=
  mul_norm_sq smooth_R.continuous (size2_cont h) (size2_cpt h)

theorem test_weight {U : Set X3} (h : Test U ξ) : Test U (fun x => R x • ξ x) := by
  stencil [h, smooth_R]

theorem ltwo_smul {α E : Type} [MeasureSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : α → E) : ltwo (c • f) = |c| * ltwo f := by
  simp only [ltwo, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem size2_smul (h : Test (ball m) ξ) (c : ℝ) (x : X3) :
    size2 m (c • ξ) x = |c| * size2 m ξ x := by
  simp only [size2, (line_hval m _).smul Test.zero c h,
    (line_D _).smul Test.zero c h, (line_D _).smul Test.zero c h.der, Pi.smul_apply, norm_smul,
    Real.norm_eq_abs]
  ring

theorem cost_smul (h : Test (ball m) ξ) (c : ℝ) : cost m (c • ξ) = |c| * cost m ξ := by
  have e := ltwo_smul |c| (fun x => R x * size2 m ξ x)
  rw [abs_abs] at e
  rw [cost, cost, ← e]
  exact congrArg ltwo (funext fun x => by rw [Pi.smul_apply, size2_smul h, smul_eq_mul]; ring)

end

section

variable {m : Hy ℝ} {ξ : Hy Smearing} {x : Hy X3}

theorem cost_pool (h : Ev (Test (ball m) ξ)) :
    Pool fun x t => R x * size2 m ξ x ≲ cost m ξ * t := by
  unfold cost
  pool_with [Pool.ltwo_bound (f := fun x => R x * size2 m ξ x) (h.mono cost_sq)]
  intro x t k
  ugrow [k]

theorem weight_pool {U : Hy (Set X3)} (h : Ev (Test U ξ)) :
    Pool fun x t => R x * ‖ξ x‖ ≲ weight ξ * t := by
  unfold weight
  pool_with [Pool.ltwo_bound (h.mono fun k => (test_weight k).norm_sq)]
  intro x t k
  vgrow [k]

/-- Hint unpacking size2. -/
theorem size_info (ξ : Hy Smearing) (hx : Ev (x ∈ ball m)) :
    (‖hval m ξ x‖ ≲ size2 m ξ x * ℓ m x) ∧
      (‖D (D ξ) x‖ ≲ size2 m ξ x) := by
  have e := hx.mono ℓ_pos
  unfold size2
  ugrow [e]

theorem caseEv (p : Hy Prop) : Ev p ∨ Ev (¬p) :=
  ev_or.mp (.of_forall (Classical.em p))

theorem h_cost (h : Ev (Test (ball m) ξ)) : ‖(hCore m).ι ξ‖ ≲ cost m ξ := by
  apply (h_size h).1.trans
  apply Pool.ltwo
  pool_with [cost_pool h]
  intro x t k
  rcases caseEv (x ∈ ball m) with hx | hx
  · have p := hx.mono ℓ_pos
    have e : Ev (ℓ m x ≤ R x) := .of_forall (ℓ_le ..)
    ugrow [k, p, e, size_info ξ hx]
  · have e := h.mp (hx.mono fun hx hi => (test_hval hi).eq_zero hx)
    vgrow [e]

end

/-! ## Penalty and symplectic form -/

section

variable {m : ℝ} {u v : FieldPair}

private theorem penalty_symm (m : ℝ) (u v : FieldPair) :
    penaltyRaw m u v = penaltyRaw m v u :=
  integral_congr_ae (.of_forall fun _ => dotY.symm ..)

private theorem pen_left (h : PairTest (ball m) v) :
    Line (PairTest (ball m)) (fun u => penaltyRaw m u v) := by
  have i {w} (hw : PairTest (ball m) w) := (dotY.test (test_yval hw.toTest)
    (test_yval h.toTest)).integrable.integrableOn (s := fill)
  intro c u w hu hw
  simp only [penaltyRaw, line_yval m _ c hu.toTest hw.toTest,
    Pi.add_apply, Pi.smul_apply, dotY.left]
  rw [integral_add ((i hu).const_mul c) (i hw), integral_const_mul, smul_eq_mul]

private theorem pen_bilin (m : ℝ) :
    Bilin (PairTest (ball m)) (PairTest (ball m)) (penaltyRaw m) := by
  refine ⟨fun _ => pen_left, fun u hu => ?_⟩
  simpa only [penalty_symm m _ u] using pen_left hu

private theorem pen_nonneg (m : ℝ) (u : FieldPair) : 0 ≤ penaltyRaw m u u :=
  integral_nonneg fun _ => dotY.nonneg _

private theorem pen_le (hu : PairTest (ball m) u) :
    penaltyRaw m u u ≤ ‖(yCore m).ι u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, (yValid m).inner hu hu]
  exact setIntegral_le_integral (dotY.test (test_yval hu.toTest)
    (test_yval hu.toTest)).integrable (.of_forall fun _ => dotY.nonneg _)

private theorem pen_bound (m : ℝ) :
    (yCore m).HasForm (yCore m) (penaltyRaw m) (penalty m) ∧ ‖penalty m‖ ≤ 1 := by
  apply (yValid m).form_unit (yValid m) (pen_bilin m)
  intro u hu bu v hv bv
  have iu : penaltyRaw m u u ≤ 1 :=
    (pen_le hu).trans (pow_le_one₀ (norm_nonneg _) bu)
  have iv : penaltyRaw m v v ≤ 1 :=
    (pen_le hv).trans (pow_le_one₀ (norm_nonneg _) bv)
  have e (c : ℝ) := pen_nonneg m (c • u + v)
  simp only [pen_left (PairTest.mix hu _ hv) _ hu hv,
    (pen_bilin m).right hu _ hu hv, (pen_bilin m).right hv _ hu hv,
    penalty_symm m v u, smul_eq_mul] at e
  exact abs_le.mpr ⟨by linarith [e 1], by linarith [e (-1)]⟩

theorem penalty_rule (hu : PairTest (ball m) u) (hv : PairTest (ball m) v) :
    ⟪penalty m ((yCore m).ι u), (yCore m).ι v⟫_ℝ = penaltyRaw m u v := (pen_bound m).1 hu hv

theorem norm_penalty (m : ℝ) : ‖penalty m‖ ≤ 1 := (pen_bound m).2

theorem adj_penalty (m : ℝ) : adj (penalty m) = penalty m :=
  (yValid m).adj_eq_of_inner (yValid m) fun u hu v hv => by
    rw [penalty_rule hu hv, penalty_rule hv hu, penalty_symm]

theorem penalty_pos (x : Y m) : 0 ≤ ⟪penalty m x, x⟫_ℝ := by
  refine (yValid m).induct (p := fun y => 0 ≤ ⟪penalty m y, y⟫_ℝ)
    (isClosed_le continuous_const ((penalty m).continuous.inner continuous_id)) ?_ x
  intro u hu
  rw [penalty_rule hu hu]
  exact pen_nonneg m u

theorem penalty_zero (hu : PairTest (exterior m) u) :
    penalty m ((yCore m).ι u) = 0 := by
  apply (yValid m).inner_ext
  intro v hv
  rw [penalty_rule hu.full hv, inner_zero_left, penaltyRaw]
  rw [setIntegral_congr_fun fill_compact.measurableSet (g := fun _ => 0), integral_zero]
  intro x hx
  beta_reduce
  rw [(test_yval_sub (exterior_sub m) hu.toTest).eq_zero (fun h => h.2 hx), dotY.zero_left]

theorem omega_skew (u v : FieldPair) : omegaRaw u v = -(omegaRaw v u) := by
  rw [omegaRaw, omegaRaw, ← integral_neg]
  exact integral_congr_ae (.of_forall fun x => by
    beta_reduce
    rw [neg_sub, dotM.symm, dotM.symm (u x).1])

private theorem omega_left (h : PairTest (ball m) v) :
    Line (PairTest (ball m)) (fun u => omegaRaw u v) := by
  have i {w} (hw : PairTest (ball m) w) :=
    ((dotM.test hw.snd h.fst).sub' (dotM.test hw.fst h.snd)).integrable
  intro c u w hu hw
  beta_reduce
  unfold omegaRaw
  rw [smul_eq_mul, ← integral_const_mul]
  refine Eq.trans ?_ (integral_add ((i hu).const_mul c) (i hw))
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [dotM.left]
  ring

theorem omega_bilin (m : ℝ) :
    Bilin (PairTest (ball m)) (PairTest (ball m)) omegaRaw :=
  ⟨fun _ => omega_left, fun u hu c v w hv hw => by
    have h := omega_left hu c hv hw
    beta_reduce at h
    rw [omega_skew, h, omega_skew v, omega_skew w, smul_neg, neg_add,
      neg_neg, neg_neg]⟩

end

theorem symp_bound {m : Hy ℝ} (hp : Ev (0 < m)) (hm : m ≲ 1) :
    Ev ((yCore m).HasForm (yCore m) omegaRaw (symp m)) ∧ (‖symp m‖ ≲ m⁻¹) := by
  refine form_bound (.of_forall (yValid m)) (.of_forall (yValid m))
    (.of_forall (omega_bilin m)) ?_
  intro u v hu hv bu bv
  apply Pool.integral
  pool_with [y_pool hu, y_pool hv]
  intro x t k l
  have e := dotM.bound (u x).2 (v x).1
  have f := dotM.bound (u x).1 (v x).2
  rcases caseEv (x ∈ ball m) with hx|hx
  · unfold yval at k l
    vgrow [k, l, bu, bv, hp, local_bound hm hx, e, f]
  · have z := (hu.and hx).mono fun h => (PairTest.toTest h.1).eq_zero h.2
    vgrow [z, e, f]

theorem symp_rule {m : ℝ} (hp : 0 < m) {u v}
    (hu : PairTest (ball m) u) (hv : PairTest (ball m) v) :
    ⟪symp m ((yCore m).ι u), (yCore m).ι v⟫_ℝ = omegaRaw u v :=
  (ev_const.mp (symp_bound (m := m) (.of_forall hp) (by ugrow [])).1) hu hv

theorem adj_symp {m : ℝ} (hp : 0 < m) : adj (symp m) = -symp m :=
  (yValid m).adj_eq_of_inner (yValid m) fun u hu v hv => by
    rw [neg_apply, inner_neg_left, symp_rule hp hu hv,
      symp_rule hp hv hu, omega_skew]

/-! ## Divergence certificates -/

section

variable {U : Set X3} {f g : X3 → ℝ} {X : X3 → X3}

theorem Test.integral_D (hf : Test U f) (i : I3) : (∫ x, D f x i) = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => 1) (g := f) (v := Pi.single i 1)
    (by simp) (by simp only [one_mul]; exact (hf.der.get i).integrable)
    (by simpa only [one_mul] using hf.integrable)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hf.diff _)
  simpa [D] using h

def div3 (X : X3 → X3) (x : X3) : ℝ := ∑ i, D X x i i

theorem test_div (h : Test U X) : Test U (div3 X) := by
  unfold div3
  stencil [h]

theorem integral_div (h : Test U X) : (∫ x, div3 X x) = 0 := by
  unfold div3
  rw [integral_finsetSum _ (fun i _ => ((h.der.get i).get i).integrable)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have s := (Stencil.of_global Set.univ h.smooth).get i
  simpa only [s.eval (Set.mem_univ _)] using (h.get i).integral_D i

/-- A flux certifies equality of integrals; give its stencil directly so
the pointwise polynomial check doesn't need to mention differentiation. -/
theorem ibp (hf : Test U f) (hg : Test U g) (X : X3 → X3) {d}
    (s : Stencil U X true d)
    (e : ∀ x ∈ U, f x - g x = ∑ i, d x i i) : (∫ x, f x) = ∫ x, g x := by
  rw [← sub_eq_zero, ← integral_sub hf.integrable hg.integrable, ← integral_div s.test]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  by_cases hx : x ∈ U
  · rw [e x hx, div3, s.eval hx]
  · rw [hf.eq_zero hx, hg.eq_zero hx, sub_self, (test_div s.test).eq_zero hx]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

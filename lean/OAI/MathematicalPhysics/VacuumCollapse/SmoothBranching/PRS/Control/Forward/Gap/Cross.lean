module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap.Echo
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Changing coordinates and crossing a tube

The reference wave operator is in divergence form. We change variables to
the listening or ray-tube coordinates and multiply the equation by a
constant times the Jacobian. This file gives exact identities for doing so
(including the Piola cancellation), then tools for working on a local
patch with smooth extensions.

Then: the exterior gap estimate, in physical coordinates. Applies `Echo` in ray
coordinates between a narrow initial strip and the test aperture. The
operator and test are pulled back by the coordinate patch; the initial
strip hypothesis is expressed in physical coordinates too.

See PRS III.H.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix FilterAll Ultra.Grow

section

open Ultra WJ Stab.Laser Stab.Laser.Focus
open _root_.Set _root_.Filter MeasureTheory
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Turn

variable {I : Type} [Fintype I]
local notation "U" => I → ℝ

/-- Inverse Jacobian matrix. -/
def J (χ : X → X) (x : X) := (jacmat χ x)⁻¹

/-- Jacobian density. -/
def jac (χ : X → X) (x : X) := |(jacmat χ x).det|

/-- Overall factor on the equation. -/
def vol (s : ℝ) (χ : X → X) (x : X) := s * jac χ x

def pullA (s : ℝ) (χ : X → X) (a : X → Mat 4 4) (x : X) :=
  vol s χ x • (J χ x * a (χ x) * (J χ x)ᵀ)

def pullB (s : ℝ) (χ : X → X) (b : X → Drift I) (x : X) : Drift I :=
  vol s χ x • fun i => ∑ j, J χ x i j • b (χ x) j

/-- Local coordinate requirements for the calculation (to order two). -/
structure Here (χ : X → X) (x : X) : Prop where
  cd : ContDiffAt ℝ 2 χ x
  ne : (jacmat χ x).det ≠ 0

variable {χ κ : X → X} {x : X} {a : X → Mat 4 4} {b : X → Drift I} {s : ℝ}

namespace Here
variable (h : Here χ x)
include h

theorem df : DifferentiableAt ℝ χ x := h.cd.differentiableAt (by decide)
theorem dc : DifferentiableAt ℝ (jacmat χ) x :=
  (h.cd.jacmat (show (1 : ℕ∞ω) + 1 ≤ 2 by decide)).differentiableAt (by decide)

theorem dd : DifferentiableAt ℝ (fun y => (jacmat χ y).det) x :=
  (differentiable_det _).comp x h.dc

theorem nearby : ∀ᶠ y in 𝓝 x, Here χ y := by
  filter_upwards [h.cd.eventually (by decide), h.dd.continuousAt.eventually_ne h.ne] with y c n
  exact ⟨c, n⟩

theorem dj : DifferentiableAt ℝ (J χ) x :=
  (differentiableAt_matrix_inv h.ne).comp x h.dc

theorem signed : ∃ c : ℝ, vol s χ =ᶠ[𝓝 x] (c • fun y => (jacmat χ y).det) := by
  rcases lt_or_gt_of_ne h.ne with q | q
  · refine ⟨-s, ?_⟩
    filter_upwards [h.dd.continuousAt.eventually (gt_mem_nhds q)] with y hy
    simp [vol, jac, abs_of_neg hy]
  · refine ⟨s, ?_⟩
    filter_upwards [h.dd.continuousAt.eventually (lt_mem_nhds q)] with y hy
    simp [vol, jac, abs_of_pos hy]

theorem dv : DifferentiableAt ℝ (vol s χ) x := by
  obtain ⟨c, e⟩ := h.signed (s := s)
  exact (h.dd.const_smul c).congr_of_eventuallyEq e

theorem da (ha : DifferentiableAt ℝ a (χ x)) : DifferentiableAt ℝ (pullA s χ a) x :=
  h.dv.smul ((h.dj.matrix_mul (ha.comp x h.df)).matrix_mul h.dj.matrix_transpose)

theorem slope (i : Fin 4) :
    pd i (vol s χ) x = vol s χ x * (J χ x * pd i (jacmat χ) x).trace := by
  obtain ⟨c, e⟩ := h.signed (s := s)
  rw [e.pd_eq, e.self_of_nhds, pd_const_smul, pd_det h.dc h.ne, Pi.smul_apply, smul_mul_assoc]
  rfl

theorem swap (i j k : Fin 4) :
    pd i (jacmat χ) x k j = pd j (jacmat χ) x k i := by
  have d (i) := (h.cd.pd i (show (1:ℕ∞ω)+1 ≤ 2 by decide)).differentiableAt (by decide)
  rw [← pd_matrix_elem h.dc, ← pd_matrix_elem h.dc]
  simp only [jacmat_apply, pd_apply (d _)]
  rw [pd_comm h.cd]

theorem piola (j : Fin 4) :
    ∑ i, pd i (vol s χ • J χ) x i j = 0 := by
  have d i : pd i (J χ) x = -(J χ x * pd i (jacmat χ) x * J χ x) := pd_matrix_inv h.dc h.ne
  simp only [pd_smul h.dv h.dj, d, h.slope, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  apply sub_eq_zero.mpr
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun n _ => ?_
  rw [h.swap]
  ring

theorem chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hf : DifferentiableAt ℝ f (χ x)) (j : Fin 4) :
    ∑ i, J χ x i j • pd i (f ∘ χ) x = pd j f (χ x) := by
  simp only [pd_comp hf h.df, ← map_smul, ← map_sum]
  apply congrArg (fderiv ℝ f _)
  ext k
  have e : jacmat χ x * J χ x = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.ne)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => arg 2; ext; rw [mul_comm, ← jacmat_apply]
  rw [← Matrix.mul_apply, e]
  simp [Pi.single_apply, Matrix.one_apply]

theorem flux_turn {p : X → Current U} (hp : DifferentiableAt ℝ p (χ x)) :
    flux (fun y => raise ((vol s χ • J χ) y) ((p ∘ χ) y)) x = vol s χ x • flux p (χ x) := by
  have d : DifferentiableAt ℝ (vol s χ • J χ) x := h.dv.smul h.dj
  simp only [flux_eq, pd_bilinear raise d (hp.comp x h.df), Pi.add_apply, Finset.sum_add_distrib,
    raise_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h.piola, zero_smul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h.chain hp]
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rfl

theorem raised {f : X → U} (hf : DifferentiableAt ℝ f (χ x)) :
    raise (J χ x)ᵀ (grad (f ∘ χ) x) = grad f (χ x) := by
  funext j
  exact h.chain hf j

omit h in
lemma raise_mul (A B : Mat 4 4) (p : Current U) : raise (A*B) p = raise A (raise B p) := by
  funext i
  simp only [raise_apply, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem momentum_turn {f : X → U} (hf : DifferentiableAt ℝ f (χ x)) :
    momentum (pullA s χ a) (f ∘ χ) x =
      raise ((vol s χ • J χ) x) (momentum a f (χ x)) := by
  rw [momentum, pullA, ← Matrix.smul_mul, ← Matrix.smul_mul, raise_mul, h.raised hf, raise_mul]
  rfl

theorem advect_turn {f : X → U} (hf : DifferentiableAt ℝ f (χ x)) :
    advect (pullB s χ b x) (grad (f ∘ χ) x) =
      vol s χ x • advect (b (χ x)) (grad f (χ x)) := by
  rw [pullB, map_smul, smul_apply]
  apply congrArg (vol s χ x • ·)
  change (∑ i, (∑ j, J χ x i j • b (χ x) j) *ᵥ grad (f ∘ χ) x i) =
    ∑ j, b (χ x) j *ᵥ grad f (χ x) j
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
  rw [Finset.sum_comm, ← h.raised hf]
  simp_rw [raise_apply, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.transpose_apply]

/-- Pullback identity for the negative divergence-form wave operator. -/
theorem wave [DecidableEq I] {f : X → U}
    (ha : DifferentiableAt ℝ a (χ x)) (hf : ContDiffAt ℝ 2 f (χ x)) :
    wc (divergenceForm (pullA s χ a) (pullB s χ b) 0) (f ∘ χ) x =
      vol s χ x • wc (divergenceForm a b 0) f (χ x) := by
  have e : momentum (pullA s χ a) (f ∘ χ) =ᶠ[𝓝 x]
      fun y => raise ((vol s χ • J χ) y) ((momentum a f ∘ χ) y) := by
    filter_upwards [h.nearby, h.df.continuousAt.eventually (hf.eventually (by decide))]
      with y k d using k.momentum_turn (d.differentiableAt (by decide))
  rw [divergence_eq (h.da ha) (hf.comp x h.cd), divergence_eq ha hf]
  rw [flux_congr e, h.flux_turn (diff_momentum ha hf),
    h.advect_turn (hf.differentiableAt (by decide))]
  simp only [Pi.zero_apply, Matrix.zero_mulVec, add_zero, smul_neg, smul_add]

end Here

theorem from_left (cd : ContDiffAt ℝ 2 χ x) (dk : DifferentiableAt ℝ κ (χ x))
    (left : κ ∘ χ =ᶠ[𝓝 x] id) :
    Here χ x ∧ J χ x = jacmat κ (χ x) := by
  have e : jacmat κ (χ x) * jacmat χ x = 1 := by
    rw [← jacmat_comp dk (cd.differentiableAt (by decide)), left.jacmat_eq, jacmat_id]
  refine ⟨⟨cd, fun h => ?_⟩, Matrix.inv_eq_left_inv e⟩
  apply zero_ne_one (α := ℝ)
  rw [← Matrix.det_one (n := Fin 4), ← e, Matrix.det_mul, h, mul_zero]

/-- Integral substitution, with zero extensions on both sides. -/
theorem integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set X} (hs : MeasurableSet S) (cd : ∀ x ∈ S, DifferentiableAt ℝ χ x) (hi : InjOn χ S)
    {f g : X → E}
    (hf : ∀ y ∉ χ '' S, f y = 0) (hg : ∀ x ∉ S, g x = 0)
    (on : ∀ x ∈ S, jac χ x • f (χ x) = g x) : (∫ y, f y) = ∫ x, g x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hg,
    integral_image_eq_integral_abs_det_fderiv_smul volume hs
      (fun x hx => (cd x hx).hasFDerivAt.hasFDerivWithinAt) hi]
  refine setIntegral_congr_fun hs fun x hx => ?_
  rw [← matCL_jacmat]
  change |LinearMap.det (Matrix.toLin' (jacmat χ x))| • f (χ x) = g x
  rw [LinearMap.det_toLin']
  exact on x hx

/-- A smooth patch to change variables on tests. -/
structure Patch (S T : Set X) (χ κ : X → X) : Prop where
  open_src : IsOpen S
  open_tgt : IsOpen T
  fwd : MapsTo χ S T
  bwd : MapsTo κ T S
  left : LeftInvOn κ χ S
  right : LeftInvOn χ κ T
  cd : ∀ x ∈ S, ContDiffAt ℝ ∞ χ x
  cd' : ∀ y ∈ T, ContDiffAt ℝ ∞ κ y

variable {S T : Set X}

namespace Patch

lemma symm (p : Patch S T χ κ) : Patch T S κ χ :=
  ⟨p.open_tgt, p.open_src, p.bwd, p.fwd, p.right, p.left, p.cd', p.cd⟩

lemma germ (p : Patch S T χ κ) (h : x ∈ S) : κ ∘ χ =ᶠ[𝓝 x] id :=
  Eventually.mono (p.open_src.mem_nhds h) fun _ hx => p.left hx

lemma prop (p : Patch S T χ κ) (h : x ∈ S) :
    Here χ x ∧ J χ x = jacmat κ (χ x) :=
  from_left ((p.cd x h).of_le (by decide))
    ((p.cd' _ (p.fwd h)).differentiableAt (by decide)) (p.germ h)

lemma kernel {k : Set X} (p : Patch S T χ κ) (hk : k ⊆ T) :
    κ '' k = S ∩ χ ⁻¹' k := by
  ext x
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨p.bwd (hk hy), show χ (κ y) ∈ k by rwa [p.right (hk hy)]⟩,
    fun ⟨hx, hy⟩ => ⟨_, hy, p.left hx⟩⟩

lemma make (hs : IsOpen S) (l : LeftInvOn κ χ S) (dc : ∀ x ∈ S, ContDiffAt ℝ ∞ χ x)
    (dk : ∀ x ∈ S, ContDiffAt ℝ ∞ κ (χ x)) :
    Patch S (χ '' S) χ κ := by
  refine ⟨hs, ?_, fun _ hx => mem_image_of_mem χ hx, ?_, l, ?_, dc, ?_⟩
  · refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    have e : κ ∘ χ =ᶠ[𝓝 x] id :=
      Eventually.mono (hs.mem_nhds hx) fun _ hy => l hy
    have hd := (dc x hx).hasStrictFDerivAt (by decide)
    rw [← hd.map_nhds_eq_of_surj]
    · exact image_mem_map (hs.mem_nhds hx)
    · have hi : Function.LeftInverse (fderiv ℝ κ (χ x)) (fderiv ℝ χ x) := by
        intro z
        rw [← ContinuousLinearMap.comp_apply,
          ← fderiv_comp _ ((dk x hx).differentiableAt (by decide)) hd.hasFDerivAt.differentiableAt,
          e.fderiv_eq, fderiv_id]
        rfl
      exact LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hi.injective)
  · rintro _ ⟨x, hx, rfl⟩; rwa [l hx]
  · rintro _ ⟨x, hx, rfl⟩; rw [l hx]
  · rintro _ ⟨x, hx, rfl⟩; exact dk x hx

lemma jac_cd (p : Patch S T χ κ) (h : x ∈ S) : ContDiffAt ℝ ∞ (jac χ) x := by
  obtain ⟨c, e⟩ := (p.prop h).1.signed (s := 1)
  rw [show vol 1 χ = jac χ from funext fun _ => one_mul _] at e
  exact (((p.cd x h).jacmat (by decide)).matrix_det.const_smul c).congr_of_eventuallyEq e

end Patch

/-- A real cosine test. -/
def sound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : X → E) (ψ c : X → ℝ) (z : ℝ) : E := ∫ x, (c x * Real.cos (ψ x + z)) • u x

/-- The phase-corrected test amplitude in source coordinates. -/
def mix (S : Set X) (χ : X → X) (φ ψ c : X → ℝ) (z : ℝ) : X → ℝ :=
  S.indicator fun x => jac χ x * c (χ x) * Real.cos (ψ (χ x) - φ x + z)

structure Receiver (S T : Set X) (χ κ : X → X) (φ ψ c : X → ℝ) : Prop
    extends Patch S T χ κ where
  smooth : ContDiff ℝ ∞ c
  compact : HasCompactSupport c
  supported : tsupport c ⊆ T
  target : ∀ y ∈ tsupport c, ContDiffAt ℝ ∞ ψ y
  source : ∀ x ∈ S, χ x ∈ tsupport c → ContDiffAt ℝ ∞ φ x

namespace Receiver
variable {φ ψ c : X → ℝ} (h : Receiver S T χ κ φ ψ c) (z : ℝ)
include h

lemma room : IsCompact (S ∩ χ ⁻¹' tsupport c) := by
  rw [← h.kernel h.supported]
  exact h.compact.image_of_continuousOn fun y hy =>
    (h.cd' y (h.supported hy)).continuousAt.continuousWithinAt

lemma mix_supp : tsupport (mix S χ φ ψ c z) ⊆ S ∩ χ ⁻¹' tsupport c := by
  refine closure_minimal ?_ h.room.isClosed
  intro x hx
  rw [Function.mem_support, mix] at hx
  by_cases k : x ∈ S
  · rw [indicator_of_mem k] at hx
    exact ⟨k, subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hx))⟩
  · simp [k] at hx

lemma mix_compact : HasCompactSupport (mix S χ φ ψ c z) :=
  h.room.of_isClosed_subset (isClosed_tsupport _) (h.mix_supp _)

lemma mix_germ (k : x ∈ S) : mix S χ φ ψ c z =ᶠ[𝓝 x]
    fun y => jac χ y * c (χ y) * Real.cos (ψ (χ y) - φ y + z) :=
  Eventually.mono (h.open_src.mem_nhds k) fun _ hy => indicator_of_mem hy _

lemma mix_cd : ContDiff ℝ ∞ (mix S χ φ ψ c z) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases k : x ∈ tsupport (mix S χ φ ψ c z)
  · have ⟨kp, kc⟩ := h.mix_supp z k
    have d := ((h.target _ kc).comp x (h.cd x kp)).sub (h.source _ kp kc)
    have t := h.smooth.contDiffAt.comp x (h.cd x kp)
    exact (((h.jac_cd kp).mul t).mul (d.add contDiffAt_const).cos).congr_of_eventuallyEq (h.mix_germ z kp)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp k)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : X → E}

omit h in
lemma sound_int {c ψ : X → ℝ} (hc : Continuous c) (cp : HasCompactSupport c)
    (d : ∀ x ∈ tsupport c, ContinuousAt ψ x)
    (hu : Continuous u) (z : ℝ) :
    Integrable (fun x => (c x * Real.cos (ψ x + z)) • u x) volume := by
  have s : Continuous (fun x => c x * Real.cos (ψ x + z)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases k : x ∈ tsupport c
    · have a : ContinuousAt (fun x => Real.cos (ψ x + z)) x :=
        Real.continuous_cos.continuousAt.comp ((d _ k).add continuousAt_const)
      exact hc.continuousAt.mul a
    · refine continuousAt_const (y := (0:ℝ)) |>.congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp k] with y e
      simp [e]
  exact (s.smul hu).integrable_of_hasCompactSupport cp.mul_right.smul_right

theorem receive (hv : Continuous v)
    (eq : ∀ x ∈ S, χ x ∈ tsupport c → u (χ x) = v x) :
    sound u ψ c z =
      sound v φ (mix S χ φ ψ c z) 0 +
      sound v φ (mix S χ φ ψ c (z+π/2)) (-π/2) := by
  have i (w : ℝ) := sound_int (h.mix_cd w).continuous (h.mix_compact w) (ψ := φ)
    (fun x k => (h.source _ (h.mix_supp w k).1 (h.mix_supp w k).2).continuousAt) hv
  unfold sound
  rw [← integral_add (i _ _) (i _ _)]
  apply Turn.integral h.open_src.measurableSet (fun x hx => (h.prop hx).1.df) h.left.injOn
  · intro y hy
    have k : y ∉ T := fun k => hy ⟨_, h.bwd k, h.right k⟩
    rw [image_eq_zero_of_notMem_tsupport (mt (@h.supported y) k), zero_mul, zero_smul]
  · intro x hx
    simp [mix, hx]
  · intro x hx
    rw [mix, mix, indicator_of_mem hx, indicator_of_mem hx]
    by_cases n : c (χ x) = 0
    · simp [n]
    rw [eq x hx (subset_tsupport _ n), smul_smul, ← add_smul,
      show ψ (χ x) + z = ψ (χ x) - φ x + z + φ x by ring, Real.cos_add, add_zero,
      ← add_assoc _ z, Real.cos_add_pi_div_two, neg_div, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
    congr 1
    ring

end Receiver

theorem tune {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget}
    {u v : Hy (X → E)} {S T : Hy (Set X)} {χ κ : Hy (X → X)} {φ ψ c : Hy (X → ℝ)}
    (h : Ev (Receiver S T χ κ φ ψ c)) (hv : Ev (Continuous v))
    (eq : Ev (∀ x ∈ S, χ x ∈ tsupport c → u (χ x) = v x))
    (tiny : ∀ r z : Hy ℝ, ‖sound v φ (mix S χ φ ψ c r) z‖ ≺[b] 1)
    (z : Hy ℝ) : ‖sound u ψ c z‖ ≺[b] 1 := by
  have e : Ev (sound u ψ c z =
      sound v φ (mix S χ φ ψ c z) 0 +
      sound v φ (mix S χ φ ψ c (z+π/2)) (-π/2)) :=
    filter_all _ => (¡h).receive _ ¡hv ¡eq
  vgrow [e, tiny z 0, tiny (z+π/2) (-π/2)]

/-! ## Jacobian bounds -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy E} {b : Budget}

lemma det {f : Hy (E → Mat 4 4)} (h : SmoothJetAt b 1 f x) :
    SmoothJetAt b 1 (fun y => (f y).det) x := by
  let F : Hy (Equiv.Perm (Fin 4) → E → ℝ) :=
    fun σ y => (↑(Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f y (σ i) i
  simp only [Matrix.det_apply']
  refine JAt.sum (f := F) fun σ _ => ?_
  have k (s : Finset (Fin 4)) : SmoothJetAt b 1 (fun y => ∏ i ∈ s, f y (σ i) i) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact .const (by vgrow [])
    | @insert i s e k =>
      simp only [Finset.prod_insert e]
      let g : Hy (E → Fin 4 → Fin 4 → ℝ) := fun y i j => f y i j
      have d : SmoothJetAt b 1 g x := h
      simpa only [one_mul] using ((d.apply (σ i)).apply i).mul k
  unfold F
  simpa only [one_mul] using (JAt.mul (JAt.const (A := 1)
    (show ‖(↑(Equiv.Perm.sign σ : ℤ) : ℝ)‖ ≲[b] 1 from by ugrow [])) (k Finset.univ))

lemma abs_bound {f : Hy (E → ℝ)} {A : Hy ℝ} (h : SmoothJetAt b A f x) (n : Ev (f x ≠ 0)) :
    SmoothJetAt b A (fun y => |f y|) x := by
  rcases ev_or.mp (n.mono fun l => lt_or_gt_of_ne l) with p | p
  · apply h.neg.congr
    filter_upwards [h.sm, p] with i d p
    exact (d.continuousAt.eventually (gt_mem_nhds p)).mono fun _ hy => abs_of_neg hy
  · apply h.congr
    filter_upwards [h.sm, p] with i d p
    exact (d.continuousAt.eventually (lt_mem_nhds p)).mono fun _ hy => abs_of_pos hy

lemma jac_bound {f : Hy (E → X)} {χ : Hy (X → X)}
    (k : Ev (Here χ (f x))) (h : SmoothJetAt b 1 (jacmat χ ∘ f) x) :
    SmoothJetAt b 1 (jac χ ∘ f) x := abs_bound (det h) (k.mono fun q => q.ne)

lemma jac_lower {χ : Hy (X → X)} {z : Hy X} (k : Ev (Here χ z))
    (h : ‖J χ z‖ ≲[b] 1) : 1 ≲[b] jac χ z := by
  have e : Ev (jac χ z * |(J χ z).det| = 1) := by
    filter_upwards [k] with i k
    rw [jac, J, ← abs_mul, ← Matrix.det_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr k.ne), Matrix.det_one, abs_one]
  have j : SmoothJetAt b 1 (fun _ : ℝ => J χ z) 0 := .const h
  ugrow [e, (det j).val]
end

end Turn
end

/-! # Crossing theorem -/

open Ultra WJ Stab.Laser Stab.Laser.Focus Turn
open _root_.Set _root_.Filter MeasureTheory
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {W : Scale} {I : Type} [Fintype I]

/-! ## Change of coordinates for broad tests -/

/-- Centered jet bound for a change of coordinates. -/
def CJ (W : Scale) (f : Hy (X → X)) (x : Hy X) : Prop :=
  SJ W.sub 1 (fun y => f y - f x) x

variable {x : Hy X} {χ κ : Hy (X → X)} {d h A : Hy ℝ}

lemma CJ.amplify (j : CJ W χ x) (s : h ≲[W.sub] 1) :
    Magnify W.sub h h x h (fun y => χ y - χ x) := by
  simpa only [sub_self, sub_zero, one_mul] using mag_gain j s

lemma CJ.map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (X → E)}
    (j : CJ W χ x) (s : h ≲[W.sub] 1) (n : Ev (h ≠ 0))
    (m : Magnify W.sub h h (χ x) A f) :
    Magnify W.sub h h x A (f ∘ χ) := by
  apply m.via (f := χ ∘ zoom h h x) n n (.of_forall (by simp))
  · exact (j.amplify s).apply 0
  · exact sj_sp (j.amplify s)

lemma CJ.matrix (j : CJ W χ x) : SJ W.sub 1 (jacmat χ) x := by
  unfold CJ at j
  refine .pi fun i => .pi fun k => ?_
  have h := (j.pd k).apply i
  simpa only [pd_sub_const, jacmat_apply] using h

lemma CJ.density (j : CJ W χ x) (k : Ev (Here χ x)) :
    SJ W.sub 1 (Turn.jac χ) x :=
  Turn.jac_bound (f := id) k j.matrix

structure Drop (W : Scale) (d : Hy ℝ) : Prop where
  tiny : d ≺[W.sub] 1
  lower : W.K⁻¹ ≲[W.sub] d

lemma Pitch.tighter (p : Pitch W h) (D : Drop W d) :
    ∃ h' : Hy ℝ, Pitch W h' ∧ Ev (0 < h') ∧ h' ≺[W.sub] 1 ∧
      h' ≲[W.sub] h ∧ W.K * (d * h') ≲[W.sub] 1 := by
  let g : Hy ℝ := (W.K * √|d|)⁻¹
  have e : Ev ((√|d|)^2 = |d|) := .of_forall (Real.sq_sqrt (abs_nonneg _))
  have p' : Ev (0 < g) := by
    have n : Ev (d ≠ 0) := by ugrow [D.lower, W.K_pos]
    filter_upwards [W.K_pos, n] with i k n
    unfold g
    positivity
  by_cases s : g ≲[W.sub] h
  · refine ⟨g, ⟨?_, ?_⟩, p', ?_, s, ?_⟩ <;> unfold g <;> ugrow [e, D.tiny, D.lower, W.K_pos]
  · refine ⟨|h|, ⟨?_, ?_⟩, p.ne.mono (fun n => abs_pos.mpr n), ?_, ?_, ?_⟩ <;>
      unfold g at s <;> ugrow [e, D.tiny, D.lower, W.K_pos, s, p.large]

variable {s t : Hy (Set X)} {u v : Hy (X → U I)} {φ ψ : Hy (X → ℝ)}

/-- No detectable pairing with a broad test supported in a set. -/
def QuietOn (W : Scale) (u : Hy (X → U I)) (ψ : Hy (X → ℝ)) (s : Hy (Set X)) : Prop :=
  ∀ ⦃h A : Hy ℝ⦄ ⦃c : Hy (X → ℝ)⦄, Pitch W h → A ≲[W.poly] 1 →
    Note W s h A c → Ev (HasCompactSupport c) →
    ∀ z : Hy ℝ, ‖sound u (fun x => W.K * ψ x) c z‖ ≺[W.poly] 1

lemma QuietOn.change {S T : Hy (Set X)} (patch : Ev (Patch S T χ κ))
    (D : Drop W d) (src : Ev (s ⊆ S)) (q : QuietOn W v φ s)
    (sv : Sm v)
    (eq : Ev (∀ x ∈ s, u (χ x) = v x))
    (dc : Ev (∀ x ∈ s, ContDiffAt ℝ ∞ φ x ∧ ContDiffAt ℝ ∞ ψ (χ x)))
    (jet : ∀ x : Hy X, Ev (x ∈ s) →
      CJ W χ x ∧ SJ W.sub d (fun z => ψ (χ z) - φ z) x) :
    QuietOn W u ψ (χ '' s) := by
  intro h A c p a m k z
  have f : Ev (S ∩ χ ⁻¹' tsupport c ⊆ s) := by
    filter_upwards [m.supp, src, patch] with i t sub P x hx
    have ⟨y, hy, e⟩ := t hx.2
    rwa [← P.left.injOn (sub hy) hx.1 e]
  have r : Ev (Receiver S T χ κ (fun x => W.K * φ x) (fun x => W.K * ψ x) c) := by
    filter_upwards [m.supp, m.sm, src, f, dc, k, patch] with i t c' sub f dc k P
    refine ⟨P, c', k, t.trans ((image_mono sub).trans (mapsTo_iff_image_subset.mp P.fwd)), ?_,
      fun x h l => contDiffAt_const.mul (dc x (f ⟨h, l⟩)).1⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := t hy
    exact contDiffAt_const.mul (dc x hx).2
  apply Turn.tune r (sv.mono fun j => j.continuous)
    (filter_all _ => fun x h k => (¡eq) x ((¡f) ⟨h, k⟩))
  intro w z
  obtain ⟨h', p', _, _, l, i⟩ := p.tighter D
  refine q p' a (.make (r.mono fun r => r.mix_cd w)
    (filter_all _ => ((¡r).mix_supp w).trans ¡f) ?_) (r.mono fun r => r.mix_compact w) z
  intro x hx
  have h : Ev (x ∈ s) := filter_all _ => (¡f) ((¡r).mix_supp _ ¡hx)
  have k : Ev (x ∈ S) := filter_all _ => (¡src) ¡h
  have ⟨j, e⟩ := jet x h
  have d := Magnify.of_sj (j.density (filter_all _ => ((¡patch).prop ¡k).1)) p'.small p'.small
  have b := j.map p'.small p'.ne ((m.jet _).shrink p.ne p.ne l l)
  have n := (d.mul b).mul (mag_twist e p'.small i w)
  simp only [one_mul, mul_one] at n
  simp only [mul_sub] at n
  exact Magnify.local_eq (h := (filter_all _ => (¡r).mix_germ w ¡k)) n

lemma quiet_patch {S T : Hy (Set X)} (patch : Ev (Patch S T χ κ))
    (D : Drop W d) (src : Ev (s ⊆ S))
    (sv : Sm v) (su : Sm u)
    (eq : Ev (∀ x ∈ s, u (χ x) = v x))
    (dc : Ev (∀ x ∈ s, ContDiffAt ℝ ∞ φ x ∧ ContDiffAt ℝ ∞ ψ (χ x)))
    (jet : ∀ x : Hy X, Ev (x ∈ s) → CJ W χ x ∧ CJ W κ (χ x) ∧
      SJ W.sub d (fun z => ψ (χ z) - φ z) x) :
    QuietOn W v φ s ↔ QuietOn W u ψ (χ '' s) := by
  refine ⟨fun h => h.change patch D src sv eq dc (fun x hx => ⟨(jet x hx).1, (jet x hx).2.2⟩), ?_⟩
  intro h
  have k : QuietOn W v φ (κ '' (χ '' s)) := by
    apply h.change (patch.mono fun p => p.symm) D _ su
    · filter_upwards [patch, src, eq] with i p t e
      rintro _ ⟨x, hx, rfl⟩; rw [p.left (t hx), e x hx]
    · filter_upwards [patch, src, dc] with i p t e
      rintro _ ⟨x, hx, rfl⟩; rw [p.left (t hx)]; exact (e x hx).symm
    · intro y hy
      have sy : Ev (κ y ∈ s ∧ y ∈ T ∧ χ (κ y) = y) := by
        filter_upwards [patch, src, hy] with i p t h
        obtain ⟨x, hx, e⟩ := h
        rw [← e, p.left (t hx)]
        exact ⟨hx, p.fwd (t hx), rfl⟩
      have ⟨_, j, m⟩ := jet _ (sy.mono fun h => h.1)
      have b : CJ W κ y := by
        unfold CJ at *
        apply (j.congr_point (sy.mono fun h => h.2.2)).congr
        filter_upwards [sy] with i h
        rw [h.2.2]
      refine ⟨b, (m.neg.comp_centered b).congr ?_⟩
      filter_upwards [patch, sy] with i p h
      filter_upwards [p.open_tgt.mem_nhds h.2.1] with z hz
      rw [p.right hz, neg_sub]
    · filter_upwards [patch, src] with i p t
      rintro _ ⟨x, hx, rfl⟩; exact p.fwd (t hx)
  intro _ _ _ p a n
  refine k p a {n with supp := ?_}
  filter_upwards [patch, src, n.supp] with i p t l x hx
  exact ⟨_, mem_image_of_mem _ (l hx), p.left (t (l hx))⟩

/-! ## Components -/

def linear (p : X) : X → ℝ := fun y => p ⬝ᵥ y

lemma sound_apply {u : X → U I} {c : X → ℝ} (su : Continuous u)
    (sc : Continuous c) (k : HasCompactSupport c)
    (p : X) (K z : ℝ) (i : I) :
    sound u (fun x => K * linear p x) c z i = ∫ x, hum (K • p) z x * u x i * c x := by
  have d : Continuous (fun x => K * linear p x) :=
    continuous_const.mul (continuous_const.dotProduct continuous_id)
  let L : U I →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change L (∫ x, _) = _
  rw [← L.integral_comp_comm (Receiver.sound_int sc k (fun _ _ => d.continuousAt) su z)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [map_smul, hum, smul_dotProduct]
  change c x * _ * u x i = _
  rw [mul_assoc, mul_comm (c x)]
  rfl

lemma sum_tiny {b : Budget} {f : Hy (U I)} (h : ∀ i, f i ≺[b] 1) :
    (∑ i, f i) ≺[b] 1 := by
  classical
  generalize (Finset.univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ugrow []
  | @insert i s e k => simp only [Finset.sum_insert e]; ugrow [h i, k]

lemma norm_tiny {b : Budget} {f : Hy (U I)} (h : ∀ i, f i ≺[b] 1) : ‖f‖ ≺[b] 1 := by
  have e : Ev (‖f‖ ≤ ∑ i, ‖f i‖) := .of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr
    fun i => Finset.single_le_sum (f := fun j => ‖f j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have j : (∑ i, ‖f i‖) ≺[b] 1 := sum_tiny fun i => by ugrow [h i]
  ugrow [j, e]

lemma pair_sound {u a : X → U I} {s : Set X} (k : IsCompact s)
    (su : Continuous u) (sa : Continuous a) (t : tsupport a ⊆ s)
    (p : X) (K z : ℝ) :
    pair s u (fun x => hum (K • p) z x • a x) =
      ∑ i, sound u (fun x => K * linear p x) (fun x => a x i) z i := by
  have c (i : I) : Continuous (fun x => a x i) := (continuous_apply i).comp sa
  have j (i : I) : tsupport (fun x => a x i) ⊆ s :=
    tsupp fun _ hx => (cast_off t hx).mono fun _ e => congrFun e i
  have cp i : HasCompactSupport (fun x => a x i) :=
    k.of_isClosed_subset (isClosed_tsupport _) (j i)
  simp only [sound_apply su (c _) (cp _)]
  simp_rw [supported_mul (j _)]
  rw [pair, ← integral_finsetSum]
  · refine setIntegral_congr_fun k.measurableSet fun x _ => ?_
    simp_rw [dotProduct_smul, smul_eq_mul, dotProduct, Finset.mul_sum, mul_assoc]
  · exact fun i _ => (((hum_sm _ _).continuous.mul ((continuous_apply i).comp su)).mul (c i))
      |>.continuousOn |>.integrableOn_compact k

variable {T : Tube W}

lemma Note.enlarge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy (X → E)}
    (n : Note W s h A a) (i : Ev (s ⊆ t)) : Note W t h A a :=
  { n with supp := filter_all _ => (¡n.supp).trans ¡i }

lemma QuietOn.deaf {p : Hy X} (q : QuietOn W v (linear p) s)
    (sv : Sm v) (i : Ev (s ⊆ T.box)) :
    Deaf T s (W.K • p) v := by
  intro h A a l b n z
  let f : Hy (U I) := fun j => sound v (fun x => W.K * linear p x) (fun x => a x j) z j
  have e : Ev (pair T.box v (fun x => hum (W.K • p) z x • a x) = ∑ j, f j) :=
    filter_all _ => pair_sound ¡T.compact (¡sv).continuous (¡n.sm).continuous ¡(n.enlarge i).supp p W.K z
  have k : (∑ j, f j) ≺[W.poly] 1 := by
    refine sum_tiny fun j => ?_
    have t : Note W s h A (fun x => a x j) := n.map (ContinuousLinearMap.proj j)
    have m := q l b t (t.enlarge i).cp z
    have g : Ev (‖f j‖ ≤ ‖sound v (fun x => W.K * linear p x) (fun x => a x j) z‖) :=
      .of_forall (norm_le_pi_norm (sound v (fun x => W.K * linear p x) (fun x => a x j) z) j)
    ugrow [m, g]
  ugrow [e, k]

lemma Microphone.quiet {C : CruiseData I} {m e : Hy (X → ℝ)} {g : Hy (X → U I)}
    (r : Microphone C T s m A u g) (l : Cruise C T d)
    (i : Ev (t ⊆ T.box)) (gate : Note W T.box 1 1 e) (one : Ev (∀ x ∈ t, m x * e x = 1)) :
    QuietOn W u (linear C.p) t := by
  intro h B c p b n k z
  have o : Ev (∀ x, c x ≠ 0 → m x * e x = 1) :=
    filter_all _ => fun x h => (¡one) x ((¡n.supp) (subset_tsupport _ h))
  refine norm_tiny fun j => ?_
  have a : Ev (sound u (fun x => W.K * linear C.p x) c z j =
      ∫ x, hum (C.freq W) z x * u x j * c x) :=
    filter_all _ => sound_apply (¡r.sm).continuous (¡n.sm).continuous ¡k C.p W.K z j
  ugrow [a, r.gap l p (n.enlarge i) b gate o z j]

/-! ## Aperture -/

/-- A narrow time ramp and a cutoff in the labels. -/
structure Stops (T : Tube W) where
  dt : Hy ℝ
  pos : Ev (0 < dt)
  cost : 1 ≲[W.sub] dt
  lid : Hy (X → ℝ)
  sm : Sm lid
  supp : Ev (∀ y, lid y ≠ 0 → sp y ∈ T.aperture)
  jet {y : Hy X} : Ev (y ∈ T.box) → SJ W.sub 1 lid y

namespace Stops

variable (b : Stops T)

def strip : Hy (Set X) := {y | y 0 ≤ T.lo + b.dt}

def debut : Hy (Set X) := b.strip ∩ T.box

def seat : Hy (Set X) :=
  {y | y ∈ T.box ∧ T.lo + b.dt ≤ y 0 ∧ y 0 ≤ T.hi - b.dt ∧ b.lid y = 1}

def ramp : Hy (X → ℝ) := fun y => Real.smoothTransition ((y 0 - T.lo) / b.dt)

def tail : Hy (X → ℝ) := fun y => Real.smoothTransition ((T.hi - y 0) / b.dt)

def gate : Hy (X → ℝ) := b.ramp * b.tail * b.lid

lemma ramp_sm : Sm b.ramp := .of_forall (Real.smoothTransition.contDiff.comp
  (((contDiff_apply ..).sub contDiff_const).div_const _))

lemma tail_sm : Sm b.tail := .of_forall (Real.smoothTransition.contDiff.comp
  ((contDiff_const.sub (contDiff_apply ..)).div_const _))

lemma low : Ev (tsupport b.ramp ⊆ {x | T.lo ≤ x 0}) := by
  filter_upwards [b.pos] with i p
  refine closure_minimal (fun y n => show T.lo ≤ y 0 from le_of_not_gt fun h => n ?_)
    (isClosed_le continuous_const (continuous_apply 0))
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) p.le)

lemma high : Ev (∀ y : X, T.lo + b.dt ≤ y 0 → b.ramp y = 1) :=
  b.pos.mono fun p _ h => Real.smoothTransition.one_of_one_le
    ((one_le_div p).mpr (by linarith))

lemma strip_supp : Ev (tsupport (grad b.ramp) ⊆ b.strip) := by
  filter_upwards [b.high] with i h
  refine closure_minimal ?_ (isClosed_le (continuous_apply 0) continuous_const)
  intro y n
  change y 0 ≤ _
  refine le_of_not_gt fun k => n ?_
  have e : b.ramp =ᶠ[𝓝 y] fun _ => 1 :=
    ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds k)).mono fun _ h' => h _ h'.le
  funext j
  change pd j b.ramp y = 0
  rw [e.pd_eq, pd_const]

lemma ramps (h : Ev (x ∈ T.box)) :
    SJ W.sub 1 b.ramp x ∧ SJ W.sub 1 b.tail x := by
  have g : SJ W.sub 1 (fun y => y 0 - x 0) x :=
    (Magnify.time 1 1 x).sj (.refl _) (.refl _) |>.mono_budget (Budget.base_le _)
  have l : Ev (|x 0 - T.lo| ≤ T.hi - T.lo) := h.mono fun m => by
    rw [abs_of_nonneg (sub_nonneg.mpr m.1)]
    exact sub_le_sub m.2.1 le_rfl
  have a : SJ W.sub 1 (fun y => y 0 - x 0 + (x 0 - T.lo)) x := by fjgrow [g, l, T.size]
  simp only [sub_add_sub_cancel] at a
  have c : SJ W.sub 1 (fun y => (T.hi - T.lo) - (y 0 - T.lo)) x := by fjgrow [a, T.size]
  simp only [sub_sub_sub_cancel_right] at c
  constructor <;> apply sj_transition
  · apply Ev.of_forall; intro; exact ((((continuous_apply _).sub continuous_const).div_const _).continuousAt)
  · intro; fjgrow [a, b.cost]
  · apply Ev.of_forall; intro; exact (((continuous_const.sub (continuous_apply _)).div_const _).continuousAt)
  · intro; fjgrow [c, b.cost]

lemma gate_supp : Ev (tsupport b.gate ⊆ T.box) := by
  filter_upwards [T.compact, b.supp, b.low, b.pos] with i k h l p
  refine closure_minimal (fun y n => ?_) k.isClosed
  change b.ramp y * b.tail y * b.lid y ≠ 0 at n
  simp only [ne_eq, mul_eq_zero, not_or] at n
  refine ⟨l (subset_tsupport _ n.1.1), le_of_not_gt fun g => n.1.2 ?_, h y n.2⟩
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g.le) p.le)

lemma gate_note : Note W T.box 1 1 b.gate := by
  refine .make (filter_all _ => ((¡b.ramp_sm).mul ¡b.tail_sm).mul ¡b.sm)
    b.gate_supp fun y hy => ?_
  have h : Ev (y ∈ T.box) := filter_all _ => (¡b.gate_supp) ¡hy
  have ⟨r, t⟩ := b.ramps h
  exact Magnify.of_sj (by simpa only [one_mul] using! (r.mul t).mul (b.jet h)) (.refl _) (.refl _)

lemma seat_one : Ev (∀ y ∈ b.seat, b.ramp y * b.gate y = 1) := by
  filter_upwards [b.pos, b.high] with i p h y hy
  have ⟨_, l, r, s⟩ := hy
  have t : b.tail y = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div p).mpr (by linarith))
  simp [gate, t, h y l, s]

end Stops

/-! ## A track in physical coordinates -/

/-- Data along an exterior ray tube. The map `χ` goes from tube coordinates
(time first, then labels) to physical coordinates. The field, coefficients
and phase are in physical coordinates. The raw covector `k` is allowed a
constant scale factor relative to the linear phase in tube coordinates. -/
structure Track (I : Type) where
  S : Hy (Set X)
  χ : Hy (X → X)
  κ : Hy (X → X)
  p : Hy X
  α : Hy ℝ
  k : Hy (X → X)
  a₀ : Hy (X → Mat 4 4)
  a : Hy (X → Mat 4 4)
  b : Hy (X → Drift I)
  H : Hy (ℝ → X → Square I)
  φ : Hy (X → ℝ)
  u : Hy (X → U I)

namespace Track

variable (C : Track I)

def speed : Hy (X → ℝ) := fun x => (C.a₀ x *ᵥ C.k x) 0

/-- The two exact ray identities needed for gap preservation. -/
def heading : Hy (X → Prop) := fun y =>
  (jacmat C.κ (C.χ y))ᵀ *ᵥ C.p = C.α • C.k (C.χ y) ∧
  C.a₀ (C.χ y) *ᵥ C.k (C.χ y) = C.speed (C.χ y) • pd 0 C.χ y

/-- Half-density transport generator (before transpose). -/
def rate : Hy (X → Square I) :=
  fun y => -((2 * C.speed (C.χ y))⁻¹ • hit (C.k (C.χ y)) (C.b (C.χ y)))

variable [DecidableEq I]

def rhs : Hy (X → U I) := wc (divergenceForm C.a C.b 0) C.u

/-- Local estimates on the track. No global assumptions are made on the
coefficients (in particular the solution's source is allowed to be very
rough elsewhere). -/
structure Point (W : Scale) (d A : Hy ℝ) (y : Hy X) : Prop where
  χ : CJ W C.χ y
  κ : CJ W C.κ (C.χ y)
  head : Ev (∀ᶠ z in 𝓝 y, C.heading z)
  regular : Ev (Soft C.a (C.χ y) ∧ Soft C.b (C.χ y) ∧ Soft C.speed (C.χ y))
  sym : Ev (C.a (C.χ y)).IsSymm
  a : SJ W.sub 1 C.a (C.χ y)
  diff : SJ W.sub d (C.a - C.a₀) (C.χ y)
  b : SJ W.sub 1 C.b (C.χ y)
  fast : 1 ≲[W.sub] C.speed (C.χ y)
  spd : SJ W.sub 1 C.speed (C.χ y)
  phase : SJ W.sub d (fun z => C.φ (C.χ z) - linear C.p z) y
  u : ‖C.u (C.χ y)‖ ≲[W.sub] A
  source : SJ W.sub A C.rhs (C.χ y)

/-- Track hypotheses. -/
structure Runs (T : Tube W) (d A : Hy ℝ) : Prop where
  drop : Drop W d
  poly : A ≲[W.poly] 1
  sm : Sm C.u
  scale : C.α ≐[W.sub] 1
  p_size : ‖C.p‖ ≐[W.sub] 1
  p_zero : Ev (C.p 0 = 0)
  patch : Ev (Patch C.S (C.χ '' C.S) C.χ C.κ)
  patch_box : Ev (T.box ⊆ C.S)
  point {y : Hy X} : Ev (y ∈ T.box) → C.Point W d A y
  flow {y : Hy X} {r : Hy ℝ} : Ev ((r, y) ∈ T.start) →
    Ev (Soft (Function.uncurry C.H) (r, y)) ∧ SJ W.sub 1 (C.H r) y ∧
    Ev (HasStep C.H r y ((C.rate y)ᵀ * C.H r y))
  init {y : Hy X} : Ev (y ∈ T.box) → Ev (C.H 0 y = 1)

/-! ## Pull the equation to the tube -/

def qa : Hy (X → Mat 4 4) := pullA 1 C.χ C.a
def qb : Hy (X → Drift I) := pullB 1 C.χ C.b

def q : Hy (X → ℝ) :=
  fun y => vol 1 C.χ y * C.α * C.speed (C.χ y)

def motor (T : Tube W) : EngineData I where
  a := stretch T.box C.qa
  b := stretch T.box C.qb
  p := C.p
  q := stretch T.box C.q
  H := C.H

def visit (T : Tube W) : Hy (X → U I) := stretch T.box (C.u ∘ C.χ)

def song (T : Tube W) : Hy (X → U I) :=
  wc (divergenceForm (C.motor T).a (C.motor T).b 0) (C.visit T)

end Track

/-! ### Pullback algebra -/

namespace Turn.Patch
variable {S T : Set X} {χ κ : X → X} {y : X} {s : ℝ}

lemma J_cd (p : Patch S T χ κ) (m : y ∈ S) : ContDiffAt ℝ ∞ (J χ) y :=
  ((p.cd y m).jacmat (by decide)).matrix_inv (p.prop m).1.ne

lemma vol_cd (p : Patch S T χ κ) (m : y ∈ S) : ContDiffAt ℝ ∞ (vol s χ) y :=
  contDiffAt_const.mul (p.jac_cd m)

lemma A_cd (p : Patch S T χ κ) (m : y ∈ S) {a : X → Mat 4 4}
    (ha : ContDiffAt ℝ ∞ a (χ y)) : ContDiffAt ℝ ∞ (pullA s χ a) y :=
  (p.vol_cd m).smul (((p.J_cd m).matrix_mul (ha.comp y (p.cd y m))).matrix_mul
    (p.J_cd m).matrix_transpose)

lemma B_cd (p : Patch S T χ κ) (m : y ∈ S) {b : X → Drift I}
    (hb : ContDiffAt ℝ ∞ b (χ y)) : ContDiffAt ℝ ∞ (pullB s χ b) y := by
  refine (p.vol_cd m).smul (contDiffAt_pi.mpr fun i => ?_)
  exact ContDiffAt.sum (f := fun j z => J χ z i j • b (χ z) j) fun j _ =>
    ((p.J_cd m).matrix_elem i j).smul ((contDiffAt_pi.mp hb j).comp y (p.cd y m))

end Turn.Patch

lemma pull_symm {a : X → Mat 4 4} {χ : X → X} {y : X} {s : ℝ}
    (h : (a (χ y)).IsSymm) : (pullA s χ a y).IsSymm := by
  rw [pullA]
  apply Matrix.IsSymm.smul
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, h.eq, mul_assoc]

lemma hit_pull (p : X) (s : ℝ) (χ : X → X) (b : X → Drift I) (y : X) :
    hit p (pullB s χ b y) = vol s χ y • hit ((J χ y)ᵀ *ᵥ p) (b (χ y)) := by
  rw [pullB, map_smul, hit_eq, hit_eq]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul (p i), mul_comm (p i)]

lemma hit_dual (p : X) (b : Drift I) : hit p (dualize b) = (hit p b)ᵀ := by
  simp only [hit_eq, Matrix.transpose_sum, Matrix.transpose_smul]; rfl

lemma turn_tick {χ : X → X} {y : X} (h : Here χ y) : J χ y *ᵥ pd 0 χ y = tick := by
  have e : pd 0 χ y = jacmat χ y *ᵥ tick := by
    ext i
    simp [tick, Matrix.mulVec, jacmat_apply]
  rw [e, Matrix.mulVec_mulVec, J, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.ne), Matrix.one_mulVec]

section
variable [UIdx] {C : Track I} {y : X}
variable (hereY : Here C.χ y) (e : J C.χ y = jacmat C.κ (C.χ y)) (j : C.heading y)
include e j

include hereY in
omit [Fintype I] in
lemma pull_off :
    C.qa y *ᵥ C.p - C.q y • tick = pullA 1 C.χ (C.a - C.a₀) y *ᵥ C.p := by
  have k : (J C.χ y)ᵀ *ᵥ C.p = C.α • C.k (C.χ y) := by rw [e, j.1]
  have v : pullA 1 C.χ C.a₀ y *ᵥ C.p = C.q y • tick := by
    rw [pullA, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, k,
      Matrix.mulVec_smul, j.2, Matrix.mulVec_smul, Matrix.mulVec_smul, turn_tick hereY]
    simp only [Track.q, mul_smul]
  rw [← v, Track.qa, pullA, pullA, pullA, Pi.sub_apply, mul_sub, sub_mul, smul_sub, Matrix.sub_mulVec]

lemma pull_rate (n : C.q y ≠ 0) :
    (2 * C.q y)⁻¹ • hit C.p (-dualize (C.qb y)) = (C.rate y)ᵀ := by
  have k : (2 * C.q y)⁻¹ * (vol 1 C.χ y * C.α) = (2 * C.speed (C.χ y))⁻¹ := by
    unfold Track.q at *
    have m := left_ne_zero_of_mul n
    rw [mul_left_comm 2, mul_inv_rev, mul_assoc, inv_mul_cancel₀ m, mul_one]
  rw [Track.qb, map_neg, hit_dual, hit_pull, e, j.1, hit_smul, Track.rate]
  simp only [Matrix.transpose_smul, Matrix.transpose_neg, smul_neg, smul_smul, k]

end

namespace Track.Runs

variable [DecidableEq I] {C : Track I}
variable (ok : C.Runs T d A)
include ok
variable {y : Hy X} (m : Ev (y ∈ T.box))
include m

lemma src : Ev (y ∈ C.S) := filter_all _ => (¡ok.patch_box) ¡m

lemma here : Ev (Here C.χ y) :=
  filter_all _ => ((¡ok.patch).prop ¡(src ok m)).1

lemma soft : Ev (Soft C.qa y ∧ Soft C.qb y ∧ Soft C.q y ∧ Soft (C.u ∘ C.χ) y) := by
  filter_upwards [ok.patch, ok.src m, (ok.point m).regular, ok.sm] with i p h ⟨a, b, s⟩ u
  have z := p.open_src.mem_nhds h
  have g := (p.cd y h).continuousAt
  exact ⟨by filter_upwards [z, g.eventually a] with x k d using p.A_cd k d,
    by filter_upwards [z, g.eventually b] with x k d using p.B_cd k d, by
      filter_upwards [z, g.eventually s] with x k d
      exact ((p.vol_cd k).mul contDiffAt_const).mul (d.comp _ (p.cd x k)),
    Eventually.mono z fun _ k => u.contDiffAt.comp _ (p.cd _ k)⟩

omit m

lemma extend_a : Sm (C.motor T).a ∧
    ∀ y : Hy X, Ev (y ∈ T.box) → Ev ((C.motor T).a =ᶠ[𝓝 y] C.qa) :=
  stretches (T.compact.mono fun k => k.isClosed) fun _ h =>
    (ok.soft h).mono fun s => s.1

lemma extend_b : Sm (C.motor T).b ∧
    ∀ y : Hy X, Ev (y ∈ T.box) → Ev ((C.motor T).b =ᶠ[𝓝 y] C.qb) :=
  stretches (T.compact.mono fun k => k.isClosed) fun _ h =>
    (ok.soft h).mono fun s => s.2.1

lemma extend_q : Sm (C.motor T).q ∧
    ∀ y : Hy X, Ev (y ∈ T.box) → Ev ((C.motor T).q =ᶠ[𝓝 y] C.q) :=
  stretches (T.compact.mono fun k => k.isClosed) fun _ h =>
    (ok.soft h).mono fun s => s.2.2.1

lemma extend_visit : Sm (C.visit T) ∧
    ∀ y : Hy X, Ev (y ∈ T.box) → Ev ((C.visit T) =ᶠ[𝓝 y] C.u ∘ C.χ) :=
  stretches (T.compact.mono fun k => k.isClosed) fun _ h =>
    (ok.soft h).mono fun s => s.2.2.2

include m

lemma J_jet : SJ W.sub 1 (J C.χ) y := by
  apply (((ok.point m).κ.matrix).comp_centered (ok.point m).χ).congr
  filter_upwards [ok.patch, ok.src m] with i p h
  filter_upwards [p.open_src.mem_nhds h] with z hz
  exact (p.prop hz).2

lemma vol_jet : SJ W.sub 1 (vol 1 C.χ) y := by
  unfold vol
  simp only [one_mul]
  exact (ok.point m).χ.density (ok.here m)

lemma floor : 1 ≲[W.sub] C.q y := by
  unfold Track.q vol
  ugrow [ok.scale, (ok.point m).fast, jac_lower (ok.here m) (ok.J_jet m).val]

lemma A_pull {a : Hy (X → Mat 4 4)} {B : Hy ℝ} (ha : SJ W.sub B a (C.χ y)) :
    SJ W.sub B (pullA 1 C.χ a) y := by
  unfold pullA
  fjgrow [ha.comp_centered (ok.point m).χ, ok.vol_jet m, ok.J_jet m]

lemma qb_jet : SJ W.sub 1 C.qb y := by
  have b := (ok.point m).b.comp_centered (ok.point m).χ
  have j : SJ W.sub 1 (fun z i k => J C.χ z i k) y := ok.J_jet m
  unfold qb pullB
  have r : SJ W.sub 1 (fun z i => ∑ k, J C.χ z i k • C.b (C.χ z) k) y := by
    refine .pi fun i => JAt.sum (f := fun k z => J C.χ z i k • C.b (C.χ z) k) fun k _ => ?_
    simpa only [one_mul] using ((j.apply i).apply k).smul (b.apply k)
  simpa only [one_mul] using (ok.vol_jet m).smul r

lemma deviation : SJ W.sub d (C.motor T).off y := by
  have k : SJ W.sub d (fun z => pullA 1 C.χ (C.a - C.a₀) z *ᵥ C.p) y := by
    fjgrow [ok.A_pull m (ok.point m).diff, ok.p_size.1]
  apply k.congr
  filter_upwards [ok.patch, ok.src m, (ok.point m).head, ok.extend_a.2 _ m, ok.extend_q.2 _ m]
    with i p s h a q
  filter_upwards [p.open_src.mem_nhds s, h, a, q] with z m j e f
  rw [EngineData.off, e, f]
  exact pull_off (p.prop m).1 (p.prop m).2 j

lemma thrust : Thrust (C.motor T) W d y where
  a := (ok.A_pull m (ok.point m).a).congr (ok.extend_a.2 _ m)
  b := (ok.qb_jet m).congr (ok.extend_b.2 _ m)
  off := ok.deviation m
  sym := by
    filter_upwards [ok.extend_a.2 _ m, (ok.point m).sym] with i e h
    rw [e.eq_of_nhds]
    exact pull_symm h
  q := by
    have q : SJ W.sub 1 C.q y := by
      unfold Track.q
      fjgrow [(ok.point m).spd.comp_centered (ok.point m).χ, ok.vol_jet m, ok.scale.1]
    exact q.congr (ok.extend_q.2 _ m)
  base := by ugrow [ok.floor m, (ok.extend_q.2 _ m).mono fun e => e.eq_of_nhds]

lemma generator :
    Ev ((C.motor T).inv y • (C.motor T).B y = (C.rate y)ᵀ) := by
  have n : Ev (C.q y ≠ 0) := by ugrow [ok.floor m]
  filter_upwards [ok.patch, ok.src m, (ok.point m).head, n, ok.extend_b.2 _ m, ok.extend_q.2 _ m]
    with i p s h n b q
  rw [EngineData.inv, EngineData.B, q.eq_of_nhds, b.eq_of_nhds]
  exact pull_rate (p.prop s).2 h.self_of_nhds n

omit m

theorem engine : Engine (C.motor T) T d where
  a_sm := ok.extend_a.1
  b_sm := ok.extend_b.1
  q_sm := ok.extend_q.1
  p_zero := ok.p_zero
  p_size := ok.p_size
  tiny := ok.drop.tiny
  lower := ok.drop.lower
  point := ok.thrust
  init := ok.init
  flow h := by
    have ⟨a, b, f⟩ := ok.flow h
    refine ⟨a, b, ?_⟩
    filter_upwards [ok.generator (h.mono fun h => h.1), f] with i g f
    rw [← Matrix.smul_mul, g]
    exact f

end Track.Runs

section
variable [DecidableEq I]

lemma smooth_wave {a : X → Mat 4 4} {b : X → Drift I} {u : X → U I}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (wc (divergenceForm a b 0) u) :=
  cd_wc (sa.prodMk ((((divPrincipal I).contDiff.comp (cd_grad sa)).add sb).prodMk contDiff_const)) su

lemma wave_eq {a a' : X → Mat 4 4} {b b' : X → Drift I} {u v : X → U I} {y : X}
    (ha : a =ᶠ[𝓝 y] a') (hb : b y = b' y) (hu : u =ᶠ[𝓝 y] v) :
    wc (divergenceForm a b 0) u y = wc (divergenceForm a' b' 0) v y := by
  refine wc_congr ?_ hu
  have e : grad a y = grad a' y := funext fun i => ha.pd_eq
  rw [divergenceForm, divergenceForm, e, hb, ha.eq_of_nhds]

namespace Track.Runs
variable {C : Track I} (ok : C.Runs T d A)
include ok

lemma song_sm : Sm (C.song T) :=
  filter_all _ => smooth_wave ¡ok.extend_a.1 ¡ok.extend_b.1 ¡ok.extend_visit.1

lemma song_jet (y : Hy X) (m : Ev (y ∈ T.box)) : SJ W.sub A (C.song T) y := by
  have k : SJ W.sub A (fun z => vol 1 C.χ z • C.rhs (C.χ z)) y := by
    fjgrow [ok.vol_jet m, (ok.point m).source.comp_centered (ok.point m).χ]
  apply k.congr
  filter_upwards [ok.patch, ok.src m, ok.extend_a.2 _ m, ok.extend_b.2 _ m, ok.extend_visit.2 _ m,
    (ok.point m).a.sm, ok.sm] with i p s a b u g h
  filter_upwards [p.open_src.mem_nhds s, a.eventuallyEq_nhds, b, u.eventuallyEq_nhds,
    (p.cd _ s).continuousAt.eventually (diff_near g)] with z r a b u g
  exact (wave_eq a b u).trans ((p.prop r).1.wave g (h.contDiffAt.of_le (by decide)))

lemma visit_quiet (i : Ev (s ⊆ T.box)) :
    QuietOn W (C.visit T) (linear C.p) s ↔ QuietOn W C.u C.φ (C.χ '' s) := by
  refine quiet_patch ok.patch ok.drop (filter_all _ => (¡i).trans ¡ok.patch_box)
    ok.extend_visit.1 ok.sm ?_ ?_ (fun x hx => ?_)
  · refine ev_forall.mpr fun y => ev_imp.mpr fun h => ?_
    have m : Ev (y ∈ T.box) := filter_all _ => (¡i) ¡h
    exact (ok.extend_visit.2 _ m).mono fun e => e.eq_of_nhds.symm
  · refine ev_forall.mpr fun y => ev_imp.mpr fun h => ?_
    have m : Ev (y ∈ T.box) := filter_all _ => (¡i) ¡h
    filter_upwards [ok.patch, ok.src m, (ok.point m).phase.sm] with j p z d
    have l : ContDiffAt ℝ ∞ (linear C.p) y := (contDiff_const.dotProduct contDiff_id).contDiffAt
    have g : ContDiffAt ℝ ∞ (C.φ ∘ C.χ) y := by simpa using! d.add l
    have g' : ContDiffAt ℝ ∞ (C.φ ∘ C.χ) (C.κ (C.χ y)) := by rwa [p.left z]
    refine ⟨l, (g'.comp _ (p.cd' _ (p.fwd z))).congr_of_eventuallyEq ?_⟩
    filter_upwards [p.open_tgt.mem_nhds (p.fwd z)] with x m
    exact congrArg C.φ (p.right m).symm
  · have p := ok.point (y := x) (filter_all _ => (¡i) ¡hx)
    exact ⟨p.χ, p.κ, p.phase⟩

lemma mic (b : Stops T) (h : QuietOn W C.u C.φ (C.χ '' b.debut)) :
    Microphone ((C.motor T).trip T) T b.strip b.ramp (1+|A|) (C.visit T) (C.song T) where
  sm := ok.extend_visit.1
  bound {y} m := by
    have e : Ev (C.visit T y = C.u (C.χ y)) := (ok.extend_visit.2 _ m).mono fun h => h.eq_of_nhds
    vgrow [e, (ok.point m).u]
  price := by ugrow [ok.poly]
  g_sm := ok.song_sm
  green := ok.engine.green ok.extend_visit.1 ok.song_sm (.of_forall fun _ _ => rfl)
  m_sm := b.ramp_sm
  m_jet m := (b.ramps m).1
  cutoff := b.low
  collar := b.strip_supp
  initial := by
    have i : Ev (b.debut ⊆ T.box) := .of_forall fun m => m.2
    intro _ _ _ p
    exact ((ok.visit_quiet i).mpr h).deaf ok.extend_visit.1 i p
  clean := ok.engine.clean ok.song_sm ok.song_jet ok.poly

/-- Crossing theorem in physical coordinates. If quiet in the initial strip,
the signal remains quiet throughout the interior. -/
theorem cross (b : Stops T) (h : QuietOn W C.u C.φ (C.χ '' b.debut)) :
    QuietOn W C.u C.φ (C.χ '' b.seat) := by
  have i : Ev (b.seat ⊆ T.box) := .of_forall fun m => m.1
  exact (ok.visit_quiet i).mp ((ok.mic b h).quiet ok.engine.cruise i b.gate_note b.seat_one)

end Track.Runs
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap

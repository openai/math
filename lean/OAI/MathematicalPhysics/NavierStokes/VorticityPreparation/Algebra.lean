module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Pulse
public import OAI.Analysis.VectorCalculus.LieDerivative
public import OAI.Analysis.Calculus.JointSpatial.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Dual


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation

open scoped ContDiff FastVector

/-! ## Cubic potentials -/

variable {φ : R3 → ℝ}

private theorem grad_norm_iter (φ : R3 → ℝ) (n : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ (n + 1) φ x‖ = ‖iteratedFDeriv ℝ n (grad φ) x‖ := by
  let g : R3 ≃ₗᵢ[ℝ] (R3 →L[ℝ] ℝ) := InnerProductSpace.toDual ℝ R3
  have he : fderiv ℝ φ = g ∘ grad φ := funext fun y => (innerSL_grad φ y).symm
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    LinearIsometryEquiv.norm_map, he]
  exact g.norm_iteratedFDeriv_comp_left _ _ _

private theorem grad_linear (a x : R3) : grad (dot a) x = a := by
  ext i
  exact (partialDeriv_linear i (dotCLM ℝ a) x).trans (dot_unitVec_right _ _)

private theorem pair_move (O : R3 ≃ₗᵢ[ℝ] R3) (a x : R3) :
    dot a (O.symm x) = dot (O a) x := by
  rw [dot_eq_inner, dot_eq_inner, O.inner_map_eq_flip]

theorem divg_similarity {u : R3 → R3} (hu : Differentiable ℝ u) (hd : coordDivergence u = 0)
    (p : R3) (r : ℝ) (O : R3 ≃ₗᵢ[ℝ] R3) :
    coordDivergence (fun x => O (u (p + r • O.symm x))) = 0 := by
  funext x
  let m (R : R3 ≃ₗᵢ[ℝ] R3) := R.toLinearIsometry.toContinuousLinearMap
  let v y := u (p + r • y)
  have hv : Differentiable ℝ v := hu.comp (by fun_prop)
  have he : fderiv ℝ (fun y => O (v (O.symm y))) x =
      m O * (fderiv ℝ v (O.symm x) * m O.symm) :=
    (O.hasFDerivAt.comp x ((hv _).hasFDerivAt.comp x O.symm.hasFDerivAt)).fderiv
  have hi : m O.symm * m O = 1 := ContinuousLinearMap.ext fun _ => O.symm_apply_apply _
  change mtrace (fderiv ℝ (fun y => O (v (O.symm y))) x) = 0
  rw [he, mtrace_mul, mul_assoc, hi, mul_one]
  change coordDivergence v (O.symm x) = 0
  rw [coordDivergence_op.comp_smul (fun y => u (p + y)),
    coordDivergence_op.comp_add_left, hd, Pi.zero_apply, smul_zero]

namespace cubicSpace

/-- Auxiliary calculus test for being a polynomial of degree at most d. -/
private structure Degree (d : ℕ) (f : R3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  high {n : ℕ} (hn : d < n) (x : R3) : iteratedFDeriv ℝ n f x = 0

private theorem Degree.at {d : ℕ} (h : Degree d φ) (n : ℕ) (x : R3) :
    ContDiffAt ℝ n φ x := (h.smooth.of_le (nat_le_infty n)).contDiffAt

private theorem Degree.mul {f g : R3 → ℝ} {d e : ℕ} (hf : Degree d f) (hg : Degree e g) :
    Degree (d + e) (fun x => f x * g x) where
  smooth := hf.smooth.mul hg.smooth
  high {n} hn x := by
    apply norm_le_zero_iff.mp
    apply (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x (nat_le_infty n)).trans_eq
    apply Finset.sum_eq_zero
    intro i _
    rcases le_or_gt i d with h | h
    · rw [hg.high (by omega), norm_zero, mul_zero]
    · rw [hf.high h, norm_zero, mul_zero, zero_mul]

private theorem Degree.affine (a : R3) (u : ℝ) : Degree 1 (fun x => dot a x + u) where
  smooth := (dotCLM ℝ a).contDiff.add contDiff_const
  high {n} hn x := by
    have hd y : grad (fun x => dot a x + u) y = a := by
      have h : DifferentiableAt ℝ (dot a) y := (dotCLM ℝ a).differentiableAt
      rw [grad_op.add h (differentiableAt_const _), grad_op.const, add_zero, grad_linear]
    obtain _ | n := n
    · contradiction
    rw [← norm_eq_zero, grad_norm_iter, funext hd,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]

private theorem degree (h : φ ∈ cubicSpace) : Degree 3 φ := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨a, b, c, u, v, w, rfl⟩
    exact ((Degree.affine a u).mul (.affine b v)).mul (.affine c w)
  | zero =>
    exact ⟨contDiff_const, fun _ _ => by simp⟩
  | add f g _ _ hf hg =>
    refine ⟨hf.smooth.add hg.smooth, ?_⟩
    intro n hn x
    rw [iteratedFDeriv_add_apply, hf.high hn, hg.high hn, add_zero]
    · exact hf.at n x
    · exact hg.at n x
  | smul a f _ hf =>
    refine ⟨hf.smooth.const_smul a, ?_⟩
    intro n hn x
    rw [iteratedFDeriv_const_smul_apply (hf.at n x), hf.high hn, smul_zero]

theorem smooth (h : φ ∈ cubicSpace) : ContDiff ℝ ∞ φ :=
  (degree h).smooth

theorem high_deriv (h : φ ∈ cubicSpace) {n : ℕ} (hn : 3 < n) :
    iteratedFDeriv ℝ n φ = 0 :=
  funext ((degree h).high hn)

theorem triple_mem (a b c : R3) (u v w : ℝ) :
    (fun x => (dot a x + u) * (dot b x + v) * (dot c x + w)) ∈ cubicSpace :=
  Submodule.subset_span ⟨a, b, c, u, v, w, rfl⟩

theorem dot_mem (a : R3) : dot a ∈ cubicSpace := by
  simpa using triple_mem a 0 0 0 1 1

theorem similarity (h : φ ∈ cubicSpace) (p : R3) (r : ℝ) (O : R3 ≃ₗᵢ[ℝ] R3) :
    (fun x => φ (p + r • O.symm x)) ∈ cubicSpace := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨a, b, c, u, v, w, rfl⟩
    have ha (a : R3) (u : ℝ) (x : R3) :
        dot a (p + r • O.symm x) + u = dot (r • O a) x + (dot a p + u) := by
      rw [dot_add_right, dot_smul_right, pair_move, dot_smul_left,
        add_comm (dot a p) _, add_assoc]
    simp only [ha]
    exact triple_mem _ _ _ _ _ _
  | zero => exact cubicSpace.zero_mem
  | add _ _ _ _ hf hg => exact cubicSpace.add_mem hf hg
  | smul a _ _ hf => exact cubicSpace.smul_mem a hf

end cubicSpace

variable {u v : R3 → R3}

/-! ## Global and local harmonic fields coming from such potentials -/

namespace IsHarGrad3

open cubicSpace

private theorem smooth₂ (h : φ ∈ cubicSpace) (x : R3) : ContDiffAt ℝ 2 φ x :=
  (smooth h).contDiffAt.of_le (nat_le_infty 2)

private theorem diff (h : φ ∈ cubicSpace) (x : R3) : DifferentiableAt ℝ φ x :=
  (smooth h).differentiable (by simp) x

theorem of_grad (h : φ ∈ cubicSpace) (hg : grad φ = u) (hd : coordDivergence u = 0) :
    IsHarGrad3 u := by
  refine ⟨φ, h, funext fun x => ?_, hg.symm⟩
  rw [← coordDivergence_grad (smooth₂ h x), hg, hd]

theorem smooth (hu : IsHarGrad3 u) : ContDiff ℝ ∞ u := by
  rcases hu with ⟨φ, h, _, rfl⟩
  exact contDiff_grad (cubicSpace.smooth h) (by simp)

theorem high_deriv (hu : IsHarGrad3 u) {n : ℕ} (hn : 2 < n) :
    iteratedFDeriv ℝ n u = 0 := by
  rcases hu with ⟨φ, h, _, rfl⟩
  funext x
  apply norm_eq_zero.mp
  rw [← grad_norm_iter, cubicSpace.high_deriv h (by omega), Pi.zero_apply, norm_zero]

theorem sol (hu : IsHarGrad3 u) : coordDivergence u = 0 := by
  rcases hu with ⟨φ, h, hΔ, rfl⟩
  funext x
  rw [coordDivergence_grad (smooth₂ h x), hΔ]

theorem const (b : R3) : IsHarGrad3 (fun _ => b) :=
  of_grad (dot_mem b) (funext (grad_linear b)) (funext (coordDivergence_op.const b))

theorem zero : IsHarGrad3 0 := const 0

theorem add (hu : IsHarGrad3 u) (hv : IsHarGrad3 v) : IsHarGrad3 (u + v) := by
  rcases hu with ⟨φ, hφ, hf, rfl⟩
  rcases hv with ⟨ψ, hψ, hg, rfl⟩
  refine ⟨_, cubicSpace.add_mem hφ hψ, funext fun x => ?_,
    (funext fun x => grad_op.add_pi (diff hφ x) (diff hψ x)).symm⟩
  simpa only [hf, hg, Pi.zero_apply, add_zero] using! coordLaplacian_add (smooth₂ hφ x) (smooth₂ hψ x)

theorem smul (hu : IsHarGrad3 u) (c : ℝ) : IsHarGrad3 (c • u) := by
  rcases hu with ⟨φ, h, hf, rfl⟩
  refine ⟨_, cubicSpace.smul_mem c h, funext fun x => ?_, (grad_op.const_smul_pi c φ).symm⟩
  simpa only [hf, Pi.zero_apply, smul_zero] using! coordLaplacian_const_smul c φ x

theorem similarity (hu : IsHarGrad3 u) (p : R3) (r : ℝ) (O : R3 ≃ₗᵢ[ℝ] R3) :
    IsHarGrad3 (fun x => O (u (p + r • O.symm x))) := by
  by_cases hr : r = 0
  · simp only [hr, zero_smul, add_zero]
    exact const _
  have hd := divg_similarity (hu.smooth.differentiable (by simp)) hu.sol p r O
  rcases hu with ⟨φ, h, _, rfl⟩
  refine of_grad (cubicSpace.smul_mem r⁻¹ (cubicSpace.similarity h p r O)) ?_ hd
  rw [grad_op.const_smul_pi]
  ext x i
  rw [Pi.smul_apply, PiLp.smul_apply, grad_apply, partialDeriv]
  erw [((diff h _).hasFDerivAt.comp x
    ((O.symm.hasFDerivAt.const_smul r).const_add p)).fderiv]
  change r⁻¹ • fderiv ℝ φ _ (r • O.symm (unitVec i)) = _
  rw [map_smul, inv_smul_smul₀ hr,
    fderiv_eq_sum_partialDeriv, ← dot_unitVec_right, ← pair_move, dot_comm]
  rfl

theorem rescale (hu : IsHarGrad3 u) (p : R3) (r : ℝ) :
    IsHarGrad3 (fun x => u (p + r • x)) :=
  hu.similarity p r (LinearIsometryEquiv.refl ℝ R3)

end IsHarGrad3

namespace PotentialSynthesis

variable {s t : Set R3}

theorem zero_mem_HarmOn (s : Set R3) : 0 ∈ HarmOn s :=
  ⟨0, .zero, fun _ _ => rfl⟩

theorem add_mem_HarmOn (hu : u ∈ HarmOn s) (hv : v ∈ HarmOn s) :
    u + v ∈ HarmOn s := by
  rcases hu with ⟨u', hu, eu⟩
  rcases hv with ⟨v', hv, ev⟩
  exact ⟨_, hu.add hv, fun _ hx => congrArg₂ (· + ·) (eu hx) (ev hx)⟩

theorem smul_mem_HarmOn (c : ℝ) (hu : u ∈ HarmOn s) :
    c • u ∈ HarmOn s := by
  rcases hu with ⟨u', hu, eu⟩
  exact ⟨_, hu.smul c, fun _ hx => congrArg (c • ·) (eu hx)⟩

end PotentialSynthesis
end VorticityPreparation

namespace VorticityPreparation.PotentialSynthesis.Build

open scoped ContDiff FastVector

/-! ## Quadratic generator -/

/-- Mixed cubic tensor, applied to two vectors. -/
def strain : R3 →L[ℝ] R3 →L[ℝ] R3 := by
  let B (a x : R3) : R3 :=
    WithLp.toLp _ (fun i => a (i + 1) * x (i + 2) + a (i + 2) * x (i + 1))
  refine bilToCLM (LinearMap.mk₂ ℝ B ?_ ?_ ?_ ?_)
  all_goals
    intros
    ext
    dsimp [B]
    ring

theorem strain_apply (a x : R3) (i : Fin 3) :
    strain a x i = a (i + 1) * x (i + 2) + a (i + 2) * x (i + 1) := rfl

theorem strain_symm (a x : R3) : strain a x = strain x a := by
  ext i
  simp [strain_apply, mul_comm, add_comm]

/-- The mixed cubic generator, gradient of x₁ x₂ x₃. -/
def Q := instrument none

theorem Q_apply (x : R3) (i : Fin 3) :
    Q x i = x (i + 1) * x (i + 2) := rfl

theorem Q_eq : Q = fun x => (2⁻¹ : ℝ) • strain x x := by
  ext x i
  simp [Q_apply, strain_apply]
  ring

theorem Q_deriv (x : R3) : HasFDerivAt Q (strain x) x := by
  rw [Q_eq]
  apply ((strain.hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_smul (2⁻¹ : ℝ)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change (2⁻¹ : ℝ) • (strain x v + strain v x) = _
  rw [strain_symm v]
  module

theorem strain_tr (a : R3) (i : Fin 3) : strain a (unitVec i) i = 0 := by
  simp [strain_apply]

-- Helps when expanding a vector identity: simplify all three coordinates at once.
private theorem r3ext {x y : R3} (h : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2) : x = y := by
  rw [PiLp.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  exact h

theorem Q_harmonic : IsHarGrad3 Q := by
  let f (i : Fin 3) : R3 → ℝ := dot (unitVec i)
  apply IsHarGrad3.of_grad (φ := fun x => f 0 x * f 1 x * f 2 x)
  · simpa only [add_zero] using cubicSpace.triple_mem (unitVec 0) (unitVec 1) (unitVec 2) 0 0 0
  · funext x
    have h (i) : DifferentiableAt ℝ (f i) x := (dotCLM ℝ _).differentiableAt
    rw [grad_mul ((h _).fun_mul (h _)) (h _), grad_mul (h _) (h _)]
    apply r3ext
    simp [f, grad_linear, Q_apply, mul_comm]
  · funext x
    apply Finset.sum_eq_zero
    intro i _
    rw [partialDeriv, (Q_deriv x).fderiv, strain_tr]

end VorticityPreparation.PotentialSynthesis.Build
namespace VorticityPreparation.PotentialSynthesis

theorem instrument_harmonic : ∀ i, IsHarGrad3 (instrument i)
  | none => Build.Q_harmonic
  | some i => .const (unitVec i)

theorem BasicOn_subset_HarmOn (s : Set R3) : BasicOn s ⊆ HarmOn s :=
  fun _ ⟨i, c, h⟩ => ⟨_, (instrument_harmonic i).smul c, h⟩

/-- The constant field $(1,1,0)$ is a harmonic gradient that cannot be used
as one instrument on any nonempty set. The coordinate instruments
each have only one nonzero component. For the mixed cubic, whenever the
first two components are nonzero, so is the third. -/
theorem instrument_add_notMem_BasicOn {s : Set R3} (hs : s.Nonempty) :
    instrument (some 0) + instrument (some 1) ∉ BasicOn s := by
  rintro ⟨i, c, h⟩
  obtain ⟨x, hx⟩ := hs
  have eq (j) : unitVec 0 j + unitVec 1 j = c * instrument i x j :=
    congrArg (fun v : R3 => v j) (h hx)
  have u : c * instrument i x 0 = 1 := by simpa using (eq 0).symm
  have v : c * instrument i x 1 = 1 := by simpa using (eq 1).symm
  cases i with
  | some j => fin_cases j <;> simp [instrument] at u v
  | none =>
    change c * (x 1 * x 2) = 1 at u
    change c * (x 2 * x 0) = 1 at v
    have w : c * instrument none x 2 = 0 := by simpa using (eq 2).symm
    have hc : c ≠ 0 := fun h => by simp [h] at u
    have hx₁ : x 1 ≠ 0 := fun h => by simp [h] at u
    have hx₀ : x 0 ≠ 0 := fun h => by simp [h] at v
    exact mul_ne_zero hc (mul_ne_zero hx₀ hx₁) w

/-- Single-instrument fields form a proper subset of the locally harmonic
controls on any nonempty set. -/
theorem BasicOn_ssubset_HarmOn {s : Set R3} (hs : s.Nonempty) :
    BasicOn s ⊂ HarmOn s :=
  ⟨BasicOn_subset_HarmOn s, fun sub =>
    instrument_add_notMem_BasicOn hs
      (sub ⟨_, (instrument_harmonic (some 0)).add (instrument_harmonic (some 1)),
        Set.eqOn_refl _ _⟩)⟩

end VorticityPreparation.PotentialSynthesis
namespace VorticityPreparation.PotentialSynthesis.Build

open scoped ContDiff FastVector

/-! ## Explicit identities -/

theorem lie_at (v w : R3 → R3) (x : R3) :
    lieBracket v w x = fderiv ℝ w x (v x) - fderiv ℝ v x (w x) := by
  rw [lieBracket, advect_eq_fderiv, advect_eq_fderiv]

theorem const_Q (a : R3) :
    lieBracket (fun _ => a) Q = strain a := by
  funext x
  rw [lieBracket_op.const_left, advect_eq_fderiv, (Q_deriv x).fderiv, strain_symm]

theorem strain_strain (b a : R3) :
    lieBracket (strain b) (strain a) = cross (cross a b) := by
  funext x
  rw [lie_at, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  ext i
  simp +decide [strain_apply, cross_apply_fin, add_assoc]
  ring

/-! ## A radial rotation -/

private def R (a : R3) : R3 → R3 := lieBracket (cross a) Q

theorem cross_deriv (a x : R3) : HasFDerivAt (cross a) (crossCLM ℝ a) x :=
  (crossCLM ℝ a).hasFDerivAt

private theorem R_apply (a x : R3) :
    R a x = strain x (cross a x) - cross a (Q x) := by
  rw [R, lie_at, (Q_deriv x).fderiv, (cross_deriv a x).fderiv, crossCLM_apply]

private theorem R_deriv (a x v : R3) :
    fderiv ℝ (R a) x v =
      strain x (cross a v) + strain v (cross a x) - cross a (strain x v) := by
  have h := ((strain.hasFDerivAt.clm_apply (cross_deriv a x)).sub
    ((cross_deriv a _).comp x (Q_deriv x))).fderiv
  rw [funext (R_apply a)]
  exact DFunLike.congr_fun h v

local notation "z" => (unitVec 2 : R3)

/-- Radial rotation field with multiplier as function of radius squared. -/
def radial (a : R3) (h : ℝ → ℝ) (x : R3) : R3 :=
  h (dot x x) • cross a x

-- A short Lie word combination producing the basic radial rotation.
private theorem radial_identity :
    radial z id =
      (4⁻¹ : ℝ) • ((2 : ℝ) • lieBracket (R z) Q + lieBracket (R (unitVec 0)) (R (unitVec 1))) := by
  funext x
  simp only [radial, id_eq, Pi.smul_apply, Pi.add_apply, lie_at, R_deriv, (Q_deriv x).fderiv,
    R_apply, dot, Fin.sum_univ_three]
  apply r3ext
  dsimp [strain_apply, cross]
  simp [Q_apply]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem dot_deriv (x : R3) :
    HasFDerivAt (fun y : R3 => dot y y) ((2 : ℝ) • dotCLM ℝ x) x := by
  apply ((dotCLM ℝ).hasFDerivAt.clm_apply (hasFDerivAt_id x)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change dot x v + dot v x = 2 * dot x v
  rw [dot_comm v, two_mul]

theorem angle_deriv {h : ℝ → ℝ} (hh : Differentiable ℝ h) (x : R3) :
    HasFDerivAt (fun y : R3 => h (dot y y)) ((2 * deriv h (dot x x)) • dotCLM ℝ x) x := by
  apply ((hh _).hasDerivAt.hasFDerivAt.comp x (dot_deriv x)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change (2 * dot x v) * deriv h (dot x x) = (2 * deriv h (dot x x)) * dot x v
  ring

theorem const_cross (a b : R3) : lieBracket (fun _ => a) (cross b) = fun _ => cross b a := by
  funext x
  rw [lieBracket_op.const_left, advect_eq_fderiv, (cross_deriv ..).fderiv, crossCLM_apply]

theorem cross_bracket (b a : R3) :
    lieBracket (cross b) (cross a) = cross (cross a b) := by
  funext x
  rw [lie_at, (cross_deriv ..).fderiv, (cross_deriv ..).fderiv]
  simp only [crossCLM_apply, cross_cross_left, cross_cross_right]
  rw [dot_comm a b]
  abel

theorem div_cross (a : R3) : coordDivergence (cross a) = 0 := by
  funext x
  apply Finset.sum_eq_zero
  intro i _
  rw [partialDeriv, (cross_deriv ..).fderiv, crossCLM_apply, ← dot_unitVec_left, dot_cross_self_right]

section

variable {h : ℝ → ℝ} (hh : Differentiable ℝ h)
include hh

theorem adv_cross_radial (a x : R3) :
    advect (cross a) (fun y => h (dot y y)) x = 0 := by
  rw [advect_eq_fderiv, (angle_deriv hh x).fderiv]
  simp [dot_cross_self_right]

theorem div_radial (a : R3) : coordDivergence (radial a h) = 0 := by
  funext x
  unfold radial
  rw [coordDivergence_smul (angle_deriv hh x).differentiableAt (cross_deriv ..).differentiableAt,
    div_cross, adv_cross_radial hh]
  simp

theorem cross_radial (b a : R3) :
    lieBracket (cross b) (radial a h) = radial (cross a b) h := by
  funext x
  unfold radial
  rw [lieBracket_op.smul_right _ (angle_deriv hh x).differentiableAt
    (cross_deriv ..).differentiableAt, adv_cross_radial hh, zero_smul, zero_add, cross_bracket]

theorem const_radial (a : R3) :
    lieBracket (fun _ => a) (radial a h) =
      fun x => (2 * deriv h (dot x x) * dot a x) • cross a x := by
  funext x
  unfold radial
  rw [lieBracket_op.smul_right _ (angle_deriv hh x).differentiableAt
    (cross_deriv ..).differentiableAt, advect_eq_fderiv, (angle_deriv hh x).fderiv, const_cross,
    cross_self_eq_zero, smul_zero, add_zero, dot_comm a]
  rfl

end

/-! ## Lie generation -/

/-- Lie algebra closure conditions with basic generators. -/
structure Seed (P : (R3 → R3) → Prop) : Prop where
  add {v w} : P v → P w → P (v + w)
  scale (r : ℝ) {v} : P v → P (r • v)
  bracket {v w} : P v → P w → P (lieBracket v w)
  const (a) : P (fun _ => a)
  quad : P Q

theorem transverse {a b : R3} (ha : ‖a‖ = 1) (hb : dot a b = 0) :
    cross a (cross b a) = b := by
  rw [cross_cross_right, dot_self, ha, one_pow, one_smul, hb, zero_smul, sub_zero]

theorem exists_axis (b : R3) : ∃ a : R3, ‖a‖ = 1 ∧ b = ‖b‖ • a := by
  by_cases hb : b = 0
  · exact ⟨z, norm_unitVec _, by simp [hb]⟩
  have h : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  refine ⟨‖b‖⁻¹ • b, ?_, (smul_inv_smul₀ h b).symm⟩
  simp [norm_smul, inv_mul_cancel₀ h]

theorem exists_cross (b : R3) : ∃ a c : R3, b = cross a c := by
  suffices ∃ a : R3, ‖a‖ = 1 ∧ dot a b = 0 by
    obtain ⟨a, ha, hb⟩ := this
    exact ⟨_, _, (transverse ha hb).symm⟩
  by_cases h : cross z b = 0
  · refine ⟨unitVec 0, norm_unitVec _, ?_⟩
    simpa +decide [cross_apply_fin] using congrArg (fun y : R3 => y 1) h
  obtain ⟨a, ha, he⟩ := exists_axis (cross z b)
  refine ⟨a, ha, ?_⟩
  have ht : dot (‖cross z b‖ • a) b = 0 := by rw [← he, dot_comm, dot_cross_self_right]
  rw [dot_smul_left] at ht
  exact (mul_eq_zero.mp ht).resolve_left (norm_ne_zero_iff.mpr h)

theorem project_radial {a : R3} (ha : ‖a‖ = 1) (b : R3) (h : ℝ → ℝ) :
    radial b h = dot a b • radial a h + radial (cross a (cross b a)) h := by
  funext x
  rw [cross_cross_right, dot_self, ha, one_pow, one_smul]
  simp only [radial, Pi.add_apply, Pi.smul_apply, cross_sub_left, cross_smul_left]
  module

namespace Seed

variable {P : (R3 → R3) → Prop} (s : Seed P)
include s

theorem strain_mem (a : R3) : P (strain a) := by
  rw [← const_Q]
  exact s.bracket (s.const _) s.quad

theorem rotation (a : R3) : P (cross a) := by
  obtain ⟨b, c, rfl⟩ := exists_cross a
  rw [← strain_strain]
  exact s.bracket (s.strain_mem _) (s.strain_mem _)

theorem radial_mem (a : R3) : P (radial a id) := by
  have hr b : P (R b) := s.bracket (s.rotation b) s.quad
  have hz : P (radial z id) := by
    rw [radial_identity]
    exact s.scale _ (s.add (s.scale _ (s.bracket (hr _) s.quad)) (s.bracket (hr _) (hr _)))
  rw [project_radial (norm_unitVec 2), ← cross_radial differentiable_id]
  exact s.add (s.scale _ hz) (s.bracket (s.rotation _) hz)

theorem axial (a : R3) : P (fun x => dot a x • cross a x) := by
  have h := s.scale (2⁻¹) (s.bracket (s.const a) (s.radial_mem a))
  rw [const_radial differentiable_id] at h
  convert h using 1
  funext x
  rw [Pi.smul_apply, deriv_id]
  module

/-- Raising shear degree by bracket against axial rotation. -/
theorem shear {a b : R3} (ha : ‖a‖ = 1) (hb : dot a b = 0) (n : ℕ) :
    P (fun x => (dot a x) ^ n • b) := by
  induction n generalizing b with
  | zero => simpa using s.const b
  | succ n ih =>
    convert s.bracket (ih (dot_cross_self_right _ b)) (s.axial a) using 1
    funext x
    have hd : HasFDerivAt (dot a) (dotCLM ℝ a) x := (dotCLM ℝ a).hasFDerivAt
    rw [lieBracket, advect_smul _ hd.differentiableAt (cross_deriv ..).differentiableAt,
      advect_smul _ (hd.differentiableAt.fun_pow n) (differentiableAt_const _), advect_const,
      advect_eq_fderiv, advect_eq_fderiv, advect_eq_fderiv, hd.fderiv, (cross_deriv ..).fderiv,
      (hd.pow n).fderiv]
    simp [dot_cross_self_left, dot_cross_self_right, transverse ha hb, smul_smul, pow_succ']

end Seed

end VorticityPreparation.PotentialSynthesis.Build

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.FramesAndStationMoments
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Scatter.CubeProof.SymbolicBroadcastingIdentity
import OAI.Analysis.AsymptoticField.MovingDomain.RegularizedNewtonPotential
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PhysicalSignalFormula


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.PressureLaw.Scatter.CubeProof

open Set Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-!
## Quartic kernel

Off diagonal, the STF contraction of ∇⁴G is a radial weight times `symbol`.
-/

section

open Matrix Filter
variable [Scale]

def radial (n : ℕ) (r : AsymptoticVector3) : 𝓡 :=
  MovingDomain.Plummer.coeff * (clen r)⁻¹ ^ n

def kernel (is : List (Fin 3)) := NearlyInternal.cKernel (iteratedPartialDeriv is (newtonKernel 0))

variable {r : AsymptoticVector3}

lemma radial_raise (hr : r ≠ 0) (n k : ℕ) :
    radial n r = radial (n + 2 * k) r * (r ⬝ᵥ r)^k := by
  have l := (clen_pos.mpr hr).ne'
  rw [radial, radial, ← sq_clen, ← pow_mul, pow_add, mul_assoc, mul_assoc,
    inv_pow _ (2 * k), inv_mul_cancel₀ (pow_ne_zero _ l), mul_one]

private lemma radial_cd (hr : r ≠ 0) (i : Fin 3) (n : ℕ) :
    HasRegularDerivAlongAt r (asymptoticUnitVec i) (radial n) (-n * radial (n + 2) r * r i) := by
  have l := (clen_pos.mpr hr).ne'
  refine ((HasRegularDerivAlongAt.const _).mul ((((regularAt_clen hr).cdat _).inv l).pow n)).of_eq ?_
  rw [dirDerivWithin_clen hr, dotProduct_asymptoticUnitVec, radial]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, zero_mul, zero_add, pow_add]
    ring

private lemma by_cd (hr : r ≠ 0) {v : AsymptoticVector3} {f g : AsymptoticVector3 → 𝓡} {a b : 𝓡}
    (hf : HasRegularDerivAlongAt r v f a) (he : ∀ {r}, r ≠ 0 → f r = g r)
      (hg : HasRegularDerivAlongAt r v g b) :
    a = b := by
  rw [← hf.eqn, ← hg.eqn]
  exact dirDerivWithin_congr_near (mem_of_superset (isOpen_ne.mem_nhds hr) fun _ hx => he hx) v

variable [NearlyInternal.ColKernelTheory]

lemma kernel_reg (is : List (Fin 3)) : RegularOn (kernel is) {0}ᶜ :=
  (NearlyInternal.newtonianPotential_isCKernel.iteratedPartialDeriv is).regOn

private lemma kernel_cd (hr : r ≠ 0) (is : List (Fin 3)) (i : Fin 3) :
    HasRegularDerivAlongAt r (asymptoticUnitVec i) (kernel is) (kernel (i :: is) r) :=
  ⟨(kernel_reg is).regAt (isOpen_ne.mem_nhds hr),
    (NearlyInternal.newtonianPotential_isCKernel.iteratedPartialDeriv is).cd i hr⟩

lemma kernel_zero (hr : r ≠ 0) : kernel [] r = radial 1 r := by
  rw [radial, pow_one]; exact MovingDomain.Plummer.cKernel_value hr

lemma kernel_one (i : Fin 3) (hr : r ≠ 0) :
    kernel [i] r = -(radial 3 r * r i) :=
  by_cd hr (kernel_cd hr [] i) kernel_zero ((radial_cd hr i 1).of_eq (by ring))

/-- Contract the inner two indices. -/
def twice (A : AsymptoticMatrix3) (is : List (Fin 3)) (r : AsymptoticVector3) : 𝓡 :=
  ∑ i, ∑ j, A i j * kernel (is ++ [i, j]) r

private def form (A : AsymptoticMatrix3) (r : AsymptoticVector3) : 𝓡 := (A *ᵥ r) ⬝ᵥ r

variable {A B : AsymptoticMatrix3}

private lemma twice_cd (hr : r ≠ 0) (A : AsymptoticMatrix3) (is : List (Fin 3)) (i : Fin 3) :
    HasRegularDerivAlongAt r (asymptoticUnitVec i) (twice A is) (twice A (i :: is) r) := by
  unfold twice
  refine HasRegularDerivAlongAt.sum _ fun k => HasRegularDerivAlongAt.sum _ fun l => ?_
  exact ((HasRegularDerivAlongAt.const _).mul (kernel_cd hr _ i)).of_eq
    (by rw [zero_mul, zero_add]; rfl)

omit [NearlyInternal.ColKernelTheory] in
private lemma delta (i j : Fin 3) : asymptoticUnitVec i j = (1 : AsymptoticMatrix3) i j := by
  simp [asymptoticUnitVec, Pi.single_apply, Matrix.one_apply, eq_comm]

private lemma twice_zero (ha : STF A) (hr : r ≠ 0) :
    twice A [] r = 3 * radial 5 r * form A r := by
  have e : twice A [] r = contract A
      ((3 * radial 5 r) • vecMulVec r r - radial 3 r • (1 : AsymptoticMatrix3)) := by
    rw [twice, contract_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
    refine by_cd hr (kernel_cd hr [j] i) (kernel_one j) ?_
    refine (((radial_cd hr i 3).mul (HasRegularDerivAlongAt.id.apply j)).neg).of_eq ?_
    simp only [delta, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    ring
  rw [e, contract_comm, sub_contract, smul_contract, smul_contract, one_contract,
    ha.2, mul_zero, sub_zero, outer_contract]; rfl

omit [NearlyInternal.ColKernelTheory] in
private lemma switch (ha : STF A) (v w : AsymptoticVector3) :
    (A *ᵥ v) ⬝ᵥ w = (A *ᵥ w) ⬝ᵥ v := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ha.1]

omit [NearlyInternal.ColKernelTheory] in
private lemma form_cd (ha : STF A) (i : Fin 3) :
    HasRegularDerivAlongAt r (asymptoticUnitVec i) (form A) (2 * (A *ᵥ r) i) := by
  unfold form
  jets
  rw [Matrix.zero_mulVec, zero_add, switch ha, dotProduct_asymptoticUnitVec, two_mul]

private lemma twice_one (ha : STF A) (j : Fin 3) (hr : r ≠ 0) :
    twice A [j] r =
      -15 * radial 7 r * form A r * r j + 6 * radial 5 r * (A *ᵥ r) j := by
  refine by_cd hr (twice_cd hr A [] j) (twice_zero ha) ?_
  jets [radial_cd hr, form_cd (r := r) ha]
  ring

private lemma twice_two (ha : STF A) (hr : r ≠ 0) :
    (of fun i j => twice A [i, j] r) =
      (105 * radial 9 r * form A r) • vecMulVec r r -
      (30 * radial 7 r) • twins (A *ᵥ r) r -
      (15 * radial 7 r * form A r) • (1 : AsymptoticMatrix3) +
      (6 * radial 5 r) • A := by
  ext i j
  refine by_cd hr (twice_cd hr A [j] i) (twice_one ha j) ?_
  jets [radial_cd hr, form_cd (r := r) ha]
  have e : (A *ᵥ asymptoticUnitVec i) j = A i j :=
    (congrFun (mulVec_asymptoticUnitVec A i) j).trans (congrFun (congrFun ha.1 i) j)
  simp only [Matrix.zero_mulVec, zero_add, e, delta, twins, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  ring

lemma quartic_kernel (ha : STF A) (hb : STF B) (hr : r ≠ 0) :
    (∑ i, ∑ j, B i j * twice A [i, j] r) = radial 9 r * symbol r A B := by
  refine (contract_sum B (of fun i j => twice A [i, j] r)).symm.trans ?_
  rw [twice_two ha hr, contract_comm]
  simp only [add_contract, sub_contract, smul_contract, twins, outer_contract, one_contract,
    hb.2, mul_zero, sub_zero, form, symbol]
  rw [switch hb (A *ᵥ r), dotProduct_comm (B *ᵥ r) (A *ᵥ r),
    radial_raise hr 5 2, radial_raise hr 7 1]
  ring

end

/-!
## Punctured kernel integrals

Recover the collective distributional identity from the off-diagonal one.
Every ∇⁴G source here vanishes cubically at the receiver.
-/

section

open Metric Filter Topology
variable [Scale]

/-- Smooth cutoff to the near region. -/
def notch (x : AsymptoticVector3) (d : ℝ) : AsymptoticVector3 → 𝓡 :=
  if h : 0 < d then (exists_ballCut x h).choose else 0

def far (x : AsymptoticVector3) (d : ℝ) (f : AsymptoticVector3 → 𝓡) : AsymptoticVector3 → 𝓡 :=
  fun y => (1 - notch x d y) * f y

/-- Space integral after excising the point x at arbitrarily small scales;
not meant as a general integration theory. -/
structure Punctured (x : AsymptoticVector3) (f : AsymptoticVector3 → 𝓡) (z : 𝓡) : Prop where
  cut : ∀ d : ℝ, 0 < d → Spaceable (far x d f)
  lim : Tendsto (fun d => spaceIntegral (far x d f)) (𝓝[>] 0) (𝓝 z)

private lemma notch_spec (x : AsymptoticVector3) {d : ℝ} (hd : 0 < d) :
    Regular (notch x d) ∧
    (∀ y, JetBound {v | ‖v‖ ≤ d} (notch x d) y 1) ∧
    Function.support (notch x d) ⊆ closedBall x d ∧
    ∀ y ∈ Metric.ball x d, notch x d y = 1 := by
  rw [notch, dite_eq_left hd]
  exact (exists_ballCut _ hd).choose_spec

variable {x : AsymptoticVector3} {f g : AsymptoticVector3 → 𝓡} {z w : 𝓡}

private lemma far_zero {d : ℝ} (hd : 0 < d) {y} (hy : y ∈ Metric.ball x d) :
    far x d f y = 0 := by
  rw [far, (notch_spec x hd).2.2.2 _ hy, sub_self, zero_mul]

namespace Punctured

lemma congr (h : Punctured x f z) (he : ∀ y ≠ x, f y = g y) : Punctured x g z := by
  have e (d : ℝ) (hd : 0 < d) : far x d f = far x d g := by
    funext y
    obtain rfl | hy := eq_or_ne y x
    · simp only [far_zero hd (mem_ball_self hd)]
    · rw [far, far, he _ hy]
  refine ⟨fun d hd => e d hd ▸ h.cut d hd, h.lim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [e d hd]

lemma eq (hf : Punctured x f z) (hg : Punctured x g w)
    (he : ∀ y ≠ x, f y = g y) : z = w :=
  tendsto_nhds_unique (hf.congr he).lim hg.lim

lemma mul (h : Punctured x f z) (a : 𝓡) :
    Punctured x (fun y => a * f y) (a * z) := by
  have e d : far x d (fun y => a * f y) = fun y => a • far x d f y :=
    funext fun _ => mul_left_comm ..
  constructor
  · intro d hd
    rw [e d]
    exact (h.cut _ hd).smul_left (.const _)
  · refine (h.lim.const_mul a).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    rw [e d, spaceIntegral_smul (h.cut d hd)]
    rfl

lemma sum {I : Type} [Fintype I] {f : I → AsymptoticVector3 → 𝓡} {z : I → 𝓡}
    (h : ∀ i, Punctured x (f i) (z i)) :
    Punctured x (fun y => ∑ i, f i y) (∑ i, z i) := by
  have e d : far x d (fun y => ∑ i, f i y) = fun y => ∑ i, far x d (f i) y :=
    funext fun _ => Finset.mul_sum ..
  constructor
  · intro d hd
    rw [e d]
    exact Spaceable.sum fun i _ => (h i).cut d hd
  · refine (tendsto_finsetSum _ (fun i _ => (h i).lim)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    rw [e d, spaceIntegral_sum (fun i _ => (h i).cut d hd)]

end Punctured

private lemma far_spaceable (hf : RegularOn f {x}ᶜ) (hb : BoundedSupport f) {d : ℝ} (hd : 0 < d) :
    Spaceable (far x d f) := by
  have reg : RegularOn (far x d f) {x}ᶜ :=
    ((RegularOn.const 1).sub (RegularOn.mono (notch_spec x hd).1 (subset_univ _))).mul hf
  obtain ⟨χ, hc, -, hs, he⟩ := exists_ballCut x (half_pos hd)
  refine ⟨niOn_split_mask (RegularOn.ni hc) ?_ ?_, hb.mul_left _⟩
  · exact (NearlyInternalOn.const 0).congr fun _ hy =>
      far_zero hd (closedBall_subset_ball (half_lt_self hd) (hs hy.2))
  · refine reg.ni.mono fun y hy (h : y = x) => hy.2 ?_
    rw [h, he x (mem_ball_self (half_pos hd))]

/-- Derivative bound with one variable jet factor and one fixed regular
factor. Only the former needs bounds through all orders. -/
private lemma derivative_bound (x : AsymptoticVector3) (is : List (Fin 3)) (hf : Regular f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ y ∈ closedBall x d,
    ∀ (g : AsymptoticVector3 → 𝓡) A, JetBound {v | ‖v‖ ≤ d} g y A →
      ‖cds univ (is.map asymptoticUnitVec) (fun z => g z • f z) y‖ ≤ C * A / d^is.length := by
  induction is using List.reverseRecOn generalizing f with
  | nil =>
    refine ⟨‖f x‖ + 1, by positivity, ?_⟩
    have h : ContinuousAt f x := (RegularOn.regAt hf univ_mem).diff.continuousAt
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
      (h.norm.eventually (gt_mem_nhds (show ‖f x‖ < ‖f x‖ + 1 by simp)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with d hdr
    intro y hy g A hg
    rw [List.map_nil, cds_nil, norm_smul, mul_comm, List.length_nil, pow_zero, div_one]
    gcongr
    · exact le_of_lt (h (closedBall_subset_ball hdr hy))
    · exact hg.norm
  | append_singleton is i ih =>
    obtain ⟨C, cp, hc⟩ := ih hf
    obtain ⟨D, dp, hd⟩ := ih (RegularOn.cd hf uniqueDiffOn_univ (asymptoticUnitVec i))
    refine ⟨C + D, add_pos cp dp, ?_⟩
    filter_upwards [hc, hd, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with d hc hd h
    obtain ⟨(d0 : 0 < d), (d1 : d ≤ 1)⟩ := h
    intro y hy g A hg
    have ha := hg.nonneg
    have hg' := hg.dirDerivWithin_of_ball_subset d0
      (fun _ => mem_closedBall_zero_iff.mp) (asymptoticUnitVec i)
    rw [norm_asymptoticUnitVec, one_mul] at hg'
    rw [List.map_append, List.map_singleton, hg.reg.cds_smul_append (RegularOn.regAt hf univ_mem),
      List.length_append, List.length_singleton, add_mul, add_div]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [pow_succ', ← div_div, mul_div_assoc]
      exact hc y hy _ _ hg'
    · exact (hd y hy _ _ hg).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one d0.le d1 (by omega)))

def beam (x e : AsymptoticVector3) (j : ℕ) (f : AsymptoticVector3 → 𝓡) (y : AsymptoticVector3) :=
  (e ⬝ᵥ (x - y))^j * f y

private lemma beam_regular (hf : Regular f) (x e : AsymptoticVector3) (j : ℕ) :
    Regular (beam x e j f) :=
  (((RegularOn.const _).dot ((RegularOn.const _).sub .id)).pow j).mul hf

private lemma offset {d : ℝ} {y} (hy : y ∈ closedBall x d) :
    JetBound {v | ‖v‖ ≤ d} (fun z => x - z) y d := by
  refine JetBound.of_dirDerivWithin ((RegularAt.const x).sub .id) ?_ (fun v hv => ?_)
  · rwa [← dist_eq_norm, dist_comm]
  · have e : dirDerivWithin univ v (fun z => x - z) = fun _ => -v := by
      funext z
      chain_cd
      rw [zero_sub]
    rw [e]
    exact (JetBound.const _).mono (by rwa [norm_neg])

variable [NearlyInternal.ColKernelTheory]

/-- Near term costs O(d): two powers from Newton, j powers from the
beam factor; each derivative can cost one power. -/
private lemma near_small (hf : Regular f) (hb : BoundedSupport f)
    (x e : AsymptoticVector3) (is : List (Fin 3)) {j : ℕ} (hj : is.length ≤ j + 1) :
    Tendsto (fun d => cds univ (is.map asymptoticUnitVec)
      (NearlyInternal.cNewton (notch x d * beam x e j f)) x)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, c0, h⟩ := derivative_bound x is hf
  have lim : Tendsto (fun d => C * ‖e‖^j * d) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      ((show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).const_mul (C * ‖e‖^j)))
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [h, Ioc_mem_nhdsGT one_pos] with d h hd
  obtain ⟨(d0 : 0 < d), d1⟩ := hd
  let g := notch x d * beam x e j f
  obtain ⟨rn, jet, sn, -⟩ := notch_spec x d0
  have r : Regular g := RegularOn.mul rn (beam_regular hf x e j)
  have b : BoundedSupport g := (hb.mul_left _).mul_left _
  have s : Function.support (cds univ (is.map asymptoticUnitVec) g) ⊆ closedBall x d :=
    (subset_tsupport _).trans ((tsupport_cds_subset ..).trans (closure_minimal
      (fun y hy => sn (show notch x d y ≠ 0 from fun h => hy (by simp [g, h])))
      isClosed_closedBall))
  have bound y : ‖cds univ (is.map asymptoticUnitVec) g y‖ ≤ C * (‖e‖ * d)^j / d^is.length := by
    by_cases z : cds univ (is.map asymptoticUnitVec) g y = 0
    · rw [z, norm_zero]
      positivity
    have hy := s z
    have eg : g = fun y => (notch x d y * (e ⬝ᵥ (x - y))^j) • f y :=
      funext fun y => (mul_assoc ..).symm
    rw [eg]
    refine h y hy _ _ ?_
    exact ((jet y).mul (((JetBound.const e).dot (offset hy)).pow j)).mono (by rw [one_mul])
  rw [NearlyInternal.cNewton_op.cds r b]
  refine (NearlyInternal.cNewton_op.norm
    (RegularOn.cds r uniqueDiffOn_univ _) d0 s bound x (.inr rfl)).trans ?_
  rw [Real.rpow_two, mul_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ = C * ‖e‖^j * d * d^(j + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one d0.le d1 hj) (by positivity)

private lemma cut_newton (hf : Regular f) (hb : BoundedSupport f) (x : AsymptoticVector3)
    (is : List (Fin 3)) {d : ℝ} (hd : 0 < d) :
    spaceIntegral (far x d (fun y => f y * kernel is (x - y))) =
      cds univ (is.map asymptoticUnitVec) (NearlyInternal.cNewton f) x -
      cds univ (is.map asymptoticUnitVec) (NearlyInternal.cNewton (notch x d * f)) x := by
  have e : far x d f = f - notch x d * f := by
    funext y
    rw [far, sub_mul, one_mul]; rfl
  have hr : Regular (notch x d * f) := RegularOn.mul (notch_spec x hd).1 hf
  have b : BoundedSupport (notch x d * f) := hb.mul_left _
  have rf : Regular (far x d f) := e.symm ▸ (RegularOn.sub hf hr : Regular (f - notch x d * f))
  have off : x ∉ tsupport (far x d f) :=
    notMem_tsupport_iff_eventuallyEq.mpr
      (mem_of_superset (ball_mem_nhds x hd) (fun _ => far_zero hd))
  have cd : cds univ (is.map asymptoticUnitVec) (NearlyInternal.cNewton (far x d f)) x = _ :=
    NearlyInternal.newtonianPotential_isCKernel.conv_off_cds (by norm_num) rf (hb.mul_left _) is off
  have r := (RegularOn.regAt (x := x) (NearlyInternal.cNewton_op.reg hf hb) univ_mem).cdr
  have s := (RegularOn.regAt (x := x) (NearlyInternal.cNewton_op.reg hr b) univ_mem).cdr
  calc
    _ = cds univ (is.map asymptoticUnitVec) (NearlyInternal.cNewton (far x d f)) x := by
      rw [cd]
      refine congrArg spaceIntegral (funext fun y => ?_)
      change (1 - _) * (f y * kernel is (x - y)) = kernel is (x - y) * ((1 - _) * f y)
      rw [← mul_assoc, mul_comm]
    _ = _ := by rw [e, NearlyInternal.cNewton_op.sub hf hr hb b]; exact r.cds_sub s _

/-- Chord multiplied into the emission (not differentiated along with
the kernel) gives an ordinary punctured integral formula. -/
lemma punctured_beam (hf : Regular f) (hb : BoundedSupport f)
    (x e : AsymptoticVector3) (is : List (Fin 3)) {j : ℕ} (hj : is.length ≤ j + 1) :
    Punctured x (fun y => beam x e j f y * kernel is (x - y))
      (cds univ (is.map asymptoticUnitVec) (NearlyInternal.cNewton (beam x e j f)) x) := by
  have r := beam_regular hf x e j
  have b : BoundedSupport (beam x e j f) := hb.mul_left _
  constructor
  · intro d hd
    refine far_spaceable ((RegularOn.mono r (subset_univ _)).mul ?_) (b.mul_right _) hd
    exact (kernel_reg is).comp ((RegularOn.const _).sub .id)
      fun y hy => sub_ne_zero.mpr (Ne.symm hy)
  · let c := cds univ (is.map asymptoticUnitVec) (NearlyInternal.cNewton (beam x e j f)) x
    have t := (tendsto_const_nhds (x := c)).sub (near_small hf hb x e is hj)
    rw [sub_zero] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact (cut_newton r b x is hd).symm

end

/-!
## Integrate

Combine the exact separated identity with the punctured kernel formula.
-/

section

variable [Scale] [NearlyInternal.ColKernelTheory] {s : Shot} {Ω : Set AsymptoticVector3}
variable (hs : s.OK Ω) (ho : OpenRep Ω)
variable {u v f : AsymptoticVector3 → 𝓡} {x : AsymptoticVector3}

include hs ho in
lemma punctured_chord {A : AsymptoticVector3 → AsymptoticMatrix3} (ha : Source Ω A)
    (x e : AsymptoticVector3) {j : ℕ} (hj : 3 ≤ j)
    (hA : ∀ y, STF (s.push Ω A y)) {B} (hB : STF B) :
    Punctured x (fun y => radial 9 (x - y) *
      ((e ⬝ᵥ (x - y))^j * symbol (x - y) (s.push Ω A y) B))
      (contract B (hess (s.psi Ω (s.chord e x j A)) x)) := by
  let S := s.chord e x j A
  have hs' : Source Ω S := hs.chord_source ha e x j
  have r := RegularOn.regAt (x := x) (hs.regular_psi ho hs') Filter.univ_mem
  have p k l : Punctured x (fun y => twice (s.push Ω S y) [k, l] (x - y))
      (hess (s.psi Ω S) x k l) := by
    rw [hess_apply r, hs.cds_psi ho hs']
    unfold twice S
    rw [hs.push_chord ho]
    exact Punctured.sum fun i => Punctured.sum fun t =>
      punctured_beam (RegularOn.entry (hs.regular_push ho ha) i t) ((hs.bounded_push ho ha).entry i t)
        x e [k, l, i, t] (by simp; omega)
  rw [contract_sum]
  refine (Punctured.sum fun k => Punctured.sum fun l => (p k l).mul (B k l)).congr ?_
  intro y hy
  unfold S
  rw [hs.push_chord ho, quartic_kernel ((hA y).smul _) hB (sub_ne_zero.mpr (Ne.symm hy)),
    smul_symbol]

include hs ho in
lemma punctured_tone (hf : Source Ω f) (x : AsymptoticVector3) (b : Tone) :
    Punctured (s.Y x)
      (fun y => radial 9 (s.Y x - y) * s.push Ω f y * desired (s.Y x - y) b)
      (b.value s Ω f x) := by
  have h := hs.regular_push ho hf
  have g := hs.bounded_push ho hf
  have p := punctured_beam h g (s.Y x) 0 (j := 0)
  have e : beam (s.Y x) 0 0 (s.push Ω f) = s.push Ω f := funext fun y => by simp [beam]
  rw [e] at p
  cases b with
  | potential =>
    refine (p [] (by decide)).congr fun y hy => ?_
    have d := sub_ne_zero.mpr (Ne.symm hy)
    rw [kernel_zero d, radial_raise d 1 4, desired]
    ring
  | gradient i =>
    rw [Tone.value, Shot.newt, ← NearlyInternal.dirDerivWithin_cNewton h g]
    refine (p [i] (by simp)).congr fun y hy => ?_
    have d := sub_ne_zero.mpr (Ne.symm hy)
    rw [kernel_one _ d, radial_raise d 3 3, desired]
    ring

def emission (s : Shot) (u f : AsymptoticVector3 → 𝓡) (a : Arrow) (y : AsymptoticVector3) :=
  f y • s.paint (fun _ => fixed 0) (mask s u a.pre) y

/-- Use a physical-coordinate source lamp. Values off the image are irrelevant. -/
def physical (s : Shot) (Ω : Set AsymptoticVector3)
    (u f : AsymptoticVector3 → 𝓡) (y : AsymptoticVector3) (l : Lamp) : Prop :=
  l.OK ∧ ∀ a, s.push Ω (emission s u f a) y = s.push Ω (u * f) y • transmit l a

include hs ho in
omit [NearlyInternal.ColKernelTheory] in
lemma exists_physical (u f : AsymptoticVector3 → 𝓡) (hx : x ∈ Ω) (y) : ∃ l, physical s Ω u f y l := by
  by_cases hy : y ∈ s.Y '' Ω
  · obtain ⟨y, hy, rfl⟩ := hy
    refine ⟨_, (hs.spot y hy).lamp, fun a => ?_⟩
    rw [hs.push_apply ho _ hy, hs.push_apply ho _ hy, emission, Shot.paint, mask,
      Lamp.birth_smul, smul_smul, mul_comm]; rfl
  · exact ⟨_, (hs.spot x hx).lamp, fun a => by
      rw [Shot.OK.push_off _ hy, Shot.OK.push_off _ hy, zero_smul]⟩

variable [Projection] (hu : Source Ω u) (hv : Source Ω v) (hf : RegularOn f Ω) (hx : x ∈ Ω)
include hs ho hu hv hf hx

lemma punctured_send {l : AsymptoticVector3 → Lamp} (hl : ∀ y, physical s Ω u f y (l y))
    (b : Tone) (a : Arrow) :
    Punctured (s.Y x) (fun y =>
      let r := s.Y x - y;
      -(v x * (radial 9 r * s.push Ω (u * f) y)) *
        ((direction a ⬝ᵥ r)^b.order * symbol r (transmit (l y) a) (receive (s x).L a)))
      (a.send s Ω u v b f x) := by
  have hj : 3 ≤ b.order := by cases b <;> simp [Tone.order]
  have m := hs.mask_source hu a.pre
  rw [Arrow.send, hs.gate_cube ho (.const _) (.const _) m (hs.mask_source hv _) _ hj hf hx,
    Shot.paint, mask, Lamp.birth_smul, smul_contract, ← neg_mul]
  have ha : Source Ω (emission s u f a) := (hs.paint_source (.const _) m).smul_left hf
  have hA y : STF (s.push Ω (emission s u f a) y) := by
    rw [(hl y).2 a]
    exact ((hl y).1.birth_STF _ _).smul _
  have hB : STF (receive (s x).L a) := (hs.spot x hx).lamp.birth_STF _ _
  refine ((punctured_chord hs ho ha (s.Y x) (direction a) hj hA hB).mul _).congr fun y _ => ?_
  rw [(hl y).2 a, smul_symbol]
  ring

lemma integrates {b : Tone} {k} {n} {a : Fin n → Arrow} (hid : Identity b k a) :
    (v x * b.value s Ω (u * f) x) • asymptoticUnitVec k =
      ∑ i, (a i).send s Ω u v b f x • tag (a i).dest := by
  choose l hl using exists_physical hs ho u f hx
  funext j
  let F := u * f
  have hF : Source Ω F := hu.smul_right hf
  have L := ((punctured_tone hs ho hF x b).mul (v x)).mul (asymptoticUnitVec k j)
  have R := Punctured.sum fun i => (punctured_send hs ho hu hv hf hx hl b (a i)).mul
    (tag (a i).dest j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm _ (asymptoticUnitVec k j),
    mul_comm _ (tag _ j)]
  refine L.eq R fun y _ => ?_
  have e := congrFun (hid (s.Y x - y) _ _ (hl y).1 (hs.spot x hx).lamp) j
  simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
  dsimp only [F]
  rw [← mul_assoc (v x), mul_comm (asymptoticUnitVec k j), mul_assoc, e, mul_neg,
    ← neg_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_comm]

end

end PressureFeedback.PressureLaw.Scatter.CubeProof

namespace PressureFeedback.PressureLaw.Scatter
open Analysis.AsymptoticField CubeProof
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-- Broadcasts for the Newton potential and each of its partial derivatives.
Directions and coefficient formulas fixed; cutoff masks on each side arbitrary. -/
public theorem broadcast [NearlyInternal.ColKernelTheory] [Projection] (b : Tone) (k : Fin 3) :
    ∃ n : ℕ, ∃ a : Fin n → Arrow,
    ∀ [Scale] {s : Shot} {Ω} (_ : s.OK Ω) (_ : OpenRep Ω) {u v f : AsymptoticVector3 → 𝓡}
      (_ : Source Ω u) (_ : Source Ω v) (_ : RegularOn f Ω) {x} (_ : x ∈ Ω),
      (v x * b.value s Ω (u * f) x) • asymptoticUnitVec k =
        ∑ i, (a i).send s Ω u v b f x • tag (a i).dest := by
  obtain ⟨n, a, h⟩ := identity b k
  exact ⟨n, a, fun hs ho _ _ _ hu hv hf _ hx => integrates hs ho hu hv hf hx h⟩

end PressureFeedback.PressureLaw.Scatter

end

end OAI.MathematicalPhysics.NavierStokes

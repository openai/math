module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ConstraintAdj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Column
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.FlatLemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevNonlinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.ScopedNS
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Interior regularity of a constraint-range annihilator

Implements `Ell.API` from `Adj`, the analytic step of Zd1.2: if the linearized
modified constraint range fails to be dense in H⁶ (precise target `Density`),
there is a nonzero C² interior solution of the weak adjoint equations.
We give a direct proof of the elliptic regularity needed here, using Fourier
modes on the torus; all estimates are at a single background.

* Part I (`decay`): local mode decay for any adjoint solution, initially of
  order H⁻⁶, for a vector Laplace system with lower-order terms.
* Part II (`representation`): from that decay, an interior C² representative.
* Part III (`makeAPI`): Hahn–Banach and reduction to that Laplace system by
  composing the linearized constraint operator with a simple test substitution
  (`kernel_substitution`). This leaves the representative solving the original
  weak adjoint system.

The further deduction, from a component-wise patch condition to density, is
separate (`Adj.API`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Ell

set_option autoImplicit false

noncomputable section

open PDE
open scoped ContDiff Topology

local notation "X" => V 3

/-!
## I. Constraint adjoint regularity by Fourier probing

Suppose a linear functional `F`, bounded on periodic H⁶, annihilates the range
of a system `P = Δ + lower` on tests supported in a given open set. Test on
oscillatory functions to bootstrap estimates for `F` on individual modes
times cutoffs, from order +6 to order -8. The order-one error per expansion
is lower than the order-two leading diagonal symbol; thus, at each induction
step we recover a power of frequency at the cost of two derivatives on
the cutoff.
-/

section Modes
open Extensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Test (U : Set X) (k : ℕ∞ω) (f : X → E) : Prop where
  per : IsPeriodic f
  reg : ContDiff ℝ k f
  supp : tsupport f ⊆ U

variable {U : Set X}

namespace Test

variable {k l : ℕ∞ω} {f g : X → E}

lemma lower (h : Test U k f) (le : l ≤ k) : Test U l f :=
  ⟨h.per, h.reg.of_le le, h.supp⟩

lemma zero : Test U k (0 : X → E) :=
  ⟨isPeriodic_const 0, contDiff_const, by simp⟩

lemma add (h : Test U k f) (h' : Test U k g) : Test U k (f + g) :=
  ⟨h.per.add h'.per, h.reg.add h'.reg,
    (tsupport_add ..).trans (Set.union_subset h.supp h'.supp)⟩

lemma sum {ι : Type*} {g : ι → X → E} (s : Finset ι)
    (h : ∀ i, Test U k (g i)) : Test U k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma smul (h : Test U k f) {g : X → ℝ} (hp : IsPeriodic g) (hr : ContDiff ℝ k g) :
    Test U k (g • f) :=
  ⟨(hp.prodMk h.per).comp (fun p => p.1 • p.2), hr.smul h.reg,
    (tsupport_smul_subset_right g f).trans h.supp⟩

lemma smul_const (h : Test U k f) (c : ℝ) : Test U k (c • f) :=
  h.smul (isPeriodic_const c) contDiff_const

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma clm_apply (h : Test U k f) {a : X → E →L[ℝ] G}
    (hp : IsPeriodic a) (hr : ContDiff ℝ k a) :
    Test U k (fun x => a x (f x)) := by
  refine ⟨(hp.prodMk h.per).comp (fun p => p.1 p.2), hr.clm_apply h.reg,
    Set.Subset.trans ?_ h.supp⟩
  refine closure_mono ?_
  intro x hx hc
  exact hx (by simp only [hc, map_zero])

lemma clm (h : Test U k f) (a : E →L[ℝ] G) :
    Test U k (fun x => a (f x)) :=
  h.clm_apply (isPeriodic_const a) contDiff_const

lemma deriv (h : Test U k f) (le : l + 1 ≤ k) (i : Fin 3) :
    Test U l (pd i f) :=
  ⟨h.per.pd i, h.reg.pd i le, (tsupport_fderiv_apply_subset ..).trans h.supp⟩

end Test

set_option genInjectivity false in
set_option genSizeOf false in
/-- Laplace plus a regular variable-coefficient order-one perturbation. -/
structure Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : X → E →L[ℝ] E
  b : Fin 3 → X → E →L[ℝ] E
  a_per : IsPeriodic a
  b_per : ∀ i, IsPeriodic (b i)
  a_reg : ContDiff ℝ 40 a
  b_reg : ∀ i, ContDiff ℝ 40 (b i)

variable (P : Op E)

def Op.dir (i : Fin 3) (f : X → E) (x : X) : E :=
  pd i (pd i f) x + P.b i x (pd i f x)

def Op.act (f : X → E) : X → E :=
  (fun x => P.a x (f x)) + ∑ i, P.dir i f

def Op.cross (i : Fin 3) (f : X → E) (x : X) : E :=
  pd i f x + pd i f x + P.b i x (f x)

lemma act_test {k : ℕ∞ω} {f} (hk : k ≤ 40) (hf : Test U (k + 1 + 1) f) :
    Test U k (P.act f) ∧ ∀ i, Test U k (P.cross i f) := by
  have h1 : k ≤ k + 1 := le_self_add
  have h := hf.lower (h1.trans le_self_add)
  have hd := hf.deriv le_rfl
  refine ⟨Test.add (h.clm_apply P.a_per (P.a_reg.of_le hk)) (Test.sum _ fun i => ?_), fun i => ?_⟩
  · exact ((hd i).deriv le_rfl i).add
      (((hd i).lower h1).clm_apply (P.b_per i) ((P.b_reg i).of_le hk))
  · exact (((hd i).add (hd i)).lower h1).add (h.clm_apply (P.b_per i) ((P.b_reg i).of_le hk))

/-! ### Oscillatory product expansion -/

lemma pd_clm_comp' {f : X → E} (hf : Differentiable ℝ f) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (a : E →L[ℝ] G) (i : Fin 3) (x : X) :
    pd i (a ∘ f) x = a (pd i f x) :=
  pd_clm_comp a (hf x)

lemma pd_add' {f g : X → E} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 3) :
    pd i (f + g) = pd i f + pd i g :=
  funext fun x => pd_add (hf x) (hg x)

lemma pd_const_smul' (f : X → E) (c : ℝ) (i : Fin 3) :
    pd i (c • f) = c • pd i f :=
  funext fun _ => pd_const_smul c

variable (z : ℂ →L[ℝ] ℝ) (n : Freq)

def osc : X → ℝ := z ∘ mode n

def rot : ℂ →L[ℝ] ℝ :=
  z.comp (ContinuousLinearMap.mul ℝ ℂ Complex.I)

lemma osc_reg : ContDiff ℝ ∞ (osc z n) := z.contDiff.comp (contDiff_mode n)

lemma osc_per : IsPeriodic (osc z n) := (isPeriodic_mode n).comp z

lemma osc_rot_rot (x : X) : osc (rot (rot z)) n x = -osc z n x := by
  change z (Complex.I * (Complex.I * _)) = -z (mode n x)
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg]

lemma osc_diff : Differentiable ℝ (osc z n) :=
  (osc_reg z n).differentiable (by decide)

lemma pd_osc (i : Fin 3) (x : X) :
    pd i (osc z n) x = freqVal n i • osc (rot z) n x := by
  rw [osc, pd_clm_comp' ((contDiff_mode n).differentiable (by decide)), pd, fderiv_mode]
  rw [mul_comm Complex.I, mul_assoc, ← Complex.real_smul, map_smul]; rfl

lemma pd_osc_smul {f : X → E} (hf : Differentiable ℝ f) (i : Fin 3) :
    pd i (osc z n • f) = osc z n • pd i f + freqVal n i • (osc (rot z) n • f) := by
  funext x
  rw [pd_smul (osc_diff z n x) (hf x), pd_osc, smul_assoc, add_comm]; rfl

lemma dir_osc {f : X → E} (hf : Test U 2 f) (i : Fin 3) :
    P.dir i (osc z n • f) + freqVal n i ^ 2 • (osc z n • f) =
      osc z n • P.dir i f + freqVal n i • (osc (rot z) n • P.cross i f) := by
  have h := hf.reg.differentiable (by decide)
  have h' := (hf.deriv (l := 1) le_rfl i).reg.differentiable (by decide)
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Op.dir, Op.cross]
  rw [pd_osc_smul z n h, pd_add' ((osc_diff z n).smul h')
    (((osc_diff (rot z) n).smul h).const_smul _),
    pd_const_smul', pd_osc_smul z n h', pd_osc_smul (rot z) n h]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', osc_rot_rot, map_add, map_smul, smul_add,
    neg_smul, smul_neg, sq, mul_smul]
  abel

lemma act_osc {f : X → E} (hf : Test U 2 f) :
    P.act (osc z n • f) + weight n • (osc z n • f) =
      osc z n • (P.act f + f) + ∑ i, freqVal n i • (osc (rot z) n • P.cross i f) := by
  have ha : (fun x => P.a x ((osc z n • f) x)) = osc z n • (fun x => P.a x (f x)) :=
    funext fun x => map_smul (P.a x) (osc z n x) (f x)
  rw [Op.act, ha, weight, add_smul, one_smul, add_comm (osc z n • f),
    ← add_assoc, add_assoc _ (∑ _, _), Finset.sum_smul, ← Finset.sum_add_distrib]
  simp_rw [dir_osc P z n hf]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← add_assoc, ← smul_add,
    ← Op.act, add_right_comm, ← smul_add]

/-! ### Sobolev size of one mode -/

def rho (n : Freq) : ℝ := √(weight n)

lemma rho_pos : 0 < rho n := Real.sqrt_pos.mpr (weight_pos n)

lemma rho_sq : rho n ^ 2 = weight n := Real.sq_sqrt (weight_pos n).le

lemma osc_spectrum (k : Freq) (h : coeff (osc z n) k ≠ 0) :
    weight k = weight n := by
  rw [weight, weight]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Evaluate the kth coefficient of the second derivative.
  have d (w : ℂ →L[ℝ] ℝ) :
      Complex.I * freqVal k i * coeff (osc w n) k =
      freqVal n i * coeff (osc (rot w) n) k := by
    rw [← coeff_fderiv (osc_per w n) ((osc_reg w n).of_le (by decide)), ← coeff_mul]
    exact congrArg (fun f => coeff f k) (funext (pd_osc w n i))
  have d2 : (Complex.I * freqVal k i)^2 * coeff (osc z n) k =
      -(freqVal n i : ℂ)^2 * coeff (osc z n) k := by
    have hr : osc (rot (rot z)) n = fun x => -1 * osc z n x :=
      funext fun x => (osc_rot_rot ..).trans (neg_one_mul _).symm
    rw [sq, mul_assoc, d, mul_left_comm, d, hr, coeff_mul,
      Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
      ← mul_assoc, mul_neg, neg_mul, sq]
  have he := mul_right_cancel₀ h d2
  rw [mul_pow, Complex.I_sq, neg_one_mul, neg_inj] at he
  exact_mod_cast he

lemma mode_ball (m : ℕ) : HBall m (mode n) (rho n ^ m) := by
  have h : HBall 0 (mode n) 1 := HBall.of_norm_le
    (isPeriodic_mode n) (continuous_mode n) (fun x => (norm_mode n x).le)
  refine ⟨h.periodic, h.continuous, pow_nonneg (rho_pos n).le _, fun L S => ?_⟩
  have hb := h.bound L S
  simp only [pow_zero, one_mul, mul_one] at hb
  rw [mul_comm, mul_pow, pow_right_comm, rho_sq]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (pow_nonneg (weight_pos n).le _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  change weight k ^ m * ‖coeff (osc L n) k‖ ^ 2 ≤ weight n ^ m * ‖coeff (osc L n) k‖ ^ 2
  by_cases hk : coeff (osc L n) k = 0
  · simp [hk]
  · rw [osc_spectrum L n k hk]

/-! ### Analytic hypotheses: order-six distributional bound and weak equation -/
def Bounded (F : (X → E) →ₗ[ℝ] ℝ) : Prop :=
  ∀ f r, HBall 6 f r → |F f| ≤ r

def Kernel (U : Set X) (P : Op E) (F : (X → E) →ₗ[ℝ] ℝ) (k : ℕ∞ω) : Prop :=
  ∀ f, Test U k f → F (P.act f) = 0

/-! ### Approximation of tests

The lower terms need not be smooth, so for the bootstrap we want the
equation also on tests of finite regularity. Approximate in H⁸, restoring
the support condition with a cutoff (`kernel8`).
-/

lemma cutoff_support {χ : X → ℝ} (hz : ∀ᶠ x in 𝓝ˢ Uᶜ, χ x = 0) :
    tsupport χ ⊆ U := by
  intro x hx
  by_contra hc
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (hz.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from hc)))) hx

lemma cutoff_pt (ho : IsOpen U) (hu : IsPeriodicSet U) {x} (hx : x ∈ U) :
    ∃ χ : X → ℝ, Test U ∞ χ ∧ ∀ᶠ z in 𝓝 x, χ z = 1 := by
  obtain ⟨χ, hp, hr, -, h, hz⟩ := exists_contDiff_cutoff_at hu ho hx
  exact ⟨χ, ⟨hp, hr, cutoff_support hz⟩, h⟩

lemma cutoff (ho : IsOpen U) (hu : IsPeriodicSet U)
    {f : X → E} {k} (hf : Test U k f) :
    ∃ χ : X → ℝ, Test U ∞ χ ∧ χ • f = f := by
  have hd : Disjoint (tsupport f) Uᶜ :=
    Set.disjoint_left.mpr fun _ hx hx' => hx' (hf.supp hx)
  obtain ⟨χ, hp, hr, -, h, hz⟩ := exists_contDiff_cutoff _ _
    hf.per.tsupport (isClosed_tsupport _) hu.compl ho.isClosed_compl hd
  refine ⟨χ, ⟨hp, hr, cutoff_support hz⟩, funext fun x => ?_⟩
  change χ x • f x = f x
  by_cases hx : f x = 0
  · rw [hx, smul_zero]
  rw [(h.filter_mono (nhds_le_nhdsSet (subset_closure hx))).self_of_nhds, one_smul]

lemma small_scale (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ C * δ < ε := by
  refine ⟨ε / (|C| + 1), by positivity, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm C]
  exact mul_lt_mul_of_pos_left ((le_abs_self C).trans_lt (lt_add_one _)) hε

variable [FiniteDimensional ℝ E]

lemma multiply
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : E →L[ℝ] G →L[ℝ] H) {m : ℕ} (hm : 3 ≤ m)
    {a : X → E} (hp : IsPeriodic a) (hr : ContDiff ℝ m a) :
    ∃ C : ℝ, ∀ ⦃f : X → G⦄ ⦃r⦄, HBall m f r →
      HBall m (fun x => L (a x) (f x)) (C * r) := by
  obtain ⟨b, hb⟩ := hp.exists_hBall hr
  obtain ⟨C, -, hC⟩ := mul_estimate L (le_refl m) le_rfl (by omega)
  exact ⟨C * b, fun _ _ hf => hC hb hf⟩

lemma product {f : X → E} (hp : IsPeriodic f) (hr : ContDiff ℝ 6 f) :
    ∃ C : ℝ, ∀ ⦃a : X → ℝ⦄ ⦃r⦄, HBall 6 a r → HBall 6 (a • f) (C * r) :=
  multiply (ContinuousLinearMap.lsmul ℝ ℝ).flip (by decide) hp hr

lemma approx (ho : IsOpen U) (hu : IsPeriodicSet U)
    {f : X → E} (hf : Test U 8 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Test U ∞ g ∧ HBall 8 (g - f) ε := by
  obtain ⟨χ, hc, one⟩ := cutoff ho hu hf
  obtain ⟨b, hb⟩ := hf.per.exists_hBall (m := 8) hf.reg
  obtain ⟨C, hC⟩ := multiply (ContinuousLinearMap.lsmul ℝ (E := E) ℝ)
    (show 3 ≤ 8 by decide) hc.per (hc.reg.of_le (by decide))
  obtain ⟨δ, hδ, small⟩ := small_scale C hε
  obtain ⟨N, hN⟩ := (hb.eventually_truncate hδ).exists
  refine ⟨χ • truncate N f, ⟨(hc.per.prodMk (isPeriodic_truncate N f)).comp (fun p => p.1 • p.2),
    hc.reg.smul (contDiff_truncate N f),
    (tsupport_smul_subset_left ..).trans hc.supp⟩, ?_⟩
  have : χ • truncate N f - f = χ • (truncate N f - f) := by rw [smul_sub, one]
  rw [this]
  exact (hC hN).mono small.le

omit [FiniteDimensional ℝ E] in
lemma act_add {f g : X → E} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    P.act (f + g) = P.act f + P.act g := by
  have diff {f : X → E} (h : ContDiff ℝ 2 f) (i : Fin 3) : Differentiable ℝ (pd i f) :=
    (h.pd i (m := 1) le_rfl).differentiable (by decide)
  have dir (i) : P.dir i (f + g) = P.dir i f + P.dir i g := by
    funext x
    simp only [Op.dir, pd_add' (hf.differentiable (by decide)) (hg.differentiable (by decide)),
      pd_add' (diff hf i) (diff hg i), Pi.add_apply, map_add]
    exact add_add_add_comm ..
  funext x
  simp only [Op.act, dir, Finset.sum_add_distrib, Pi.add_apply, map_add]
  exact add_add_add_comm ..

lemma act_bound :
    ∃ C : ℝ, ∀ ⦃f : X → E⦄ ⦃r⦄, HBall 8 f r → HBall 6 (P.act f) (C * r) := by
  have mul {a} := multiply (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (show 3 ≤ 6 by decide) (a := a)
  obtain ⟨C, hC⟩ := mul P.a_per (P.a_reg.of_le (by decide))
  choose D hD using fun i => mul (P.b_per i) ((P.b_reg i).of_le (by decide))
  refine ⟨C + ∑ i, (1 + D i), fun f r h => ?_⟩
  have dir (i) : HBall 6 (P.dir i f) ((1 + D i) * r) := by
    have hd : HBall 7 (pd i f) r := h.pd (by decide) le_rfl i
    rw [add_mul, one_mul]
    exact (hd.pd (by decide) le_rfl i).add (hD i (hd.lower (by decide)))
  rw [add_mul, Finset.sum_mul]
  exact (hC (h.lower (by decide))).add' (HBall.sum' fun i _ => dir i)

variable {P} {F : (X → E) →ₗ[ℝ] ℝ}

lemma kernel8 (ho : IsOpen U) (hu : IsPeriodicSet U)
    (hb : Bounded F) (hk : Kernel U P F ∞) : Kernel U P F 8 := by
  intro f hf
  by_contra hn
  obtain ⟨C, hC⟩ := act_bound P
  obtain ⟨ε, hε, small⟩ := small_scale C (abs_pos.mpr hn)
  obtain ⟨g, hg, hd⟩ := approx ho hu hf hε
  have h := congrArg F (act_add P (hd.contDiff (k := 2) (by decide))
    (hf.reg.of_le (by decide)))
  rw [sub_add_cancel, hk g hg, map_add] at h
  have b := hb _ _ (hC hd)
  rw [eq_neg_of_add_eq_zero_left h.symm, abs_neg] at b
  exact small.not_ge b

/-! ### Fourier bootstrap

`Gain m` means growth at most ρ^{6−m}. To prove it for
F(osc • f), the induction step uses F(P(osc • f)) = 0 and the
oscillatory product expansion (`act_osc`), which solve for ρ² F(osc • f)
in terms of other profiles of cost at most one frequency factor.
The profiles may be less regular by two derivatives.
-/

def Gain (m : ℕ) (h : Freq → ℝ) :=
  ∃ C : ℝ, ∀ n, |h n| * rho n ^ m ≤ C * rho n ^ 6

lemma gain_step {m : ℕ} {h g : Freq → ℝ} {v : Fin 3 → Freq → ℝ}
    (hg : Gain m g) (hv : ∀ i, Gain m (v i))
    (eqn : ∀ n, weight n * h n = g n + ∑ i, freqVal n i * v i n) :
    Gain (m+1) h := by
  obtain ⟨C, hC⟩ := hg
  choose D hD using hv
  refine ⟨C + ∑ i, D i, fun n => ?_⟩
  have hp := rho_pos n
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = |weight n * h n| * rho n ^ m := by
      rw [abs_mul, abs_of_pos (weight_pos n), ← rho_sq, sq, pow_succ]
      ac_rfl
    _ ≤ (|g n| + ∑ i, |freqVal n i * v i n|) * rho n ^ m := by
      rw [eqn]
      exact mul_le_mul_of_nonneg_right
        ((abs_add_le ..).trans (by gcongr; exact Finset.abs_sum_le_sum_abs ..))
        (pow_nonneg hp.le _)
    _ ≤ _ := by
      rw [add_mul, add_mul, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
      · have h1 : 1 ≤ rho n := Real.one_le_sqrt.mpr (one_le_weight n)
        simpa only [one_mul] using mul_le_mul h1 (hC n) (by positivity) hp.le
      · rw [abs_mul, mul_assoc]
        have h1 : |freqVal n i| ≤ rho n :=
          (Real.le_sqrt (abs_nonneg _) (weight_pos n).le).mpr
            (by rw [sq_abs]; exact freqVal_sq_le_weight ..)
        exact mul_le_mul h1 (hD i n) (by positivity) hp.le

theorem bootstrap (hb : Bounded F) (hk : Kernel U P F 8)
    (m : ℕ) (hm : m ≤ 14) (w : ℂ →L[ℝ] ℝ)
    {f : X → E} (hf : Test U ↑(8 + 2*m) f) :
    Gain m (fun n => F (osc w n • f)) := by
  induction m generalizing w f with
  | zero =>
    obtain ⟨C, hC⟩ := product hf.per (hf.reg.of_le (by decide))
    refine ⟨C * ‖w‖, fun n => ?_⟩
    rw [pow_zero, mul_one, mul_assoc]
    exact hb _ _ (hC ((mode_ball n 6).clm w))
  | succ m ih =>
    specialize ih (by omega)
    let k : ℕ∞ω := ↑(8 + 2*m)
    have lo : 8 ≤ k := by unfold k; exact_mod_cast (show 8 ≤ 8 + 2*m by omega)
    have hi : k ≤ 40 := by unfold k; exact_mod_cast (show 8 + 2*m ≤ 40 by omega)
    have hf' : Test U (k + 1 + 1) f := by
      rw [Nat.mul_succ, ← add_assoc, show (2:ℕ) = 1 + 1 from rfl] at hf
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, k] using hf
    have hf0 := hf'.lower (show k ≤ _ from le_self_add.trans le_self_add)
    obtain ⟨ha, hc⟩ := act_test P hi hf'
    refine gain_step (ih w (ha.add hf0)) (fun i => ih (rot w) (hc i)) (fun n => ?_)
    have ht := hf0.lower lo
    have h := hk _ (ht.smul (osc_per w n) ((osc_reg w n).of_le (by decide)))
    have step := congrArg F (act_osc P w n (ht.lower (by decide)))
    rw [map_add, h, zero_add, map_add, map_sum] at step
    simpa only [map_smul, smul_eq_mul] using step

def Decay (U : Set X) (F : (X → E) →ₗ[ℝ] ℝ) : Prop :=
  ∀ f, Test U ∞ f → ∀ w : ℂ →L[ℝ] ℝ, ∃ C : ℝ, ∀ n,
    |F (osc w n • f)| * rho n ^ 4 ≤ C * (weight n ^ 2)⁻¹

/-- Summable mode bounds even after four derivatives. -/
theorem decay (ho : IsOpen U) (hu : IsPeriodicSet U)
    (hb : Bounded F) (hk : Kernel U P F ∞) :
    Decay U F := by
  intro f hf w
  obtain ⟨C, hC⟩ := bootstrap hb (kernel8 ho hu hb hk) 14 le_rfl w (hf.lower (by decide))
  refine ⟨C, fun n => ?_⟩
  rw [le_mul_inv_iff₀ (pow_pos (weight_pos n) 2), ← rho_sq, ← pow_mul,
    ← mul_le_mul_iff_left₀ (pow_pos (rho_pos n) 6),
    mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact hC n

end Modes

/-!
## II. Local representation of the constraint annihilator

After the mode bootstrap, each smooth interior cutoff times
the distribution has decaying Fourier coefficients. Sum its Fourier series
to obtain a classical C² representative; glue over all cutoffs.
-/

section Representation

open Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Summing an H⁴-summable series and pairing the result. -/
lemma sum_pair {term : Freq → X → ℝ} {r : Freq → ℝ}
    (hs : Summable r) (ht : ∀ n, HBall 4 (term n) (r n)) :
    ∃ y : X → ℝ, IsPeriodic y ∧ ContDiff ℝ 2 y ∧
      ∀ g : X → ℝ, Continuous g →
        Tendsto (fun N => ∑ n ∈ band N, ∫ x, term n x * g x ∂vol)
          atTop (𝓝 (∫ x, y x * g x ∂vol)) := by
  let y (x : X) := ∑' n, term n x
  let s (I : Finset Freq) (x : X) := ∑ n ∈ I, term n x
  have bs (I) : HBall 4 (s I) (∑ n ∈ I, r n) := HBall.sum fun n _ => ht n
  have hu : TendstoUniformly s y atTop :=
    tendstoUniformly_tsum (hs.mul_left embConst) fun n => (ht n).norm_le (by decide)
  have hy : HBall 4 y (∑' n, r n) :=
    HBall.of_tendstoUniformly (Eventually.of_forall bs) hu hs.hasSum
  refine ⟨y, hy.periodic, hy.contDiff (k := 2) (by decide), fun g hg => ?_⟩
  suffices h : Tendsto (fun I => ∫ x, s I x * g x ∂vol) atTop (𝓝 (∫ x, y x * g x ∂vol)) by
    refine (h.comp tendsto_band).congr (fun N => ?_)
    simp only [Function.comp_apply, s, Finset.sum_mul]
    exact integral_finsetSum _ (fun n _ => integrable_vol ((ht n).continuous.mul hg))
  apply tendsto_integral_filter_of_dominated_convergence (fun x => (‖y x‖ + 1) * ‖g x‖)
  · exact Eventually.of_forall fun I => ((bs I).continuous.mul hg).aestronglyMeasurable
  · refine (Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one).mono fun I h =>
      Eventually.of_forall fun x => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← dist_zero_left, ← dist_zero_left (y x)]
    exact (dist_triangle _ _ _).trans (add_le_add le_rfl (h x).le)
  · exact integrable_vol ((hy.continuous.norm.add continuous_const).mul hg.norm)
  · exact Eventually.of_forall fun x => (hu.tendsto_at x).mul_const _

variable {U : Set X}

section Terms

variable (F : (X → E) →ₗ[ℝ] ℝ) (f : X → E)

def component (z : ℂ →L[ℝ] ℝ) (n : Freq) (x : X) : ℝ :=
  F (osc z n • f) * osc z n x

def term (n : Freq) : X → ℝ :=
  component F f Complex.reCLM n + component F f Complex.imCLM n

lemma term_bound (h : Decay U F) (hf : Test U ∞ f) :
    ∃ r, Summable r ∧ ∀ n, HBall 4 (term F f n) (r n) := by
  have comp (z : ℂ →L[ℝ] ℝ) :
      ∃ r, Summable r ∧ ∀ n, HBall 4 (component F f z n) (r n) := by
    obtain ⟨C, hC⟩ := h f hf z
    refine ⟨_, (summable_inv_weight_sq.mul_left C).mul_left ‖z‖, fun n =>
      (((mode_ball n 4).clm z).smul (F (osc z n • f))).mono ?_⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
  obtain ⟨r, sr, hr⟩ := comp Complex.reCLM
  obtain ⟨s, ss, hs⟩ := comp Complex.imCLM
  exact ⟨_, sr.add ss, fun n => (hr n).add (hs n)⟩

lemma term_integral (n : Freq) {g : X → ℝ} (hg : Continuous g) :
    ∫ x, term F f n x * g x ∂vol = F (modePart n g • f) := by
  let c z := ∫ x, osc z n x * g x ∂vol
  let a := Complex.reCLM
  let b := Complex.imCLM
  have decomp : modePart n g • f =
      c a • (osc a n • f) + c b • (osc b n • f) := by
    funext x
    change (osc a n x * c a + osc b n x * c b) • f x = _
    rw [add_smul, mul_comm _ (c a), mul_comm _ (c b), mul_smul, mul_smul]
    rfl
  have int (z) : Integrable (fun x => F (osc z n • f) * (osc z n x * g x)) vol :=
    integrable_vol (continuous_const.mul ((osc_reg z n).continuous.mul hg))
  simp only [term, Pi.add_apply, component, add_mul, mul_assoc]
  rw [integral_add (int a) (int b), integral_const_mul, integral_const_mul,
    decomp, map_add, F.map_smul, F.map_smul]
  exact congrArg₂ (· + ·) (mul_comm _ (c a)) (mul_comm _ (c b))

lemma sum_term_integral (N : ℕ) {g : X → ℝ} (hg : Continuous g) :
    ∑ n ∈ band N, ∫ x, term F f n x * g x ∂vol = F (truncate N g • f) := by
  simp_rw [term_integral F f _ hg]
  rw [← map_sum, ← Finset.sum_smul]
  have : ∑ n ∈ band N, modePart n g = truncate N g := funext fun x => Finset.sum_apply ..
  rw [this]

end Terms

variable {F : (X → E) →ₗ[ℝ] ℝ}

/-! For a smooth interior multiplier `f`, represent g ↦ F(g • f) by
pairing against a function. Indeed, pairing against the Fourier partial
sum gives exactly the truncated-input functional (`sum_term_integral`).
Take limits. -/

lemma local_rep [FiniteDimensional ℝ E] (hb : Bounded F) (hd : Decay U F)
    {f} (hf : Test U ∞ f) :
    ∃ y : X → ℝ, IsPeriodic y ∧ ContDiff ℝ 2 y ∧
      ∀ g : X → ℝ, IsPeriodic g → ContDiff ℝ 6 g →
        ∫ x, y x * g x ∂vol = F (g • f) := by
  obtain ⟨r, hs, ht⟩ := term_bound F f hd hf
  obtain ⟨y, yp, yr, ys⟩ := sum_pair hs ht
  refine ⟨y, yp, yr, fun g gp gr => tendsto_nhds_unique (ys g gr.continuous) ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R, hg⟩ := gp.exists_hBall (m := 6) gr
  obtain ⟨C, hC⟩ := product hf.per (hf.reg.of_le (by decide))
  obtain ⟨δ, hδ, small⟩ := small_scale C hε
  filter_upwards [hg.eventually_truncate hδ] with N hN
  rw [sum_term_integral F f N gr.continuous, Real.dist_eq, ← map_sub, ← sub_smul]
  exact (hb _ _ (hC hN)).trans_lt small

lemma pairing_ext {a b : X → ℝ} (ap : IsPeriodic a) (ac : Continuous a)
    (bp : IsPeriodic b) (bc : Continuous b)
    (h : ∀ g : X → ℝ, IsPeriodic g → ContDiff ℝ ∞ g →
      ∫ x, a x * g x ∂vol = ∫ x, b x * g x ∂vol) :
    a = b := by
  refine eq_of_coeff_eq ap ac bp bc fun n => ?_
  suffices hc : ∀ z : ℂ →L[ℝ] ℝ, z (coeff a n) = z (coeff b n) from
    Complex.ext (hc Complex.reCLM) (hc Complex.imCLM)
  intro z
  have aux (f : X → ℝ) (fc : Continuous f) :
      z (coeff f n) = ∫ x, f x * osc z (-n) x ∂vol := by
    have int : Integrable (fun x => mode (-n) x * (f x : ℂ)) vol :=
      integrable_vol ((continuous_mode (-n)).mul (Complex.continuous_ofReal.comp fc))
    rw [coeff, ← z.integral_comp_comm int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change z (_ * _) = _
    rw [mul_comm, ← Complex.real_smul, map_smul]; rfl
  rw [aux a ac, aux b bc]
  exact h _ (osc_per _ _) (osc_reg ..)

lemma per_mul {a b : X → ℝ} (ap : IsPeriodic a) (bp : IsPeriodic b) :
    IsPeriodic (a * b) :=
  (ap.prodMk bp).comp fun p => p.1 * p.2

/-- Local representatives for different cutoffs agree on common plateaux.
Hence they glue; use yet another cutoff to get the pairing identity against
any given interior test. No boundary regularity of the representative is needed. -/
lemma glue (ho : IsOpen U) (hu : IsPeriodicSet U)
    (G : (X → ℝ) → ℝ)
    (loc : ∀ χ : X → ℝ, Test U ∞ χ →
      ∃ y : X → ℝ, IsPeriodic y ∧ ContDiff ℝ 2 y ∧
        ∀ g : X → ℝ, IsPeriodic g → ContDiff ℝ 6 g →
          ∫ x, y x * g x ∂vol = G (χ * g)) :
    ∃ y : X → ℝ, IsPeriodic y ∧ ContDiffOn ℝ 2 y U ∧
      ∀ g, Test U 6 g → Continuous (y * g) ∧ ∫ x, y x * g x ∂vol = G g := by
  choose v vp vr eqn using loc
  have compat (a b) (ha : Test U ∞ a) (hb : Test U ∞ b) :
      v a ha * b = v b hb * a := by
    refine pairing_ext (per_mul (vp a ha) hb.per) ((vr a ha).continuous.mul hb.reg.continuous)
      (per_mul (vp b hb) ha.per) ((vr b hb).continuous.mul ha.reg.continuous)
      (fun g gp gr => ?_)
    simp only [Pi.mul_apply, mul_assoc]
    change ∫ x, v a ha x * (b * g) x ∂vol = ∫ x, v b hb x * (a * g) x ∂vol
    rw [eqn a ha _ (per_mul hb.per gp) ((hb.reg.mul gr).of_le (by decide)),
      eqn b hb _ (per_mul ha.per gp) ((ha.reg.mul gr).of_le (by decide)), mul_left_comm a b]
  have values (x : X) : ∃ c : ℝ,
      (x ∉ U → c = 0) ∧
      (x ∈ U → ∀ (a : X → ℝ) ha, a x = 1 → c = v a ha x) := by
    by_cases hx : x ∈ U
    · obtain ⟨b, hb, one⟩ := cutoff_pt ho hu hx
      refine ⟨v b hb x, fun h => (h hx).elim, fun _ a ha h => ?_⟩
      simpa only [Pi.mul_apply, h, one.self_of_nhds, mul_one] using congrFun (compat b a hb ha) x
    · exact ⟨0, fun _ => rfl, fun h => (hx h).elim⟩
  choose y yz agree using values
  refine ⟨y, fun x n => ?_, fun x hx => ?_, fun g hg => ?_⟩
  · have hn : x + (fun i => (n i : ℝ)) ∈ U ↔ x ∈ U := hu x n
    by_cases hx : x ∈ U
    · obtain ⟨a, ha, one⟩ := cutoff_pt ho hu hx
      have h := one.self_of_nhds
      rw [agree _ (hn.mpr hx) a ha ((ha.per x n).trans h), agree x hx a ha h]
      exact vp a ha x n
    · rw [yz x hx, yz _ (hn.not.mpr hx)]
  · obtain ⟨a, ha, one⟩ := cutoff_pt ho hu hx
    refine ContDiffAt.contDiffWithinAt ((vr a ha).contDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [ho.mem_nhds hx, one] with z hz h using agree z hz a ha h
  · obtain ⟨a, ha, one⟩ := cutoff ho hu hg
    change a * g = g at one
    have eq : y * g = v a ha * g := by
      funext x
      simp only [Pi.mul_apply]
      by_cases hx : g x = 0
      · rw [hx, mul_zero, mul_zero]
      · have h : a x = 1 := mul_right_cancel₀ hx
          ((show a x * g x = g x from congrFun one x).trans (one_mul _).symm)
        rw [agree x (hg.supp (subset_closure hx)) a ha h]
    change Continuous (y * g) ∧ ∫ x, (y * g) x ∂vol = G g
    rw [eq]
    refine ⟨(vr a ha).continuous.mul hg.reg.continuous, ?_⟩
    exact (eqn a ha g hg.per hg.reg).trans (congrArg G one)

lemma scalar_rep [FiniteDimensional ℝ E]
    (ho : IsOpen U) (hu : IsPeriodicSet U)
    (hb : Bounded F) (hd : Decay U F) (e : E) :
    ∃ y : X → ℝ, IsPeriodic y ∧ ContDiffOn ℝ 2 y U ∧
      ∀ g, Test U 6 g → Continuous (y * g) ∧
        ∫ x, y x * g x ∂vol = F (g • fun _ => e) := by
  refine glue ho hu (fun g => F (g • fun _ => e)) fun χ hχ => ?_
  have ht : Test U ∞ (χ • fun _ => e) :=
    hχ.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight e)
  obtain ⟨y, yp, yr, eqn⟩ := local_rep hb hd ht
  refine ⟨y, yp, yr, fun g gp gr => ?_⟩
  rw [eqn g gp gr, ← mul_smul, mul_comm g χ]

/-- Local representation as integration against a C² vector, in the
scalar-plus-vector target of the constraints. -/
theorem representation {F : (X → ℝ × X) →ₗ[ℝ] ℝ}
    (ho : IsOpen U) (hu : IsPeriodicSet U)
    (hb : Bounded F) (hd : Decay U F) :
    ∃ y : X → ℝ × X, IsPeriodic y ∧ ContDiffOn ℝ 2 y U ∧
      ∀ g, Test U 6 g →
        ∫ x, ((y x).1 * (g x).1 + ∑ i, (y x).2 i * (g x).2 i) ∂vol = F g := by
  choose v vp vr eqn using scalar_rep ho hu hb hd
  let a : ℝ × X := (1, 0)
  let b (i : Fin 3) : ℝ × X := (0, Pi.single i 1)
  refine ⟨fun x => (v a x, fun i => v (b i) x),
    fun x n => Prod.ext (vp a x n) (funext fun i => vp (b i) x n),
    (vr a).prodMk (contDiffOn_pi.mpr fun i => vr (b i)),
    fun g hg => ?_⟩
  let p x := (g x).1
  let q i x := (g x).2 i
  have decomp : (p • fun _ => a) + ∑ i, (q i • fun _ => b i) = g := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply']
    ext
    · simp [a, b, Prod.fst_sum, p]
    · simp [a, b, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, q]
  have ha := eqn a p (hg.clm (ContinuousLinearMap.fst ..))
  have h (i) := eqn (b i) (q i) ((hg.clm (ContinuousLinearMap.snd ..)).clm
    (ContinuousLinearMap.proj i))
  have ia : Integrable (fun x => v a x * p x) vol := integrable_vol ha.1
  have ib (i) : Integrable (fun x => v (b i) x * q i x) vol := integrable_vol (h i).1
  change ∫ x, (v a x * p x + ∑ i, v (b i) x * q i x) ∂vol = _
  rw [integral_add ia (integrable_finsetSum _ fun i _ => ib i),
    integral_finsetSum _ (fun i _ => ib i), ha.2,
    Finset.sum_congr rfl (fun i _ => (h i).2), ← map_sum, ← map_add, decomp]

end Representation

/-! ## III. The constraint operator -/

/-! ### Separation in terms of (possibly semi-norm) balls

We use the algebraic Hahn–Banach theorem to work directly with raw functions,
avoiding any new type or topology. The functional can be defined on *all*
functions, even though it is only bounded on the finite (semi-)norm subspace.
-/

section Hahn

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem hb_absorbing (B : E → ℝ → Prop)
    (zero : B 0 0)
    (add : ∀ {x y r s}, B x r → B y s → B (x + y) (r + s))
    (smul : ∀ {x r}, B x r → ∀ a : ℝ, B (a • x) (|a| * r))
    (nonneg : ∀ {x r}, B x r → 0 ≤ r)
    (finite : ∀ x, ∃ r, B x r)
    (f : E) (ε : ℝ) (hε : 0 < ε)
    (lower : ∀ r, B f r → ε ≤ r) :
    ∃ F : E →ₗ[ℝ] ℝ, 0 < F f ∧ ∀ x r, B x r → |F x| ≤ r := by
  let p (x : E) := sInf {r | B x r}
  have p_greatest (x a) (ha : ∀ r, B x r → a ≤ r) : a ≤ p x :=
    le_csInf (finite x) ha
  have p_nn (x) : 0 ≤ p x := p_greatest x _ fun _ => nonneg
  have p_le {x r} (h : B x r) : p x ≤ r :=
    csInf_le ⟨0, fun _ => nonneg⟩ h
  have p_add (x y : E) : p (x + y) ≤ p x + p y := by
    rw [← sub_le_iff_le_add]
    refine p_greatest _ _ fun r hr => ?_
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine p_greatest _ _ fun s hs => ?_
    exact sub_le_iff_le_add'.mpr (p_le (add hr hs))
  have p_hom_le (a : ℝ) (ha : 0 < a) (x : E) : p (a • x) ≤ a * p x := by
    rw [← div_le_iff₀' ha]
    refine p_greatest _ _ fun r h => ?_
    rw [div_le_iff₀' ha]
    simpa only [abs_of_pos ha] using p_le (smul h a)
  have p_hom (a : ℝ) (ha : 0 < a) (x : E) : p (a • x) = a * p x := by
    refine le_antisymm (p_hom_le a ha x) ?_
    have := p_hom_le a⁻¹ (inv_pos.mpr ha) (a • x)
    rwa [inv_smul_smul₀ ha.ne', le_inv_mul_iff₀ ha] at this
  have pf : 0 < p f := hε.trans_le (p_greatest _ _ lower)
  have hf : f ≠ 0 := fun h => pf.not_ge (p_le (h.symm ▸ zero))
  let l : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton f (p f) hf
  have hf' : f ∈ l.domain := Submodule.mem_span_singleton_self f
  have lf : l.toFun ⟨f, hf'⟩ = p f := LinearPMap.mkSpanSingleton_apply ℝ ℝ _ _
  have dom : ∀ x : l.domain, l x ≤ p x := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change l.toFun (c • ⟨f, hf'⟩) ≤ p (c • f)
    rw [l.toFun.map_smul, lf, smul_eq_mul]
    rcases le_or_gt c 0 with hc | hc
    · exact (mul_nonpos_of_nonpos_of_nonneg hc pf.le).trans (p_nn _)
    · exact (p_hom _ hc _).symm.le
  obtain ⟨F, agree, bound⟩ := exists_extension_of_le_sublinear l p p_hom p_add dom
  have Ff : F f = p f := (agree ⟨f, hf'⟩).trans lf
  refine ⟨F, pf.trans_eq Ff.symm, fun x r h => ?_⟩
  refine abs_le.mpr ⟨?_, (bound x).trans (p_le h)⟩
  rw [neg_le, ← map_neg]
  exact (bound _).trans (p_le (by simpa using smul h (-1)))

theorem hb (B : E → ℝ → Prop)
    (zero : B 0 0)
    (add : ∀ {x y r s}, B x r → B y s → B (x + y) (r + s))
    (smul : ∀ {x r}, B x r → ∀ a : ℝ, B (a • x) (|a| * r))
    (nonneg : ∀ {x r}, B x r → 0 ≤ r)
    (f : E) (finite : ∃ r, B f r)
    (ε : ℝ) (hε : 0 < ε)
    (lower : ∀ r, B f r → ε ≤ r) :
    ∃ F : E →ₗ[ℝ] ℝ, 0 < F f ∧ ∀ x r, B x r → |F x| ≤ r := by
  let S : Submodule ℝ E :=
    { carrier := {x | ∃ r, B x r}
      zero_mem' := ⟨_, zero⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, add h k⟩
      smul_mem' := fun a _ ⟨_, h⟩ => ⟨_, smul h a⟩ }
  obtain ⟨g, pos, bound⟩ := hb_absorbing (fun x : S => B x)
    zero (fun h k => add h k) (fun h a => smul h a) (fun h => nonneg h) (fun x => x.2)
    ⟨f, finite⟩ ε hε lower
  obtain ⟨F, rfl⟩ := g.exists_extend
  exact ⟨F, pos, fun x r h => bound ⟨x, r, h⟩ r h⟩

end Hahn

open Change
open scoped Matrix.Norms.Elementwise

local notation "Y" => ℝ × V 3
local notation "M" => Mat 3 3

variable {D U : Set X}

/-! ### The symmetric test substitution

On a scalar and vector `(p, q)` we set
`Hᵢⱼ = p δᵢⱼ` and `Kᵢⱼ = ∂ᵢ qⱼ + ∂ⱼ qᵢ − (div q) δᵢⱼ`.
-/

section

open ContinuousLinearMap
variable {k : ℕ∞ω} {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma Test.prod {f : X → E} {g : X → G} (hf : Test U k f) (hg : Test U k g) :
    Test U k (fun x => (f x, g x)) := by
  have : (fun x => (f x, g x)) =
      (fun x => inl ℝ E G (f x)) + (fun x => inr ℝ E G (g x)) := by
    ext <;> simp
  rw [this]
  exact (hf.clm _).add (hg.clm _)

lemma Test.pi {f : Fin 3 → X → E} (hf : ∀ i, Test U k (f i)) :
    Test U k (fun x i => f i x) := by
  have : (fun x i => f i x) = ∑ i, (fun x => single ℝ (fun _ => E) i (f i x)) := by
    funext x
    rw [Finset.sum_apply]
    exact (Finset.univ_sum_single (fun i => f i x)).symm
  rw [this]
  exact Test.sum _ fun i => (hf i).clm _

end

def H : (Y) →L[ℝ] M :=
  (ContinuousLinearMap.fst ℝ ℝ X).smulRight (1 : M)

lemma H_eval (z : Y) (i j) : H z i j = if i = j then z.1 else 0 := by
  change (z.1 • (1 : M)) i j = _
  simp [Matrix.one_apply]

set_option backward.isDefEq.respectTransparency.types false in
def K : (Fin 3 → Y) →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z i j =>
        (z i).2 j + (z j).2 i - (if i = j then ∑ k, (z k).2 k else 0)
      map_add' := by
        intro a b
        ext i j
        simp only [Pi.add_apply, Prod.snd_add, Matrix.add_apply, Finset.sum_add_distrib]
        split <;> abel
      map_smul' := by
        intro c a
        ext i j
        simp only [Pi.smul_apply, Prod.smul_snd, Matrix.smul_apply, RingHom.id_apply,
          smul_sub, smul_add]
        split
        · rw [Finset.smul_sum]
        · rw [smul_zero] }

lemma K_eval (z : Fin 3 → Y) (i j) :
    K z i j = (z i).2 j + (z j).2 i - (if i = j then ∑ k, (z k).2 k else 0) := rfl

def J (f : Source) : Pair :=
  fun x => (H (f x), K (fun i => pd i f x))

lemma J_symm (f : Source) : IsSymm (J f) := by
  intro x
  unfold J
  refine ⟨Matrix.IsSymm.ext (fun i j => ?_), Matrix.IsSymm.ext (fun i j => ?_)⟩
  · simp only [H_eval, eq_comm]
  · simp only [K_eval, add_comm, eq_comm]

lemma J_test {f : Source} (hf : Test U ∞ f) : Test U ∞ (J f) :=
  (hf.clm H).prod ((Test.pi fun i => hf.deriv le_rfl i).clm K)

lemma LJ {f : Source} (hf : Test U ∞ f) (x : X) :
    L (J f) x = ∑ i, pd i (pd i f) x := by
  have diff (i) := (hf.deriv (l := ∞) le_rfl i).reg.differentiable (by decide)
  have da (i j) : pd i (pd j (fst (J f))) x = H (pd i (pd j f) x) := by
    have : pd j (fst (J f)) = H ∘ pd j f :=
      funext (pd_clm_comp' (hf.reg.differentiable (by decide)) H j)
    rw [this]
    exact pd_clm_comp' (diff j) H i x
  have db (j) : pd j (snd (J f)) x = K (fun k => pd j (pd k f) x) := by
    exact (pd_clm_comp' (differentiable_pi.mpr diff) K j x).trans
      (congrArg K (pd_pi (fun k => diff k x)))
  apply Prod.ext
  · simp [L, da, H_eval, Prod.fst_sum]
  · funext i
    have comm (j) : pd j (pd i f) x = pd i (pd j f) x :=
      pd_comm (hf.reg.of_le (by decide)).contDiffAt j i
    simp [L, db, K_eval, Prod.snd_sum, Finset.sum_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, comm]

def j0 : (Y) →L[ℝ] Jet := (H.prod 0).prod 0

def jD : (Fin 3 → Y) →L[ℝ] Jet :=
  (ContinuousLinearMap.prod 0 K).prod
    (ContinuousLinearMap.pi fun i => H.comp (ContinuousLinearMap.proj i))

def j1 (i : Fin 3) : (Y) →L[ℝ] Jet :=
  jD.comp (ContinuousLinearMap.single ℝ (fun _ => Y) i)

lemma jetJ {f : Source} (hf : Test U ∞ f) (x : X) :
    jet (J f) x = j0 (f x) + ∑ i, j1 i (pd i f x) := by
  let z i := pd i f x
  have : ∑ i, j1 i (pd i f x) = jD z := by
    change ∑ i, jD (Pi.single i (z i)) = _
    rw [← map_sum, Finset.univ_sum_single]
  rw [this]
  refine Prod.ext (Prod.ext (add_zero _).symm (zero_add _).symm) (funext fun i => ?_)
  exact (pd_clm_comp' (hf.reg.differentiable (by decide)) H i x).trans (zero_add _).symm

-- Spell out the normed structures when forming maps on matrices.

abbrev Hom (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :=
  E →L[ℝ] G

lemma kernel_substitution {A : X → Hom Jet (Y)} (ap : IsPeriodic A) (ar : ContDiff ℝ 47 A)
    {F : Source →ₗ[ℝ] ℝ}
    (hann : ∀ u, Test U ∞ u → IsSymm u →
      F (L u + fun x => A x (jet u x)) = 0) :
    ∃ P : Op (Y), Kernel U P F ∞ := by
  have reg (c : (Y) →L[ℝ] Jet) : ContDiff ℝ 40 (fun x => (A x).comp c) :=
    (ar.of_le (by decide)).clm_comp contDiff_const
  let P : Op (Y) :=
    { a := fun x => (A x).comp j0
      b := fun i x => (A x).comp (j1 i)
      a_per := ap.comp (·.comp j0)
      b_per := fun i => ap.comp (·.comp (j1 i))
      a_reg := reg _
      b_reg := fun i => reg _ }
  refine ⟨P, fun f hf => ?_⟩
  have eq : P.act f = L (J f) + fun x => A x (jet (J f) x) := by
    funext x
    simp only [Op.act, Pi.add_apply, Finset.sum_apply, Op.dir]
    rw [LJ hf, jetJ hf, map_add, map_sum, Finset.sum_add_distrib]
    exact add_left_comm ..
  rw [eq]
  exact hann _ (J_test hf) (J_symm f)

/-! ### Separation of the linearized range -/

lemma testBall {u : Pair} (hu : Test U ∞ u) (m : ℕ) :
    ∃ b, PairBall m u b := by
  obtain ⟨b, hb⟩ := hu.per.exists_hBall (m := m + 1)
    (hu.reg.of_le (by exact_mod_cast (show ((m + 1 : ℕ) : ℕ∞) ≤ ⊤ from le_top)))
  exact ⟨b, PairBall.of_both hb⟩

lemma L_test {u : Pair} (hu : Test U ∞ u) : Test U 6 (L u) := by
  obtain ⟨_, bu⟩ := testBall hu 9
  obtain ⟨_, -, bd⟩ := L_bound 8 (by decide)
  have h := bd bu
  exact ⟨h.periodic, h.contDiff (k := 6) le_rfl,
    (closure_minimal (L_support u) (isClosed_tsupport _)).trans hu.supp⟩

variable {S : Submodule ℝ Source}

/-- Apply Hahn–Banach with the H⁶ seminorm modulo the linearized range
and columns (on symmetric interior tests). -/
lemma separation {T : Pair → Source} (ht : LowerOrder T) (h : ¬ ColumnDensity T D S) :
    ∃ F : Source →ₗ[ℝ] ℝ, Bounded F ∧
      (∃ f, Test (interior D) ∞ f ∧ 0 < F f) ∧
      (∀ u, Test (interior D) ∞ u → IsSymm u → F (L u + T u) = 0) ∧
      ∀ g ∈ S, F g = 0 := by
  let B (g : Source) (r : ℝ) :=
    ∃ u : Pair, Test (interior D) ∞ u ∧ IsSymm u ∧
      ∃ k ∈ S, HBall 6 (g - (L u + T u) - k) r
  have tz : T 0 = 0 := by
    simpa only [zero_smul] using ht.smul 0 PairBall.zero
  have incl {g r} (hg : HBall 6 g r) : B g r := by
    refine ⟨0, Test.zero, IsSymm.zero, 0, S.zero_mem, ?_⟩
    rwa [L_zero, tz, add_zero, sub_zero, sub_zero]
  have add {g g' r s} : B g r → B g' s → B (g + g') (r + s) := by
    rintro ⟨u, hu, su, k, hk, h1⟩ ⟨v, hv, sv, l, hl, h2⟩
    obtain ⟨_, bu⟩ := testBall hu 6
    obtain ⟨_, bv⟩ := testBall hv 6
    refine ⟨u + v, hu.add hv, su.add sv, k+l, S.add_mem hk hl, ?_⟩
    rw [L_add (by decide) bu bv, ht.add bu bv, add_add_add_comm, add_sub_add_comm,
      add_sub_add_comm]
    exact h1.add h2
  have smul {g r} : B g r → ∀ c : ℝ, B (c • g) (|c| * r) := by
    rintro ⟨u, hu, su, k, hk, hu'⟩ c
    obtain ⟨_, bu⟩ := testBall hu 6
    refine ⟨c • u, hu.smul_const c, su.smul c, c • k, S.smul_mem c hk, ?_⟩
    rw [L_smul, ht.smul c bu, ← smul_add, ← smul_sub, ← smul_sub]
    exact hu'.smul c
  unfold ColumnDensity at h
  push Not at h
  obtain ⟨f, hp, hr, hs, ε, hε, sep⟩ := h
  obtain ⟨_, bf⟩ := hp.exists_hBall (m := 6) (hr.of_le (by decide))
  have lower : ∀ r, B f r → ε ≤ r := by
    rintro r ⟨u, hu, su, k, hk, hu'⟩
    exact le_of_not_gt fun lt => sep u hu.per hu.reg su
      (fun x hx => interior_subset (hu.supp (subset_closure hx))) k hk (hu'.mono lt.le)
  obtain ⟨F, pos, b⟩ := hb B (incl HBall.zero) add smul
    (fun ⟨_, _, _, _, _, hu⟩ => hu.nonneg) f ⟨_, incl bf⟩ ε hε lower
  refine ⟨F, fun _ _ h => b _ _ (incl h), ⟨f, ⟨hp, hr, hs⟩, pos⟩, fun u hu su => ?_, fun g hg => ?_⟩
  · exact abs_nonpos_iff.mp
      (b _ 0 ⟨u, hu, su, 0, S.zero_mem, by rw [sub_self, sub_zero]; exact HBall.zero⟩)
  · exact abs_nonpos_iff.mp
      (b _ 0 ⟨0, Test.zero, IsSymm.zero, g, hg, by
        rw [L_zero, tz, add_zero, sub_zero, sub_self]; exact HBall.zero⟩)

/-! ### Regular coefficients -/

lemma jet_test {k : ℕ∞ω} {u : Pair} (h : Test U (k + 1) u) :
    Test U k (jet u) :=
  (h.lower le_self_add).prod (Test.pi fun i =>
    (h.clm (ContinuousLinearMap.fst ..)).deriv le_rfl i)

def coeffField (Λ : ℝ) (w : Pair) (x : X) : Hom Jet (Y) :=
  fderiv ℝ (lower Λ) (jet (encode w) x)

lemma regularity [Change.API] (Λ : ℝ) {w : Pair}
    (hp : IsPeriodic w) (hs : ContDiff ℝ 48 w) (hv : Valid w) :
    IsPeriodic (coeffField Λ w) ∧ ContDiff ℝ 47 (coeffField Λ w) ∧
      LowerOrder (DN Λ (encode w)) := by
  have encTest : Test Set.univ 48 (encode w) :=
    ⟨hp.comp enc, contDiff_iff_contDiffAt.mpr fun x =>
      ((Change.API.enc (hv.2 x).det_pos).of_le (by decide)).comp x hs.contDiffAt,
      Set.subset_univ _⟩
  have val := encode_valid hv
  obtain ⟨_, ball⟩ := encTest.per.exists_hBall (m := 7) (encTest.reg.of_le (by decide))
  have jt := jet_test (k := 47) encTest
  refine ⟨jt.per.comp (fderiv ℝ (lower Λ)), contDiff_iff_contDiffAt.mpr fun x => ?_,
    Change.API.lowerOrder Λ val (PairBall.of_both ball)⟩
  exact ((Change.API.lower Λ (z := jet (encode w) x) (val.2 x).det_pos).fderiv_right
    (by decide)).comp x jt.reg.contDiffAt

/-- Hahn–Banach and interior regularity, also allowing obstacle columns. -/
public theorem column_failure [Change.API] {Λ : ℝ} {w : Pair}
    (hp : IsPeriodic w) (hs : ContDiff ℝ 48 w) (hv : Valid w)
    (hd : IsPeriodic fun x => x ∈ D)
    (hc : Columns D S)
    (h : ¬ ColumnDensity (DN Λ (encode w)) D S) :
    ∃ y : Source, IsPeriodic y ∧ ContDiffOn ℝ 2 y (interior D) ∧
      (∃ x ∈ interior D, y x ≠ 0) ∧
      (∀ u : Pair, IsPeriodic u → ContDiff ℝ ∞ u → IsSymm u → tsupport u ⊆ interior D →
        ∫ x, Adj.pair y (L u + DN Λ (encode w) u) x ∂vol = 0) ∧
      ∀ g ∈ S, ∫ x, Adj.pair y g x ∂vol = 0 := by
  obtain ⟨p, r, lo⟩ := regularity Λ hp hs hv
  obtain ⟨F, b, ⟨f, ft, pos⟩, ann, ann'⟩ := separation lo h
  obtain ⟨P, hk⟩ := kernel_substitution p r ann
  have per := (show IsPeriodicSet D from fun x n => (hd x n).to_iff).interior
  obtain ⟨y, yp, yr, rep⟩ := representation isOpen_interior per b
    (decay isOpen_interior per b hk)
  refine ⟨y, yp, yr, ?_, fun u up ur sy us => ?_, ?_⟩
  · by_contra! hz
    have g (x) : (y x).1 * (f x).1 + ∑ i, (y x).2 i * (f x).2 i = 0 := by
      by_cases hx : f x = 0
      · simp [hx]
      · simp [hz x (ft.supp (subset_closure hx))]
    rw [← rep f (ft.lower (by decide))] at pos
    simp [g] at pos
  · have hu : Test (interior D) ∞ u := ⟨up, ur, us⟩
    have tu : Test (interior D) 6 (DN Λ (encode w) u) :=
      (jet_test (hu.lower (by decide))).clm_apply p (r.of_le (by decide))
    exact (rep _ ((L_test hu).add tu)).trans (ann u hu sy)
  · intro g hg
    obtain ⟨gp, gr, gs⟩ := hc g hg
    exact (rep g ⟨gp, gr.of_le (by decide), gs⟩).trans (ann' g hg)

public theorem makeAPI [Change.API] : Ell.API where
  coefficients {Λ w} hp hs hv q := by
    obtain ⟨p, r, -⟩ := regularity Λ hp hs hv
    exact ⟨p.comp (· q), r.clm_apply contDiff_const⟩
  failure {Λ w D} hp hs hv hd h := by
    have hf : ¬ ColumnDensity (DN Λ (encode w)) D ⊥ := by
      rw [columnDensity_bot]
      exact h
    obtain ⟨y, yp, yr, hny, hann, -⟩ := column_failure hp hs hv hd (by simp) hf
    exact ⟨y, yp, yr, hny, hann⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Constraint.Ell.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Ell

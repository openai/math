module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Datum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.CorrectAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ConstraintAdj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Density
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change
import Mathlib.Analysis.Matrix.PosDef
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Extension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.BallOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.BallCoord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffReal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Approx
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Analytic approximation with elementary ends

Part of the computable analytic launch example (Zd4). Also used to
make the same analytic approximations in the Kerr density theorem (Ig).

* The end interface (`Tip`) is an elementary recipe near infinity.
* Approximation of Gaussian-localized fields: after factoring out a Gaussian, do
  periodic approximation on very large cubes, giving computability for free.
* Regularize the elementary recipe on the whole space, by adding a Gaussian to
  squared radius; control the error to all derivative orders by Cauchy estimates.
  After subtracting this profile we can apply the Gaussian-localized approximation.
* Effective cofactor expressions via the same arithmetic closure property as in
  the holomorphic extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

/-!
## Tail recipes

Interface for analytic approximation at spatial infinity (cf. Zd4).
Both the static and the stationary rotating profile fit the pattern:
elementary expressions in a compactifying pair `(1/r,x/r²)`, regular
even when we treat the arguments as independent near zero.

We keep track of fields with this prescribed germ as end (`Tip`).
The class of expressions is deliberately simple: rational constants,
algebra and square roots suffice; then extension and effectivity of
their Gaussian regularizations come almost free. In particular we can
construct recipes not only in physical but also in cofactor variables;
the recipe itself is never required to be the analytic datum.
-/

@[expose] public section

sb_fix_matrix

namespace AtInfinity

open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
open Filter Set

open Constraint

abbrev P := ℝ × V 3
abbrev Q := Mat 3 3 × Mat 3 3

def pin (x : V 3) : P := ((rad x)⁻¹, ((rad x)^2)⁻¹ • x)

/-- Elementary scalar expressions as germs at the tip. -/
inductive Recipe : (P → ℝ) → Prop where
| rat (q : ℚ) : Recipe (fun _ => q)
| fst : Recipe Prod.fst
| snd (i : Fin 3) : Recipe (fun p => p.2 i)
| add {f g} : Recipe f → Recipe g → Recipe (fun p => f p + g p)
| mul {f g} : Recipe f → Recipe g → Recipe (fun p => f p * g p)
| inv {f} : Recipe f → f 0 ≠ 0 → Recipe (fun p => (f p)⁻¹)
| sqrt {f} : Recipe f → 0 < f 0 → Recipe (fun p => √(f p))
| congr {f g} : Recipe f → f =ᶠ[𝓝 0] g → Recipe g

variable {n : ℕ}

def MR (A : P → Mat n n) : Prop := ∀ i j, Recipe (fun p => A p i j)

structure Recipes (u : P → Q) : Prop where
  fst : MR (fun p => (u p).1)
  snd : MR (fun p => (u p).2)

/-- Pair with a recipe on the tail. -/
def Tip (v : Pair) : Prop :=
  ∃ u, Recipes u ∧ u 0 = (1, 0) ∧ v =ᶠ[cocompact (V 3)] u ∘ pin

variable {f g : P → ℝ}

namespace Recipe

lemma cd (hf : Recipe f) : ContDiffAt ℝ 1 f 0 := by
  induction hf with
  | rat => exact contDiffAt_const
  | fst => exact contDiffAt_fst
  | snd i => exact contDiffAt_pi.mp contDiffAt_snd i
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | inv _ hn h => exact h.inv hn
  | sqrt _ hn h => exact h.sqrt hn.ne'
  | congr _ he h => exact h.congr_of_eventuallyEq he.symm

lemma zero : Recipe (fun _ => 0) := by simpa using rat 0
lemma one : Recipe (fun _ => 1) := by simpa using rat 1
lemma two : Recipe (fun _ => 2) := by simpa using rat 2

lemma neg (hf : Recipe f) : Recipe (fun p => -f p) := by simpa using (rat (-1)).mul hf

lemma sub (hf : Recipe f) (hg : Recipe g) : Recipe (fun p => f p - g p) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma div (hf : Recipe f) (hg : Recipe g) (hn : g 0 ≠ 0) : Recipe (fun p => f p / g p) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hn)

lemma pow (hf : Recipe f) (k : ℕ) : Recipe (fun p => f p ^ k) := by
  induction k with
  | zero => simpa using one
  | succ _ h => simp only [pow_succ]; exact h.mul hf

variable {ι : Type} {F : P → ι → ℝ}

lemma sum (s : Finset ι) (h : ∀ i, Recipe (fun p => F p i)) :
    Recipe (fun p => ∑ i ∈ s, F p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma prod (s : Finset ι) (h : ∀ i, Recipe (fun p => F p i)) :
    Recipe (fun p => ∏ i ∈ s, F p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i _ hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

variable {u : P → P}

lemma comp (hf : Recipe f) (h₁ : Recipe (fun p => (u p).1))
    (h₂ : ∀ i, Recipe (fun p => (u p).2 i)) (he : u 0 = 0) :
    Recipe (fun p => f (u p)) := by
  have hc : Tendsto u (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt u 0 := h₁.cd.continuousAt.prodMk
      (continuousAt_pi.2 fun i => (h₂ i).cd.continuousAt)
    simpa only [he] using h.tendsto
  induction hf with
  | rat q => exact rat q
  | fst => exact h₁
  | snd i => exact h₂ i
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | inv _ hn h => exact h.inv (he.symm ▸ hn)
  | sqrt _ hn h => exact h.sqrt (he.symm ▸ hn)
  | congr _ h k => exact k.congr (hc.eventually h)

lemma diff (hf : Recipe f) : ∀ᶠ p in 𝓝 0, DifferentiableAt ℝ f p := by
  filter_upwards [hf.cd.eventually (by simp)] with _ h using h.differentiableAt (by simp)

lemma derivative (hf : Recipe f) (h₁ : Recipe (fun p => (u p).1))
    (h₂ : ∀ i, Recipe (fun p => (u p).2 i)) :
    Recipe (fun p => fderiv ℝ f p (u p)) := by
  induction hf with
  | rat => simpa using zero
  | fst =>
    let L : P →L[ℝ] ℝ := ContinuousLinearMap.fst ..
    change Recipe (fun p => fderiv ℝ L p (u p))
    simp only [L.fderiv]
    exact h₁
  | snd i =>
    let L : P →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ..)
    change Recipe (fun p => fderiv ℝ L p (u p))
    simp only [L.fderiv]
    exact h₂ i
  | add hf hg h k =>
    apply (h.add k).congr
    filter_upwards [hf.diff, hg.diff] with p hf hg
    rw [fderiv_fun_add hf hg]; rfl
  | mul hf hg h k =>
    apply ((hf.mul k).add (hg.mul h)).congr
    filter_upwards [hf.diff, hg.diff] with p hf hg
    rw [fderiv_fun_mul hf hg]; rfl
  | @inv f hf hn h =>
    apply (((hf.pow 2).inv (pow_ne_zero _ hn)).neg.mul h).congr
    filter_upwards [hf.diff, hf.cd.continuousAt.eventually_ne hn] with p hf hn
    change _ = fderiv ℝ ((fun z => z⁻¹) ∘ f) _ _
    rw [((hasDerivAt_inv hn).comp_hasFDerivAt p hf.hasFDerivAt).fderiv]
    rfl
  | sqrt hf hn h =>
    apply ((one.div (two.mul (hf.sqrt hn))
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 hn).ne')).mul h).congr
    filter_upwards [hf.diff, hf.cd.continuousAt.eventually_ne hn.ne'] with p hf hn
    rw [fderiv_sqrt hf hn]; rfl
  | congr _ he h =>
    apply h.congr
    filter_upwards [he.fderiv (𝕜 := ℝ)] with _ h
    rw [h]

end Recipe

namespace MR

variable {A B : P → Mat n n}

lemma continuous (h : MR A) : ContinuousAt A 0 :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (h i j).cd.continuousAt

lemma zero : MR (fun _ => (0 : Mat n n)) := fun _ _ => Recipe.zero

lemma one : MR (fun _ => (1 : Mat n n)) := by
  intro i j
  simp only [Matrix.one_apply]
  split
  · exact Recipe.one
  · exact Recipe.zero

lemma add (h : MR A) (k : MR B) : MR (fun p => A p + B p) :=
  fun i j => (h i j).add (k i j)

lemma neg (h : MR A) : MR (fun p => -A p) := fun i j => (h i j).neg

lemma sub (h : MR A) (k : MR B) : MR (fun p => A p - B p) :=
  fun i j => (h i j).sub (k i j)

lemma transpose (h : MR A) : MR (fun p => (A p)ᵀ) := fun i j => h j i

lemma smul (hf : Recipe f) (h : MR A) : MR (fun p => f p • A p) :=
  fun i j => hf.mul (h i j)

lemma mul (h : MR A) (k : MR B) : MR (fun p => A p * B p) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Recipe.sum _ fun a => (h i a).mul (k a j)

lemma trace (h : MR A) : Recipe (fun p => (A p).trace) :=
  Recipe.sum _ fun i => h i i

lemma det (h : MR A) : Recipe (fun p => (A p).det) := by
  simp only [Matrix.det_apply']
  exact Recipe.sum _ fun σ => .mul (by simpa using Recipe.rat (σ.sign : ℤ))
    (Recipe.prod _ fun i => h (σ i) i)

lemma adjugate (h : MR A) : MR (fun p => (A p).adjugate) := by
  intro i j
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
    exact (Recipe.one.neg.pow _).mul (det (fun a b => h _ _))

lemma inv (h : MR A) (hn : (A 0).det ≠ 0) : MR (fun p => (A p)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.adjugate.smul (h.det.inv hn)

lemma scale (h : MR A) (q : ℚ) : MR (fun p => A ((q : ℝ) • p)) := fun i j =>
  (h i j).comp ((Recipe.rat _).mul .fst) (fun k => (Recipe.rat _).mul (.snd k)) (smul_zero _)

end MR

lemma large_rad : Tendsto rad (cocompact (V 3)) atTop :=
  tendsto_atTop_mono norm_le_rad tendsto_norm_cocompact_atTop

lemma tendsto_pin : Tendsto pin (cocompact (V 3)) (𝓝 0) := by
  have h : Tendsto (fun x => (rad x)⁻¹) _ _ := large_rad.inv_tendsto_atTop
  refine h.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ h))
  filter_upwards [large_rad.eventually (eventually_gt_atTop 0)] with x hx
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (pow_pos hx _), inv_mul_le_iff₀ (pow_pos hx _),
    sq, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]
  exact norm_le_rad _

lemma pin_smul {a : ℝ} (ha : 0 < a) (x : V 3) :
    pin (a • x) = a⁻¹ • pin x := by
  rw [pin, rad_smul, abs_of_pos ha, mul_inv, mul_pow, mul_inv, smul_smul, mul_right_comm,
    sq a, mul_inv, mul_assoc a⁻¹ a⁻¹ a, inv_mul_cancel₀ ha.ne', mul_one, ← smul_smul]
  rfl

namespace Tip

variable {v w : Pair}

lemma tendsto (h : Tip v) : Tendsto v (cocompact (V 3)) (𝓝 (1, 0)) := by
  obtain ⟨u, hu, he, hv⟩ := h
  have hc : ContinuousAt u 0 := hu.fst.continuous.prodMk hu.snd.continuous
  exact he ▸ (hc.tendsto.comp tendsto_pin).congr' hv.symm

lemma dilate (h : Tip v) {q : ℚ} (hq : 0 < (q : ℝ)) :
    Tip (fun x => ((v ((q : ℝ) • x)).1, (q : ℝ) • (v ((q : ℝ) • x)).2)) := by
  obtain ⟨u, hu, he, hv⟩ := h
  refine ⟨fun p => let z := u (((q⁻¹ : ℚ) : ℝ) • p); (z.1, (q : ℝ) • z.2), ?_, ?_, ?_⟩
  · exact ⟨hu.fst.scale _, (hu.snd.scale _).smul (.rat _)⟩
  · simp only [smul_zero, he]
  · have ht : Tendsto ((q : ℝ) • ·) (cocompact (V 3)) (cocompact (V 3)) :=
      (Homeomorph.smulOfNeZero _ hq.ne').map_cocompact.le
    filter_upwards [ht.eventually hv] with x hx
    rw [hx, Function.comp_apply, pin_smul hq, Function.comp_apply, Rat.cast_inv]

lemma encode (h : Tip v) : Tip (encode v) := by
  obtain ⟨u, hu, he, hv⟩ := h
  have hi := hu.fst.inv (by simp [he])
  refine ⟨fun p => enc (u p), ⟨hi.smul hu.fst.det,
    ((hi.mul hu.snd).mul hi).sub (hi.smul (hi.mul hu.snd).trace)⟩,
    by simp [he, enc, toH, toK], ?_⟩
  filter_upwards [hv] with x hx using congrArg enc hx

lemma congr (h : Tip v) (he : v =ᶠ[cocompact (V 3)] w) : Tip w :=
  let ⟨_, hu, h0, hv⟩ := h
  ⟨_, hu, h0, he.symm.trans hv⟩

lemma symm (h : Tip v) (hs : IsSymm v) : ∃ u, Recipes u ∧
    (∀ p, (u p).1.IsSymm ∧ (u p).2.IsSymm) ∧ v =ᶠ[cocompact (V 3)] u ∘ pin := by
  obtain ⟨u, hu, -, hv⟩ := h
  let t (a : Mat 3 3) := (2 : ℝ)⁻¹ • (a + aᵀ)
  have r {A} (h : MR A) : MR (fun p => t (A p)) :=
    (h.add h.transpose).smul (Recipe.two.inv two_ne_zero)
  have ht a : (t a).IsSymm := by
    rw [Matrix.IsSymm]
    simp only [t, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose]
    rw [add_comm]
  have e {a : Mat 3 3} (h : a.IsSymm) : a = t a := by
    dsimp only [t]
    rw [h, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
  refine ⟨fun p => (t (u p).1, t (u p).2), ⟨r hu.fst, r hu.snd⟩, fun _ => ⟨ht _, ht _⟩, ?_⟩
  filter_upwards [hv] with x hx
  simp only [Function.comp_apply] at hx ⊢
  rw [← hx]
  exact Prod.ext (e (hs x).1) (e (hs x).2)

end Tip

end AtInfinity

end
noncomputable section
open scoped EffTactic

section
namespace TrialApprox
open SmoothBranching.Extensions

open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Normed FastC
open _root_.Filter _root_.Set Metric Constraint Approx

variable {k : ℕ} {f : V 3 → ℝ} {a ε : ℝ}

theorem le_inf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-! ## Computable, bounded-holomorphic trigonometric polynomials -/

theorem cos_tBound (v : V 3) (t : ℝ) :
    TBound embR 0 (fun x => Real.cos (v ⬝ᵥ x - t)) := by
  let g (z : Vc) := ∑ i, (v i : ℂ) * z i
  have hd : Differentiable ℂ g := .fun_sum fun i _ =>
    (differentiable_apply i).const_mul _
  let A := ∑ i, |v i|
  refine ⟨1, Real.exp A, one_pos, fun z => Complex.cos (g z - t),
    ⟨fun x => ?_, (Complex.differentiable_cos.comp (hd.sub_const _)).differentiableOn⟩, fun z hz => ?_⟩
  · change _ = (Real.cos _ : ℂ)
    simp [Complex.ofReal_cos, g, dotProduct, cpx_apply]
  have h : |(g z - t).im| ≤ A := by
    simp only [g, Complex.sub_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((norm_le_pi_norm (imag z) i).trans
        (le_of_lt hz)))
  rw [wt_zero, one_mul]
  unfold Complex.cos
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num),
    mul_two]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_I_re]
    exact (neg_le_abs _).trans h
  · rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_I_re, Complex.neg_im, neg_neg]
    exact (le_abs_self _).trans h

theorem trig_tBound {G} (h : Trig G f) : TBound embR 0 f := by
  induction h with
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | cos q v _ =>
    have h := (cos_tBound v 0).smul q
    simp only [sub_zero] at h
    exact h
  | sin q v _ =>
    have h := (cos_tBound v (Real.pi/2)).smul q
    simp only [Real.cos_sub_pi_div_two] at h
    exact h

theorem trig_eff {L : ℝ} (hL : 0 < L) (he : Eff L) (h : Trig (freq (fun _ => L)) f) :
    Eff f := by
  have he' (v : V 3) (hv : v ∈ freq (fun _ => L)) : Eff v := by
    apply Eff.pointwise
    intro i; obtain ⟨z, hz⟩ := hv i
    rw [hz]
    have : Eff (L⁻¹) := (Eff.real_inv (f := fun _ : ℕ => L) he.const
      (fun _ => hL.ne')).app (show Eff (0 : ℕ) from by effective)
    rw [div_eq_mul_inv]
    effective
  induction h with
  | @add f g _ _ _ _ => change Eff (fun x => f x + g x); effective
  | cos q v hv => have := he' v hv; effective
  | sin q v hv => have := he' v hv; effective

/-! ## Periodization -/

theorem exists_periodic_models (hf : CBall 0 k f a) :
    ∃ b : ℝ, ∀ L : ℝ, 1 ≤ L → ∃ g, Per (fun _ => L) g ∧ CBall 0 k g b ∧
      EqOn g f (ball 0 (L / 4)) := by
  obtain ⟨u, hp, hs, -, hu⟩ := PDE.exists_contDiff_periodic_local_id_ball 0
    (by norm_num : (1:ℝ) / 4 < _) one_pos (by norm_num)
  let p : V 3 := fun _ => 1
  have hp' : Per p u := by
    intro x z
    unfold shift
    simpa only [p, mul_one] using hp x z
  obtain ⟨D, hD, hc⟩ : ∃ D, 1 ≤ D ∧ CBall 0 k u D := by
    let v : V 3 := fun _ => 1/2
    obtain ⟨d, hd⟩ := (isCompact_Icc (a := -v) (b := v)).bddAbove_image
      (hs.of_le (le_inf k)).continuous_jnorm.continuousOn
    refine ⟨_, le_max_left 1 d, CBall.of_jbound₀ hs fun x => le_max_of_le_right ?_⟩
    obtain ⟨z, hz⟩ := exists_shift (p := p) (fun _ => one_pos) x
    rw [← hp'.jnorm_per k x z]
    exact hd ⟨_, hz, rfl⟩
  refine ⟨k.factorial * a * D ^ k, fun L hL => ?_⟩
  have hL' : 0 < L := one_pos.trans_le hL
  let A := L⁻¹ • ContinuousLinearMap.id ℝ (V 3)
  let ψ := L • (u ∘ A)
  have hψ : ContDiff ℝ ∞ ψ := (hs.comp A.contDiff).const_smul L
  have heq x : ψ x = L • u (L⁻¹ • x) := rfl
  refine ⟨f ∘ ψ, ?_, CBall.of_jbound₀ (hf.smooth.comp hψ) (fun x => ?_), ?_⟩
  · intro x z
    have h : L⁻¹ • shift (fun _ => L) z = shift p z := by
      funext i
      simp only [Pi.smul_apply, shift, p, smul_eq_mul, mul_one]
      rw [mul_comm _ L, inv_mul_cancel_left₀ hL'.ne']
    rw [Function.comp_apply, Function.comp_apply, heq, heq, smul_add, h, hp']
  · have hd i (hi : 1 ≤ i) (hik : i ≤ k) : ‖iteratedFDeriv ℝ i ψ x‖ ≤ D ^ i := by
      have h := hs.comp A.contDiff
      rw [iteratedFDeriv_const_smul_apply (h.of_le (le_inf i)).contDiffAt,
        A.iteratedFDeriv_comp_right hs x (le_inf i), norm_smul,
        Real.norm_eq_abs, abs_of_pos hL']
      refine (mul_le_mul_of_nonneg_left
        (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..) hL'.le).trans ?_
      have hA : ‖A‖ = L⁻¹ := by simp [A, norm_smul, abs_of_pos hL']
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hA, mul_left_comm]
      have hpow := pow_le_of_le_one (inv_nonneg.mpr hL'.le) (inv_le_one_of_one_le₀ hL)
        (show i ≠ 0 from by omega)
      have hu := hc.bound i hik (A x)
      rw [wt_zero, one_mul] at hu
      exact (mul_le_of_le_one_right (norm_nonneg _)
        ((mul_le_mul_of_nonneg_left hpow hL'.le).trans_eq (mul_inv_cancel₀ hL'.ne'))).trans
        (hu.trans (le_self_pow₀ hD (by omega)))
    refine (jnorm_comp' hf.contDiff.contDiffAt
      (hψ.of_le (le_inf k)).contDiffAt hD hd).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hf.jbound₀ _) (Nat.cast_nonneg _))
      (pow_nonneg (zero_le_one.trans hD) _)
  · intro x hx
    have hx' : L⁻¹ • x ∈ closedBall (0 : V 3) (1 / 4) := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hL', inv_mul_le_iff₀ hL', ← div_eq_mul_one_div]
      exact (mem_ball_zero_iff.mp hx).le
    rw [Function.comp_apply, heq, hu hx', id_eq, smul_inv_smul₀ hL'.ne']

theorem scalar (hf : CBall 0 k f a) (hε : 0 < ε) :
    ∃ u, CBall (-1) k (u - f) ε ∧ TBound embR 0 u ∧ Eff u := by
  obtain ⟨b, hb⟩ := exists_periodic_models hf
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((Real.tendsto_exp_neg_atTop_nhds_zero
    |>.mul_const (b + a)).eventually_lt_const (by rw [zero_mul]; exact half_pos hε))
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (4 * (R + 1)))
  have hN' := (le_max_left ..).trans hN
  let p : V 3 := fun _ => N
  have hp i : 0 < p i := one_pos.trans_le hN'
  obtain ⟨g, hg, hk, he⟩ := hb N hN'
  have hgf : CBall (-1) k (g - f) (ε/2) := by
    refine ⟨(hk.sub hf).smooth, fun n hn x => ?_⟩
    by_cases hx : x ∈ ball 0 ((N : ℝ) / 4)
    · have h : g - f =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        rw [Pi.sub_apply, he hy, sub_self, Pi.zero_apply]
      rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
      exact (CBall.zero.bound n hn x).trans (half_pos hε).le
    rw [mem_ball_zero_iff, not_lt, div_le_iff₀ (by norm_num)] at hx
    have hRx : R ≤ rSq x := by
      linarith only [((le_max_right ..).trans hN).trans hx, norm_le_rSq_add_one x]
    have h := (hk.sub hf).bound n hn x
    rw [wt_zero, one_mul] at h
    refine (mul_le_mul_of_nonneg_left h (wt_nonneg ..)).trans ?_
    rw [wt, neg_one_mul]
    exact le_of_lt (hR _ hRx)
  obtain ⟨u, hu, hl⟩ := exists_trig (le_inf k) hk.contDiff (hg.invariant hp)
  obtain ⟨i, hi⟩ := (eventually_jnorm_sub_lt hp hg (fun j => (hu j).per hp) hl
    le_rfl (half_pos hε)).exists
  refine ⟨u i, ?_, trig_tBound (hu i), trig_eff (hp 0) ?_ (hu i)⟩
  · have h0 : CBall 0 k (u i - g) (ε/2) :=
      .of_jbound₀ ((hu i).smooth.sub hk.smooth) fun x => (hi x).le
    simpa only [sub_add_sub_cancel, add_halves] using (h0.lower (by norm_num)).add hgf
  · change Eff (N : ℝ)
    effective

theorem matrix {g : V 3 → Mat 3 3} (hg : CBall 0 k g a) (hs : ∀ x, (g x).IsSymm)
    (hε : 0 < ε) :
    ∃ u, (∀ x, (u x).IsSymm) ∧ CBall (-1) k (u - g) ε ∧ TBound embMat 0 u ∧ Eff u := by
  choose u hc ht he using fun (z : {f : V 3 → ℝ // CBall 0 k f a}) => scalar z.property hε
  let b i j := (⟨_, hg.entry i j⟩ : {f : V 3 → ℝ // CBall 0 k f a})
  refine ⟨fun x => Matrix.of fun i j => u (b i j) x, ?_,
    CBall.mat fun i j => hc (b i j), TBound.mat fun i j => ht (b i j), ?_⟩
  · intro x
    refine Matrix.IsSymm.ext fun i j => ?_
    have h : b j i = b i j := Subtype.ext (funext fun y => (hs y).apply i j)
    simp only [Matrix.of_apply, h]
  · exact Eff.matrix_of.comp (Eff.of_pointwise fun i => Eff.of_pointwise fun j => he (b i j))

theorem isSymm_smul {g : Pair} (h : Constraint.IsSymm g) (w : V 3 → ℝ) :
    Constraint.IsSymm (fun x => w x • g x) :=
  fun x => ⟨(h x).1.smul _, (h x).2.smul _⟩

theorem eff_wt : Eff wt := by unfold wt rSq; effective

theorem localized {g : Pair} (hs : Constraint.IsSymm g)
    (h : CBall 0 (k+2) (fun x => wt 4 x • g x) a) : Trial k g := by
  intro ε hε
  obtain ⟨B, hB⟩ := (tBound_wt (-4)).cBall (p := 3) (by norm_num) (k+2)
  obtain ⟨δ, hδ, he⟩ : ∃ δ > 0, 2 ^ (k+2) * B * δ ≤ ε := by
    have hl : Tendsto (fun x : ℝ => 2 ^ (k+2) * B * x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, id_eq] using (tendsto_nhdsWithin_of_tendsto_nhds
        ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul (2 ^ (k+2) * B)))
    exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hl.eventually (ge_mem_nhds hε))).exists
  have hs' := isSymm_smul hs (wt 4)
  obtain ⟨u, hsu, hcu, htu, heu⟩ := matrix h.fst (fun x => (hs' x).1) hδ
  obtain ⟨v, hsv, hcv, htv, hev⟩ := matrix h.snd (fun x => (hs' x).2) hδ
  let w : Pair := fun x => (u x, v x)
  refine ⟨fun x => wt (-4) x • w x,
    isSymm_smul (g := w) (fun x => ⟨hsu x, hsv x⟩) _, ?_,
    ((tBound_wt (-4)).smul_apply (htu.prod htv)).lower (by norm_num), ?_⟩
  · have hh : CBall (-1) (k+2) (fun x => w x - wt 4 x • g x) δ := hcu.prod hcv
    have hc := (hB.smul_apply hh).mono he
    simp only [smul_sub, smul_smul, ← wt_add, neg_add_cancel, wt_zero, one_smul,
      show (3:ℝ) + -1 = 2 by norm_num] at hc
    exact hc
  · have := eff_wt; unfold w; effective

theorem compactApprox : CompactApprox := by
  intro k v hs hc hv
  obtain ⟨_, h⟩ := CBall.of_compactSupport ((tBound_wt 4).smooth.smul hs)
    (hc.smul_left (f := wt 4)) 0 (k+2)
  exact localized hv h

/-! ## Exterior Cauchy estimates -/

def region (r R : ℝ) : Set Vc := tube r ∩ {z | R < ‖real z‖}

def Tail (q : ℝ) (v : Pair) : Prop :=
  ∃ r R B : ℝ, 0 < r ∧ ∃ g : Vc → (MatC × MatC),
    DifferentiableOn ℂ g (region r R) ∧
    (∀ x, R < ‖x‖ → g (cpx x) = embPair.coe (v x)) ∧
    ∀ z ∈ region r R, wt q (real z) * ‖g z‖ ≤ B

variable {p q : ℝ} {u v : Pair}

namespace Tail

theorem of_TBound (h : TBound embPair q v) : Tail q v := by
  obtain ⟨r, B, h⟩ := h
  obtain ⟨g, he, hb⟩ := h.ext
  exact ⟨r, 0, B, h.pos, g, he.diff.mono inter_subset_left,
    fun x _ => he.eq x, fun z hz => hb z hz.1⟩

theorem lower (h : Tail q v) (hp : p ≤ q) : Tail p v := by
  obtain ⟨r, R, B, hr, g, hg, he, hb⟩ := h
  exact ⟨r, R, B, hr, g, hg, he, fun z hz =>
    (mul_le_mul_of_nonneg_right (wt_mono hp _) (norm_nonneg _)).trans (hb z hz)⟩

theorem sub (hu : Tail q u) (hv : Tail q v) : Tail q (u - v) := by
  obtain ⟨r, R, A, hr, f, hf, he, hb⟩ := hu
  obtain ⟨s, S, B, hs, g, hg, he', hb'⟩ := hv
  have h₁ : region (min r s) (max R S) ⊆ region r R :=
    by simp only [subset_def, region, tube, mem_inter_iff, mem_ofPred, lt_min_iff, max_lt_iff]; tauto
  have h₂ : region (min r s) (max R S) ⊆ region s S :=
    by simp only [subset_def, region, tube, mem_inter_iff, mem_ofPred, lt_min_iff, max_lt_iff]; tauto
  refine ⟨_, _, A+B, lt_min hr hs, _, (hf.mono h₁).sub (hg.mono h₂), ?_, ?_⟩
  · intro x hx
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, he x (max_lt_iff.mp hx).1, he' x (max_lt_iff.mp hx).2]
  · intro z hz
    refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (wt_nonneg ..)).trans ?_
    rw [mul_add]; exact add_le_add (hb z (h₁ hz)) (hb' z (h₂ hz))

theorem wt_action (h : Tail q v) (t : ℝ) :
    Tail (-t + q) (fun x => wt t x • v x) := by
  obtain ⟨r, R, B, hr, g, hg, he, hb⟩ := h
  obtain ⟨A, ha⟩ := tBall_wt t hr
  obtain ⟨f, hf, hfb⟩ := ha.ext
  refine ⟨r, R, A*B, hr, fun z => f z • g z,
    (hf.diff.mono inter_subset_left).smul hg, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [hf.eq, he x hx, map_smul]; exact Complex.coe_smul ..
  · intro z hz
    rw [norm_smul, wt_add, mul_mul_mul_comm]
    exact mul_le_mul (hfb z hz.1) (hb z hz) (mul_nonneg (wt_nonneg ..) (norm_nonneg _)) ha.nonneg

theorem cauchy (h : Tail q v) (hp : p < q) :
    ∃ R C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : V 3), R < ‖x‖ →
      wt p x * ‖iteratedFDeriv ℝ n v x‖ ≤ C * (C * n)^n := by
  obtain ⟨r, R, B, hr, g, hg, he, hb⟩ := h
  obtain ⟨A, ha, hw⟩ := exists_wt_shift hp r
  let C := max (A*B) (2 / r)
  have hc : 0 < C := (div_pos (by norm_num) hr).trans_le (le_max_right ..)
  refine ⟨R+r, C, hc, fun n x hx => ?_⟩
  have he' : ∀ᶠ y in 𝓝 x, g (cpx y) = embPair.coe (v y) := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt
      ((lt_add_of_pos_right R hr).trans hx)] using he
  have hd (z) (hz : z ∈ ball (cpx x) r) : dist x (real z) < r := by
    rw [dist_comm]
    exact (real_lipschitz z (cpx x)).trans_lt hz
  have hsub : ball (cpx x) r ⊆ region r R := by
    intro z hz
    refine ⟨ball_cpx_subset_tube _ hz, ?_⟩
    change R < _
    linarith only [hx, hd z hz, norm_sub_norm_le x (real z), dist_eq_norm x (real z)]
  have hb' z (hz : z ∈ ball (cpx x) r) : ‖g z‖ ≤ C / wt p x := by
    rw [le_div_iff₀ (wt_pos ..), mul_comm]
    refine (mul_le_mul_of_nonneg_right (hw _ _ (hd z hz).le) (norm_nonneg _)).trans ?_
    rw [mul_assoc]; exact le_max_of_le_left (mul_le_mul_of_nonneg_left (hb z (hsub hz)) ha.le)
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_le_of_extension embPair x hr he' (hg.mono hsub) hb' n)
    (wt_nonneg ..)).trans ?_
  rw [mul_comm _ (C / _), ← mul_assoc, mul_div_cancel₀ _ (wt_pos p x).ne',
    mul_div_right_comm]
  gcongr
  exact le_max_right ..

theorem cBall (h : Tail q v) (hs : ContDiff ℝ ∞ v) (hp : p < q) (k : ℕ) :
    ∃ b, CBall p k v b := by
  obtain ⟨R, C, -, hc⟩ := h.cauchy hp
  have h' (i : Fin (k+1)) : ∃ b, ∀ x, wt p x * ‖iteratedFDeriv ℝ i v x‖ ≤ b := by
    obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : V 3) R).bddAbove_image
      ((continuous_wt p).mul (hs.continuous_iteratedFDeriv (le_inf i)).norm).continuousOn
    refine ⟨max b (C * (C * i.val)^i.val), fun x => ?_⟩
    rcases lt_or_ge R ‖x‖ with hx | hx
    · exact le_max_of_le_right (hc _ x hx)
    · exact le_max_of_le_left (hb ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩)
  choose b hb using h'
  obtain ⟨a, ha⟩ := (finite_range b).bddAbove
  exact ⟨a, hs, fun i hi x => (hb ⟨i, by omega⟩ x).trans (ha (mem_range_self _))⟩

end Tail

open AtInfinity

/-! ## Regularizing end recipes

Work in a very small ball about zero in recipe-space. Since the
Gaussian coefficient in the regularized inverse-radius expression
can be arbitrarily large, we can ensure the result will be taking
its values in this ball.
-/

namespace Ball
open scoped RealArith

lemma shrink {X : Type*} [NormedAddCommGroup X] {p : X → Prop} (hp : ∀ᶠ x in 𝓝 0, p x) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, ‖x‖ ≤ δ → p x := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with δ hδ x hx
  exact h (by simpa using hx.trans_lt hδ)

def Effective {X : Type} [Rep X] (g : P → X) (δ : ℝ) : Prop :=
  ∀ s : V 3 → P, Eff s → (∀ x, ‖s x‖ ≤ δ) → Eff (fun x => g (s x))

lemma eff {g : P → ℝ} (hg : Recipe g) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Effective g δ := by
  induction hg with
  | rat => exact .of_forall fun _ _ _ _ => by effective
  | fst => exact .of_forall fun _ _ h _ => by effective
  | snd => exact .of_forall fun _ _ h _ => by effective
  | add _ _ i j =>
    filter_upwards [i, j] with _ a b s h r
    have := a s h r
    have := b s h r
    effective
  | mul _ _ i j =>
    filter_upwards [i, j] with _ a b s h r
    have := a s h r
    have := b s h r
    effective
  | inv hg hn i =>
    filter_upwards [i, shrink (hg.cd.continuousAt.eventually_ne hn)] with _ a b s h r
    exact Eff.real_inv (a s h r) (fun x => b _ (r x))
  | sqrt _ _ i =>
    filter_upwards [i] with _ a s h r
    have := a s h r
    effective
  | @congr g g' _ he i =>
    filter_upwards [i, shrink he] with _ a b s h r
    rw [show (fun x => g' (s x)) = (fun x => g (s x)) from
      funext fun x => (b _ (r x)).symm]
    exact a s h r

lemma eff_matrix {g : P → Mat 3 3} (hg : MR g) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Effective g δ := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => eff (hg i j)]
    with _ a s h r
  exact Eff.matrix_of.comp (Eff.of_pointwise fun i => Eff.of_pointwise fun j => a i j s h r)

lemma eff_pair {g : P → Q} (hg : Recipes g) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Effective g δ := by
  filter_upwards [eff_matrix hg.fst, eff_matrix hg.snd] with _ a b s h r
  exact (a s h r).prod (b s h r)

abbrev Pc := ℂ × Vc
abbrev Qc := MatC × MatC

def embed (s : P) : Pc := (s.1, cpx s.2)

lemma embed_zero : embed 0 = 0 := by simp [embed]

def root (z : ℂ) := z ^ ((1/2 : ℝ) : ℂ)

lemma root_eq {x : ℝ} (hx : 0 ≤ x) : root x = √x := by
  rw [root, ← Complex.ofReal_cpow hx, Real.sqrt_eq_rpow]

lemma root_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ root z :=
  differentiableAt_id.cpow (differentiableAt_const _) (.inl hz)

lemma root_norm (z : ℂ) : ‖root z‖ = √‖z‖ := by
  rw [root, Complex.norm_cpow_real, Real.sqrt_eq_rpow]

lemma extend {g : P → ℝ} (hg : Recipe g) :
    ∃ G : Pc → ℂ, (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ G z) ∧
      ∀ᶠ s in 𝓝 0, G (embed s) = g s := by
  induction hg with
  | rat q =>
    exact ⟨fun _ => ((q : ℝ) : ℂ), .of_forall fun _ => differentiableAt_const _,
      .of_forall fun _ => rfl⟩
  | fst =>
    exact ⟨_, .of_forall fun _ => differentiableAt_fst, .of_forall fun _ => rfl⟩
  | snd i =>
    exact ⟨fun z => z.2 i, .of_forall fun _ => differentiableAt_pi.mp differentiableAt_snd i,
      .of_forall fun _ => rfl⟩
  | add _ _ h k =>
    obtain ⟨F, d, e⟩ := h
    obtain ⟨G, d', e'⟩ := k
    refine ⟨fun z => F z + G z,
      (d.and d').mono fun _ p => p.1.add p.2, ?_⟩
    filter_upwards [e, e'] with _ a b
    rw [a, b, Complex.ofReal_add]
  | mul _ _ h k =>
    obtain ⟨F, d, e⟩ := h
    obtain ⟨G, d', e'⟩ := k
    refine ⟨fun z => F z * G z,
      (d.and d').mono fun _ p => p.1.mul p.2, ?_⟩
    filter_upwards [e, e'] with _ a b
    rw [a, b, Complex.ofReal_mul]
  | inv _ hn h =>
    obtain ⟨F, d, e⟩ := h
    have hn' : F 0 ≠ 0 := by
      rw [← embed_zero, e.self_of_nhds]
      exact_mod_cast hn
    refine ⟨fun z => (F z)⁻¹, ?_, e.mono fun _ a => by simp only [a, Complex.ofReal_inv]⟩
    filter_upwards [d, d.self_of_nhds.continuousAt.eventually_ne hn'] with _ a b
    exact a.inv b
  | sqrt hg hp h =>
    obtain ⟨F, d, e⟩ := h
    have hp' : 0 < (F 0).re := by
      rw [← embed_zero, e.self_of_nhds]
      exact hp
    refine ⟨root ∘ F, ?_, ?_⟩
    · have c := Complex.continuous_re.continuousAt.comp d.self_of_nhds.continuousAt
      filter_upwards [d, c.eventually (lt_mem_nhds hp')] with _ a b
      exact (root_diff b).comp _ a
    · filter_upwards [e, hg.cd.continuousAt.eventually (le_mem_nhds hp)] with _ a b
      rw [Function.comp_apply, a, root_eq b]
  | congr _ he h =>
    obtain ⟨F, d, e⟩ := h
    refine ⟨F, d, ?_⟩
    filter_upwards [e, he] with _ a b
    rw [a, b]

lemma extend_matrix {g : P → Mat 3 3} (hg : MR g) :
    ∃ G : Pc → MatC, (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ G z) ∧
      ∀ᶠ s in 𝓝 0, G (embed s) = embMat.coe (g s) := by
  choose F d e using fun i j => extend (hg i j)
  refine ⟨fun z => Matrix.of fun i j => F i j z, ?_, ?_⟩
  · filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (d i)] with z dz
    have : DifferentiableAt ℂ (fun z i j => F i j z) z :=
      differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr (dz i)
    exact this
  · filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (e i)] with s es
    apply Matrix.ext
    exact es

lemma extend_pair {g : P → Q} (hg : Recipes g) :
    ∃ G : Pc → Qc, (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ G z) ∧
      ∀ᶠ s in 𝓝 0, G (embed s) = embPair.coe (g s) := by
  obtain ⟨_, d, e⟩ := extend_matrix hg.fst
  obtain ⟨_, d', e'⟩ := extend_matrix hg.snd
  exact ⟨_, (d.and d').mono fun _ h => h.1.prodMk h.2,
    (e.and e').mono fun _ h => Prod.ext h.1 h.2⟩

/-- Regularizing the pin by substituting for squared radius. -/
def atSq (x : V 3) (s : ℝ) : P := ((√s)⁻¹, s⁻¹ • x)
def atC (z : Vc) (s : ℂ) : Pc := ((root s)⁻¹, s⁻¹ • z)

lemma rad_sq' (x : V 3) : rad x ^ 2 = rSq x := by
  rw [rad_sq]
  simp only [dotProduct, rSq, sq]

lemma atSq_rSq (x : V 3) : atSq x (rSq x) = pin x := by
  rw [atSq, ← rad_sq', Real.sqrt_sq (rad_nonneg _)]
  rfl

lemma cpx_norm (x : V 3) : ‖cpx x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [cpx_apply, Complex.norm_real]
    exact norm_le_pi_norm x i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simpa [cpx_apply] using norm_le_pi_norm (cpx x) i

lemma embed_norm (s : P) : ‖embed s‖ = ‖s‖ := by
  rw [Prod.norm_def, Prod.norm_def s, embed]
  simp only [Complex.norm_real, cpx_norm]

lemma atC_real (x : V 3) {s : ℝ} (hs : 0 ≤ s) :
    atC (cpx x) s = embed (atSq x s) := by
  simp only [atC, root_eq hs, embed, atSq, Complex.ofReal_inv, map_smul]
  rw [← Complex.coe_smul, Complex.ofReal_inv]

-- half-plane for the regularized squared radius

def high (D : ℝ) (z : Vc) (s : ℂ) := D + ‖z‖^2 / 4 ≤ s.re

variable {D δ : ℝ}

lemma high_lower {z : Vc} {s : ℂ} (h : high (D+1) z s) : high D z s := by
  unfold high at *
  rarith [h]

lemma high_pos {z : Vc} {s : ℂ} (hD : 0 < D) (h : high D z s) : 0 < s.re := by
  unfold high at h
  rarith [hD, h, sq_nonneg ‖z‖]

lemma safe (hδ : 0 < δ) : ∃ D > 0, ∀ z s, high D z s → ‖atC z s‖ ≤ δ := by
  have hp : 0 < δ⁻¹ := inv_pos.mpr hδ
  have he := inv_mul_cancel₀ hδ.ne'
  refine ⟨δ⁻¹^2, pow_pos hp _, fun z s h => ?_⟩
  have hs := (high_pos (pow_pos hp _) h).trans_le (Complex.re_le_norm _)
  have hl : δ⁻¹^2 + ‖z‖^2 / 4 ≤ ‖s‖ := le_trans h (Complex.re_le_norm _)
  rw [atC, Prod.norm_def]
  dsimp only
  rw [norm_inv, root_norm, norm_smul, norm_inv]
  apply max_le
  · have h' : δ⁻¹ ≤ √‖s‖ := Real.le_sqrt_of_sq_le (by rarith [hl, sq_nonneg ‖z‖])
    exact (inv_le_inv₀ (Real.sqrt_pos.mpr hs) hp).mpr h' |>.trans_eq (inv_inv _)
  · rw [inv_mul_le_iff₀ hs]
    have hb : δ⁻¹ * ‖z‖ ≤ ‖s‖ := by
      rarith [hl, sq_nonneg (δ⁻¹ - ‖z‖ / 2)]
    rarith [hb * hδ, he * ‖z‖]

lemma atC_diff {z : Vc} {s : ℂ} (h : 0 < s.re) :
    DifferentiableAt ℂ (Function.uncurry atC) (z, s) := by
  have hs := h.trans_le (Complex.re_le_norm _)
  have hr : root s ≠ 0 := by
    rw [← norm_pos_iff, root_norm]
    exact Real.sqrt_pos.mpr hs
  have d : DifferentiableAt ℂ Prod.snd (z, s) := differentiableAt_snd
  have d' := (root_diff h).comp (z, s) d
  exact (d'.inv hr).prodMk
    ((d.inv (norm_pos_iff.mp hs)).smul differentiableAt_fst)

/-- Complex extension evaluated at the complex position and a substituted
squared radius. Uniform bounds when that radius argument has sufficiently
large real part, plus effectivity on the real slice. -/
structure Kernel (g : P → Q) (G : Vc → ℂ → Qc) (D B : ℝ) : Prop where
  nonneg : 0 ≤ B
  diff {z s} : high D z s → DifferentiableAt ℂ (Function.uncurry G) (z, s)
  bound {z s} : high D z s → ‖G z s‖ ≤ B
  spec {x : V 3} {s : ℝ} : high D (cpx x) s → G (cpx x) s = embPair.coe (g (atSq x s))
  eff (s : V 3 → ℝ) : Eff s → (∀ x, high D (cpx x) (s x)) → Eff (fun x => g (atSq x (s x)))

variable {g : P → Q} {G : Vc → ℂ → Qc} {B : ℝ}

lemma kernel (h : Recipes g) : ∃ G D B, Kernel g G D B := by
  obtain ⟨F, d, e⟩ := extend_pair h
  have b : ∀ᶠ z in 𝓝 0, ‖F z‖ ≤ ‖F 0‖ + 1 :=
    d.self_of_nhds.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one _))
  have hp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, heff, hd, he, hb⟩ :=
    (hp.and ((eff_pair h).and ((shrink d).and ((shrink e).and (shrink b))))).exists
  obtain ⟨D, hD, hs⟩ := safe hδ
  have r {x : V 3} {s : ℝ} (h : high D (cpx x) s) : ‖atSq x s‖ ≤ δ := by
    rw [← embed_norm, ← atC_real x (show 0 ≤ s from (high_pos hD h).le)]
    exact hs _ _ h
  refine ⟨(fun z s => F (atC z s)), D, ‖F 0‖ + 1, by positivity,
    fun {z s} h => (hd _ (hs _ _ h)).comp (z, s) (atC_diff (high_pos hD h)),
    fun h => hb _ (hs _ _ h), ?_, ?_⟩
  · intro x s h
    rw [atC_real _ (show 0 ≤ s from (high_pos hD h).le)]
    exact he _ (r h)
  · intro s cs hs
    refine heff _ ?_ (fun x => r (hs x))
    have hn x : 0 < s x := high_pos hD (hs x)
    have hi : Eff (fun x => (s x)⁻¹) := Eff.real_inv cs (fun x => (hn x).ne')
    have hsq : Eff (fun x => (√(s x))⁻¹) :=
      Eff.real_inv (by effective) (fun x => (Real.sqrt_pos.mpr (hn x)).ne')
    unfold atSq
    effective

lemma Kernel.lip (h : Kernel g G D B) {z s t}
    (hs : high (D+1) z s) (ht : high (D+1) z t) :
    ‖G z s - G z t‖ ≤ (2 * B / 1) * ‖s - t‖ := by
  have diff {s} (hs : high D z s) : DifferentiableAt ℂ (G z) s :=
    (h.diff hs).comp s ((differentiableAt_const z).prodMk differentiableAt_id)
  have hc : Convex ℝ {w | high (D+1) z w} :=
    (convex_Ici _).linear_preimage Complex.reCLM.toLinearMap
  refine hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun _ hx => diff (high_lower hx)) ?_ ht hs
  intro x hx
  have m y (hy : y ∈ ball x 1) : high D z y := by
    rw [mem_ball, dist_comm, dist_eq_norm] at hy
    have hr := (Complex.re_le_norm _).trans_lt hy
    rw [Complex.sub_re] at hr
    change high (D+1) z x at hx
    unfold high at hx ⊢
    rarith [hx, hr]
  exact Holo.norm_fderiv_le one_pos
    (fun y hy => (diff (m y hy)).differentiableWithinAt)
    (fun y hy => h.bound (m y hy))

lemma high_cSq {z t} (hz : z ∈ tube 1) (h : D + 4 ≤ rSq (real z) / 2 + t.re) :
    high D z (cSq z + t) := by
  have b := norm_le_norm_add_norm_sub (cpx (real z)) z
  rw [cpx_norm, ← dist_eq_norm, dist_comm, dist_cpx_real] at b
  have bz : ‖z‖ ≤ rad (real z) + 1 :=
    b.trans (add_le_add (norm_le_rad _) (le_of_lt hz))
  have bs := pow_le_pow_left₀ (norm_nonneg _) bz 2
  rw [high, Complex.add_re, re_cSq]
  rarith [bs, rad_sq' (real z), sq_nonneg (rad (real z) - 1), rSq_imag_le hz, h]

lemma cushion (D : ℝ) : ∃ w, TBound embR 6 w ∧ Eff w ∧
    ∀ x, D + 5 ≤ rSq x / 2 + w x := by
  let T := 2 * (D+5)
  obtain ⟨n, hn⟩ := exists_nat_ge ((D+5) / Real.exp (-6 * T))
  rw [div_le_iff₀ (Real.exp_pos _)] at hn
  refine ⟨fun x => n * wt (-6) x, ?_, ?_, fun x => ?_⟩
  · have := (tBound_wt (-6)).smul n
    rw [neg_neg] at this
    exact this
  · have := eff_wt; effective
  · rcases le_total T (rSq x) with h|h
    · have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (wt_nonneg (-6) x)
      unfold T at h
      rarith [h, hp]
    · refine hn.trans (le_add_of_nonneg_of_le (div_nonneg (rSq_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)))
      rarith [h]

def profile (g : P → Q) (w : V 3 → ℝ) : Pair :=
  fun x => g (atSq x (rSq x + w x))

variable {w : V 3 → ℝ}

lemma add_sq_real {x : V 3} {b : ℝ} {t : ℂ} (h : t = b) :
    cSq (cpx x) + t = ((rSq x + b : ℝ) : ℂ) := by
  rw [cSq_cpx, h, Complex.ofReal_add]

-- To put the regularization itself on a tube, choose the width small
-- to keep our Gaussian close to its real values.

lemma Kernel.profile_bound (h : Kernel g G D B) (hw : TBound embR 6 w)
    (ew : Eff w) (hc : ∀ x, D + 5 ≤ rSq x / 2 + w x) :
    TBound embPair 0 (profile g w) ∧ Eff (profile g w) := by
  obtain ⟨r, ⟨f, hf, hd⟩, hr, hr'⟩ :=
    (((hw.lower (p := 0) (by norm_num)).ext_close one_pos).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))).exists
  have m z (hz : z ∈ tube r) : high D z (cSq z + f z) := by
    apply high_cSq (tube_mono hr' hz)
    have he := hd z hz
    rw [dist_comm, dist_eq_norm] at he
    have he' : w (real z) - (f z).re < 1 := (Complex.re_le_norm _).trans_lt he
    rarith [hc (real z), he']
  have re x : cSq (cpx x) + f (cpx x) = ((rSq x + w x : ℝ) : ℂ) :=
    add_sq_real (hf.eq x)
  have mr x : high D (cpx x) ((rSq x + w x : ℝ) : ℂ) := by
    rw [← re]
    exact m _ (cpx_mem_tube hr x)
  refine ⟨⟨r, B, hr, (fun z => G z (cSq z + f z)), ⟨?_, ?_⟩, ?_⟩, h.eff _ ?_ mr⟩
  · intro x
    rw [re]
    exact h.spec (mr x)
  · intro z hz
    exact (h.diff (m _ hz)).comp_differentiableWithinAt z
      (differentiableWithinAt_id.prodMk
        ((differentiable_cSq z).differentiableWithinAt.add (hf.diff _ hz)))
  · intro z hz
    rw [wt_zero, one_mul]
    exact h.bound (m z hz)
  · unfold rSq
    effective

lemma norm_far {P : V 3 → Prop} (h : ∀ᶠ x in cocompact (V 3), P x) :
    ∃ R, ∀ x, R < ‖x‖ → P x := by
  obtain ⟨_, hk, he⟩ := mem_cocompact.mp h
  obtain ⟨R, hR⟩ := hk.bddAbove_image continuous_norm.continuousOn
  exact ⟨R, fun x hx => he fun a => hx.not_ge (hR ⟨x, a, rfl⟩)⟩

-- For the exterior difference estimate instead, use a tube where we
-- have the Gaussian estimate throughout. Far out the kernel is safe
-- even without the regularization, so compare with the unperturbed one.

lemma Kernel.profile_tail (h : Kernel g G D B) (hw : TBound embR 6 w)
    (hv : v =ᶠ[cocompact (V 3)] g ∘ pin) :
    Tail 6 (v - profile g w) := by
  obtain ⟨R, hR⟩ := norm_far hv
  obtain ⟨r, C, hc⟩ := hw
  obtain ⟨f, hf, hb⟩ := hc.ext
  let S := max R (2 * (D+5+C) + 1)
  have hr : 0 < min 1 r := lt_min one_pos hc.pos
  have sub : region (min 1 r) S ⊆ tube r :=
    inter_subset_left.trans (tube_mono (min_le_right _ _))
  have both z (hz : z ∈ region (min 1 r) S) :
      high (D+1) z (cSq z) ∧ high (D+1) z (cSq z + f z) := by
    have hw : 1 ≤ wt 6 (real z) := wt_zero _ ▸ wt_mono (by norm_num) _
    have he : -(f z).re ≤ C :=
      ((Complex.re_le_norm (-f z)).trans_eq (norm_neg _)).trans
        ((le_mul_of_one_le_left (norm_nonneg _) hw).trans (hb z (sub hz)))
    have hz₁ := tube_mono (min_le_left _ _) hz.1
    have hz₂ := (max_lt_iff.mp (show S < ‖real z‖ from hz.2)).2.trans_le
      (norm_le_rSq_add_one _)
    constructor
    · rw [← add_zero (cSq z)]
      apply high_cSq hz₁
      rw [Complex.zero_re]
      rarith [hz₂, hc.nonneg]
    · exact high_cSq hz₁ (by rarith [hz₂, he])
  refine ⟨_, S, 2 * B / 1 * C, hr,
    fun z => G z (cSq z) - G z (cSq z + f z), ?_, ?_, ?_⟩
  · intro z hz
    have d := (differentiable_cSq z).differentiableWithinAt
      (s := region (min 1 r) S)
    obtain ⟨s, t⟩ := both z hz
    exact ((h.diff (high_lower s)).comp_differentiableWithinAt z
      (differentiableWithinAt_id.prodMk d)).sub
      ((h.diff (high_lower t)).comp_differentiableWithinAt z
        (differentiableWithinAt_id.prodMk (d.add ((hf.diff z (sub hz)).mono sub))))
  · intro x hx
    obtain ⟨s, t⟩ := both (cpx x) ⟨cpx_mem_tube hr x, hx⟩
    have e := add_sq_real (x := x) (b := w x) (hf.eq x)
    dsimp only
    rw [e] at t ⊢
    rw [cSq_cpx] at s ⊢
    rw [h.spec (high_lower s), h.spec (high_lower t), atSq_rSq, Pi.sub_apply,
      hR x (max_lt_iff.mp hx).1, map_sub]
    rfl
  · intro z hz
    obtain ⟨s, t⟩ := both z hz
    refine (mul_le_mul_of_nonneg_left (h.lip s t) (wt_nonneg ..)).trans ?_
    rw [norm_sub_rev, add_sub_cancel_left, mul_left_comm]
    have := h.nonneg
    exact mul_le_mul_of_nonneg_left (hb z (sub hz)) (by positivity)

end Ball

lemma exists_profile (hv : Tip v) (hs : Constraint.IsSymm v) :
    ∃ p : Pair, TBound embPair 0 p ∧ Eff p ∧ Constraint.IsSymm p ∧ Tail 6 (v - p) := by
  obtain ⟨g, hg, hg', he⟩ := hv.symm hs
  obtain ⟨G, D, B, h⟩ := Ball.kernel hg
  obtain ⟨w, hw, ew, hc⟩ := Ball.cushion D
  obtain ⟨b, e⟩ := h.profile_bound hw ew hc
  exact ⟨_, b, e, fun _ => hg' _, h.profile_tail hw he⟩

/-! ## Applications to approximation -/

theorem bounded (hd : ContDiff ℝ ∞ v) (hs : Constraint.IsSymm v)
    (h : Tip v) (k : ℕ) : ∃ b, CBall 0 k v b := by
  obtain ⟨p, hp, _, _, ht⟩ := exists_profile h hs
  obtain ⟨a, ha⟩ := ht.cBall (hd.sub hp.smooth) (p := 0) (by norm_num) k
  obtain ⟨b, hb⟩ := hp.cBall₀ k
  exact ⟨a+b, by simpa only [sub_add_cancel] using ha.add hb⟩

theorem trial (hd : ContDiff ℝ ∞ v) (hs : Constraint.IsSymm v)
    (h : Tip v) (k : ℕ) : Trial k v := by
  obtain ⟨p, hp, hep, hsp, ht⟩ := exists_profile h hs
  obtain ⟨_, hc⟩ := (ht.wt_action 4).cBall
    ((tBound_wt 4).smooth.smul (hd.sub hp.smooth)) (p := 0) (by norm_num) (k+2)
  intro ε hε
  obtain ⟨u, hu, hc', ht, he⟩ := localized (hs.sub hsp) hc ε hε
  refine ⟨_, hu.add hsp, ?_, ht.add hp, ?_⟩
  · rw [sub_sub_eq_add_sub] at hc'; exact hc'
  · change Eff (fun x => u x + p x)
    effective

theorem exterior {d e z : Data} (hd : ContDiff ℝ ∞ d) (hs : Constraint.IsSymm d)
    (h : Tip d) {R : ℝ} (hz : ∀ x, R ≤ rad x → d x = z x)
    (he : TBound embPair 0 e) {k a} (hc : CBall 1 k (e - d) a) :
    ∃ R' ≥ R, ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : V 3), R' ≤ rad x →
      Real.exp (rad x ^ 2 / 2) * ‖iteratedFDeriv ℝ n (e - z) x‖ ≤
        C * (C * n)^n := by
  obtain ⟨p, hp, _, _, h₂⟩ := exists_profile h hs
  obtain ⟨b, hb⟩ := h₂.cBall (hd.sub hp.smooth) (p := 1) (by norm_num) k
  have h₁ : Tail (3 * 4⁻¹) (e - p) := by
    have hw := hc.add hb
    rw [sub_add_sub_cancel] at hw
    obtain ⟨r, hr⟩ := (he.sub hp).thin hw.value
      (p := 3 * 4⁻¹) (by norm_num) (by norm_num) (lt_add_one _)
    exact .of_TBound ⟨r, _, hr⟩
  have h₃ := h₁.sub (h₂.lower (by norm_num))
  rw [sub_sub_sub_cancel_right] at h₃
  obtain ⟨S, C, hC, hw⟩ := h₃.cauchy (p := 1/2) (by norm_num)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : V 3) S).bddAbove_image continuous_rad.continuousOn
  have hR := lt_add_one R
  refine ⟨_, hR.le.trans (le_max_left _ (L+1)), C, hC, fun n x hx => ?_⟩
  have hdz : d =ᶠ[𝓝 x] z :=
    (continuous_rad.continuousAt.eventually (le_mem_nhds
      (hR.trans_le ((le_max_left ..).trans hx)))).mono hz
  have hsub : e - d =ᶠ[𝓝 x] e - z := .sub .rfl hdz
  rw [← (hsub.iteratedFDeriv ℝ n).self_of_nhds, Ball.rad_sq', ← one_div_mul_eq_div]
  refine hw n x (lt_of_not_ge fun hn => ?_)
  exact (lt_add_one L).not_ge (((le_max_right ..).trans hx).trans
    (hL ⟨x, mem_closedBall_zero_iff.mpr hn, rfl⟩))

end TrialApprox

/-! ## Effective cofactor expressions -/

open Constraint

variable {X : Type} [Rep X]

lemma closedEff : ClosedOps (fun f : X → ℝ => Eff f) where
  zero := by effective
  one := by effective
  add := by intros; effective
  neg := by intros; effective
  mul := by intros; effective
  inv := fun h hn => Eff.real_inv h hn
  sqrt := by intros; effective

lemma assemble_mat {A : X → Mat 3 3} (h : ∀ i j, Eff (fun x => A x i j)) :
    Eff A :=
  Eff.matrix_of.comp (Eff.of_pointwise fun i => Eff.of_pointwise fun j => h i j)

theorem eff_decode {v : Pair} (hv : Eff v) (hp : ∀ x, 0 < (v x).1.det) :
    Eff (decode v) := by
  obtain ⟨a, b⟩ := closedEff.decode_regular v
    (fun i j => by effective) (fun i j => by effective) hp
  exact (assemble_mat a).prod (assemble_mat b)

public theorem lowerEffProof : LowerEff where
  eff := by
    obtain ⟨a, b⟩ := closedEff.lower_regular
      (Subtype.val (p := fun x : Change.Jet => 0 < x.1.1.det))
      (fun i j => by effective) (fun i j => by effective)
      (fun i j k => by effective) Subtype.property
    exact a.prod (Eff.of_pointwise b)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ana.lowerEffProof

/-!
## Constructing the analytic launch datum

Start with an exact-static launch with splice witness. First zoom to
rational mass (within the strong open), then again so the datum varies
slowly as required for the analytic correction theorem. Use the splice
witness for its density hypothesis and the analytic profile for the trial
function. Unzoom; the result is still close, hence small in the strong
topology after decoding. Compare again with the profile to obtain explicit
bounds to all derivative orders on the exterior tail. The approximation
step after the first zoom works unchanged for data with any end described
by a recipe.
-/

section

open Set Filter Metric Constraint
open scoped Matrix.Norms.Elementwise ContDiff Topology

sb_fix_matrix

namespace Build

local notation "M" => Mat 3 3

variable {d : Data} {v : Pair} {k j : ℕ} {a b m R : ℝ}

def Solved (v : Pair) := L v + N 0 v = 0

lemma Solved.dilate (h : Solved v) (a : ℝ) : Solved (dilatePair a v) := by
  unfold Solved at *
  funext x
  have hn := N_dilate 0 a v x
  rw [mul_zero] at hn
  rw [Pi.add_apply, L_dilate, hn, ← smul_add, ← Pi.add_apply, h,
    Pi.zero_apply, smul_zero]
  rfl

lemma valid (hd : d.SmoothVac) : Valid d :=
  ⟨fun x => ⟨(hd.vac x).pos.isHermitian, (hd.vac x).symm⟩, fun x => (hd.vac x).pos⟩

lemma solved_iff [Change.API] (hc : ContDiff ℝ ∞ d) (hv : Valid d) :
    Solved (encode d) ↔ d.SmoothVac := by
  have h : Res 0 d = L (encode d) + N 0 (encode d) := funext fun x =>
    Change.API.identity_at 0 (.of_forall fun y => ⟨hv.2 y, (hv.1 y).2⟩)
      ((hc.of_le (by decide)).contDiffAt)
  rw [Solved, ← h, funext_iff]
  simp only [Pi.zero_apply, res_zero 0 hv, mul_zero]
  exact ⟨fun h => ⟨hc, fun x => ⟨⟨hv.2 x, (hv.1 x).2⟩, (h x).1, (h x).2⟩⟩,
    fun h x => ⟨(h.vac x).ham, (h.vac x).mom⟩⟩

lemma solved [Change.API] (hd : d.SmoothVac) : Solved (encode d) :=
  (solved_iff hd.cd (valid hd)).mpr hd

lemma cd [Change.API] (hd : d.SmoothVac) : ContDiff ℝ ∞ (encode d) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (Change.API.enc (hd.vac x).pos.det_pos).comp x hd.cd.contDiffAt

lemma static_dilate (hs : d.StaticEnd m R) (ha : 0 < a) :
    Data.StaticEnd (dilatePair a d) (m/a) (R/a) := by
  intro x hx
  have hr : rad (a • x) = a * rad x := by rw [rad_smul, abs_of_pos ha]
  rw [dilatePair, hs _ (hr.symm ▸ (div_le_iff₀' ha).mp hx)]
  simp only [Data.schwarzschild, smul_zero]
  rw [hr, div_div, mul_left_comm 2 a]

open AtInfinity

lemma compact [Change.API] (hd : d.SmoothVac) (hs : Tip d) :
    ∃ S : Set (M × M), IsCompact S ∧ (∀ z ∈ S, z.1.PosDef) ∧
      ∀ x, encode d x ∈ S := by
  have h := hs.encode.tendsto.isCompact_insert_range_of_cocompact (cd hd).continuous
  refine ⟨_, h, ?_, fun x => .inr (mem_range_self _)⟩
  rintro _ (rfl|⟨x, rfl⟩)
  · exact Matrix.PosDef.one
  · exact (Change.encode_valid (valid hd)).2 x

lemma bounded [Change.API] (hd : d.SmoothVac) (hs : Tip d) (k : ℕ) :
    ∃ b, CBall 0 k (encode d) b :=
  TrialApprox.bounded (cd hd) (Change.encode_valid (valid hd)).1 hs.encode k

def Approx (k : ℕ) (v : Pair) :=
  ∀ ε > 0, ∃ w : Pair, Valid w ∧ Solved w ∧ CBall 1 k (w - v) ε ∧ TBound embPair 0 w ∧ Eff w

lemma Approx.dilate (h : Approx k v) (ha : 1 ≤ a) (he : Eff a) :
    Approx k (dilatePair a v) := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (a * max 1 |a| ^ k)
  obtain ⟨w, hv, hs, hb, ht, hw⟩ := h δ hδ
  refine ⟨_, hv.dilate a, hs.dilate a, ?_, ?_, ?_⟩
  · have hx := (hb.scale a).lower (p := 1) (by rw [one_mul]; exact one_le_pow₀ ha)
    rw [show dilatePair a w - dilatePair a v = dilatePair a (w-v) by
      funext x
      exact Prod.ext rfl (smul_sub ..).symm]
    have hε' : |a| * (max 1 |a| ^ k * δ) ≤ ε := by
      rw [← mul_assoc]
      nth_rw 1 [abs_of_nonneg (zero_le_one.trans ha)]
      exact hδε.le
    exact (hx.fst.mono ((le_mul_of_one_le_left hx.nonneg
      (ha.trans (le_abs_self _))).trans hε')).prod ((hx.snd.smul a).mono hε')
  · have hu := ht.scale a
    rw [zero_mul] at hu
    exact hu.fst.prod (hu.snd.smul a)
  · unfold dilatePair
    effective

def rest (v : Pair) := fun x => (snd v x, (Change.jet v x).2)

lemma rest_ball (hv : CBall 0 (k+1) v b) (ha : 0 < a) (ha' : a ≤ 1) :
    CBall 0 k (rest (dilatePair a v)) (a*b) := by
  have h : CBall 0 k (rest v) b :=
    (hv.snd.shrink (Nat.le_succ k)).prod (CBall.pi fun i => hv.fst.pd i)
  have h' := (h.scale a).smul a
  rw [zero_mul, abs_of_pos ha, max_eq_left ha', one_pow, one_mul] at h'
  rw [show rest (dilatePair a v) = a • (fun x => rest v (a • x)) by
    funext x; rw [rest, jet_dilate]; rfl]
  exact h'

lemma approx [Change.API] [CorrectAPI] (hk : 1 ≤ k)
    (hd : d.SmoothVac) (hs : Tip d)
    (hl : ∀ c : ℝ, 0 < c → LinDense (encode (dilatePair c d))) :
    Approx k (encode d) := by
  obtain ⟨S, hS, hp, hr⟩ := compact hd hs
  obtain ⟨b, hb⟩ := bounded hd hs (k+1)
  have hB : 0 < b+1 := add_pos_of_nonneg_of_pos hb.nonneg zero_lt_one
  obtain ⟨δ, hδ, H⟩ := CorrectAPI.correct k hk (b+1) hB _ (hS.image continuous_fst)
    (by rintro _ ⟨z,hz,rfl⟩; exact hp z hz)
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (lt_min zero_lt_one (div_pos hδ hB))
  have ha₁ := (lt_min_iff.mp ha').1.le
  have ha₂ : (a : ℝ) * b ≤ δ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha.le).trans
      ((lt_div_iff₀ hB).mp (lt_min_iff.mp ha').2).le
  have htrial : Trial k (encode (dilatePair a d)) := by
    refine TrialApprox.trial ?_ (Change.encode_valid ((valid hd).dilate _)).1
      (hs.dilate ha).encode k
    rw [encode_dilate]
    exact ((cd hd).fst.prodMk ((cd hd).snd.const_smul _)).comp (contDiff_id.const_smul _)
  have hlin := hl a ha
  rw [encode_dilate] at hlin htrial
  have hfst := (hb.fst.shrink (Nat.le_succ k)).scale (a : ℝ)
  rw [zero_mul, abs_of_pos ha, max_eq_left ha₁, one_pow, one_mul] at hfst
  have happ : Approx k (dilatePair a (encode d)) :=
    H _ (fun x => ⟨_, hr ((a : ℝ) • x), rfl⟩)
      (hfst.mono (le_add_of_nonneg_right zero_le_one))
      ((rest_ball hb ha ha₁).mono ha₂) ((solved hd).dilate _) hlin TrialApprox.compactApprox htrial
  have he : Eff (a : ℝ)⁻¹ := by rw [← Rat.cast_inv]; effective
  have hu := happ.dilate ((one_le_inv₀ ha).mpr ha₁) he
  rwa [← dilate_mul, inv_mul_cancel₀ ha.ne', dilate_one] at hu

lemma raw [Change.API] [CorrectAPI] (hd : d.SmoothVac)
    (hs : Tip d)
    (h : Approx k (encode d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : Data, e.SmoothVac ∧ CBall 1 k (e - d) ε ∧
      TBound embPair 0 e ∧ ComputableData e := by
  obtain ⟨S, hS, hp, hr⟩ := compact hd hs
  obtain ⟨b, hb⟩ := bounded hd hs k
  have ho : IsOpen {z : M × M | 0 < z.1.det} :=
    isOpen_lt continuous_const continuous_fst.matrix_det
  obtain ⟨r, hr₀, hsub⟩ := hS.exists_cthickening_subset_open ho (fun z hz => (hp z hz).det_pos)
  obtain ⟨C, hC, H⟩ := comp_sub_estimate hS.cthickening ho hsub
    (fun _ hz => (Change.API.dec hz).contDiffWithinAt) k (r+b)
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hr₀ (div_pos hε hC))
  obtain ⟨w, hv, hs', hc, ht, hw⟩ := h δ hδ
  have hwr := (hc.lower zero_le_one).mono (lt_min_iff.mp hδ').1.le
  have hwS (x) : w x ∈ cthickening r S :=
    mem_cthickening_of_dist_le _ _ _ _ (hr x) (by rw [dist_eq_norm]; exact hwr.value₀ x)
  have ht' : TBound embPair 0 (decode w) := by
    obtain ⟨_, hdec⟩ := dec_ext
    exact ht.comp hS.cthickening hwS (fun z hz => hdec z (hsub hz))
  have he := eff_decode hw (fun x => (hv.2 x).det_pos)
  refine ⟨_, ?_, ?_, ht', he, CorrectAPI.eff_pds ht' he⟩
  · apply (solved_iff ht'.smooth (Change.decode_valid hv)).mp
    rwa [Change.encode_decode hv]
  · have hcw := hwr.add hb
    rw [sub_add_cancel] at hcw
    have hc' := H hwS (fun x => self_subset_cthickening _ (hr x)) hcw
      (hb.mono (le_add_of_nonneg_left hr₀.le)) hc
    rw [← Change.decode_encode (valid hd)]
    exact hc'.mono ((lt_div_iff₀' hC).mp (lt_min_iff.mp hδ').2).le

variable {u : Set (ℝ × V 3 × Data)}

lemma strong [Launch.StrongLift] (hu : StrongOpen j u) (hd : (m, 0, d) ∈ u) :
    ∃ ε > 0, ∀ e : Data, e.SmoothVac → CBall 1 j (e-d) ε → (m, 0, e) ∈ u := by
  obtain ⟨δ, hδ, H⟩ := Launch.StrongLift.of_decay hu hd
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_mul_lt hδ (Real.exp ((↑(j+3 : ℕ) : ℝ)^2))
  refine ⟨_, hε, fun e he hc => ?_⟩
  have aux {f : V 3 → M} (hf : CBall 1 j f ε) (i) (hi : i ≤ j) (x)
      (n : ℕ) (hn : n ≤ j+3) :
      (1+rad x)^n * ‖iteratedFDeriv ℝ i f x‖ ≤ δ := by
    refine le_trans ?_ hεδ.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf.bound _ hi x) (Real.exp_pos _).le)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (pow_le_pow_right₀ (le_add_of_nonneg_right (rad_nonneg x)) hn).trans ?_
    rw [add_comm]
    refine (pow_le_pow_left₀ (add_nonneg (rad_nonneg x) zero_le_one)
      (Real.add_one_le_exp _) _).trans ?_
    have hr : rSq x = rad x ^ 2 := by rw [rad_sq, rSq]; simp only [sq, dotProduct]
    rw [← Real.exp_nat_mul, wt, ← Real.exp_add, Real.exp_le_exp, one_mul, hr]
    generalize (↑(j+3 : ℕ) : ℝ) = p
    linarith [sq_nonneg (p - rad x), sq_nonneg p, sq_nonneg (rad x)]
  exact H e he (fun i hi x => aux hc.fst _ hi _ _ (by omega))
    (fun i hi x => aux hc.snd _ hi _ _ (by omega))

/-- Analytic approximation with a recipe end. On the exterior,
all-order control of the Gaussian decay relative to that same end. -/
public theorem with_tip [Change.API] [CorrectAPI] [Launch.StrongLift] {z : Data}
    (hu : StrongOpen j u) (hd : (m, 0, d) ∈ u)
    (hs : Tip z) (hz : ∀ x, R ≤ rad x → d x = z x)
    (hl : ∀ c : ℝ, 0 < c → LinDense (encode (dilatePair c d))) :
    ∃ e : Data, (m, 0, e) ∈ u ∧ AnalyticOnNhd ℝ e univ ∧ ComputableData e ∧
      ∃ R' ≥ R, ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : V 3), R' ≤ rad x →
        Real.exp (rad x ^ 2 / 2) * ‖iteratedFDeriv ℝ n (e - z) x‖ ≤
          C * (C * n)^n := by
  have ht : Tip d := hs.congr ((large_rad.eventually (eventually_ge_atTop R)).mono
    fun x hx => (hz x hx).symm)
  have hv := (hu.strong _ _ _ hd).toSmoothVac
  obtain ⟨ε, hε, h⟩ := strong hu hd
  obtain ⟨e, he, hc, han, hw⟩ := raw hv ht (approx (le_max_left 1 j) hv ht hl) hε
  exact ⟨e, h e he (hc.shrink (le_max_right ..)), fun x _ => han.analyticAt x, hw,
    TrialApprox.exterior hv.cd (valid hv).1 ht hz han hc⟩

lemma tip_schwarzschild (m : ℚ) : Tip (Data.schwarzschild m) := by
  refine ⟨fun p => ((1 + (m : ℝ) / 2 * p.1)^4 • 1, 0), ⟨?_, MR.zero⟩, by simp, ?_⟩
  · have c := (Recipe.rat m).div .two two_ne_zero
    exact MR.smul ((Recipe.one.add (c.mul .fst)).pow 4) MR.one
  · exact .of_forall fun x => by
      rw [Data.schwarzschild, ← div_div, div_eq_mul_inv _ (rad x)]
      rfl

lemma of_rational [Change.API] [CorrectAPI] [Launch.StrongLift] {m : ℚ}
    (hu : StrongOpen j u) (hd : ((m : ℝ), 0, d) ∈ u) (hs : d.StaticEnd m R)
    (hl : ∀ c : ℝ, 0 < c → LinDense (encode (dilatePair c d))) : AnalyticExamples u := by
  obtain ⟨e, he, ha, hc, R', hR, htail⟩ := with_tip hu hd (tip_schwarzschild m) hs hl
  have hm := (hu.strong _ _ _ hd).pos
  exact ⟨m, by exact_mod_cast hm, d, e, R', hd, he, fun x hx => hs x (hR.trans hx), ha, hc, htail⟩

end Build

public theorem analyticDatumAPIProof [Adj.API] [Change.API] [CorrectAPI] [Launch.StrongLift] :
    AnalyticDatumAPI where
  build {j u d m R} hu hd hs hw := by
    have hd' := hu.strong _ _ _ hd
    have hm := hd'.pos
    -- Vary the mass by zooming within the open set.
    have ht : Tendsto (fun x => m / x) (𝓝 m) (𝓝 1) := by
      rw [← div_self hm.ne']
      exact tendsto_const_nhds.div tendsto_id hm.ne'
    have h : ∀ᶠ x in 𝓝 m, 0 < m/x ∧ (m/(m/x), 0, dilatePair (m/x) d) ∈ u :=
      ht.eventually ((eventually_gt_nhds zero_lt_one).and (Launch.StrongLift.zoom_open hs hu hd))
    obtain ⟨_, ⟨q, rfl⟩, ha, hq⟩ :=
      ((mem_closure_iff_frequently.mp (Rat.denseRange_cast m)).and_eventually h).exists
    have hs' := Build.static_dilate hs ha
    rw [div_div_cancel₀ hm.ne'] at hq hs'
    apply Build.of_rational hu hq hs'
    intro c hc
    rw [← dilate_mul]
    exact dense_of d hd'.toSmoothVac hw _ (mul_pos hc ha)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ana.analyticDatumAPIProof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

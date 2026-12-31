module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonGrowth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Higher growth and generator labels

Internal to `Horizon.Attractor`. We finish the bunched attraction estimates
and construct the asymptotic label as in V B3.

* `dn_principal1`, `dn_principal2`: Faà di Bruno estimates treating one
  or both leading terms. To identify the leading terms without counting
  partitions, substitute affine functions and use functoriality of jets
  under affine pre- or post-composition.
* `cocycle_high`: first derivative growth at rate μ > 0 implies growth
  of higher derivatives at rate jμ indexed by order j. For j ≥ 2 apply
  the composition estimate over the last step, contracting the leading
  term relative to the target growth. Applied in `hf_high` and `df_high`;
  for `dflow` the cocycle trick `augmented` gives all time derivatives.
* `pass` (at order 2): C² limit by interpolation of increments, with room in the rates.
* `relative_reg`: label construction; apply that criterion in the interior,
  using displacement decay to bound angle increments (`angle_error`, `pull_drift`);
  extend through tube boundary by following a positive length of ray.
* `lab`: label in coordinates of observation cut; hence periodic.
* `retract_shadow`: the second retraction to use in the general decay
  argument of `Growth` (this one projects by label). Now we can include
  fast vectors, so derive joint estimates on shadowing error and the
  derivative on the fast kernel.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Ray Set Filter Topology
open Real (exp)

/-! ## Faà di Bruno bounds -/

abbrev dn {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (f : E → F) (x : E) :=
  iteratedFDeriv ℝ n f x

section Jets

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {n : ℕ} {x : E} {B R : ℝ}

lemma dn_pre (L : E →L[ℝ] F) (rg : CAt n g (L x)) :
    dn n (g ∘ L) x = (dn n g (L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨s, hs, os, xs⟩ := mem_nhds_iff.mp rg.ev_nat
  have u := os.preimage L.continuous
  have cs : ContDiffOn ℝ n g s := fun y hy => (show CAt n g y from hs hy).contDiffWithinAt
  have xu : x ∈ L ⁻¹' s := xs
  simpa only [iteratedFDerivWithin_of_isOpen n u xu, iteratedFDerivWithin_of_isOpen n os xs]
    using L.iteratedFDerivWithin_comp_right cs os.uniqueDiffOn u.uniqueDiffOn xs le_rfl

lemma dn_aff (L : E →L[ℝ] F) (c : F) (rg : CAt n g (L x + c)) :
    dn n (fun y => g (L y + c)) x =
      (dn n g (L x + c)).compContinuousLinearMap (fun _ => L) := by
  have rt : CAt n (fun y => g (y + c)) (L x) :=
    rg.comp (f := fun y => y + c) _ (contDiffAt_id.add contDiffAt_const)
  simpa only [Function.comp_def, dn, iteratedFDeriv_comp_add_right] using dn_pre L rt

lemma dn_post (L : F →L[ℝ] G) (rf : CAt n f x) :
    dn n (L ∘ f) x = L.compContinuousMultilinearMap (dn n f x) :=
  L.iteratedFDeriv_comp_left rf le_rfl

lemma dn_one {f' : E → F} (h : fderiv ℝ f x = fderiv ℝ f' x) :
    dn 1 f x = dn 1 f' x := by
  ext1; simp only [dn, iteratedFDeriv_one_apply, h]

lemma dn_vanish (L : E →L[ℝ] F) (hf : ∀ y, HasFDerivAt f L y) (hn : 1 < n) :
    dn n f x = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have e : fderiv ℝ f = (fun _ => L) := funext fun y => (hf y).fderiv
    apply norm_eq_zero.mp
    simp only [dn, ← norm_iteratedFDeriv_fderiv, e,
      iteratedFDeriv_const_of_ne (by omega : n ≠ 0), Pi.zero_apply, norm_zero]

lemma size_sum (p : OrderedFinpartition n) : ∑ i, p.partSize i = n := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr p.equivSigma

lemma size_gap (p : OrderedFinpartition n) (i : Fin p.length) :
    p.partSize i + p.length ≤ n + 1 := by
  have q : p.partSize i - 1 ≤ ∑ i, (p.partSize i - 1) :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (p.partSize i - 1)) (Finset.mem_univ i)
  rw [Finset.sum_tsub_distrib _ (fun i _ => p.partSize_pos i), size_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at q
  have := p.length_le
  omega

def piece (g : F → G) (f : E → F) (x : E) (p : OrderedFinpartition n) :=
  p.compAlongOrderedFinpartition (dn p.length g (f x)) (fun i => dn (p.partSize i) f x)

lemma dn_sum (rg : CAt n g (f x)) (rf : CAt n f x) :
    dn n (g ∘ f) x = ∑ p, piece g f x p :=
  iteratedFDeriv_comp rg rf le_rfl

/-- Inner principal term (length one). Take `g` itself linear with same derivative. -/
lemma dn_inside (rf : CAt n f x) (hn : 0 < n) :
    (fderiv ℝ g (f x)).compContinuousMultilinearMap (dn n f x) =
      ∑ p : OrderedFinpartition n, if p.length = 1 then piece g f x p else 0 := by
  let L := fderiv ℝ g (f x)
  rw [← dn_post L rf, dn_sum L.contDiff.contDiffAt rf]
  apply Finset.sum_congr rfl
  intro p _
  split
  next h =>
    have e : dn p.length L (f x) = dn p.length g (f x) := by
      rw [h]
      apply dn_one L.hasFDerivAt.fderiv
    unfold piece
    rw [e]
  next h =>
    have e : dn p.length L (f x) = 0 :=
      dn_vanish L (fun _ => L.hasFDerivAt) (by have := p.length_pos hn; omega)
    apply norm_le_zero_iff.mp
    refine (p.norm_compAlongOrderedFinpartition_le _ _).trans ?_
    rw [e, norm_zero, zero_mul]

/-- Outer principal term (all singletons). Take `f` affine instead. -/
lemma dn_outside (rg : CAt n g (f x)) :
    (dn n g (f x)).compContinuousLinearMap (fun _ => fderiv ℝ f x) =
      ∑ p : OrderedFinpartition n, if p.length = n then piece g f x p else 0 := by
  let L := fderiv ℝ f x
  let c := f x - L x
  let a y := L y + c
  have ax : a x = f x := add_sub_cancel _ _
  have da (y) : HasFDerivAt a L y := L.hasFDerivAt.add_const c
  have rg' : CAt n g (a x) := ax.symm ▸ rg
  have de := dn_aff L c rg'
  rw [show L x + c = _ from ax] at de
  rw [← de]
  change dn n (g ∘ a) x = _
  have ra : CAt n a x := L.contDiff.contDiffAt.add contDiffAt_const
  rw [dn_sum rg' ra]
  apply Finset.sum_congr rfl
  intro p _
  split
  next h =>
    have e (i) : dn (p.partSize i) a x = dn (p.partSize i) f x := by
      rw [show p.partSize i = 1 by have := size_gap p i; have := p.partSize_pos i; omega]
      exact dn_one (da x).fderiv
    simp only [piece, ax, e]
  next h =>
    apply norm_le_zero_iff.mp
    apply (p.norm_compAlongOrderedFinpartition_le _ _).trans
    obtain ⟨i, hi⟩ : ∃ i, 1 < p.partSize i := by
      by_contra! nh
      have e i : p.partSize i = 1 := le_antisymm (nh i) (p.partSize_pos i)
      apply h
      simpa only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        using size_sum p
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [dn_vanish L da hi, norm_zero]), mul_zero]

variable {A : ℝ}

/-- A common bound for partition sums. -/
def faa (n : ℕ) (A B : ℝ) := Fintype.card (OrderedFinpartition n) * (A * B^n)

lemma faa_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ faa n A B := by unfold faa; positivity

lemma sum_bound (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (u : OrderedFinpartition n → E [×n]→L[ℝ] G)
    (h : ∀ p, u p = 0 ∨ (u p = piece g f x p ∧ ‖dn p.length g (f x)‖ ≤ A ∧
      ∀ i, ‖dn (p.partSize i) f x‖ ≤ B * R ^ p.partSize i)) :
    ‖∑ p, u p‖ ≤ faa n A B * R^n := by
  unfold faa
  rw [mul_assoc, mul_assoc, ← Finset.card_univ]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro p _
  rcases h p with he | ⟨he, hg, hf⟩
  · rw [he, norm_zero]; positivity
  rw [he]
  apply (p.norm_compAlongOrderedFinpartition_le _ _).trans
  refine mul_le_mul hg ?_ (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hA
  apply (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hf i)).trans
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, size_sum, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB p.length_le) (pow_nonneg hR _)

/-- Inner derivative order `i` allowed to cost `R^i` in all three estimates. -/
lemma dn_bound (hn : 0 < n) (rg : CAt n g (f x)) (rf : CAt n f x)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hg : ∀ i ∈ Icc 1 n, ‖dn i g (f x)‖ ≤ A)
    (hf : ∀ i ∈ Icc 1 n, ‖dn i f x‖ ≤ B * R^i) :
    ‖dn n (g ∘ f) x‖ ≤ faa n A B * R^n := by
  rw [dn_sum rg rf]
  exact sum_bound hR hA hB _ fun p => Or.inr
    ⟨rfl, hg _ ⟨p.length_pos hn, p.length_le⟩, fun i =>
      hf _ ⟨p.partSize_pos i, p.partSize_le i⟩⟩

lemma dn_bound_double {m : ℕ}
    (hn : 0 < n) (hm : n+n ≤ m) (rg : CAt n g (f x)) (rf : CAt n f x)
    (hR : 1 ≤ R) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hg : ∀ i ∈ Icc 1 n, ‖dn i g (f x)‖ ≤ A * R^i)
    (hf : ∀ i ∈ Icc 1 n, ‖dn i f x‖ ≤ B * R^i) :
    ‖dn n (g ∘ f) x‖ ≤ faa n A B * R^m := by
  have r := zero_le_one.trans hR
  refine (dn_bound hn rg rf r (mul_nonneg hA (pow_nonneg r n)) hB (fun i hi =>
    (hg i hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hi.2) hA)) hf).trans ?_
  rw [show faa n (A*R^n) B = faa n A B * R^n by unfold faa; ac_rfl, mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hm) (faa_nonneg hA (zero_le_one.trans hB))

/-- Remainder bound independent of top inner derivative. -/
lemma dn_principal1 (hn : 1 < n) (rg : CAt n g (f x)) (rf : CAt n f x)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hg : ∀ i ∈ Icc 1 n, ‖dn i g (f x)‖ ≤ A)
    (hf : ∀ i ∈ Ico 1 n, ‖dn i f x‖ ≤ B * R^i) :
    ‖dn n (g ∘ f) x - (fderiv ℝ g (f x)).compContinuousMultilinearMap (dn n f x)‖ ≤
        faa n A B * R^n := by
  have hn' : 0 < n := by omega
  rw [dn_sum rg rf, dn_inside rf hn', ← Finset.sum_sub_distrib]
  apply sum_bound (f := f) (g := g) (x := x) hR hA hB
  intro p
  split
  · exact .inl (sub_self _)
  right
  refine ⟨sub_zero _, hg _ ⟨p.length_pos hn', p.length_le⟩, ?_⟩
  have := p.length_pos hn'
  exact fun i => hf _ ⟨p.partSize_pos i, by have := size_gap p i; omega⟩

/-- Remainder bound independent of both top derivatives. -/
lemma dn_principal2 (hn : 1 < n) (rg : CAt n g (f x)) (rf : CAt n f x)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hg : ∀ i ∈ Ico 1 n, ‖dn i g (f x)‖ ≤ A)
    (hf : ∀ i ∈ Ico 1 n, ‖dn i f x‖ ≤ B * R^i) :
    ‖dn n (g ∘ f) x - (fderiv ℝ g (f x)).compContinuousMultilinearMap (dn n f x) -
        (dn n g (f x)).compContinuousLinearMap (fun _ => fderiv ℝ f x)‖ ≤
        faa n A B * R^n := by
  have hn' : 0 < n := by omega
  rw [dn_sum rg rf, dn_inside rf hn', ← Finset.sum_sub_distrib, dn_outside rg,
    ← Finset.sum_sub_distrib]
  apply sum_bound (f := f) (g := g) (x := x) hR hA hB
  intro p
  have := p.length_pos hn'
  have := p.length_le
  split
  · left; rw [ite_eq_right (by omega), sub_zero, sub_self]
  split
  · left; rw [sub_zero, sub_self]
  right
  exact ⟨by rw [sub_zero, sub_zero], hg _ ⟨p.length_pos hn', by omega⟩,
    fun i => hf _ ⟨p.partSize_pos i, by have := size_gap p i; omega⟩⟩

end Jets

/-! ## Higher growth for a germ cocycle -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Side} {μ : ℝ}

/-- Base for the exponential bounds. -/
def weight (μ : ℝ) (s : Side) (a b : ℝ) := exp (μ * dur s a b)

lemma one_weight {a b : ℝ} (hm : 0 < μ) (hab : 0 ≤ dur s a b) :
    1 ≤ weight μ s a b := Real.one_le_exp (by positivity)

lemma weight_add (a c b : ℝ) :
    weight μ s a b = weight μ s a c * weight μ s c b := by
  simp only [weight, ← Real.exp_add, ← mul_add, dur_add]

lemma strong_steps {X : Type} (t : X → ℝ) {P : X → Prop}
    (step : ∀ x, (∀ y, 0 ≤ t y → t y ≤ t x - 1 → P y) → P x) (x : X) : P x := by
  refine (measure fun y => ⌈t y⌉₊).wf.induction x fun z ih =>
    step z fun y hy h => ih y ?_
  change ⌈t y⌉₊ + 1 ≤ ⌈t z⌉₊
  rw [← Nat.ceil_add_one hy]
  exact Nat.ceil_mono (le_sub_iff_add_le.mp h)

lemma order_gain {X Y K P C : ℝ} (hn : 2 ≤ n) (hx : 1 ≤ X) (hy : 1 ≤ Y) (hk : 0 ≤ K)
    (hp : P ≤ K) (h : 1 + C ≤ Y) :
    P * X^n + C * Y * (K * X^n) ≤ K * (X^n * Y^n) := by
  have s : 1 + C * Y ≤ Y^n := by
    refine le_trans ?_ (pow_le_pow_right₀ hy hn)
    rw [sq]
    refine (add_le_add hy le_rfl).trans ?_
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right h (zero_le_one.trans hy)
  have xp := pow_nonneg (zero_le_one.trans hx) n
  refine (add_le_add (mul_le_mul_of_nonneg_right hp xp) le_rfl).trans ?_
  rw [← one_add_mul, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left s (mul_nonneg hk xp)

/-- Order-j growth from first-order growth for a smooth germ cocycle.
No assumption that equal-time action is the identity. Assumes derivative bounds on
bounded time intervals. -/
lemma cocycle_high (F : ℝ → ℝ → E → E) (D : Set E) (hm : 0 < μ)
    (reg : ∀ a b, 0 ≤ dur s a b → ∀ x ∈ D, CAt n (F a b) x)
    (split : ∀ a c b, 0 ≤ dur s a c → 0 ≤ dur s c b → ∀ x ∈ D,
      F a c x ∈ D ∧ F a b =ᶠ[𝓝 x] F c b ∘ F a c)
    (short : ∀ t, ∃ A > (0 : ℝ), ∀ a b, 0 ≤ dur s a b → dur s a b ≤ t →
      ∀ x ∈ D, ∀ j ∈ Icc 1 n, ‖dn j (F a b) x‖ ≤ A)
    (low : ∃ C > (0 : ℝ), ∀ a b, 0 ≤ dur s a b → ∀ x ∈ D,
      ‖fderiv ℝ (F a b) x‖ ≤ C * weight μ s a b) :
    ∃ B ≥ (1 : ℝ), ∀ a b, 0 ≤ dur s a b → ∀ x ∈ D, ∀ j ∈ Icc 1 n,
      ‖dn j (F a b) x‖ ≤ B * weight μ s a b ^ j := by
  obtain ⟨C, hC, low⟩ := low
  suffices ∀ m ≤ n, ∃ B ≥ (1 : ℝ), ∀ a b, 0 ≤ dur s a b → ∀ x ∈ D, ∀ j ∈ Icc 1 m,
    ‖dn j (F a b) x‖ ≤ B * weight μ s a b ^ j from this n le_rfl
  intro m
  induction m with
  | zero =>
    exact fun _ => ⟨1, le_rfl, fun _ _ _ _ _ _ ⟨_, _⟩ => by omega⟩
  | succ m ih =>
    intro hmn
    obtain ⟨B, hB, old⟩ := ih (by omega)
    -- Choose a step long enough that its growth base Y exceeds 1+C.
    -- Then above order one, Y^j beats the first derivative bound C*Y by ≥1.
    obtain ⟨t, ht, ht'⟩ := pick_time hm (1+C)
    rw [zero_mul, Real.exp_zero, mul_one] at ht'
    obtain ⟨A, hA, short⟩ := short t
    let P := faa (m+1) A B
    obtain ⟨K, kb, kc, ka, kp⟩ : ∃ K, B ≤ K ∧ C ≤ K ∧ A ≤ K ∧ P ≤ K :=
      ⟨max (max B C) (max A P), by simp⟩
    have hK := hB.trans kb
    refine ⟨K, hK, ?_⟩
    intro a
    refine strong_steps (dur s a) ?_
    intro b step hab x hx j hj
    have rw1 := one_weight hm hab
    rcases lt_or_eq_of_le hj.2 with jlt | rfl
    · exact (old a b hab x hx j ⟨hj.1, by omega⟩).trans
        (mul_le_mul_of_nonneg_right kb (by positivity))
    by_cases m0 : m = 0
    · rw [m0, zero_add, pow_one, dn, norm_iteratedFDeriv_one]
      exact (low a b hab x hx).trans
        (mul_le_mul_of_nonneg_right kc (by positivity))
    rcases le_total (dur s a b) t with r | r
    · exact (short a b hab r x hx _ ⟨hj.1, hmn⟩).trans
        (ka.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ rw1)))
    -- Use the composition through cut c. X, Y are the growth bases before, after c.
    let c := bwd s b t
    have cb : dur s c b = t := dur_bwd s b t
    have hcb : 0 ≤ dur s c b := (zero_le_one.trans ht).trans cb.ge
    have hac : 0 ≤ dur s a c := by linarith only [r, cb, dur_add s a c b]
    obtain ⟨hy, eq⟩ := split a c b hac hcb x hx
    let X := weight μ s a c
    let Y := weight μ s c b
    have hX : 1 ≤ X := one_weight hm hac
    have hY : 1 ≤ Y := one_weight hm hcb
    have reg_m : (↑(m+1 : ℕ) : ℕ∞) ≤ n := by exact_mod_cast hmn
    rw [weight_add a c b, mul_pow, dn, (eq.iteratedFDeriv ℝ _).self_of_nhds]
    -- Compose. Chain-rule error costs P*X^j by the lower-order bounds;
    -- principal term costs C * Y * (K * X^j) by duration induction.
    have err := dn_principal1 (by omega)
      ((reg c b hcb _ hy).lower reg_m) ((reg a c hac x hx).lower reg_m)
      (by positivity : 0 ≤ X) hA.le hB
      (fun i hi => short c b hcb cb.le _ hy i ⟨hi.1, hi.2.trans hmn⟩)
      (fun i hi => old a c hac x hx i ⟨hi.1, Nat.lt_succ_iff.mp hi.2⟩)
    have tail := step c hac (by linarith only [ht, cb, dur_add s a c b]) hac x hx _ hj
    apply (norm_le_norm_sub_add _ _).trans
    apply (add_le_add err ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul (low c b hcb _ hy) tail (norm_nonneg _) (by change 0 ≤ C * Y; positivity)))).trans
    change P * X^(m+1) + C * Y * (K * X^(m+1)) ≤ K * (X^(m+1) * Y^(m+1))
    exact order_gain (by omega) hX hY (by positivity) kp (by unfold Y weight; rw [cb]; exact ht'.le)

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type} [Axes E ι] [Fintype ι] {f : ℋ (E → F)} {x : ℋ E} {f₀ : E → F} {x₀ : E}

lemma cv_dnorm (h : CvJet n f x f₀ x₀) :
    Cv ‖dn n f x‖ ‖dn n f₀ x₀‖ := by
  induction n generalizing F with
  | zero => simpa [dn] using h.val.norm
  | succ n ih =>
    simpa only [dn, norm_iteratedFDeriv_fderiv] using ih (h.fderivJet (by simp))

lemma big_dnorm (h : CvJet n f x f₀ x₀) {j : ℋ ℕ} (hj : Ev (j ∈ Icc 1 n)) :
    Ev (‖dn j f x‖ ≤ big) := by
  obtain ⟨i, hi, cv⟩ := exists_cv_mem isCompact_Icc hj
  have eq : Ev (j = i) := cv.eventually (isOpen_discrete _ |>.mem_nhds (mem_singleton i))
  evt [eq, big_bound (cv_dnorm (h.lower (by exact_mod_cast hi.2 : (i : ℕ∞) ≤ n)))] with eq h
  rw [eq]
  exact h

end

/-! ### Generator flow -/

variable {k : ℕ} {g : GField} {h : Horizon}

lemma hf_reg (ha : IsAttractor k s g h) (a b : ℝ) {θ : X 3} (hn : θ ≠ 0) :
    CAt 3 (horFlow s g h a b) θ :=
  (ha.horizon.reg_flow_high ha.good (by decide) (by decide : (3 : ℕ∞) + 1 ≤ 10)
    a b hn).right.right

/-- Higher generator derivatives, in either time direction. -/
lemma hf_high (ha : IsAttractor k s g h) (hw : HorGrowth s g h μ) (hm : 0 < μ) (e : Side) :
    ∃ B ≥ (1 : ℝ), ∀ a b, 0 ≤ dur e a b → ∀ θ ∈ shell 3, ∀ j ∈ Icc 1 3,
      ‖dn j (horFlow s g h a b) θ‖ ≤ B * weight μ e a b ^ j := by
  apply cocycle_high _ _ hm
  · exact fun a b _ _ ht => hf_reg ha a b (ne_zero_of_mem_shell ht)
  · intro a c b _ _ θ ht
    have hn := ne_zero_of_mem_shell ht
    refine ⟨ha.hbase.hor.flow_mem ha.hbase.good a c hn, ?_⟩
    exact (eventually_ne_nhds hn).mono fun _ hy =>
      (ha.hbase.hor.flow_trans ha.hbase.good a c b hy).symm
  · intro t
    apply big_test
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro a b hab ht θ hθ j hj
    obtain ⟨B, a₀, H, ca⟩ := ha.hbase.anchor a
    obtain ⟨t₀, _, ct⟩ := exists_cv_mem isCompact_Icc (Ev.and hab ht)
    obtain ⟨θ₀, hθ₀, cθ⟩ := exists_cv_mem (isCompact_shell 3) hθ
    have hn := ne_zero_of_mem_shell hθ₀
    have cb := cv_later ca ct
    have cv := CvJet.fixed (ha.horizon.reg_flow_high ha.good (j := 3)
      (by decide) (by decide) _ _ hn) (ca.prodMk_nhds (cb.prodMk_nhds cθ))
    refine big_dnorm (cv.right.right.congr ?_ .rfl) hj
    evt [H.pg, H.ph] with pg ph
    refine .of_forall fun y => ?_
    simpa only [sub_add_cancel] using congrFun (ph.hor_flow pg s (a-B) (b-B)) y
  · obtain ⟨C, c, r⟩ := rate_bound hw
    refine ⟨C, c, fun a b hab θ ht => ?_⟩
    simpa only [abs_dur hab, weight] using r a b θ ht

/-! ### Direction flow -/

abbrev Params := ℝ × ℝ × Phase 3

/-- Propagate time parameters along with the direction variable, to
control the total jet (including initial and final time derivatives).
In a composition through the intermediate time c, we shift the intermediate
cut by the same increment as the final one. Thus the two time parameters
output by the first map are both this increment. -/
def augmented (g : GField) (a b : ℝ) (p : Params) : Params :=
  (p.2.1, p.2.1, dflow g (p.1 + a) (p.2.1 + b) p.2.2)

def band (α : ℝ) : Set (Phase 3) := ball 1 ×ˢ {p | len p ∈ Icc α α⁻¹}
def seedSet (α : ℝ) : Set Params := (fun z => (0, 0, z)) '' band α

lemma dn_prod {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F × G} {x : E} (rf : CAt n f x) :
    ‖dn n f x‖ = max ‖dn n (fun y => (f y).1) x‖ ‖dn n (fun y => (f y).2) x‖ := by
  have e := iteratedFDeriv_prodMk rf.fst rf.snd (i := n) le_rfl
  exact (congrArg norm e).trans (ContinuousMultilinearMap.opNorm_prod ..)

def dfAll (g : GField) (p : Params) := dflow g p.1 p.2.1 p.2.2

variable {a b : ℝ} {z : Phase 3} {α : ℝ}

lemma dfReg {l : ℕ∞} (hs : Segment g a b z (tube 1)) (hg : GoodSide (l+1) s g) :
    CAt l (dfAll g) (a, b, z) :=
  hs.flows.dreg_of fun u hu => (hg.good _ (hs.stays u hu)).smooth

lemma aug_reg {l : ℕ∞} (hs : Segment g a b z (tube 1)) (hg : GoodSide (l+1) s g) :
    CAt l (augmented g a b) (0, 0, z) := by
  refine contDiffAt_snd.fst.prodMk (contDiffAt_snd.fst.prodMk ?_)
  let f : Params → Params := fun p => (p.1+a, p.2.1+b, p.2.2)
  have h : CAt l (dfAll g) (f (0, 0, z)) := by simpa [f] using dfReg hs hg
  exact h.comp _ ((contDiffAt_fst.add contDiffAt_const).prodMk
    ((contDiffAt_snd.fst.add contDiffAt_const).prodMk contDiffAt_snd.snd))

lemma aug_norm (reg : CAt n (augmented g a b) (0, 0, z)) (hn : 1 ≤ n) {D : ℝ} (hd : 1 ≤ D) :
    ‖dn n (augmented g a b) (0, 0, z)‖ ≤ D ↔ ‖dn n (dfAll g) (a, b, z)‖ ≤ D := by
  let L : Params →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have low : ‖dn n L (0, 0, z)‖ ≤ D := by
    apply le_trans _ hd
    rcases lt_or_eq_of_le hn with h | rfl
    · rw [dn_vanish L (fun _ => L.hasFDerivAt) h, norm_zero]; positivity
    · rw [dn, norm_iteratedFDeriv_one, L.hasFDerivAt.fderiv]
      apply L.opNorm_le_bound zero_le_one
      intro p; rw [one_mul]
      exact (norm_fst_le p.2).trans (norm_snd_le p)
  rw [dn_prod reg, dn_prod reg.snd, max_le_iff, max_le_iff]
  refine (and_iff_right low).trans ((and_iff_right low).trans ?_)
  have e : (fun p => (augmented g a b p).2.2) = (fun p => dfAll g (p + (a, b, 0))) := by
    ext1
    simp [augmented, dfAll]
  rw [e, dn, iteratedFDeriv_comp_add_right]
  simp [dn]

lemma band_compact : IsCompact (band α) :=
  (ball_compact _).prod ((ball_compact α⁻¹).of_isClosed_subset
    (isClosed_Icc.preimage continuous_len) (fun _ h => h.2))

lemma band_ne (hα : 0 < α) (hz : z ∈ band α) : z.2 ≠ 0 :=
  len_pos.mp (lt_of_lt_of_le hα hz.2.1)

lemma flows_ev (hs : Segment g a b z (tube 1)) :
    ∀ᶠ p : Params in 𝓝 (0, 0, z), Flows g 0 (p.1 + a) (p.2.1 + b) p.2.2 := by
  have h : Tendsto (fun p : Params => (p.1+a, p.2.1+b, p.2.2)) (𝓝 (0, 0, z)) (𝓝 (a, b, z)) := by
    simpa only [zero_add] using (show Continuous (fun p : Params => (p.1+a, p.2.1+b, p.2.2))
      from by fun_prop).tendsto (0, 0, z)
  exact h.eventually hs.flows.eventually

/-- Higher direction derivatives forward (including both time derivatives). -/
lemma df_high (ha : IsAttractor k s g h) (hw : HorGrowth s g h μ) (hm : 0 < μ)
    (hα : 0 < α) (hg : GoodSide (n+1) s g) :
    ∃ B ≥ (1 : ℝ), ∀ a b, 0 ≤ dur s a b → ∀ z ∈ band α, ∀ j ∈ Icc 1 n,
      ‖dn j (dfAll g) (a, b, z)‖ ≤ B * weight μ s a b ^ j := by
  have H := ha.hbase
  have seg {a b z} (hab : 0 ≤ dur s a b) (hz : z ∈ band α) :=
    H.good.segment le_rfl (band_ne hα hz) hz.1 hab
  have reg {a b z} (hab : 0 ≤ dur s a b) (hz : z ∈ band α) {j} (hj : j ≤ n) :
      CAt j (augmented g a b) (0, 0, z) :=
    (aug_reg (seg hab hz) hg).lower (by exact_mod_cast hj)
  refine (cocycle_high (n := n) (s := s) (augmented g) (seedSet α) hm ?_ ?_ ?_ ?_).imp ?_
  · rintro a b hab _ ⟨z, hz, rfl⟩
    exact reg hab hz le_rfl
  · -- Cocycle law
    rintro a c b hac hcb _ ⟨z, hz, rfl⟩
    have hs := seg hac hz
    refine ⟨?_, ?_⟩
    · have hα' : α ≤ 1 := by
        by_contra! hi
        exact (lt_trans (inv_lt_one_of_one_lt₀ hi) hi).not_ge (hz.2.1.trans hz.2.2)
      have hm : dflow g a c z ∈ band α :=
        ⟨hs.mem, show freq (dflow g a c z) ∈ Icc α α⁻¹ by
          rw [hs.flows.freq_dflow]; exact ⟨hα', (one_le_inv₀ hα).mpr hα'⟩⟩
      exact ⟨_, hm, by simp [augmented]⟩
    · have ht := seg ((add_nonneg hac hcb).trans (dur_add s a c b).le) hz
      filter_upwards [flows_ev hs, flows_ev ht] with p u v
      exact Prod.ext rfl (Prod.ext rfl (u.dflow_change v).symm)
  · -- Short steps by compactness
    intro t
    obtain ⟨A, _, r⟩ : ∃ A > (0 : ℝ), ∀ a b, 0 ≤ dur s a b → dur s a b ≤ t →
        ∀ z ∈ band α, ∀ j ∈ Icc 1 n, ‖dn j (dfAll g) (a, b, z)‖ ≤ A := by
      apply big_test
      simp only [Ev.forall_iff, Ev.imp_iff]
      intro a b hab ht z hz j hj
      obtain ⟨B, a₀, S, ca⟩ := H.anchor a
      obtain ⟨t₀, _, ct⟩ := exists_cv_mem isCompact_Icc (Ev.and hab ht)
      obtain ⟨z₀, hz₀, cz⟩ := exists_cv_mem band_compact hz
      exact big_dnorm (MetCmp.segment (S.met_high hg) (Ev.const_iff.mpr H.good) H.good ca
        (cv_later ca ct) cz (band_ne hα hz₀) (by evt [hab, hz]; exact seg hab hz)).2.2.1 hj
    refine ⟨max 1 A, by positivity, ?_⟩
    rintro a b hab ht _ ⟨z, hz, rfl⟩ j hj
    exact (aug_norm (reg hab hz hj.2) hj.1 (le_max_left ..)).mpr
      ((r a b hab ht z hz j hj).trans (le_max_right ..))
  · -- First derivative
    obtain ⟨C, _, low⟩ := first_growth ha hw hm hα
    refine ⟨max 1 C, by positivity, ?_⟩
    rintro a b hab _ ⟨z, hz, rfl⟩
    have hs := seg hab hz
    have w := one_weight hm hab
    rw [← norm_iteratedFDeriv_one]
    apply (aug_norm (aug_reg hs H.good) le_rfl
      (one_le_mul_of_one_le_of_one_le (le_max_left ..) w)).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
    rw [dn, norm_iteratedFDeriv_one]
    have h := low a b z hz.2.1 hs
    rw [abs_dur hab, loss, ite_eq_left hab, mul_one] at h
    exact le_trans ((le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (le_add_of_nonneg_right (norm_nonneg _))) h
  · -- Return to original variables
    rintro B ⟨hB, r⟩
    refine ⟨hB, fun a b hab z hz j hj => ?_⟩
    exact (aug_norm (reg hab hz hj.2) hj.1 (one_le_mul_of_one_le_of_one_le hB
      (one_le_pow₀ (one_weight hm hab)))).mp (r a b hab _ ⟨z, hz, rfl⟩ j hj)

/-! ## A criterion for C² convergence -/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E → F} {S T : Set E} {p q m : ℝ}

/-- Rate p on short-step differences. -/
def Drift (f : ℝ → E → F) (S : Set E) (p : ℝ) :=
  ∃ C > (0 : ℝ), ∀ᶠ t in atTop, ∀ u ∈ Icc t (t+1), ∀ x ∈ S, dist (f t x) (f u x) ≤ C * exp (p*t)

lemma exp_decay (hp : p < 0) : Tendsto (fun t => exp (p*t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hp)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Drift.subset (h : Drift f S p) (hs : T ⊆ S) : Drift f T p := by
  obtain ⟨C, hc, e⟩ := h
  exact ⟨C, hc, e.mono fun _ h u hu x hx => h u hu x (hs hx)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Drift.limit [CompleteSpace F] (h : Drift f S p) (hp : p < 0) :
    ∃ g, TendstoUniformlyOn f g atTop S := by
  obtain ⟨C, hc, e⟩ := h
  obtain ⟨t₀, h₀⟩ := eventually_atTop.mp e
  have den : 0 < 1 - exp p := sub_pos.mpr (Real.exp_lt_one_iff.mpr hp)
  let K := C / (1 - exp p)
  have ck : C + K * exp p = K := by
    rw [← eq_sub_iff_add_eq, ← mul_one_sub, div_mul_cancel₀ _ den.ne']
  have est (x) (hx : x ∈ S) (u : ℝ) :
      ∀ t, t₀ ≤ t → t ≤ u → dist (f t x) (f u x) ≤ K * exp (p*t) := by
    refine strong_steps (fun t => u-t) ?_
    intro t ih ht tu
    rcases le_total u (t+1) with r | r
    · have hK : C ≤ K :=
        (le_add_of_nonneg_right (by unfold K; positivity : 0 ≤ K * exp p)).trans ck.le
      exact (h₀ t ht u ⟨tu, r⟩ x hx).trans (mul_le_mul_of_nonneg_right hK (by positivity))
    · specialize ih (t+1) (sub_nonneg.mpr r) (sub_add_eq_sub_sub ..).le
        (ht.trans ((lt_add_one _).le)) r
      apply (dist_triangle _ _ _).trans
      apply (add_le_add (h₀ t ht _ ⟨(lt_add_one _).le, le_rfl⟩ x hx) ih).trans
      rw [mul_add, mul_one, Real.exp_add, mul_comm (exp (p*t)), ← mul_assoc, ← add_mul, ck]
  have small : Tendsto (fun t => K * exp (p*t)) atTop (𝓝 0) := by
    simpa using (exp_decay hp).const_mul K
  have cauchy : UniformCauchySeqOn f atTop S := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((eventually_ge_atTop t₀).and (small.eventually (gt_mem_nhds hε)))
    refine ⟨N, fun t ht u hu x hx => ?_⟩
    rcases le_total t u with e | e
    · exact (est x hx u t (hN _ ht).1 e).trans_lt (hN _ ht).2
    · rw [dist_comm]
      exact (est x hx t u (hN _ hu).1 e).trans_lt (hN _ hu).2
  exact ⟨fun x => limUnder atTop (fun t => f t x), cauchy.tendstoUniformlyOn_of_tendsto fun _ hx =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchy.cauchySeq hx))⟩

/-- Elementary interpolation bound, by linear approximation on a shell. -/
lemma blend {w : E → F} {x : E} {r A B D : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hD : 0 ≤ D) (hB : D*r ≤ B)
    (h : ∀ y ∈ Metric.ball x r, CAt 2 w y ∧ ‖w y‖ ≤ A*r ∧ ‖dn 2 w y‖ ≤ D) :
    ‖fderiv ℝ w x‖ ≤ B + 4*A := by
  have : 0 ≤ B := (by positivity : 0 ≤ D*r).trans hB
  have hx := Metric.mem_ball_self (x := x) hr
  apply ContinuousLinearMap.opNorm_le_of_shell hr (by positivity)
    (by norm_num : 1 < ‖(2 : ℝ)‖)
  intro v hv hvr
  have hy : x+v ∈ Metric.ball x r := by simpa [Metric.mem_ball, dist_eq_norm] using hvr
  have osc z (hz : z ∈ Metric.ball x r) : ‖fderiv ℝ w z - fderiv ℝ w x‖ ≤ B :=
    calc
      _ ≤ D * ‖z-x‖ := (convex_ball ..).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => ((h y hy).1.fderiv_c (by decide)).diff1)
        (fun y hy => by
          rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
          exact (h y hy).2.2)
        hx hz
      _ ≤ D*r := mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact le_of_lt hz) hD
      _ ≤ B := hB
  have err := (convex_ball ..).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (h y hy).1.diff (by decide)) osc hx hy
  rw [add_sub_cancel_left, norm_sub_rev] at err
  norm_num at hv
  apply (norm_le_norm_sub_add _ _).trans
  rw [add_mul]
  refine add_le_add err ((norm_sub_le ..).trans ?_)
  linear_combination (h _ hy).2.1 + (h _ hx).2.1 + (4*A)*hv

/-- The short-step estimates pass to derivatives at the midpoint rate,
by interpolation at scale `exp (-m*t)`. -/
lemma Drift.deriv {d : ℝ} (h : Drift f S (q - 2*m)) (hd : 0 < d)
    (hs : ∀ x ∈ T, Metric.ball x d ⊆ S)
    (hg : ∃ D > (0 : ℝ), ∀ᶠ t in atTop, ∀ x ∈ S,
      CAt 2 (f t) x ∧ ‖dn 2 (f t) x‖ ≤ D * exp (q*t))
    (hq : 0 ≤ q) (hm : 0 < m) :
    Drift (fun t => fderiv ℝ (f t)) T (q - m) := by
  obtain ⟨A, hA, diff⟩ := h
  obtain ⟨D, hD, hg⟩ := hg
  let B := D + D * exp q
  refine ⟨B + 4*A, by unfold B; positivity, ?_⟩
  filter_upwards [diff, eventually_forall_ge_atTop.mpr hg,
    (exp_decay (neg_lt_zero.mpr hm)).eventually (gt_mem_nhds hd)]
    with t ht reg small u hu x hx
  let r := exp (-m*t)
  have mem := hs x hx (Metric.mem_ball_self hd)
  rw [dist_eq_norm, ← fderiv_sub ((reg t le_rfl x mem).1.diff (by decide))
    ((reg u hu.1 x mem).1.diff (by decide)), add_mul, mul_assoc]
  refine blend (D := B * exp (q*t)) (show 0 < r from Real.exp_pos _) (by positivity)
    (by unfold B; positivity) ?_ ?_
  · unfold r
    rw [mul_assoc, ← Real.exp_add, ← add_mul, ← sub_eq_add_neg]
  intro y hy
  have hs' := hs x hx (Metric.ball_subset_ball (le_of_lt small) hy)
  have h₁ := reg t le_rfl y hs'
  have h₂ := reg u hu.1 y hs'
  refine ⟨h₁.1.sub h₂.1, ?_, ?_⟩
  · unfold r
    rw [mul_assoc, ← Real.exp_add, ← add_mul, ← sub_eq_add_neg, ← sub_add_eq_sub_sub, ← two_mul,
      Pi.sub_apply, ← dist_eq_norm]
    exact ht u hu y hs'
  · rw [dn, iteratedFDeriv_sub_apply h₁.1 h₂.1]
    unfold B
    rw [add_mul, mul_assoc, ← Real.exp_add, add_comm q, ← mul_add_one]
    apply (norm_sub_le ..).trans
    exact add_le_add h₁.2 (h₂.2.trans (by gcongr; exact hu.2))

lemma pass_succ (hs : IsOpen S) {g : E → F} {j : E → E →L[ℝ] F}
    (reg : ∀ᶠ t in atTop, ∀ x ∈ S, DifferentiableAt ℝ (f t) x)
    (hg : TendstoUniformlyOn f g atTop S)
    (hj : TendstoUniformlyOn (fun t => fderiv ℝ (f t)) j atTop S)
    (smooth : ContDiffOn ℝ n j S) :
    ContDiffOn ℝ (n+1) g S := by
  have d (x) (hx : x ∈ S) : HasFDerivAt g (j x) x := by
    have hx' := hs.mem_nhds hx
    apply hasFDerivAt_of_tendstoUniformlyOnFilter (f' := fun t => fderiv ℝ (f t))
      (f := f) (l := atTop)
    · intro s hs
      exact (hj.tendstoUniformlyOnFilter s hs).filter_mono
        (Filter.prod_mono le_rfl (le_principal_iff.mpr hx'))
    · exact (reg.prod_mk (eventually_mem_set.mpr hx')).mono fun _ h => (h.1 _ h.2).hasFDerivAt
    · exact eventually_of_mem hx' fun _ hy => hg.tendsto_at hy
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hs]
  exact ⟨fun _ hx => (d _ hx).differentiableAt.differentiableWithinAt,
    by simp, smooth.congr (fun _ hx => (d _ hx).fderiv)⟩

/-- Criterion: short-step increments decay fast in value; all jets through order
`n+1` grow at worst with rate `q`. Then the limit is C^n in the interior.
Interpolate one derivative at a time. The difference between `q` and the
increment rate halves at each step; room assumed to still get decay. -/
lemma pass [CompleteSpace F] (n : ℕ) {r : ℝ} (hq : 0 ≤ q) (hr : q < r)
    (dr : Drift f S (q - 2^n * r))
    (high : ∀ j ∈ Icc 1 (n+1), ∃ D > (0 : ℝ), ∀ᶠ t in atTop, ∀ x ∈ S,
      CAt j (f t) x ∧ ‖dn j (f t) x‖ ≤ D * exp (q*t)) :
    ∃ g, TendstoUniformlyOn f g atTop S ∧ ∀ x, S ∈ 𝓝 x → CAt n g x := by
  induction n generalizing F S with
  | zero =>
    obtain ⟨g, cg⟩ := dr.limit (by simpa only [pow_zero, one_mul, sub_neg] using hr)
    obtain ⟨_, _, reg⟩ := high 1 ⟨le_rfl, le_rfl⟩
    have c : ContDiffOn ℝ 0 g S := contDiffOn_zero.mpr (cg.continuousOn (reg.mono
      (fun _ h _ hx => (h _ hx).1.continuousAt.continuousWithinAt)).frequently)
    exact ⟨g, cg, fun _ hx => c.contDiffAt hx⟩
  | succ n ih =>
    have rp := hq.trans_lt hr
    obtain ⟨g, cg⟩ := dr.limit (sub_neg.mpr (hr.trans_le
      (le_mul_of_one_le_left rp.le (one_le_pow₀ (by norm_num)))))
    refine ⟨g, cg, fun x hx => ?_⟩
    obtain ⟨d, hd, hs⟩ := Metric.mem_nhds_iff.mp hx
    let T := Metric.ball x (d/2)
    have st : T ⊆ S := (Metric.ball_subset_ball (half_le_self hd.le)).trans hs
    rw [pow_succ', mul_assoc] at dr
    have d₁ := dr.deriv (T := T) (half_pos hd)
      (fun y hy => (Metric.ball_half_subset y hy).trans hs)
      (high 2 ⟨by decide, by omega⟩) hq (by positivity)
    obtain ⟨J, cj, smooth⟩ := ih d₁ fun j hj => by
      obtain ⟨D, hD, reg⟩ := high (j+1) ⟨by omega, Nat.succ_le_succ hj.2⟩
      refine ⟨D, hD, ?_⟩
      filter_upwards [reg] with t reg y hy
      rw [dn, norm_iteratedFDeriv_fderiv]
      exact ⟨(reg _ (st hy)).1.fderiv_c (by simp), (reg _ (st hy)).2⟩
    obtain ⟨_, _, reg⟩ := high 1 ⟨le_rfl, by omega⟩
    have c := pass_succ Metric.isOpen_ball
      (reg.mono fun _ h _ hy => (h _ (st hy)).1.diff1)
      (cg.mono st) cj (fun _ hy =>
        (smooth _ (Metric.isOpen_ball.mem_nhds hy)).contDiffWithinAt)
    exact c.contDiffAt (Metric.ball_mem_nhds _ (half_pos hd))

end

/-! ## Approximating the label -/

/-- Late angle pulled back by the generator flow (to the initial cut). -/
def pull (s : Side) (g : GField) (h : Horizon) (a t : ℝ) (z : Phase 3) :=
  horFlow s g h (fwd s a t) a (dflow g a (fwd s a t) z).1

structure Admits (z : Phase 3) : Prop where
  loc : z.1 ∈ ball 1
  ne : z.2 ≠ 0

lemma Admits.seg (hz : Admits z) (H : Base s g h) (hab : 0 ≤ dur s a b) :
    Segment g a b z (tube 1) :=
  H.good.segment le_rfl hz.ne hz.loc hab

lemma admits_band (hα : 0 < α) (hz : z ∈ band α) : Admits z :=
  ⟨hz.1, band_ne hα hz⟩

lemma admits_disk (hz : z ∈ disk) : Admits z :=
  ⟨hz.1, ne_zero_of_mem_shell hz.2⟩

lemma unweight {r μ t A B C f w : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (g : exp (r*t) ≤ C*f) (h : f*A ≤ B*exp (μ*t)*w) :
    A ≤ (C*B)*exp (-(r-μ)*t)*w := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (r*t))
  calc
    _ ≤ C*(f*A) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right g hA
    _ ≤ C*(B*exp (μ*t)*w) := mul_le_mul_of_nonneg_left h hC
    _ = _ := by
      have e : μ*t = r*t + -(r-μ)*t := by rw [neg_sub, sub_mul, add_sub_cancel]
      rw [e, Real.exp_add]
      ac_rfl

lemma unweight' {r μ t A B C f : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (g : exp (r*t) ≤ C*f) (h : f*A ≤ B*exp (μ*t)) :
    A ≤ (C*B)*exp (-(r-μ)*t) := by
  rw [← mul_one (_ * exp _)]
  exact unweight hA hC g (by rwa [mul_one])

variable (ha : IsAttractor k s g h)
include ha

lemma bunch_pair : ∃ μ > (0 : ℝ), HorGrowth s g h μ ∧ HorGain s g h (100*μ) := by
  obtain ⟨μ, m, g₀, f⟩ := (ha.of_le (Nat.zero_le _)).bunched
  exact ⟨μ, m, g₀, by norm_num [bunch] at f; exact f⟩

lemma gain_bound {r : ℝ} (hr : HorGain s g h r) :
    ∃ C > (0 : ℝ), ∀ a b z, 0 ≤ dur s a b → Segment g a b z (tube 1) →
      exp (r * dur s a b) ≤ C * factor g a b z := by
  obtain ⟨L, hL, pg, ph⟩ := ha.period
  obtain ⟨u, hu, C, hC⟩ := hr.segments ⟨hL, ha.good, ha.horizon, pg, ph⟩ ha.attracts
  exact ⟨exp C, Real.exp_pos _, fun a b z ht hs =>
    gain_exp hs.flows.factor_pos ht hu.le (abs_dur ht ▸ hC a b z ht hs)⟩

lemma late_test {R : ℝ → ℝ → Phase 3 → Prop}
    (test : ∀ (B b : ℋ ℝ) (z : ℋ (Phase 3)) (b₀ z₀), AtGraph s g h B b z b₀ z₀ →
      Ev (R big b z)) :
    ∃ C > (0 : ℝ), ∀ a b z, Segment g a b z (tube 1) → C ≤ dur s a b →
      R C b (dflow g a b z) := by
  apply big_test
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro a b z hs ht
  obtain ⟨B, b₀, z₀, P⟩ := late ha hs (fun t => by evt [ht, big_long t] with ht h; exact h.trans ht)
  exact test B b _ b₀ z₀ P

lemma late_len : ∃ T > (0 : ℝ), ∀ a b z, Segment g a b z (tube 1) → T ≤ dur s a b →
    0.2 < len (dflow g a b z).1 := by
  apply late_test ha (R := fun _ _ z => 0.2 < len z.1)
  intro B b z b₀ z₀ P
  exact (continuous_len.continuousAt.tendsto.comp P.cv.fst_nhds).eventually
    (lt_mem_nhds (lt_trans (by norm_num) P.graph.len_range.1))

omit ha in
lemma patch_lip {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type} [Axes E ι] [Fintype ι] {x y : ℋ E} {z₀ : E}
    {f : ℋ (E → F)} {f₀ : E → F}
    (hx : Cv x z₀) (hy : Cv y z₀)
    (hf : ∀ z : ℋ E, Cv z z₀ → CvJet 1 f z f₀ z₀) :
    Ev (dist (f x) (f y) ≤ big * ‖x - y‖) := by
  evt [cv_lipschitz hf cv_const (lt_add_one _) hy hx,
       big_long (‖fderiv ℝ f₀ z₀‖ + 1)] with h ht
  rw [dist_eq_norm]
  exact h.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

/-- Starting late, angular error after a short step is at most a constant
times the initial displacement from the lift. Compare with starting at the
lifted point using local derivative bounds. -/
lemma angle_error :
    ∃ C > (0 : ℝ), ∀ a b z, Segment g a b z (tube 1) → C ≤ dur s a b →
      ∀ c, dur s b c ∈ Icc 0 1 →
      let y := dflow g a b z
      dist (az (dflow g b c y)) (horFlow s g h b c (az y)) ≤ C * ‖residue (snap s h) b y‖ := by
  apply late_test ha (R := fun C b y => ∀ c, dur s b c ∈ Icc 0 1 →
    dist (az (dflow g b c y)) (horFlow s g h b c (az y)) ≤ C * ‖residue (snap s h) b y‖)
  intro B b y b₀ y₀ P
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro c hc
  obtain ⟨t, _, ct⟩ := exists_cv_mem isCompact_Icc hc
  have cc := cv_later P.time ct
  have e := patch_lip P.cv P.snap_cv fun v hv =>
    (((P.replace hv).dflowJet cc (hc.mono fun h => h.1)).fst.smooth
      (contDiffAt_ang (P.graph.move _).ne))
  exact e

lemma pull_drift (hw : HorGrowth s g h μ) (hm : 0 < μ) (hr : HorGain s g h (100*μ)) (a : ℝ) :
    Drift (pull s g h a) {z | Admits z} (-98*μ) := by
  have H := ha.hbase
  obtain ⟨T, hT, p⟩ := late_len ha
  obtain ⟨C, hC, err⟩ := angle_error ha
  obtain ⟨D, hD, ds⟩ := ha.hbase.retract_snap.point_decay ha hw hm
  obtain ⟨G, hG, gain⟩ := gain_bound ha hr
  obtain ⟨L, hL, lip⟩ := hw.lip H.hor H.good
  refine ⟨(L * exp μ) * (C * (G*D)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop C] with t ht ht' u hu z hz
  change Admits z at hz
  let b := fwd s a t
  let c := fwd s a u
  have ab : dur s a b = t := dur_fwd ..
  have ac : dur s a c = u := dur_fwd ..
  have bc : dur s b c ∈ Icc 0 1 := by
    constructor <;> linarith only [hu.1, hu.2, dur_add s a b c, ab, ac]
  have long_b := ht.trans ab.ge
  have long_c := (ht.trans hu.1).trans ac.ge
  have hab := hT.le.trans long_b
  have hac := hT.le.trans long_c
  let y := dflow g a b z
  let v := dflow g a c z
  have sb := hz.seg H hab
  have sc := hz.seg H hac
  have pos : (0 : ℝ) < 0.2 := by norm_num
  have yne : y.1 ≠ 0 := len_pos.mp (pos.trans (p a b z sb long_b))
  have vne : v.1 ≠ 0 := len_pos.mp (pos.trans (p a c z sc long_c))
  have yn := ne_zero_of_mem_shell (ang_mem yne)
  -- Compare the two angles on cut c (y on cut b, v on cut c).
  -- Error there is bounded by displacement on cut b, which has rate -99μ.
  have e := err a b z sb (ht'.trans ab.ge) c bc
  change dist (az (dflow g b c (dflow g a b z))) _ ≤ _ at e
  rw [sb.flows.dflow_change sc.flows] at e
  have ds' := unweight' (norm_nonneg _) hG.le (gain a b z hab sb) (ds a z hz.loc hz.ne b hab)
  rw [ab] at ds'
  -- Return to initial cut, costing another exp(μ*u).
  change dist (horFlow s g h b a y.1) (horFlow s g h c a v.1) ≤ _
  rw [← H.hor.flow_ang b a, ← H.hor.flow_ang c a, ← H.hor.flow_trans H.good b c a yn,
      dist_comm]
  apply (lip c a _ (ang_mem vne) _ (H.hor.flow_mem H.good b c yn)).trans
  rw [abs_sub_comm, abs_dur hac, ac]
  calc
    _ ≤ (L * exp (μ*(t+1))) * (C * (G*D * exp (-(100*μ-μ)*t))) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hm.le))
          hL.le)
        (e.trans (mul_le_mul_of_nonneg_left ds' hC.le)) dist_nonneg
        (mul_nonneg hL.le (Real.exp_pos _).le)
    _ = _ := by
      rw [show -98*μ*t = μ*t + (-(100*μ-μ)*t) by ring, mul_add, mul_one,
        Real.exp_add, Real.exp_add]
      ac_rfl

omit ha in
lemma dn_right {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E} {y : F} {f : E × F → G}
    (rf : CAt n f (x, y)) :
    ‖dn n (fun v => f (x, v)) y‖ ≤ ‖dn n f (x, y)‖ := by
  let L : F →L[ℝ] E × F := ContinuousLinearMap.inr ℝ _ _
  have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v => by
    change ‖((0:E), v)‖ ≤ _; simp
  have e v : L v + (x, 0) = (x, v) := Prod.ext (zero_add _) (add_zero _)
  have d := dn_aff L (x, 0) (x := y) (g := f) (n := n) (by rwa [e])
  simp only [e] at d
  rw [d]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun _ _ => hl))

omit ha in
lemma reverse_side (s : Side) : ∃ e, ∀ a b, dur e b a = dur s a b := by
  cases s
  · exact ⟨.outer, by intros; simp [dur, Side.sign]⟩
  · exact ⟨.inner, by intros; simp [dur, Side.sign]⟩

/-- The growth input for interpolation: rates ≤ 6μ for derivatives through order three. -/
lemma pull_high (hw : HorGrowth s g h μ) (hm : 0 < μ) (a : ℝ) (hα : 0 < α) :
    ∀ j ∈ Icc 1 (3 : ℕ), ∃ D > (0 : ℝ), ∀ᶠ t in atTop, ∀ z ∈ band α,
      CAt j (pull s g h a t) z ∧ ‖dn j (pull s g h a t) z‖ ≤ D * exp (6*μ*t) := by
  intro j hj
  have j3 : (j : ℕ∞) ≤ 3 := by exact_mod_cast hj.2
  have hg := ha.good.of_le (by decide : 3+1 ≤ (10 : ℕ∞))
  obtain ⟨e, rev⟩ := reverse_side s
  obtain ⟨A, hA, hf⟩ := hf_high ha hw hm e
  obtain ⟨B, hB, df⟩ := df_high ha hw hm hα (n := 3) hg
  obtain ⟨T, hT, p⟩ := late_len ha
  have hA₀ := zero_le_one.trans hA
  have amp : 1 ≤ 5*B := one_le_mul_of_one_le_of_one_le (by norm_num) hB
  refine ⟨max 1 (faa j A (5*B)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht z hz
  let b := fwd s a t
  have ab : dur s a b = t := dur_fwd ..
  have hab := hT.le.trans (ht.trans ab.ge)
  have hba : 0 ≤ dur e b a := by rwa [rev]
  have seg := (admits_band hα hz).seg ha.hbase hab
  have rd := dfReg seg hg
  have fixed : CAt 3 (dflow g a b) z := rd.right.right
  -- Factor pull through a fixed linear multiple of positional projection,
  -- chosen so that this angular input at z is unit.
  let r := len (dflow g a b z).1
  have hr : 0.2 < r := p a b z seg (ht.trans ab.ge)
  have rp : 0 < r := lt_trans (by norm_num) hr
  let L : Phase 3 →L[ℝ] X 3 := r⁻¹ • ContinuousLinearMap.fst ℝ _ _
  have hl : ‖L‖ ≤ 5 := by
    apply L.opNorm_le_bound (by norm_num)
    intro v
    change ‖r⁻¹ • v.1‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr rp.le)]
    exact mul_le_mul ((inv_le_comm₀ rp (by norm_num)).mpr (le_trans (by norm_num) hr.le))
      (norm_fst_le _) (norm_nonneg _) (by norm_num)
  let f := L ∘ dflow g a b
  have mem : f z ∈ shell 3 := ang_mem (len_pos.mp rp)
  have rg := hf_reg ha b a (ne_zero_of_mem_shell mem)
  have rf : CAt 3 f z := L.contDiff.contDiffAt.comp _ fixed
  have eq : horFlow s g h b a ∘ f = pull s g h a t :=
    funext fun _ => ha.horizon.flow_smul b a _ (inv_pos.mpr rp)
  rw [← eq]
  refine ⟨(rg.lower j3).comp _ (rf.lower j3), ?_⟩
  -- Compose jets, costing ≤ R^6 from the weights
  -- (R^i allowed on order i in each map).
  let R := weight μ s a b
  have hR : 1 ≤ R := one_weight hm hab
  have ee : exp (6*μ*t) = R^6 := by
    unfold R weight
    rw [ab, ← Real.exp_nat_mul, mul_assoc]; norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
  rw [ee]
  refine dn_bound_double hj.1 (by have := hj.2; omega) (rg.lower j3) (rf.lower j3) hR hA₀ amp ?_ ?_
  · intro i hi
    have bound := hf b a hba _ mem i ⟨hi.1, hi.2.trans hj.2⟩
    simpa only [R, weight, rev] using bound
  · intro i hi
    have i3 := hi.2.trans hj.2
    have i3' : (i : ℕ∞) ≤ 3 := by exact_mod_cast i3
    rw [dn_post L (fixed.lower i3'), mul_assoc]
    apply (L.norm_compContinuousMultilinearMap_le _).trans
    exact mul_le_mul hl ((dn_right (rd.lower i3').right).trans
      ((dn_right (rd.lower i3')).trans (df a b hab z hz i ⟨hi.1, i3⟩)))
      (norm_nonneg _) (by norm_num)

omit ha

/-! ## Genuine limits and regularity -/

/-- Absolute-cut approximant (also defined near the tube). -/
def aim (s : Side) (g : GField) (h : Horizon) (a : ℝ) (z : Phase 3) (t : ℝ) :=
  horFlow s g h (s.sign * t) 0 (dflow g a (s.sign * t) z).1

/-- Ambient good data for defining and transporting the label. Used also
in an open neighborhood of the tube, crucially for differentiation. -/
structure Ready (s : Side) (g : GField) (h : Horizon) (a : ℝ) (z : Phase 3) : Prop where
  late : ∀ᶠ t in atTop, Flows g 0 a (s.sign * t) z ∧ (dflow g a (s.sign * t) z).1 ≠ 0
  cv : Tendsto (aim s g h a z) atTop (𝓝 (label s g h a z))
  mem : label s g h a z ∈ shell 3

lemma Ready.of_cv {θ : X 3}
    (late : ∀ᶠ t in atTop, Flows g 0 a (s.sign * t) z ∧ (dflow g a (s.sign * t) z).1 ≠ 0)
    (cv : Tendsto (aim s g h a z) atTop (𝓝 θ)) (mem : θ ∈ shell 3) :
    Ready s g h a z ∧ label s g h a z = θ := by
  have e : label s g h a z = θ := cv.limUnder_eq
  subst θ
  exact ⟨⟨late, cv, mem⟩, rfl⟩

lemma Ready.backward (r : Ready s g h b (dflow g a b z)) (hf : Flows g 0 a b z) :
    Ready s g h a z ∧ label s g h a z = label s g h b (dflow g a b z) := by
  apply Ready.of_cv _ _ r.mem
  · filter_upwards [r.late] with t ht
    exact ⟨hf.dtrans ht.1, by rw [← hf.dflow_trans ht.1]; exact ht.2⟩
  · refine r.cv.congr' ?_
    filter_upwards [r.late] with t ht
    rw [aim, aim, hf.dflow_trans ht.1]

lemma future (s : Side) (a : ℝ) :
    Tendsto (fun t => dur s a (s.sign*t)) atTop atTop := by
  simp only [dur, mul_sub, s.sign_cancel]
  exact tendsto_atTop_add_const_right _ (-(s.sign*a)) tendsto_id

lemma unit_band (hx : len z.1 < 1) (hu : freq z = 1) :
    band (1/2) ∈ 𝓝 z := by
  refine prod_mem_nhds (continuous_len.continuousAt (ge_mem_nhds hx)) ?_
  have : Icc (1/2) (1/2)⁻¹ ∈ 𝓝 (freq z) :=
    by rw [hu]; exact Icc_mem_nhds (by norm_num) (by norm_num)
  exact continuous_len.continuousAt this

include ha

/-- Return from the initial cut to cut zero to see the actual label limit. -/
lemma from_pull (hz : Admits z) {θ : X 3}
    (cv : Tendsto (fun t => pull s g h a t z) atTop (𝓝 θ)) :
    θ ∈ shell 3 ∧ Ready s g h a z ∧ label s g h a z = horFlow s g h a 0 θ := by
  have H := ha.hbase
  obtain ⟨T, hT, p⟩ := late_len ha
  have late : ∀ᶠ t in atTop, Flows g 0 a (s.sign * t) z ∧ (dflow g a (s.sign * t) z).1 ≠ 0 := by
    filter_upwards [(future s a).eventually (eventually_ge_atTop T)] with t ht
    have hs := hz.seg H (hT.le.trans ht)
    exact ⟨hs.flows, len_pos.mp ((by norm_num : (0 : ℝ) < 0.2).trans (p _ _ _ hs ht))⟩
  have q : Tendsto (fun t => horFlow s g h (s.sign*t) a (dflow g a (s.sign*t) z).1)
      atTop (𝓝 θ) := by
    simpa only [Function.comp_def, pull, fwd_dur] using cv.comp (future s a)
  have mem := (isCompact_shell 3).isClosed.mem_of_tendsto q
    (late.mono fun t ht => H.hor.flow_mem H.good _ _ ht.2)
  have hn := ne_zero_of_mem_shell mem
  refine ⟨mem, Ready.of_cv late ?_ (H.hor.flow_mem H.good _ _ hn)⟩
  exact ((hf_reg ha a 0 hn).continuousAt.tendsto.comp q).congr'
    (late.mono fun t ht => H.hor.flow_trans H.good _ _ _ ht.2)

/-- Apply `pass` to construct labels, in a fixed cut (near a point strictly inside). -/
lemma fixed_ready (a : ℝ) (hx : len z.1 < 1) (hu : freq z = 1) :
    CAt 2 (label s g h a) z ∧ ∀ᶠ y in 𝓝 z, Ready s g h a y := by
  obtain ⟨μ, hm, hw, hr⟩ := bunch_pair ha
  have hp : 0 < (1/2 : ℝ) := by norm_num
  have hz := unit_band hx hu
  have rate : -98*μ = 6*μ - 2^2*(26*μ) := by ring
  have dr := pull_drift ha hw hm hr a
  rw [rate] at dr
  obtain ⟨w, u, reg⟩ := pass 2 (by positivity) (by linarith only [hm])
    (dr.subset (fun _ hy => admits_band hp hy)) (pull_high ha hw hm a hp)
  have r := eventually_of_mem hz fun _ hy =>
    from_pull ha (admits_band hp hy) (u.tendsto_at hy)
  have hg := hf_reg ha a 0 (ne_zero_of_mem_shell r.self_of_nhds.1)
  exact ⟨CAt.congr ((hg.lower (by decide)).comp z (reg z hz)) (r.mono fun _ h => h.2.2),
    r.mono fun _ h => h.2.1⟩

/-- Joint regularity at all admitted points. Flow forward to a fixed cut,
so also into the interior of the tube. -/
theorem relative_reg (a : ℝ) (hz : Admits z) :
    CAt 2 (fun p => label s g h p.1 p.2) (a, z) ∧
    ∀ᶠ p in 𝓝 (a, z), Ready s g h p.1 p.2 := by
  let b := fwd s a 1
  have hab : 0 < dur s a b := (dur_fwd s a 1).symm ▸ zero_lt_one
  have hs := hz.seg ha.hbase hab.le
  let f : ℝ × Phase 3 → Params := fun p => (p.1, b, p.2)
  have rf : CAt 2 f (a, z) := contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  have rd : CAt 2 (dfAll g ∘ f) (a, z) :=
    CAt.chain (f := f) (dfReg hs (ha.good.of_le (by decide))) rf
  obtain ⟨rl, ev⟩ := fixed_ready ha b (ha.good.ends_inside hab hs) hs.flows.freq_dflow
  have h : ∀ᶠ p in 𝓝 (a, z), Ready s g h p.1 p.2 ∧
      label s g h p.1 p.2 = label s g h b ((dfAll g ∘ f) p) := by
    filter_upwards [rf.continuousAt.eventually hs.flows.eventually,
      rd.continuousAt.eventually ev] with p hf hr
    exact hr.backward hf
  exact ⟨CAt.congr (CAt.chain (f := dfAll g ∘ f) rl rd) (h.mono fun _ hh => hh.2),
    h.mono fun _ hh => hh.1⟩

omit ha

/-! ## Label geometry -/

/-- Label expressed on the observation cut. -/
def lab (s : Side) (g : GField) (h : Horizon) (a : ℝ) (z : Phase 3) :=
  horFlow s g h 0 a (label s g h a z)

lemma fast_iff (v : Phase 3) :
    v ∈ fast s g h a z ↔ fderiv ℝ (label s g h a) z v = 0 := Iff.rfl

lemma admits_start (hs : Segment g a b z (tube 1)) : Admits z :=
  ⟨hs.start, hs.flows.ne_start⟩

lemma admits_end (hs : Segment g a b z (tube 1)) : Admits (dflow g a b z) :=
  admits_disk (disk_end hs)

lemma Point.admits (p : Point s g h a z) : Admits z :=
  admits_start (p.seg a)

lemma Ready.ne (r : Ready s g h a z) : label s g h a z ≠ 0 :=
  ne_zero_of_mem_shell r.mem

variable {L : ℝ}

lemma Ready.period (r : Ready s g h a z) (H : Base s g h)
    (pg : Periodic g L) (ph : Periodic h L) :
    label s g h (a+L) z = horFlow s g h L 0 (label s g h a z) := by
  let u (t : ℝ) := t - s.sign*L
  have tu : Tendsto u atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have c := (H.hor.reg_flow H.good L 0 r.ne).right.right.continuousAt
  suffices Tendsto (aim s g h (a+L) z) atTop (𝓝 (horFlow s g h L 0 (label s g h a z))) from
    this.limUnder_eq
  refine (c.tendsto.comp (r.cv.comp tu)).congr' ?_
  filter_upwards [tu.eventually r.late] with t ht
  unfold Function.comp aim
  have e : s.sign*t = s.sign * u t + L := by
    unfold u; rw [mul_sub, s.sign_cancel, sub_add_cancel]
  have p : horFlow s g h (s.sign * u t+L) L = horFlow s g h (s.sign * u t) 0 := by
    simpa only [zero_add] using ph.hor_flow pg s (s.sign * u t) 0
  rw [e, pg.dflow, ← p]
  exact H.hor.flow_trans H.good _ _ _ ht.2

lemma Ready.period_lab (r : Ready s g h a z) (H : Base s g h)
    (pg : Periodic g L) (ph : Periodic h L) :
    lab s g h (a+L) z = lab s g h a z := by
  rw [lab, r.period H pg ph, H.hor.flow_trans H.good _ _ _ r.ne]
  have p := ph.hor_flow pg s 0 a
  rw [zero_add] at p
  rw [p, lab]

include ha

lemma near_ready (a : ℝ) (hz : Admits z) : ∀ᶠ y in 𝓝 z, Ready s g h a y :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (relative_reg ha a hz).2

lemma ready (a : ℝ) (hz : Admits z) : Ready s g h a z :=
  (near_ready ha a hz).self_of_nhds

lemma label_diff (a : ℝ) (hz : Admits z) : DifferentiableAt ℝ (label s g h a) z :=
  (relative_reg ha a hz).1.right.diff (by decide)

lemma lab_reg (a : ℝ) (hz : Admits z) : CAt 1 (fun p => lab s g h p.1 p.2) (a, z) :=
  CAt.chain (f := fun p : ℝ × Phase 3 => (0, p.1, label s g h p.1 p.2))
    (ha.hbase.hor.reg_flow ha.hbase.good 0 a (ready ha a hz).ne)
    (contDiffAt_const.prodMk (contDiffAt_fst.prodMk ((relative_reg ha a hz).1.lower (by decide))))

lemma lab_ev (a : ℝ) (hz : Admits z) : ∀ᶠ y in 𝓝 z, lab s g h a y ∈ shell 3 :=
  (near_ready ha a hz).mono fun _ r => ha.hbase.hor.flow_mem ha.hbase.good 0 a r.ne

lemma lab_ne (a : ℝ) (hz : Admits z) : lab s g h a z ≠ 0 :=
  ne_zero_of_mem_shell (lab_ev ha a hz).self_of_nhds

lemma lab_diff (a : ℝ) (hz : Admits z) : DifferentiableAt ℝ (lab s g h a) z :=
  (lab_reg ha a hz).right.diff1

omit ha in
lemma chain {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E}
    {f : E → F} {g : F → G} {r : E → G}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g (f x))
    (eq : g ∘ f =ᶠ[𝓝 x] r) (v : E) :
    fderiv ℝ g (f x) (fderiv ℝ f x v) = fderiv ℝ r x v := by
  rw [← eq.fderiv_eq, fderiv_comp x dg df]
  rfl

lemma dlab (a : ℝ) (hz : Admits z) (v : Phase 3) :
    fderiv ℝ (horFlow s g h 0 a) (label s g h a z) (fderiv ℝ (label s g h a) z v) =
      fderiv ℝ (lab s g h a) z v :=
  chain (label_diff ha a hz) ((hf_reg ha 0 a (ready ha a hz).ne).diff (by decide)) .rfl v

lemma lab_recut (a b : ℝ) (hz : Admits z) :
    horFlow s g h a b ∘ lab s g h a =ᶠ[𝓝 z] horFlow s g h 0 b ∘ label s g h a :=
  (near_ready ha a hz).mono fun _ r => ha.hbase.hor.flow_trans ha.hbase.good _ _ _ r.ne

lemma lab_label (a : ℝ) (hz : Admits z) :
    horFlow s g h a 0 ∘ lab s g h a =ᶠ[𝓝 z] label s g h a :=
  (lab_recut ha a 0 hz).trans ((near_ready ha a hz).mono fun _ r =>
    (ha.horizon.flow_self (mem_univ _) r.ne).trans (ang_of_mem r.mem))

lemma dlab_label (a : ℝ) (hz : Admits z) (v : Phase 3) :
    fderiv ℝ (horFlow s g h a 0) (lab s g h a z) (fderiv ℝ (lab s g h a) z v) =
      fderiv ℝ (label s g h a) z v :=
  chain (lab_diff ha a hz) ((hf_reg ha a 0 (lab_ne ha a hz)).diff (by decide))
    (lab_label ha a hz) v

lemma lab_kernel (a : ℝ) (hz : Admits z) (v : Phase 3) :
    v ∈ fast s g h a z ↔ fderiv ℝ (lab s g h a) z v = 0 := by
  rw [fast_iff]
  constructor
  · intro hv; rw [← dlab ha a hz, hv, map_zero]
  · intro hv; rw [← dlab_label ha a hz, hv, map_zero]

lemma invariant (hs : Segment g a b z (tube 1)) :
    label s g h b ∘ dflow g a b =ᶠ[𝓝 z] label s g h a := by
  filter_upwards [hs.flows.eventually_fixed, hs.flows.diff_dflow.continuousAt.eventually
    (near_ready ha b (admits_end hs))] with y hf r
  exact (r.backward hf).2.symm

lemma linear (hs : Segment g a b z (tube 1)) (v : Phase 3) :
    fderiv ℝ (label s g h b) (dflow g a b z) (fderiv ℝ (dflow g a b) z v) =
      fderiv ℝ (label s g h a) z v :=
  chain hs.flows.diff_dflow (label_diff ha b (admits_end hs)) (invariant ha hs) v

lemma transports (hs : Segment g a b z (tube 1)) (v : Phase 3) :
    fderiv ℝ (dflow g a b) z v ∈ fast s g h b (dflow g a b z) ↔ v ∈ fast s g h a z := by
  rw [fast_iff, fast_iff, linear ha hs]

/-- Read the initial lab via the lab on the end cut and the backward
generator flow between these cuts (derivative version). -/
lemma dlab_back (hs : Segment g a b z (tube 1)) (v : Phase 3) :
    fderiv ℝ (horFlow s g h b a) (lab s g h b (dflow g a b z))
      (fderiv ℝ (lab s g h b) (dflow g a b z) (fderiv ℝ (dflow g a b) z v)) =
      fderiv ℝ (lab s g h a) z v := by
  have c := chain (lab_diff ha b (admits_end hs))
    ((hf_reg ha b a (lab_ne ha b (admits_end hs))).diff (by decide))
    (lab_recut ha b a (admits_end hs)) (fderiv ℝ (dflow g a b) z v)
  rw [c, fderiv_comp _ ((hf_reg ha 0 a (ready ha b (admits_end hs)).ne).diff (by decide))
      (label_diff ha b (admits_end hs)), ContinuousLinearMap.comp_apply, linear ha hs,
      show label s g h b _ = _ from (invariant ha hs).self_of_nhds, dlab ha a (admits_start hs)]

variable {θ : X 3}

lemma label_lift (a : ℝ) (hn : θ ≠ 0) :
    label s g h a (horLift s h a θ) = horFlow s g h a 0 θ := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr
  intro t
  dsimp only
  rw [← ha.horizon.flow_ang (s.sign*t)]
  exact (ha.hbase.hor.flow_trans ha.hbase.good a _ 0 hn).symm

lemma lab_lift (a : ℝ) (hn : θ ≠ 0) : lab s g h a (horLift s h a θ) = ang θ := by
  rw [lab, label_lift ha a hn, ha.hbase.hor.flow_trans ha.hbase.good _ _ _ hn,
    ha.horizon.flow_self (mem_univ a) hn]

lemma dlab_lift (a : ℝ) (hn : θ ≠ 0) (v : X 3) :
    fderiv ℝ (lab s g h a) (horLift s h a θ) (fderiv ℝ (horLift s h a) θ v) =
      fderiv ℝ ang θ v :=
  chain (ha.hbase.lift_reg a hn).diff1
    (lab_diff ha a (ha.hbase.point a hn).admits)
    ((eventually_ne_nhds hn).mono fun _ hx => lab_lift ha a hx) v

lemma lab_point (p : Point s g h a z) : lab s g h a z = az z := by
  simpa only [p.lift, ang_of_mem p.az_mem] using lab_lift ha a p.az_ne

lemma labJet {B a : ℋ ℝ} {a₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3} (H : Sync s g h B)
    (ht : Cv (a-B) a₀) (hz : Cv z z₀) (hm : Admits z₀) :
    CvJet 1 (lab s g h a) z (lab s g h a₀) z₀ := by
  have cp : Cv (a-B, z) (a₀, z₀) := ht.prodMk_nhds hz
  refine (CvJet.fixed (lab_reg ha a₀ hm) cp).right.congr ?_ .rfl
  have ev : Ev (∀ᶠ p in 𝓝 (a-B, z), Ready s g h p.1 p.2) :=
    cp.eventually (relative_reg ha a₀ hm).2.eventually_nhds
  evt [H.pg, H.ph, ev] with pg ph ev
  refine ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually ev).mono fun _ r => ?_
  simpa only [id, sub_add_cancel] using r.period_lab H.toBase pg ph

lemma dlab_bound : ∃ C > (0 : ℝ), ∀ a, ∀ z ∈ disk, ‖fderiv ℝ (lab s g h a) z‖ ≤ C := by
  apply big_test
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro a z hz
  obtain ⟨B, a₀, H, ht⟩ := ha.hbase.anchor a
  obtain ⟨z₀, hm, cz⟩ := exists_cv_mem disk_compact hz
  exact big_bound ((labJet ha H ht cz (admits_disk hm)).fderiv_cv le_rfl).norm

/-- Lower growth controlled by initial cut-label differential. -/
lemma lower_growth (hw : HorGrowth s g h μ) :
    ∃ C > (0 : ℝ), ∀ a b z, Segment g a b z (tube 1) → ∀ v d,
      d ≤ ‖fderiv ℝ (lab s g h a) z v‖ →
      (d / C) * exp (-μ * |b-a|) ≤ ‖fderiv ℝ (dflow g a b) z v‖ := by
  obtain ⟨C, hC, r⟩ := rate_bound hw
  obtain ⟨D, hD, q⟩ := dlab_bound ha
  refine ⟨C*D, mul_pos hC hD, fun a b z hs v d hd => ?_⟩
  have e := clm_bound (r b a _ (lab_ev ha b (admits_end hs)).self_of_nhds)
    (clm_bound (q b _ (disk_end hs)) (le_refl ‖fderiv ℝ (dflow g a b) z v‖))
  rw [dlab_back ha hs, abs_sub_comm] at e
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
    div_le_iff₀ (mul_pos hC hD)]
  exact hd.trans (e.trans_eq (by ac_rfl))

lemma trivial_seg (a : ℝ) (hz : Admits z) : Segment g a a z (tube 1) :=
  hz.seg ha.hbase (by simp [dur])

lemma invariant_dir (a : ℝ) (hz : Admits z) :
    label s g h a ∘ dir =ᶠ[𝓝 z] label s g h a := by
  rw [← show dflow g a a = dir from funext fun _ => dflow_self]
  exact invariant ha (trivial_seg ha a hz)

lemma linear_dir (a : ℝ) (hz : Admits z) (v : Phase 3) :
    fderiv ℝ (label s g h a) (dir z) (fderiv ℝ dir z v) =
      fderiv ℝ (label s g h a) z v := by
  rw [← show dflow g a a = dir from funext fun _ => dflow_self]
  exact linear ha (trivial_seg ha a hz) v

/-! ## Fast decay and asymptotes -/

omit ha

/-- Lift of the labeled generator. -/
def shadow (s : Side) (g : GField) (h : Horizon) (a : ℝ) :=
  horLift s h a ∘ lab s g h a

include ha

lemma retract_shadow : Retraction s g h (shadow s g h) where
  fixes {a z} p := by rw [shadow, Function.comp_apply, lab_point ha p, p.lift]
  bound _ _ _ := ha.hbase.norm_lift ..
  near {B a z a₀ z₀} P := by
    have j := labJet ha P.toSync P.time P.cv P.graph.admits
    have hn := lab_ne ha a₀ P.graph.admits
    exact ⟨(j.val.eventually (eventually_ne_nhds hn)).mono fun _ h => ha.hbase.point _ h,
      (P.toSync.liftJet P.time j.val hn).comp j⟩

lemma shadow_diff (a : ℝ) (hz : Admits z) : DifferentiableAt ℝ (shadow s g h a) z :=
  (ha.hbase.lift_reg a (lab_ne ha a hz)).diff1.comp z (lab_diff ha a hz)

lemma residue_fast (hz : Admits z) {v : Phase 3} (hv : v ∈ fast s g h a z) :
    fderiv ℝ (residue (shadow s g h) a) z v = v := by
  rw [residue, fderiv_sub differentiableAt_id (shadow_diff ha a hz), fderiv_id,
      shadow, fderiv_comp _ (ha.hbase.lift_reg a (lab_ne ha a hz)).diff1 (lab_diff ha a hz),
      sub_apply, ContinuousLinearMap.comp_apply,
      (lab_kernel ha a hz v).mp hv, map_zero, sub_zero]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleMean
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Finite harmonic bookkeeping (H.l, and the cited K)

Single-carrier profiles are conveniently finite trigonometric polynomials
(of *some* finite degree, not necessarily optimized), even in vector spaces
where no complex scalar action is given.

* `oscK`: complex positive-sign convention; `harm`, `harmon`: coefficients.
* `Trig m f`: bandwidth ≤ m for real module-valued f.
* `Trig.reconstruct`: evaluation via a degree-dependent finite sampling
  set (`Trig.node`) and smooth weights. In particular a parameter-dependent
  trigonometric polynomial of fixed bandwidth can be estimated by sampling;
  see also `Trig.harm_sample`.
* `Trig.synth`, `Trig.sum_carrier`: reconstruction from coefficients.
* `Musical m n f`: also imposes zero mean and parity n;
  even the weights can be chosen with these properties (`Musical.reconstruct`).
  For transport use this formula with primitives of the weights via
  `((Musical.musical_wt n i).exists_antideriv)`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Function Complex
open scoped Real Topology ContDiff ComplexConjugate

variable {ι : Type*}

/-- Carrier at frequency k (positive sign convention). -/
def oscK (k : ℤ) (t : ℝ) : ℂ :=
  exp (I * k * t)

/-- k-th harmonic, via normalized circle averaging. -/
def harm (k : ℤ) (f : ℝ → ℂ) : ℂ :=
  circleMean (fun t => oscK (-k) t * f t)

/-- k-th harmonic componentwise. -/
def harmon (k : ℤ) (f : ℝ → ι → ℝ) (i : ι) : ℂ :=
  harm k (fun t => f t i)

/-- Real module-valued trigonometric polynomial, degree at most n. -/
inductive Trig {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) : (ℝ → E) → Prop
  | mode {k : ℤ} (hk : k.natAbs ≤ n) (c : ℂ) (v : E) :
      Trig n (fun t => (oscK k t * c).re • v)
  | add {f g : ℝ → E} :
      Trig n f → Trig n g → Trig n (fun t => f t + g t)

/-! ## Oscillatory factors -/

variable {n m : ℕ} {k l : ℤ}

@[simp] theorem oscK_zero (t : ℝ) : oscK 0 t = 1 := by simp [oscK]
@[simp] theorem oscK_at_zero (k : ℤ) : oscK k 0 = 1 := by simp [oscK]

@[simp] theorem oscK_ne_zero (k : ℤ) (t : ℝ) : oscK k t ≠ 0 :=
  exp_ne_zero _

theorem oscK_add (k : ℤ) (s t : ℝ) :
    oscK k (s + t) = oscK k s * oscK k t := by
  rw [oscK, ofReal_add, mul_add, exp_add]; rfl

theorem oscK_mul (k l : ℤ) (t : ℝ) :
    oscK k t * oscK l t = oscK (k + l) t := by
  simp only [oscK, Int.cast_add, mul_add, add_mul, exp_add]

@[simp] theorem oscK_neg (k : ℤ) (t : ℝ) :
    oscK k (-t) = oscK (-k) t := by
  simp [oscK]

@[simp] theorem conj_oscK (k : ℤ) (t : ℝ) :
    conj (oscK k t) = oscK (-k) t := by
  simp [oscK, ← exp_conj]

@[simp] theorem star_oscK (k : ℤ) (t : ℝ) :
    star (oscK k t) = oscK (-k) t :=
  conj_oscK k t

@[simp] theorem norm_oscK (k : ℤ) (t : ℝ) : ‖oscK k t‖ = 1 := by
  simp [oscK, norm_exp]

theorem oscK_pi (k : ℤ) : oscK k π = (-1 : ℂ) ^ k := by
  rw [oscK, show I * k * (π : ℂ) = k * (π * I) from by ring, exp_int_mul, exp_pi_mul_I]

theorem periodic_oscK (k : ℤ) : Periodic (oscK k) (2 * π) := by
  have h : oscK k (2 * π) = 1 := by
    rw [oscK, ← exp_int_mul_two_pi_mul_I k]
    congr 1; push_cast; ring
  intro t
  rw [oscK_add, h, mul_one]

theorem contDiff_oscK (k : ℤ) {r : WithTop ℕ∞} : ContDiff ℝ r (oscK k) :=
  (contDiff_const.mul ofRealCLM.contDiff).cexp

theorem continuous_oscK (k : ℤ) : Continuous (oscK k) :=
  (contDiff_oscK k (r := ∞)).continuous

theorem hasDerivAt_oscK (k : ℤ) (t : ℝ) :
    HasDerivAt (oscK k) (I * k * oscK k t) t := by
  rw [mul_comm]
  have h := ((ofRealCLM.hasDerivAt (x := t)).const_mul (I * k)).cexp
  simpa only [ofRealCLM_apply, ofReal_one, mul_one] using! h

theorem circleMean_oscK (k : ℤ) :
    circleMean (oscK k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst k
    rw [show oscK 0 = fun _ => 1 from funext oscK_zero, circleMean_const]
  have h := circleMean_zero_of_hasDerivAt (periodic_oscK k)
    (g := fun t => I * k * oscK k t) (continuous_const.mul (continuous_oscK k)) (hasDerivAt_oscK k)
  rw [circleMean_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hk))

/-! ## Harmonic coefficients -/

section
variable {f g : ℝ → ℂ}

theorem harm_congr (h : ∀ t, f t = g t) (k : ℤ) :
    harm k f = harm k g :=
  congrArg (harm k) (funext h)

theorem harm_zero (k : ℤ) : harm k (fun _ => 0) = 0 := by simp [harm]

theorem harm_add (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    harm k (fun t => f t + g t) = harm k f + harm k g := by
  simp only [harm, mul_add]
  exact circleMean_add ((continuous_oscK _).mul hf) ((continuous_oscK _).mul hg)

theorem harm_sum {s : Finset ι} {u : ι → ℝ → ℂ}
    (hu : ∀ i ∈ s, Continuous (u i)) (k : ℤ) :
    harm k (fun t => ∑ i ∈ s, u i t) = ∑ i ∈ s, harm k (u i) := by
  simp only [harm, Finset.mul_sum]
  refine circleMean_sum (h := fun i t => oscK _ t * u i t) ?_
  exact fun i hi => (continuous_oscK _).mul (hu i hi)

theorem harm_mul_const (f : ℝ → ℂ) (c : ℂ) (k : ℤ) :
    harm k (fun t => f t * c) = harm k f * c := by
  simp only [harm, ← mul_assoc]
  exact circleMean_mul_const _ _

theorem harm_const_mul (c : ℂ) (f : ℝ → ℂ) (k : ℤ) :
    harm k (fun t => c * f t) = c * harm k f := by
  simp_rw [mul_comm c]
  exact harm_mul_const _ _ _

theorem harm_smul (c : ℝ) (f : ℝ → ℂ) (k : ℤ) :
    harm k (fun t => c • f t) = c • harm k f := by
  simp only [real_smul, harm_const_mul]

theorem harm_neg (f : ℝ → ℂ) (k : ℤ) :
    harm k (fun t => -f t) = -harm k f := by
  simpa only [neg_one_mul] using harm_const_mul (-1) f k

theorem harm_sub (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    harm k (fun t => f t - g t) = harm k f - harm k g := by
  simpa only [sub_eq_add_neg, harm_neg] using harm_add (g := fun t => -g t) hf hg.neg k

theorem harm_oscK (k l : ℤ) :
    harm k (oscK l) = if k = l then 1 else 0 := by
  simp only [harm, oscK_mul, circleMean_oscK, neg_add_eq_zero]

theorem harm_const (c : ℂ) (k : ℤ) :
    harm k (fun _ => c) = if k = 0 then c else 0 := by
  simpa only [oscK_zero, one_mul, harm_oscK, ite_mul, zero_mul] using harm_mul_const (oscK 0) c k

theorem harm_freq_zero (f : ℝ → ℂ) : harm 0 f = circleMean f := by simp [harm]

theorem harm_modulate (f : ℝ → ℂ) (l k : ℤ) :
    harm k (fun t => oscK l t * f t) = harm (k - l) f := by
  simp only [harm, ← mul_assoc, oscK_mul, show -(k - l) = -k + l by abel]

theorem harm_shift (hf : Periodic f (2 * π)) (s : ℝ) (k : ℤ) :
    harm k (fun t => f (t + s)) = oscK k s * harm k f := by
  unfold harm
  have h : Periodic (fun t => oscK (-k) t * f t) (2 * π) :=
    (periodic_oscK _).mul hf
  rw [← circleMean_add_right h s, ← circleMean_const_mul]
  apply circleMean_congr
  intro t
  rw [oscK_add, mul_assoc, mul_left_comm (oscK k s), ← mul_assoc (oscK k s),
    oscK_mul, add_neg_cancel, oscK_zero, one_mul]

theorem harm_conj (hf : Continuous f) (k : ℤ) :
    harm k (fun t => conj (f t)) = conj (harm (-k) f) := by
  unfold harm
  let L := conjCLE.toContinuousLinearMap
  change _ = L _
  rw [← circleMean_clm L (f := fun t => oscK (- -k) t * f t) ((continuous_oscK _).mul hf)]
  refine circleMean_congr fun t => ?_
  change _ = conj (_ * _)
  rw [map_mul, conj_oscK, neg_neg]

theorem harm_hasDerivAt (hf : Periodic f (2 * π)) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) (k : ℤ) :
    harm k g = I * k * harm k f := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  unfold harm
  rw [← circleMean_const_mul, ← sub_eq_zero, ← circleMean_sub]
  · apply circleMean_zero_of_hasDerivAt ((periodic_oscK (-k)).mul hf)
    · exact ((continuous_oscK _).mul hg).sub (continuous_const.mul ((continuous_oscK _).mul cf))
    · intro t
      have h := (hasDerivAt_oscK (-k) t).mul (hd t)
      convert! h using 1
      push_cast; ring
  · exact (continuous_oscK _).mul hg
  · exact continuous_const.mul ((continuous_oscK _).mul cf)

theorem harm_deriv (hf : Periodic f (2 * π)) (hc : ContDiff ℝ 1 f) (k : ℤ) :
    harm k (deriv f) = I * k * harm k f :=
  harm_hasDerivAt hf hc.continuous_deriv_one (fun t => (hc.differentiable one_ne_zero t).hasDerivAt) k

end

section
variable {f g : ℝ → ι → ℝ}

theorem harmon_add (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    harmon k (fun t => f t + g t) = harmon k f + harmon k g := by
  ext i : 1
  simp only [Pi.add_apply, harmon, ofReal_add]
  exact harm_add (continuous_ofReal.comp ((continuous_apply i).comp hf))
    (continuous_ofReal.comp ((continuous_apply i).comp hg)) k

theorem harmon_neg (f : ℝ → ι → ℝ) (k : ℤ) :
    harmon k (fun t => -f t) = -harmon k f := by
  ext i : 1
  simp only [Pi.neg_apply, harmon, ofReal_neg, harm_neg]

theorem harmon_sub (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    harmon k (fun t => f t - g t) = harmon k f - harmon k g := by
  simpa only [sub_eq_add_neg, harmon_neg] using harmon_add hf (g := fun t => -g t) hg.neg k

theorem harmon_smul (a : ℝ) (f : ℝ → ι → ℝ) (k : ℤ) :
    harmon k (fun t => a • f t) = a • harmon k f := by
  ext i : 1
  simp only [Pi.smul_apply, harmon, smul_eq_mul, real_smul, ofReal_mul, harm_const_mul]

theorem harmon_zero (k : ℤ) :
    harmon k (fun _ => (0 : ι → ℝ)) = 0 := by
  ext i : 1
  simp [harmon, harm_zero]

theorem harmon_shift (hf : Periodic f (2 * π)) (s : ℝ) (k : ℤ) :
    harmon k (fun t => f (t + s)) = oscK k s • harmon k f := by
  funext i
  exact harm_shift (f := fun t => f t i) (hf.comp (fun x => (x i : ℂ))) _ _

theorem harmon_freq_neg (hf : Continuous f) (k : ℤ) :
    harmon (-k) f = star (harmon k f) := by
  funext i
  have cf : Continuous (fun t => (f t i : ℂ)) :=
    (continuous_ofReal.comp ((continuous_apply i).comp hf))
  simpa only [conj_ofReal, neg_neg] using! harm_conj cf (-k)

variable [Fintype ι]

theorem harmon_freq_zero (hf : Continuous f) (i : ι) :
    harmon 0 f i = circleMean f i := by
  rw [harmon, harm_freq_zero]
  exact circleMean_clm (ofRealCLM.comp (ContinuousLinearMap.proj i)) hf

theorem harmon_hasDerivAt (hf : Periodic f (2 * π)) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) (k : ℤ) :
    harmon k g = (I * k) • harmon k f := by
  funext i
  let L : (ι → ℝ) →L[ℝ] ℂ := ofRealCLM.comp (ContinuousLinearMap.proj i)
  exact harm_hasDerivAt (hf.comp L) (L.continuous.comp hg)
    (fun t => L.hasFDerivAt.comp_hasDerivAt t (hd t)) k

theorem harmon_deriv (hf : Periodic f (2 * π)) (hc : ContDiff ℝ 1 f) (k : ℤ) :
    harmon k (deriv f) = (I * k) • harmon k f :=
  harmon_hasDerivAt hf hc.continuous_deriv_one (fun t => (hc.differentiable one_ne_zero t).hasDerivAt) k

end

namespace Trig

variable {E F G : Type*}

/-! ## Trigonometric profiles: elementary closure properties -/

section

variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F]
variable [AddCommGroup G] [Module ℝ G]
variable {f g : ℝ → E}

theorem congr (hf : Trig n f) (e : ∀ t, f t = g t) : Trig n g :=
  funext e ▸ hf

theorem mono (hf : Trig n f) (hn : n ≤ m) : Trig m f := by
  induction hf with
  | mode hk c v => exact mode (hk.trans hn) c v
  | add _ _ ih ig => exact ih.add ig

theorem const (v : E) : Trig n (fun _ => v) :=
  (mode (n := n) (k := 0) (by simp) 1 v).congr fun t => by simp

theorem zero : Trig n (fun _ => (0 : E)) :=
  const 0

theorem sum {s : Finset ι} {u : ι → ℝ → E}
    (hu : ∀ i ∈ s, Trig n (u i)) : Trig n (fun t => ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem map (hf : Trig n f) (L : E →ₗ[ℝ] F) : Trig n (fun t => L (f t)) := by
  induction hf with
  | mode hk c v => simpa only [map_smul] using mode hk c (L v)
  | add _ _ ih ig => simp only [map_add]; exact ih.add ig

theorem neg (hf : Trig n f) : Trig n (fun t => -f t) :=
  hf.map (-LinearMap.id)

theorem sub (hf : Trig n f) (hg : Trig n g) : Trig n (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

theorem const_smul {R : Type*} [Monoid R] [DistribMulAction R E] [SMulCommClass R ℝ E]
    (a : R) (hf : Trig n f) : Trig n (fun t => a • f t) :=
  hf.map { toFun := (a • ·), map_add' := smul_add a, map_smul' := fun r x => smul_comm a r x }

theorem smul_const {u : ℝ → ℝ} (hu : Trig n u) (v : E) : Trig n (fun t => u t • v) :=
  hu.map (LinearMap.id.smulRight v)

theorem prodMk {u : ℝ → F} (hf : Trig n f) (hu : Trig n u) :
    Trig n (fun t => (f t, u t)) :=
  ((hf.map (LinearMap.inl ℝ E F)).add (hu.map (LinearMap.inr ℝ E F))).congr fun _ =>
    Prod.ext (add_zero _) (zero_add _)

theorem fst {u : ℝ → E × F} (hu : Trig n u) : Trig n (fun t => (u t).1) :=
  hu.map (LinearMap.fst ℝ _ _)

theorem snd {u : ℝ → E × F} (hu : Trig n u) : Trig n (fun t => (u t).2) :=
  hu.map (LinearMap.snd ℝ _ _)

theorem periodic (hf : Trig n f) : Periodic f (2 * π) := by
  induction hf with
  | mode hk c v => intro t; dsimp only; rw [periodic_oscK _ t]
  | add _ _ ih ig => exact ih.add ig

theorem shift (hf : Trig n f) (s : ℝ) : Trig n (fun t => f (t + s)) := by
  induction hf with
  | @mode k hk c v =>
    simp only [oscK_add, mul_assoc]
    exact mode hk (oscK k s * c) v
  | add _ _ ih ig => exact ih.add ig

variable {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
variable {h : ℝ → ∀ i, X i}

theorem eval (hh : Trig n h) (i : ι) : Trig n (fun t => h t i) :=
  hh.map (LinearMap.proj i)

private theorem pi_finite [Fintype ι] (hh : ∀ i, Trig n (fun t => h t i)) : Trig n h := by
  classical
  let u (i : ι) (t : ℝ) := LinearMap.single ℝ X i (h t i)
  exact (sum (s := Finset.univ) (u := u) (fun i _ => (hh i).map (LinearMap.single ℝ X i))).congr
    fun t => Finset.univ_sum_single (h t)

theorem re {u : ℝ → ℂ} (hu : Trig n u) : Trig n (fun t => (u t).re) :=
  hu.map reCLM.toLinearMap

theorem ofReal {u : ℝ → ℝ} (hu : Trig n u) : Trig n (fun t => (u t : ℂ)) :=
  hu.map ofRealCLM.toLinearMap

theorem osc (hk : k.natAbs ≤ n) : Trig n (oscK k) := by
  refine ((mode hk 1 (1 : ℂ)).add (mode hk (-I) I)).congr fun t => ?_
  simp [real_smul]

private theorem re_mul_re (x y : ℂ) :
    x.re * y.re = (x * y * (2 : ℂ)⁻¹).re + (x * conj y * (2 : ℂ)⁻¹).re := by
  simp; ring

theorem map₂ {u : ℝ → F} (hf : Trig n f) (hu : Trig m u) (L : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    Trig (n + m) (fun t => L (f t) (u t)) := by
  induction hf with
  | add _ _ ih ig => simp only [map_add, LinearMap.add_apply]; exact ih.add ig
  | @mode k hk c v =>
    induction hu with
    | add _ _ ih ig => simp only [map_add]; exact ih.add ig
    | @mode l hl d w =>
      have ha := (Int.natAbs_add_le k l).trans (Nat.add_le_add hk hl)
      have hs := (Int.natAbs_sub_le k l).trans (Nat.add_le_add hk hl)
      refine ((mode ha (c * d * 2⁻¹) (L v w)).add
        (mode hs (c * conj d * 2⁻¹) (L v w))).congr fun t => ?_
      rw [map_smul L, LinearMap.smul_apply, map_smul, ← smul_assoc, smul_eq_mul, re_mul_re,
        ← add_smul, map_mul, conj_oscK, sub_eq_add_neg, ← oscK_mul, ← oscK_mul]
      ac_rfl

theorem smul {u : ℝ → ℝ} (hu : Trig n u) (hf : Trig m f) :
    Trig (n + m) (fun t => u t • f t) :=
  hu.map₂ hf (LinearMap.lsmul ℝ E)

variable {R : Type*} [NonUnitalNonAssocRing R] [Module ℝ R]
  [SMulCommClass ℝ R R] [IsScalarTower ℝ R R] {u w : ℝ → R}

theorem mul (hu : Trig n u) (hw : Trig m w) :
    Trig (n + m) (fun t => u t * w t) :=
  hu.map₂ hw (LinearMap.mul ℝ R)

theorem mul_const (hu : Trig n u) (c : R) : Trig n (fun t => u t * c) :=
  hu.mul (m := 0) (const c)

theorem const_mul (hu : Trig n u) (c : R) : Trig n (fun t => c * u t) :=
  hu.map (LinearMap.mul ℝ R c)

end

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℝ → E}

theorem clm (hf : Trig n f) (L : E →L[ℝ] F) : Trig n (fun t => L (f t)) :=
  hf.map L.toLinearMap

theorem contDiff (hf : Trig n f) {r : WithTop ℕ∞} : ContDiff ℝ r f := by
  induction hf with
  | mode hk c v =>
    exact (reCLM.contDiff.comp ((contDiff_oscK _).mul contDiff_const)).smul contDiff_const
  | add _ _ ih ig => exact ih.add ig

theorem continuous (hf : Trig n f) : Continuous f :=
  (hf.contDiff (r := ∞)).continuous

theorem differentiable (hf : Trig n f) : Differentiable ℝ f :=
  (hf.contDiff (r := 1)).differentiable one_ne_zero

theorem deriv (hf : Trig n f) : Trig n (deriv f) := by
  induction hf with
  | @mode k hk c v =>
    refine (mode hk (I * k * c) v).congr fun t => ?_
    rw [show oscK k t * (I * k * c) = I * k * oscK k t * c by ac_rfl]
    exact ((reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_oscK k t).mul_const c)).smul_const v).deriv.symm
  | add hf hg ih ig =>
    exact (ih.add ig).congr fun t => (deriv_add (hf.differentiable t) (hg.differentiable t)).symm

end

/-! ## A common finite sampling formula

Extract a basis among the tuples `k ↦ oscK k t`.
-/

/-- Frequencies through degree n. -/
def freqs (n : ℕ) : Finset ℤ := Finset.Icc (-n) n

@[simp] theorem mem_freqs : k ∈ freqs n ↔ k.natAbs ≤ n := by
  rw [freqs, Finset.mem_Icc]; omega

structure Sample (n : ℕ) where
  Index : Type
  finite : Fintype Index
  node : Index → ℝ
  weight : Index → ℝ → ℝ
  trig : ∀ i, Trig n (weight i)
  osc : ∀ (k : ℤ), k.natAbs ≤ n → ∀ t, (∑ i, weight i t • oscK k (node i)) = oscK k t

attribute [instance] Sample.finite

private theorem exists_sampling {M : Type*} [AddCommGroup M] [Module ℝ M]
    [Module.Finite ℝ M] {v : ℝ → M} (hv : Trig n v) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → ℝ) (w : κ → ℝ → ℝ),
      (∀ i, Trig n (w i)) ∧ ∀ t, (∑ i, w i t • v (a i)) = v t := by
  obtain ⟨κ, a, -, hsp, hi⟩ := exists_linearIndependent' ℝ v
  have := hi.finite
  let := Fintype.ofFinite κ
  let M₀ := Submodule.span ℝ (Set.range (v ∘ a))
  let u (t : ℝ) : M₀ := ⟨v t, by
    unfold M₀
    rw [hsp]
    exact Submodule.subset_span ⟨t, rfl⟩⟩
  let b := Module.Basis.span hi
  refine ⟨κ, inferInstance, a, fun i t => b.coord i (u t), ?_, ?_⟩
  · intro i
    obtain ⟨L, hL⟩ := (b.coord i).exists_extend
    exact (hv.map L).congr fun t => LinearMap.congr_fun hL (u t)
  · intro t
    have h := congrArg M₀.subtype (b.sum_repr (u t))
    simp only [map_sum, map_smul, b, Module.Basis.span_apply] at h
    exact h

theorem exists_sample (n : ℕ) : Nonempty (Sample n) := by
  let v (t : ℝ) (i : ↥(freqs n)) := oscK i t
  have hv : Trig n v := pi_finite (fun i => osc (mem_freqs.mp i.property))
  obtain ⟨κ, fin, a, w, hw, he⟩ := exists_sampling hv
  refine ⟨κ, fin, a, w, hw, fun k hk t => ?_⟩
  have h := congrFun (he t) ⟨k, mem_freqs.mpr hk⟩
  rw [Finset.sum_apply] at h
  exact h

/-- A fixed, degree-dependent finite sampling scheme. -/
def sample (n : ℕ) : Sample n := Classical.choice (exists_sample n)

abbrev Index (n : ℕ) : Type := (sample n).Index

def node {n : ℕ} (i : Index n) : ℝ := (sample n).node i

def wt {n : ℕ} (i : Index n) : ℝ → ℝ := (sample n).weight i

theorem trig_wt (i : Index n) : Trig n (wt i) :=
  (sample n).trig i

section

variable [AddCommGroup E] [Module ℝ E] {f : ℝ → E}

/-- Sampling reconstruction, using only real weights independent of `E`. -/
theorem reconstruct (hf : Trig n f) (t : ℝ) :
    (∑ i : Index n, wt i t • f (node i)) = f t := by
  induction hf with
  | mode hk c v =>
    dsimp only
    rw [← (sample n).osc _ hk t]
    simp only [Finset.sum_mul, smul_mul_assoc, re_sum, smul_re,
      smul_eq_mul, Finset.sum_smul, mul_smul, node, wt]
  | add _ _ ih ig => simp only [smul_add, Finset.sum_add_distrib, ih, ig]

theorem of_reconstruct (hf : ∀ t, (∑ i : Index n, wt i t • f (node i)) = f t) :
    Trig n f := by
  let u (i : Index n) (t : ℝ) := wt i t • f (node i)
  have hu (i : Index n) : Trig n (u i) := (trig_wt i).smul_const _
  exact (sum (u := u) (s := Finset.univ) (fun i _ => hu i)).congr hf

theorem pi {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    {h : ℝ → ∀ i, X i} (hh : ∀ i, Trig n (fun t => h t i)) :
    Trig n h := by
  refine of_reconstruct fun t => funext fun i => ?_
  rw [Finset.sum_apply]
  exact (hh i).reconstruct t

theorem of_injective [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (hL : Injective L)
    (hf : Trig n (fun t => L (f t))) : Trig n f := by
  refine of_reconstruct fun t => hL ?_
  simp only [map_sum, map_smul]
  exact hf.reconstruct t

end

/-! ## Profiles with parameters -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℝ → E}

theorem of_tendsto {s : Filter ι} [s.NeBot] {u : ι → ℝ → E}
    (hu : ∀ᶠ i in s, Trig n (u i)) (ht : ∀ t, Tendsto (fun i => u i t) s (𝓝 (f t))) :
    Trig n f := by
  refine of_reconstruct fun t => tendsto_nhds_unique ?_ (ht t)
  have h : Tendsto (fun i => ∑ j : Index n, wt j t • u i (node j)) s
      (𝓝 (∑ j : Index n, wt j t • f (node j))) :=
    tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.smul (ht (node j)))
  exact h.congr' (hu.mono fun i hi => hi.reconstruct t)

theorem of_hasDerivAt {s : ℝ} {u : ℝ → ℝ → E} (hu : ∀ᶠ y in 𝓝 s, Trig n (u y))
    (hd : ∀ t, HasDerivAt (fun y => u y t) (f t) s) : Trig n f := by
  refine of_tendsto (s := 𝓝[≠] s) (u := fun y t => slope (fun r => u r t) s y) ?_
    (fun t => hasDerivAt_iff_tendsto_slope.mp (hd t))
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds] with y hy
  exact (hy.sub hu.self_of_nhds).const_smul _

theorem of_hasFDerivAt {x : F} {u : F → ℝ → E} {L : ℝ → F →L[ℝ] E}
    (hu : ∀ᶠ y in 𝓝 x, Trig n (u y))
    (hd : ∀ t, HasFDerivAt (fun y => u y t) (L t) x) : Trig n L := by
  refine of_reconstruct fun t => ?_
  have h : HasFDerivAt (fun y => ∑ i : Index n, wt i t • u y (node i))
      (∑ i : Index n, wt i t • L (node i)) x :=
    HasFDerivAt.fun_sum (fun i _ => (hd (node i)).const_smul (wt i t))
  refine h.unique ((hd t).congr_of_eventuallyEq ?_)
  exact hu.mono fun y hy => hy.reconstruct t

theorem contDiffAt_apply {x : F} {u : F → ℝ → E} {a : F → ℝ} {r : WithTop ℕ∞}
    (hu : ∀ᶠ y in 𝓝 x, Trig n (u y)) (hd : ∀ t, ContDiffAt ℝ r (fun y => u y t) x)
    (ha : ContDiffAt ℝ r a x) :
    ContDiffAt ℝ r (fun y => u y (a y)) x := by
  have h : ContDiffAt ℝ r (fun y => ∑ i : Index n, wt i (a y) • u y (node i)) x :=
    ContDiffAt.sum (fun i _ => ((trig_wt i).contDiff.contDiffAt.comp x ha).smul (hd _))
  exact h.congr_of_eventuallyEq (hu.mono fun y hy => (hy.reconstruct _).symm)

end

/-! ## Periodic primitives -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

private theorem exists_primitive (hf : Trig n f) :
    ∃ (v : E) (u : ℝ → E), Trig n u ∧ ∀ t, HasDerivAt u (f t - v) t := by
  induction hf with
  | @mode k hk c v =>
    by_cases h : k = 0
    · subst k
      exact ⟨c.re • v, _, zero, fun t => by
        simp only [oscK_zero, one_mul, sub_self]
        exact hasDerivAt_const _ _⟩
    refine ⟨0, _, mode hk ((I * k)⁻¹ * c) v, fun t => ?_⟩
    dsimp only
    have e : I * k * oscK k t * ((I * k)⁻¹ * c) = oscK k t * c := by
      rw [mul_comm (I * k) (oscK k t), mul_assoc, mul_inv_cancel_left₀]
      exact mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr h)
    rw [sub_zero, ← e]
    exact (reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_oscK k t).mul_const ((I * k)⁻¹ * c))).smul_const v
  | add _ _ ih ig =>
    obtain ⟨v, u, hu, hd⟩ := ih
    obtain ⟨v', u', hu', hd'⟩ := ig
    refine ⟨v + v', _, hu.add hu', fun t => ?_⟩
    dsimp only
    rw [add_sub_add_comm]
    exact (hd t).add (hd' t)

variable [CompleteSpace E]

theorem exists_antideriv (hf : Trig n f) :
    ∃ u : ℝ → E, Trig n u ∧ ∀ t, HasDerivAt u (f t - circleMean f) t := by
  obtain ⟨v, u, hu, hd⟩ := hf.exists_primitive
  have h := circleMean_zero_of_hasDerivAt (g := fun t => f t - v)
    hu.periodic (hf.continuous.sub continuous_const) hd
  rw [circleMean_sub hf.continuous continuous_const, circleMean_const] at h
  rw [sub_eq_zero.mp h]
  exact ⟨u, hu, hd⟩

theorem antideriv (hf : Trig n f) {g : ℝ → E} (hg : Periodic g (2 * π))
    (hd : ∀ t, HasDerivAt g (f t) t) : Trig n g := by
  obtain ⟨u, hu, hu'⟩ := hf.exists_antideriv
  have hzero (t : ℝ) : HasDerivAt (g - u) 0 t := by
    simpa only [circleMean_zero_of_hasDerivAt hg hf.continuous hd, sub_zero, sub_self] using
      (hd t).sub (hu' t)
  refine ((const ((g - u) 0)).add hu).congr fun t => ?_
  exact eq_sub_iff_add_eq.mp (is_const_of_deriv_eq_zero
    (fun t => (hzero t).differentiableAt) (fun t => (hzero t).deriv) 0 t)

end

/-! ## Fourier reconstruction -/

variable {f g : ℝ → ℂ}

/-- It suffices to treat complex harmonics and sums. -/
theorem complex_induction {P : (ℝ → ℂ) → Prop} (hf : Trig n f)
    (base : ∀ (k : ℤ), k.natAbs ≤ n → ∀ c, P (fun t => oscK k t * c))
    (plus : ∀ {u v}, Trig n u → Trig n v → P u → P v → P (fun t => u t + v t)) :
    P f := by
  induction hf with
  | @mode k hk c v =>
    have e : (fun t => (oscK k t * c).re • v) =
        (fun t => oscK k t * (c * (v / 2)) + oscK (-k) t * (conj c * (v / 2))) := by
      funext t
      rw [← mul_assoc, ← mul_assoc (oscK (-k) t), ← add_mul, ← conj_oscK, ← map_mul,
        add_conj, ofReal_mul, ofReal_ofNat, real_smul]
      ring
    rw [e]
    have hm : (-k).natAbs ≤ n := by simpa only [Int.natAbs_neg] using hk
    exact plus ((osc hk).mul_const _) ((osc hm).mul_const _) (base k hk _) (base _ hm _)
  | add hu hv ih ig => exact plus hu hv ih ig

theorem harm_eq_zero (hf : Trig n f) (hk : n < k.natAbs) : harm k f = 0 := by
  refine complex_induction (P := fun u => harm k u = 0) hf ?_ ?_
  · intro l hl c
    rw [harm_mul_const, harm_oscK, ite_eq_right, zero_mul]
    rintro rfl
    exact hk.not_ge hl
  · intro _ _ hu hv ih ig; rw [harm_add hu.continuous hv.continuous, ih, ig, add_zero]

theorem synth (hf : Trig n f) (t : ℝ) :
    (∑ k ∈ freqs n, oscK k t * harm k f) = f t := by
  refine complex_induction (P := fun u => (∑ k ∈ freqs n, oscK k t * harm k u) = u t) hf ?_ ?_
  · intro k hk c
    simp only [harm_mul_const, harm_oscK, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', mem_freqs, hk, ite_true]
  · intro _ _ hu hv ih ig
    simp only [harm_add hu.continuous hv.continuous, mul_add, Finset.sum_add_distrib, ih, ig]

theorem ext (hf : Trig n f) (hg : Trig m g)
    (he : ∀ k, harm k f = harm k g) : f = g := by
  funext t
  rw [← (hf.mono (le_max_left n m)).synth t, ← (hg.mono (le_max_right n m)).synth t]
  simp_rw [he]

theorem harm_sample (hf : Trig n f) (k : ℤ) :
    harm k f = ∑ i : Index n, harm k (fun t => wt i t) * f (node i) := by
  let h (i : Index n) (t : ℝ) := (wt i t : ℂ) * f (node i)
  have hsum := harm_sum (s := Finset.univ) (u := h)
    (fun i _ => ((trig_wt i).ofReal.mul_const _).continuous) k
  refine (harm_congr hf.reconstruct k).symm.trans (hsum.trans ?_)
  simp only [h, harm_mul_const]

theorem harm_hasDerivAt_param {s : ℝ} {u : ℝ → ℝ → ℂ}
    (hu : ∀ᶠ y in 𝓝 s, Trig n (u y))
    (hd : ∀ t, HasDerivAt (fun y => u y t) (f t) s) (k : ℤ) :
    HasDerivAt (fun y => harm k (u y)) (harm k f) s := by
  let c (i : Index n) := harm k (fun t => wt i t)
  have h : HasDerivAt (fun y => ∑ i, c i * u y (node i)) (∑ i, c i * f (node i)) s :=
    HasDerivAt.fun_sum (fun i _ => (hd (node i)).const_mul (c i))
  rw [(of_hasDerivAt hu hd).harm_sample k]
  exact h.congr_of_eventuallyEq (hu.mono fun y hy => hy.harm_sample k)

theorem of_harm_eq_zero (hf : Trig n f)
    (he : ∀ k : ℤ, m < k.natAbs → harm k f = 0) : Trig m f := by
  let h (k : ℤ) (t : ℝ) := oscK k t * harm k f
  refine (sum (u := h) (s := freqs n) ?_).congr hf.synth
  intro k _
  rcases le_or_gt k.natAbs m with hk | hk
  · exact (osc hk).mul_const _
  · simp only [h, he k hk, mul_zero]
    exact zero

/-- Convolution formula (finite on the left factor side). -/
theorem harm_mul (hf : Trig n f) (hg : Continuous g) (k : ℤ) :
    harm k (fun t => f t * g t) =
      ∑ l ∈ freqs n, harm l f * harm (k - l) g := by
  let h (l : ℤ) (t : ℝ) := harm l f * (oscK l t * g t)
  have hsum := harm_sum (s := freqs n) (u := h)
    (fun l _ => continuous_const.mul ((continuous_oscK l).mul hg)) k
  refine (harm_congr ?_ k).trans (hsum.trans ?_)
  · intro t
    simp only [h, ← mul_assoc, mul_comm (harm _ f) (oscK _ t), ← Finset.sum_mul, hf.synth]
  · simp only [h, harm_const_mul, harm_modulate]

variable {u v : ℝ → ι → ℝ}

theorem harmon_eq_zero (hu : Trig n u) (hk : n < k.natAbs) :
    harmon k u = 0 := funext fun i => (hu.eval i).ofReal.harm_eq_zero hk

theorem synth_harmon (hu : Trig n u) (t : ℝ) :
    (∑ k ∈ freqs n, oscK k t • harmon k u) = fun i => (u t i : ℂ) := by
  funext i
  rw [Finset.sum_apply]
  exact (hu.eval i).ofReal.synth t

theorem of_harmon_eq_zero (hu : Trig n u)
    (he : ∀ k : ℤ, m < k.natAbs → harmon k u = 0) : Trig m u := by
  refine pi fun i => ?_
  have h := (hu.eval i).ofReal.of_harm_eq_zero (m := m) (fun k hk => congrFun (he k hk) i)
  exact h.re

theorem harmon_sample (hu : Trig n u) (k : ℤ) (i : ι) :
    harmon k u i = ∑ l : Index n, harm k (fun t => wt l t) * u (node l) i :=
  (hu.eval i).ofReal.harm_sample k

theorem ext_harmon (hu : Trig n u) (hv : Trig m v)
    (he : ∀ k : ℤ, 0 ≤ k → harmon k u = harmon k v) : u = v := by
  have cu : Continuous u := continuous_pi fun i => (hu.eval i).continuous
  have cv : Continuous v := continuous_pi fun i => (hv.eval i).continuous
  funext t i
  refine ofReal_injective (congrFun ((hu.eval i).ofReal.ext (hv.eval i).ofReal ?_) t)
  intro k
  suffices harmon k u = harmon k v from congrFun this i
  rcases le_total 0 k with hk | hk
  · exact he k hk
  · rw [← neg_neg k, harmon_freq_neg cu, harmon_freq_neg cv, he _ (neg_nonneg.mpr hk)]

theorem harmon_hasDerivAt_param [Fintype ι] {s : ℝ} {U : ℝ → ℝ → ι → ℝ}
    (hu : ∀ᶠ y in 𝓝 s, Trig n (U y))
    (hd : ∀ t, HasDerivAt (fun y => U y t) (u t) s) (k : ℤ) :
    HasDerivAt (fun y => harmon k (U y)) (harmon k u) s := by
  refine hasDerivAt_pi.mpr fun i => ?_
  exact harm_hasDerivAt_param (u := fun y t => U y t i)
    (hu.mono fun y hy => (hy.eval i).ofReal)
    (fun t => ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_pi.mp (hd t) i)) k

end Trig

/-! ## Real monochromatic packets -/

/-- A real pair of opposite harmonics. The amplitude convention is the
coefficient of the positive harmonic (for positive k). -/
def carrier (k : ℤ) (A : ι → ℂ) (t : ℝ) (i : ι) : ℝ :=
  2 * (oscK k t * A i).re

section

variable (k : ℤ) (A B : ι → ℂ)

theorem ofReal_carrier (t : ℝ) (i : ι) :
    (carrier k A t i : ℂ) =
      oscK k t * A i + oscK (-k) t * conj (A i) := by
  rw [carrier, ← add_conj, map_mul, conj_oscK]

@[simp] theorem carrier_zero (t : ℝ) : carrier k (0 : ι → ℂ) t = 0 := by
  funext i; simp [carrier]

theorem carrier_add (t : ℝ) :
    carrier k (A + B) t = carrier k A t + carrier k B t := by
  funext i
  simp only [Pi.add_apply, carrier, mul_add, add_re]

theorem carrier_smul (r t : ℝ) :
    carrier k (r • A) t = r • carrier k A t := by
  funext i
  simp only [Pi.smul_apply, carrier, mul_smul_comm, smul_re]

theorem carrier_neg (t : ℝ) :
    carrier k (-A) t = -carrier k A t := by
  simpa only [neg_one_smul] using carrier_smul k A (-1) t

theorem carrier_shift (t s : ℝ) :
    carrier k A (t + s) = carrier k (oscK k s • A) t := by
  funext i
  rw [carrier, oscK_add, mul_assoc]
  rfl

theorem carrier_shift_pi (t : ℝ) :
    carrier k A (t + π) = ((-1 : ℝ) ^ k) • carrier k A t := by
  have e : oscK k π • A = ((-1 : ℝ) ^ k) • A := by
    funext i
    simp only [Pi.smul_apply, oscK_pi, real_smul, ofReal_zpow, ofReal_neg,
      ofReal_one, smul_eq_mul]
  rw [carrier_shift, e, carrier_smul]

theorem trig_carrier : Trig k.natAbs (carrier k A) :=
  Trig.pi fun i => ((Trig.osc (k := k) le_rfl).mul_const (A i)).re.const_mul 2

theorem harmon_carrier (l : ℤ) :
    harmon l (carrier k A) =
      (if l = k then A else 0) + (if l = -k then star A else 0) := by
  funext i
  simp only [harmon, ofReal_carrier, Pi.add_apply]
  rw [harm_add, harm_mul_const, harm_mul_const, harm_oscK, harm_oscK]
  · simp only [ite_mul, zero_mul, one_mul, ite_apply, Pi.zero_apply]
    rfl
  · exact (continuous_oscK _).mul continuous_const
  · exact (continuous_oscK _).mul continuous_const

theorem harmon_carrier_self (hk : k ≠ 0) :
    harmon k (carrier k A) = A := by
  rw [harmon_carrier, ite_eq_left rfl, ite_eq_right (show k ≠ -k by omega), add_zero]

theorem circleMean_carrier [Fintype ι] (hk : k ≠ 0) :
    circleMean (carrier k A) = 0 := by
  funext i
  apply ofReal_injective
  rw [← harmon_freq_zero (trig_carrier k A).continuous,
    harmon_carrier, ite_eq_right (Ne.symm hk), ite_eq_right (show 0 ≠ -k by omega)]
  simp

theorem hasDerivAt_carrier (t : ℝ) :
    HasDerivAt (carrier k A) (carrier k ((I * k) • A) t) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  simp only [carrier, Pi.smul_apply, smul_eq_mul]
  rw [show oscK k t * (I * k * A i) = I * k * oscK k t * A i by ac_rfl]
  exact (reCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_oscK k t).mul_const (A i))).const_mul 2

theorem deriv_carrier [Fintype ι] : deriv (carrier k A) = carrier k ((I * k) • A) :=
  funext fun t => (hasDerivAt_carrier k A t).deriv

/-- As linear map in the amplitude. -/
def carrierL (t : ℝ) : (ι → ℂ) →L[ℝ] ι → ℝ where
  toFun X := carrier k X t
  map_add' _ _ := carrier_add _ _ _ _
  map_smul' _ _ := carrier_smul _ _ _ _
  cont := continuous_pi fun i => continuous_const.mul
    (continuous_re.comp (continuous_const.mul (continuous_apply i)))

theorem carrierL_apply (t : ℝ) : carrierL k t A = carrier k A t := rfl

end

section

variable [Fintype ι]

omit [Fintype ι] in
theorem harmon_sum {J : Type*} {s : Finset J} {u : J → ℝ → ι → ℝ}
    (hu : ∀ j ∈ s, Continuous (u j)) (k : ℤ) :
    harmon k (fun t => ∑ j ∈ s, u j t) = ∑ j ∈ s, harmon k (u j) := by
  funext i
  simp only [harmon, Finset.sum_apply, ofReal_sum]
  exact harm_sum (u := fun j t => u j t i)
    (fun j hj => continuous_ofReal.comp ((continuous_apply i).comp (hu j hj))) k

theorem harmon_sum_carrier {s : Finset ℤ} (hs : ∀ k ∈ s, 0 < k) (A : ℤ → ι → ℂ)
    (hl : 0 ≤ l) :
    harmon l (fun t => ∑ k ∈ s, carrier k (A k) t) = if l ∈ s then A l else 0 := by
  rw [harmon_sum (fun k _ => (trig_carrier k (A k)).continuous)]
  simp only [harmon_carrier, Finset.sum_add_distrib, Finset.sum_ite_eq]
  have h : (∑ k ∈ s, if l = -k then star (A k) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ite_eq_right ?_
    exact ne_of_gt ((neg_neg_of_pos (hs k hk)).trans_le hl)
  rw [h, add_zero]

theorem Trig.sum_carrier {f : ℝ → ι → ℝ} (hf : Trig n f) (hz : circleMean f = 0)
    (t : ℝ) :
    (∑ k ∈ Finset.Ioc 0 (n : ℤ), carrier k (harmon k f) t) = f t := by
  let g (k : ℤ) := carrier k (harmon k f)
  let s := Finset.Ioc 0 (n : ℤ)
  have hg : Trig n (fun t => ∑ k ∈ s, g k t) := by
    refine Trig.sum (u := g) fun k hk => (trig_carrier k _).mono ?_
    obtain ⟨hk0, hkn⟩ := Finset.mem_Ioc.mp hk
    omega
  have h : harmon 0 f = 0 := by
    funext i; simp [harmon_freq_zero hf.continuous, hz]
  refine congrFun (hg.ext_harmon hf ?_) t
  intro l hl
  rw [harmon_sum_carrier (s := s) (fun _ hk => (Finset.mem_Ioc.mp hk).1) (fun k => harmon k f) hl]
  rcases hl.eq_or_lt with he | hp
  · subst l; simp [h]
  split_ifs with hn
  · rfl
  · exact (hf.harmon_eq_zero (by simp only [s, Finset.mem_Ioc] at hn; omega)).symm

end

/-! ## Centered trigonometric polynomials of definite parity -/

/-- A condition on oscillatory profiles at order n; degree bound m may be chosen large. -/
structure Musical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m n : ℕ) (f : ℝ → E) : Prop where
  trig : Trig m f
  mean : circleMean f = 0
  parity : ∀ t, f (t + π) = (-1 : ℝ) ^ n • f t

namespace Musical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : ℝ → E}

theorem mono (hf : Musical m n f) {l : ℕ} (hm : m ≤ l) : Musical l n f :=
  ⟨hf.trig.mono hm, hf.mean, hf.parity⟩

theorem of_pow_eq (hf : Musical m n f) {q : ℕ} (h : (-1 : ℝ) ^ n = (-1 : ℝ) ^ q) :
    Musical m q f :=
  ⟨hf.trig, hf.mean, fun t => by rw [hf.parity, h]⟩

theorem congr (hf : Musical m n f) (he : ∀ t, f t = g t) : Musical m n g :=
  funext he ▸ hf

theorem zero : Musical m n (fun _ => (0 : E)) :=
  ⟨.zero, circleMean_zero, fun _ => (smul_zero _).symm⟩

theorem add (hf : Musical m n f) (hg : Musical m n g) :
    Musical m n (fun t => f t + g t) where
  trig := hf.trig.add hg.trig
  mean := by rw [circleMean_add hf.trig.continuous hg.trig.continuous, hf.mean, hg.mean, add_zero]
  parity := fun t => by simp only [hf.parity, hg.parity, smul_add]

theorem neg (hf : Musical m n f) : Musical m n (fun t => -f t) where
  trig := hf.trig.neg
  mean := by rw [circleMean_neg, hf.mean, neg_zero]
  parity := fun t => by simp only [hf.parity, smul_neg]

theorem sub (hf : Musical m n f) (hg : Musical m n g) :
    Musical m n (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem const_smul (hf : Musical m n f) (a : ℝ) :
    Musical m n (fun t => a • f t) where
  trig := hf.trig.const_smul a
  mean := by rw [circleMean_smul, hf.mean, smul_zero]
  parity := fun t => by simp only [hf.parity]; exact smul_comm _ _ _

theorem sum {s : Finset ι} {u : ι → ℝ → E}
    (hu : ∀ i ∈ s, Musical m n (u i)) : Musical m n (fun t => ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem shift (hf : Musical m n f) (s : ℝ) :
    Musical m n (fun t => f (t + s)) where
  trig := hf.trig.shift s
  mean := (circleMean_add_right hf.trig.periodic s).trans hf.mean
  parity := fun t => by rw [add_right_comm, hf.parity]

theorem carrier_packet [Fintype ι] (hk : k ≠ 0)
    (hp : (-1 : ℝ) ^ k = (-1 : ℝ) ^ n) (A : ι → ℂ) :
    Musical k.natAbs n (carrier k A) :=
  ⟨trig_carrier k A, circleMean_carrier k A hk, fun t => by rw [carrier_shift_pi, hp]⟩

theorem harmon_eq_zero [Fintype ι] {u : ℝ → ι → ℝ}
    (hu : Musical m n u) (hp : (-1 : ℝ) ^ k ≠ (-1 : ℝ) ^ n) :
    harmon k u = 0 := by
  have h := harmon_shift hu.trig.periodic π k
  simp only [hu.parity, harmon_smul, oscK_pi] at h
  have e : (-1 : ℝ) ^ k • harmon k u = (-1 : ℝ) ^ n • harmon k u := by
    rw [h]
    funext i
    simp only [Pi.smul_apply, real_smul, ofReal_zpow, ofReal_neg, ofReal_one, smul_eq_mul]
  rw [← sub_eq_zero, ← sub_smul] at e
  exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hp)

/-- A centered, parity projected sampling weight. -/
def wt (n : ℕ) (i : Trig.Index m) (t : ℝ) : ℝ :=
  let a := Trig.wt i
  2⁻¹ * ((a t - circleMean a) + (-1 : ℝ) ^ n * (a (t + π) - circleMean a))

private theorem sign_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]; simp

private theorem symmetrize {a : ℝ → ℝ} (ha : Trig m a)
    (hz : circleMean a = 0) (n : ℕ) :
    Musical m n (fun t => 2⁻¹ * (a t + (-1 : ℝ) ^ n * a (t + π))) where
  trig := (ha.add ((ha.shift π).const_mul _)).const_mul _
  mean := by
    rw [circleMean_const_mul, circleMean_add, circleMean_const_mul,
      circleMean_add_right ha.periodic, hz, mul_zero, add_zero, mul_zero]
    · exact ha.continuous
    · exact continuous_const.mul (ha.shift π).continuous
  parity := fun t => by
    rw [add_assoc, ← two_mul, ha.periodic, smul_eq_mul,
      mul_left_comm ((-1) ^ n), mul_add ((-1) ^ n), ← mul_assoc ((-1) ^ n) ((-1) ^ n),
      sign_mul_self, one_mul, add_comm (a (t + π))]

theorem musical_wt (n : ℕ) (i : Trig.Index m) : Musical m n (wt n i) := by
  refine symmetrize ((Trig.trig_wt i).sub (.const _)) ?_ n
  rw [circleMean_sub (Trig.trig_wt i).continuous continuous_const, circleMean_const, sub_self]

variable [CompleteSpace E]

theorem clm [CompleteSpace F] (hf : Musical m n f) (L : E →L[ℝ] F) :
    Musical m n (fun t => L (f t)) where
  trig := hf.trig.clm L
  mean := by rw [circleMean_clm L hf.trig.continuous, hf.mean, map_zero]
  parity := fun t => by rw [hf.parity, map_smul]

theorem smul_const {a : ℝ → ℝ} (ha : Musical m n a) (v : E) :
    Musical m n (fun t => a t • v) :=
  ha.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

theorem of_antideriv (hf : Musical m n f) (hp : Periodic g (2 * π))
    (hz : circleMean g = 0) (hd : ∀ t, HasDerivAt g (f t) t) :
    Musical m n g := by
  have hg := hf.trig.antideriv hp hd
  refine ⟨hg, hz, fun t => ?_⟩
  let h (s : ℝ) := g (s + π) - (-1 : ℝ) ^ n • g s
  have hz' (s : ℝ) : HasDerivAt h 0 s := by
    have h1 : HasDerivAt (fun s => g (s + π)) ((-1 : ℝ) ^ n • f s) s := by
      simpa only [hf.parity, one_smul] using!
        (hd (s + π)).scomp s ((hasDerivAt_id' s).add_const π)
    simpa only [sub_self] using! h1.sub ((hd s).const_smul ((-1 : ℝ) ^ n))
  have he : h = fun _ => h t :=
    funext fun s => is_const_of_deriv_eq_zero (fun s => (hz' s).differentiableAt)
      (fun s => (hz' s).deriv) s t
  have hm : circleMean h = 0 := by
    unfold h
    rw [circleMean_sub, circleMean_smul, circleMean_add_right hp,
      hz, smul_zero, sub_self]
    · exact (hg.shift π).continuous
    · exact continuous_const.smul hg.continuous
  rw [he, circleMean_const] at hm
  exact sub_eq_zero.mp hm

theorem exists_antideriv (hf : Musical m n f) :
    ∃ g, Musical m n g ∧ ∀ t, HasDerivAt g (f t) t := by
  obtain ⟨g, hg, hd⟩ := hf.trig.exists_antideriv
  have hd' (t : ℝ) : HasDerivAt (fun s => g s - circleMean g) (f t) t := by
    simpa only [hf.mean, sub_zero] using (hd t).sub_const (circleMean g)
  refine ⟨_, hf.of_antideriv ((hg.sub (.const _)).periodic) ?_ hd', hd'⟩
  rw [circleMean_sub hg.continuous continuous_const, circleMean_const, sub_self]

theorem reconstruct (hf : Musical m n f) (t : ℝ) :
    (∑ i : Trig.Index m, wt n i t • f (Trig.node i)) = f t := by
  have hm : (∑ i : Trig.Index m, circleMean (Trig.wt i) • f (Trig.node i)) = 0 := by
    have e := circleMean_sum (s := Finset.univ)
      (h := fun i : Trig.Index m => fun t => Trig.wt i t • f (Trig.node i))
      (fun i _ => (Trig.trig_wt i).continuous.smul continuous_const)
    simp only [hf.trig.reconstruct, hf.mean, circleMean_smul_const] at e
    exact e.symm
  simp only [wt, mul_smul, add_smul, sub_smul, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hf.trig.reconstruct, hm, sub_zero, hf.parity]
  rw [← mul_smul ((-1) ^ n), sign_mul_self, one_smul, ← two_smul ℝ,
    ← mul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

theorem of_reconstruct
    (hf : ∀ t, (∑ i : Trig.Index m, wt n i t • f (Trig.node i)) = f t) :
    Musical m n f :=
  (sum (s := Finset.univ) (u := fun i t => wt n i t • f (Trig.node i))
    (fun i _ => (musical_wt n i).smul_const _)).congr hf

theorem of_tendsto {s : Filter ι} [s.NeBot] {u : ι → ℝ → E}
    (hu : ∀ᶠ i in s, Musical m n (u i))
    (ht : ∀ t, Tendsto (fun i => u i t) s (𝓝 (f t))) :
    Musical m n f := by
  refine of_reconstruct fun t => tendsto_nhds_unique ?_ (ht t)
  have h : Tendsto (fun i => ∑ j : Trig.Index m, wt n j t • u i (Trig.node j)) s
      (𝓝 (∑ j : Trig.Index m, wt n j t • f (Trig.node j))) :=
    tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.smul (ht (Trig.node j)))
  exact h.congr' (hu.mono fun i hi => hi.reconstruct t)

theorem deriv (hf : Musical m n f) : Musical m n (deriv f) :=
  of_tendsto (s := 𝓝[≠] (0 : ℝ))
    (u := fun s t => s⁻¹ • (f (t + s) - f t))
    (Eventually.of_forall fun s => ((hf.shift s).sub hf).const_smul _)
    (fun t => hasDerivAt_iff_tendsto_slope_zero.mp (hf.trig.differentiable t).hasDerivAt)

end Musical

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

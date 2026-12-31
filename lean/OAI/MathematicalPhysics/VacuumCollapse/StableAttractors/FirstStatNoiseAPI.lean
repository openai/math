module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.SafeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.PairMom
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Norm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobSchur -- internal
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts -- internal
import Mathlib.Probability.Distributions.Gaussian.Fernique -- internal
import Mathlib.Probability.Independence.InfinitePi -- internal
import Mathlib.Topology.PartitionOfUnity

-- internal

/-!
# Gaussian realization and selection

This file collects all the Gaussian estimates and
continuous selection in the abstract probability space (independent of the PDEs).
The main theorems are `wick1_ok` through `wick4_ok`, `safe_noise`, `safe_line`,
`safe_mix`, and `selection`.

* Cubature and Stein identity for a finite standard Gaussian.
* Tail self-improvement at fixed degree via interpolation on a circle pair of noises.
* Wick Gram bounds (order ≤4) by integration by parts; application to
  white estimates.
* Joint moment and covariance bounds, and line-integral concentration.
* Continuous selection over compact parameter sets by conditional
  expectations.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace First.Stat

open ProbabilityTheory MeasureTheory Filter
open Poly renaming Map → Deg -- internal

open Poly -- internal

variable {I J : Type} [Fintype I] [Fintype J] {n m : ℕ}
variable {f g : (I → ℝ) → ℝ}

-- begin internal

/-! ### Integration -/

theorem gridInt (j : I → Fin n) (z : Fin n → ℝ) :
    Integrable (fun x => gridWeight z x j) (gauss I) := by
  have hi (p : ℕ) : Integrable (fun x : ℝ => x^p) (gaussianReal 0 1) := by
    have hl : MemLp id p (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
    exact hl.integrable_norm_pow'.mono' (by fun_prop) (by simp)
  exact Integrable.fintype_prod (f := fun i x => weight z x (j i))
    (fun _ => integrable_finsetSum _ fun _ _ => (hi _).mul_const _)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Map.gaussInt (hf : Deg n f) : Integrable f (gauss I) := by
  classical
  rw [funext (hf.sep.interp (node_injective _))]
  exact integrable_finsetSum _ fun _ _ => (gridInt _ _).smul_const _

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Map.cubature [DecidableEq I] (hf : Deg n f) :
    ∫ x, f x ∂(gauss I) = ∑ j, (∫ x, gridWeight (node n) x j ∂(gauss I)) * f (node n ∘ j) := by
  conv_lhs => rw [funext (hf.sep.interp (node_injective _))]
  unfold gridInterp
  rw [integral_finsetSum _ (fun _ _ => (gridInt _ _).smul_const _)]
  simp [integral_mul_const]

/-! ### Gaussian integration by parts -/

omit [Fintype I] in
theorem dCoord (x v : I → ℝ) (i : I) : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)

namespace Density

def pdf (x : I → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 1 (x i)

theorem pos (x : I → ℝ) : 0 ≤ pdf x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg ..

theorem meas : Measurable (fun x : I → ℝ => ENNReal.ofReal (pdf x)) := by
  unfold pdf gaussianPDFReal; fun_prop

theorem law : gauss I = volume.withDensity (fun x => ENNReal.ofReal (pdf x)) := by
  apply Measure.pi_eq
  intro s hs
  have hi : Integrable pdf (volume : Measure (I → ℝ)) := Integrable.fintype_prod
    (f := fun _ => gaussianPDFReal 0 1) (fun _ => integrable_gaussianPDFReal ..)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (Eventually.of_forall pos),
    volume_pi, Measure.restrict_pi_pi]
  unfold pdf
  simp_rw [gaussianReal_apply_eq_integral _ one_ne_zero]
  rw [integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1)]
  exact ENNReal.ofReal_prod_of_nonneg fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

theorem integral : (∫ x, f x ∂(gauss I)) = ∫ x, pdf x * f x := by
  rw [law, integral_withDensity_eq_integral_toReal_smul meas (by simp)]
  simp [pos]

theorem int (hf : Deg n f) : Integrable (fun x => pdf x * f x) := by
  have h := hf.gaussInt
  rw [law, integrable_withDensity_iff_integrable_smul' meas (by simp)] at h
  simpa [pos] using h

theorem deriv (r x : I → ℝ) :
    HasLineDerivAt ℝ pdf (pdf x * (-(r ⬝ᵥ x))) x r := by
  have h (i : I) : HasDerivAt (fun t : ℝ => -(x i + t * r i)^2 / 2) (-(r i * x i)) 0 := by
    convert! ((dCoord x r i).pow 2).neg.div_const 2 using 1
    ring
  unfold HasLineDerivAt pdf gaussianPDFReal
  simp only [Finset.prod_mul_distrib, ← Real.exp_sum, NNReal.coe_one, mul_one, sub_zero,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  apply HasDerivAt.const_mul
  simpa [dotProduct] using (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).exp

end Density

theorem deg_dot (r : I → ℝ) : Deg 1 (fun x => r ⬝ᵥ x) :=
  Deg.of_linear (dotProductBilin ℝ ℝ r)

theorem delta_dot (r x v : I → ℝ) : delta (fun x => r ⬝ᵥ x) x v = r ⬝ᵥ v :=
  Deg.delta_of_linear (dotProductBilin ℝ ℝ r) x v

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Map.stein (hf : Deg n f) (r : I → ℝ) :
    ∫ x, (r ⬝ᵥ x) * f x ∂(gauss I) = ∫ x, delta f x r ∂(gauss I) := by
  rw [Density.integral, Density.integral]
  have e := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) ?_ (Density.int (hf.delta_dir r)) (Density.int hf)
    (fun x _ => Density.deriv r x) (fun x _ => hf.hasLineDerivAt x r)
  · simpa [mul_assoc, integral_neg] using e.symm
  · simpa [mul_assoc] using Density.int ((deg_dot r).neg.mul hf)

/-! ### Gaussian symmetries -/

namespace Gaussian

theorem select_mp {f : J → I} (hf : Function.Injective f) :
    MeasurePreserving (fun x j => x (f j)) (gauss I) (gauss J) := by
  refine ⟨by fun_prop, ?_⟩
  simpa only [Measure.infinitePi_eq_pi] using!
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => gaussianReal 0 1) hf

theorem curry_mp :
    MeasurePreserving (fun x i j => x (i, j)) (gauss (I × J)) (.pi fun _ => gauss J) := by
  refine ⟨by fun_prop, ?_⟩
  simpa only [Measure.infinitePi_eq_pi] using!
    Measure.infinitePi_map_curry (fun _ : I => fun _ : J => gaussianReal 0 1)

theorem dot_mp {a : J → ℝ} (ha : a ∈ weights J) :
    MeasurePreserving (fun x => ∑ j, a j * x j) (gauss J) (gaussianReal 0 1) := by
  have h : Measurable fun x : J → ℝ => ∑ j, a j * x j := by fun_prop
  refine ⟨h, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [charFun_apply_real, integral_map h.aemeasurable (by fun_prop)]
  unfold gauss
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum, ← mul_assoc]
  rw [integral_fintype_prod_eq_prod (fun j x => Complex.exp (t * a j * (x : ℝ) * Complex.I))]
  simp_rw [← Complex.ofReal_mul t, ← charFun_apply_real, charFun_gaussianReal]
  have ha' : ∑ j, (a j : ℂ)^2 = 1 := by exact_mod_cast (ha : ∑ j, (a j)^2 = 1)
  simp [← Complex.exp_sum, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, ha']

theorem mix_mp {a : J → ℝ} (ha : a ∈ weights J) :
    MeasurePreserving (mix a) (gauss (J × I)) (gauss I) :=
  (measurePreserving_pi _ _ (fun _ : I => dot_mp ha)).comp
    (curry_mp.comp (select_mp Prod.swap_injective))

theorem rotate_mp (θ : ℝ) :
    MeasurePreserving (ContinuousLinearMap.rotation θ)
      ((gauss I).prod (gauss I)) ((gauss I).prod (gauss I)) := by
  let μ := gaussianReal 0 1
  have h : MeasurePreserving (ContinuousLinearMap.rotation θ) (μ.prod μ) (μ.prod μ) :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self (by simp [μ]) θ⟩
  have h' := measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => μ) (fun _ => μ)
  exact h'.comp ((measurePreserving_pi _ _ (fun _ => h)).comp (h'.symm _))

/-- Resampling one block of the noise. -/
def paste [DecidableEq J] (j : J) (z : (I → ℝ) × (J × I → ℝ)) (p : J × I) : ℝ :=
  if p.1 = j then z.1 p.2 else z.2 p

theorem paste_mp [DecidableEq J] (j : J) :
    MeasurePreserving (paste j) ((gauss I).prod (gauss (J × I))) (gauss (J × I)) := by
  let f (p : J × I) : I ⊕ J × I := if p.1 = j then .inl p.2 else .inr p
  have hf : Function.Injective f := by rintro ⟨_, _⟩ ⟨_, _⟩; unfold f; split_ifs <;> simp_all
  convert! (select_mp hf).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ => gaussianReal 0 1)) using 1
  funext z p
  simp only [Function.comp_apply, f, paste]
  split <;> rfl

end Gaussian

-- end internal

section

variable {N : Scale} {I : ℋ Type} [∀ [Cur], Fintype I]

/-- Mixing independent noises with weights of unit length preserves safety. -/
public theorem safe_mix {J : ℋ Type} [∀ [Cur], Fintype J] {a : ℋ (J → ℝ)}
    (h : Ev (a ∈ weights J)) :
    Tendsto (fun x : ℋ (J × I → ℝ) => (mix a x : ℋ (I → ℝ)))
      (safe N (J × I)) (safe N I) := /-impl-/ by
  refine tendsto_iff_forall_eventually_mem.mpr ?_
  intro P hP
  obtain ⟨s, hs, hs'⟩ := safe_iff.mp hP
  refine safe_iff.mpr ⟨(mix a) ⁻¹' s, ?_, fun _ hx => hs' _ hx⟩
  refine negl_gauss hs ?_
  evt [h]
  exact ENNReal.toReal_mono (measure_ne_top _ _) ((Gaussian.mix_mp h).measure_preimage_le sᶜ)

end

-- begin internal

namespace Gaussian

/-! ### Tail self-improvement

If `|f x|` is very large, then *for every y*, one of boundedly many
rotation angles produces two large values simultaneously. By
rotation invariance, the measure of such x is bounded by a sum of
squares. To see the deterministic claim, use a finite node set
in a rational parameterization of rotations, arranged in rows.

1. In each row, interpolate the first output at angle zero
   (value `f x`). Pick a node with large first output.
2. Among the chosen nodes, one has large second output: interpolate
   the second output at angle −π/2 (again value `f x`).
-/

def D (t : ℝ) := 1 + t^2
def A (t : ℝ) := (1 - t^2) / D t
def B (t : ℝ) := 2*t / D t

theorem dpos (t : ℝ) : 0 < D t := by unfold D; positivity

omit [Fintype I] in
theorem circle (hf : Deg n f) (x y : I → ℝ) :
    Uni (4*n) (fun t => D t^n * f (A t • x + B t • y)) := by
  have hD : Uni 2 D := (Uni.const _).add (Uni.id.pow 2)
  have hw (j : Fin (n+1)) : Uni (2*n)
      (fun t => D t^n * weight (node n) (D t)⁻¹ j) := by
    unfold weight
    simp only [Finset.mul_sum, ← mul_assoc]
    apply Uni.sum
    intro i _
    have hi := (hD.pow (n-i.val)).mono (show 2*(n-i.val) ≤ 2*n by omega)
    refine (hi.smul_const (dual (node n) i j)).congr fun t => ?_
    rw [pow_sub₀ _ (dpos t).ne']
    · ring
    · omega
  let v (t : ℝ) := (1-t^2) • x + (2*t) • y
  have hv : Uni 2 v :=
    (((Uni.const _).sub (Uni.id.pow 2)).smul_const _).add
      (((Uni.id.const_smul 2).mono (by decide)).smul_const _)
  rw [show 4*n = 2*n + 2*n by omega]
  refine (Uni.sum Finset.univ (fun j _ => (hw j).mul (hf (hv.const_smul (node n j))))).congr ?_
  intro t
  have e : A t • x + B t • y = 0 + (D t)⁻¹ • v t := by
    simp [v, A, B, smul_add, smul_smul, div_eq_inv_mul]
  rw [e, hf.interp]
  simp [Finset.mul_sum, mul_assoc]

abbrev K (n : ℕ) := Fin (4*n+1)
abbrev Grid (n : ℕ) := K n × K n

def pt : Grid n ↪ ℝ := (Encodable.encode' _).trans (Infinite.natEmbedding ℝ)

def fee (t : ℝ) (σ : K n → Grid n) :=
  ∑ i, |weight (pt ∘ σ) t i * D (pt (σ i))^n|

def cost (n : ℕ) (t : ℝ) := ⨆ σ : K n → Grid n, fee t σ
def loss (n : ℕ) := max (cost n 0) (cost n (-1))

omit [Fintype I] in
theorem pick (hf : Deg n f) {T : ℝ} (hT : 0 ≤ T)
    (x y : I → ℝ) {σ : K n → Grid n} (hs : Function.Injective σ) (t : ℝ)
    (h : cost n t * T < |f (A t • x + B t • y)|) :
    ∃ i, T < |f (A (pt (σ i)) • x + B (pt (σ i)) • y)| := by
  by_contra! hb
  apply h.not_ge
  calc
    _ ≤ |D t^n * f (A t • x + B t • y)| := by
      rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_pow₀
        (le_add_of_nonneg_right (sq_nonneg t))).trans (le_abs_self _))
    _ ≤ fee t σ * T := by
      rw [(circle hf x y).interp (pt.injective.comp hs), fee, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [smul_eq_mul, ← mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_ciSup (Finite.bddAbove_range _) σ) hT

def θ (t : ℝ) := 2 * Real.arctan t

theorem angle (t : ℝ) : Real.cos (θ t) = A t ∧ Real.sin (θ t) = B t := by
  rw [θ, Real.cos_two_mul, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, A, B, D]
  constructor <;> field_simp <;> rw [Real.sq_sqrt (by positivity)]
  ring

theorem two_large (hf : Deg n f) {T : ℝ} (hT : 0 ≤ T)
    (x y : I → ℝ) (h : loss n * T < |f x|) :
    ∃ j : Grid n, let z := ContinuousLinearMap.rotation (θ (pt j)) (x, y)
      T < |f z.1| ∧ T < |f z.2| := by
  have h₁ : cost n 0 * T < |f x| := (mul_le_mul_of_nonneg_right (le_max_left ..) hT).trans_lt h
  have h₂ : cost n (-1) * T < |f x| :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) hT).trans_lt h
  choose j hj using fun i => pick hf hT x y (σ := fun k => (i, k))
    (fun _ _ e => congrArg Prod.snd e) 0 (by simpa [A, B, D] using h₁)
  obtain ⟨i, hi⟩ := pick hf hT y (-x) (σ := fun i => (i, j i))
    (fun _ _ e => congrArg Prod.fst e) (-1) (by norm_num [A, B, D]; exact h₂)
  refine ⟨(i, j i), ?_⟩
  rw [ContinuousLinearMap.rotation_apply, (angle _).1, (angle _).2]
  exact ⟨hj i, by simpa [add_comm] using hi⟩

def tail (f : (I → ℝ) → ℝ) (T : ℝ) := (gauss I).real {x | T < |f x|}

theorem square (hf : Deg n f) {T U : ℝ} (hT : 0 ≤ T) (h : loss n * T ≤ U) :
    tail f U ≤ (Fintype.card (Grid n) : ℝ) * (tail f T * tail f T) := by
  let μ := (gauss I).prod (gauss I)
  let S := {x | T < |f x|}
  let V (j : Grid n) := ContinuousLinearMap.rotation (θ (pt j)) ⁻¹' (S ×ˢ S)
  calc
    _ = μ.real ({x | U < |f x|} ×ˢ Set.univ) := by simp [tail, μ, Measure.real]
    _ ≤ μ.real (⋃ i, V i) := measureReal_mono fun ⟨x, y⟩ hx =>
      Set.mem_iUnion.mpr (two_large hf hT x y (h.trans_lt hx.1))
    _ ≤ ∑ i, μ.real (V i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Grid n, μ.real (S ×ˢ S) := by
      exact Finset.sum_le_sum fun i _ => ENNReal.toReal_mono (measure_ne_top _ _)
        ((rotate_mp _).measure_preimage_le _)
    _ = _ := by simp [S, μ, tail, Measure.real]

theorem markov (hf : Deg n f) {T : ℝ} (hT : 0 < T) :
    tail f T ≤ (∫ x, |f x| ∂(gauss I)) / T := by
  refine le_trans (measureReal_mono (show {x | T < |f x|} ⊆ {x | T ≤ |f x|} from
    fun x h => (show T < |f x| from h).le)) ?_
  exact (le_div_iff₀' hT).mpr (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hf.gaussInt.abs _)

/-- Tail amplification at the power scale. -/
theorem negl_tail {N : Scale} {I : ℋ Type} [∀ [Cur], Fintype I]
    {f : ℋ ((I → ℝ) → ℝ)} (hf : Ev (Deg n f)) {d : ℝ}
    (hi : N.Bd d (∫ x, |f x| ∂(gauss I))) (b : ℝ) (hb : d < b) :
    N.Negl (tail f (N.val ^ b)) := by
  obtain ⟨a, hda, hab⟩ := exists_between hb
  have h (k : ℕ) (c : ℝ) (hc : a < c) : N.Bd ((d-a)*2^k) (tail f (N.val ^ c)) := by
    induction k generalizing c with
    | zero =>
      exact bd_gauss ((hi.div (N.pow_mag c).2).mono (by rw [pow_zero, mul_one]; gcongr))
        (hf.mono fun h => markov h (Real.rpow_pos_of_pos N.pos c))
    | succ k ih =>
      obtain ⟨c', hac, hcc⟩ := exists_between hc
      have hx := ih c' hac
      refine bd_gauss (((N.const_bd (Fintype.card (Grid n) : ℝ)).mul (hx.mul hx)).mono
        (by rw [pow_succ]; exact (by ring : _ = _).le)) ?_
      have h0 := (N.const_bd (loss n)).mul (N.pow_mag c').1 _ (show 0+c' < c by simpa)
      evt [hf, h0]
      exact square hf (Real.rpow_nonneg N.pos.le c') ((le_abs_self _).trans h0)
  intro e
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (-e/(a-d)) one_lt_two
  exact (h k b hab).mono (by linarith only [(div_lt_iff₀ (sub_pos.mpr hda)).mp hk])

theorem safe_poly {N : Scale} {I : ℋ Type} [∀ [Cur], Fintype I]
    {f : ℋ ((I → ℝ) → ℝ)} (hf : Ev (Deg n f)) {d : ℝ}
    (hi : N.Bd d (∫ x, |f x| ∂(gauss I))) :
    ∀ᶠ x : ℋ (I → ℝ) in safe N I, N.Bd d (f x) :=
  safe_bd f (negl_tail hf hi)

end Gaussian

/-! ### Wick products

For the Wick polynomials of order n (here n ≤ 4) the Gram matrix has
absolute row sums at most n!. This gives the required second-moment
bound for arbitrary linear combinations. Combined with the factorization
in `WW` and the tail lemma it gives white realization.
-/

namespace Chaos

variable {A : Type} [Fintype A] {w : (I → ℝ) → A → ℝ}

def gram (w : (I → ℝ) → A → ℝ) (a b : A) : ℝ :=
  ∫ x, w x a * w x b ∂(gauss I)

structure Valid (n : ℕ) (w : (I → ℝ) → A → ℝ) : Prop where
  deg (a : A) : Deg n (fun x => w x a)
  row (a : A) : ∑ b, |gram w a b| ≤ n.factorial

section ladder

variable [DecidableEq I]

def e (i j : I) : ℝ := if i = j then 1 else 0

theorem dot (i : I) (x : I → ℝ) : e i ⬝ᵥ x = x i := by simp [e, dotProduct]

omit [Fintype I] [DecidableEq I] in
theorem coord (i : I) : Deg 1 (fun x : I → ℝ => x i) :=
  Deg.of_linear (.proj i : (I → ℝ) →ₗ[ℝ] ℝ)

theorem adjoint (hf : Deg n f) (hg : Deg m g) (i : I) :
    ∫ x, (x i * f x - delta f x (e i)) * g x ∂(gauss I) =
      ∫ x, f x * delta g x (e i) ∂(gauss I) := by
  have hi := ((hf.delta_dir (e i)).mul hg).gaussInt
  simp_rw [sub_mul, mul_assoc]
  rw [integral_sub (((coord i).mul (hf.mul hg)).gaussInt) hi]
  simp_rw [← dot i, (hf.mul hg).stein, hf.delta_mul hg]
  rw [integral_add hi (hf.mul (hg.delta_dir _)).gaussInt]
  exact add_sub_cancel_left ..

/-- Gram bound ladder step. Require the raising recursion (`hr`) and the
line-derivative formula dropping any index (`hd`); `p k` brings index `k`
to the front. Lowering one side of the Gram matrix by adjunction gives a
sum of permuted copies of the previous step, tensored with an identity. -/
theorem step (hw : Valid n w) {z : (I → ℝ) → I × A → ℝ}
    (hr : ∀ x i a, z x (i, a) = x i * w x a - delta (fun x => w x a) x (e i))
    (p : Fin (n+1) → Equiv.Perm (I × A))
    (hd : ∀ x v b, HasLineDerivAt ℝ (fun x => z x b)
      (∑ k, v (p k b).1 * w x (p k b).2) x v) :
    Valid (n+1) z := by
  have hz (b) : Deg (n+1) (fun x => z x b) := by
    rcases b with ⟨i, a⟩
    simp_rw [hr, Nat.add_comm n]
    exact ((coord i).mul (hw.deg a)).sub (((hw.deg a).delta_dir _).mono (by omega))
  refine ⟨hz, ?_⟩
  rintro ⟨i, a⟩
  let u (c : I × A) := e i c.1 * gram w a c.2
  have g (b) : gram z (i, a) b = ∑ k, u (p k b) := by
    unfold gram
    simp_rw [hr _ i a]
    rw [adjoint (hw.deg a) (hz b)]
    have d (x) := ((hz b).hasLineDerivAt x (e i)).unique (hd x (e i) b)
    simp_rw [d, Finset.mul_sum, mul_left_comm (w _ a) (e i _)]
    rw [integral_finsetSum _ (fun _ _ => ((hw.deg _).mul (hw.deg _)).gaussInt.const_mul _)]
    simp [u, gram, integral_const_mul]
  calc
    _ ≤ ∑ b, ∑ k, |u (p k b)| := Finset.sum_le_sum fun b _ => by
      rw [g]; exact Finset.abs_sum_le_sum_abs ..
    _ = ∑ _k : Fin (n+1), ∑ c, |u c| := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Equiv.sum_comp (p k) (fun c => |u c|)
    _ ≤ ∑ _k : Fin (n+1), (n.factorial : ℝ) := Finset.sum_le_sum fun _ _ => by
      simpa [u, e, Fintype.sum_prod_type_right, apply_ite] using hw.row a
    _ = _ := by simp [Nat.factorial_succ]

section
omit [Fintype I]

theorem w2 (x : I → ℝ) (a b) : wick2 x (a, b) = x a * x b - e a b := rfl

theorem w3 (x : I → ℝ) (a b c) :
    wick3 x (a, b, c) = x a * wick2 x (b, c) - (e a b * x c + e a c * x b) := by
  simp [wick3, e, sub_add_eq_sub_sub]

theorem w4 (x : I → ℝ) (a b c d) :
    wick4 x (a, b, c, d) = x a * wick3 x (b, c, d) -
      (e a b * wick2 x (c, d) + e a c * wick2 x (b, d) + e a d * wick2 x (b, c)) := by
  simp [wick4, e, sub_add_eq_sub_sub]

variable (x v : I → ℝ)

theorem d2 (a b) : HasDerivAt (fun t : ℝ => wick2 (x+t • v) (a, b))
    (v a * x b + v b * x a) 0 := by
  simp_rw [w2]
  convert! ((dCoord x v a).mul (dCoord x v b)).sub_const (e a b) using 1
  simp [mul_comm]

theorem d3 (a b c) : HasDerivAt (fun t : ℝ => wick3 (x+t • v) (a, b, c))
    (v a * wick2 x (b, c) + v b * wick2 x (a, c) + v c * wick2 x (a, b)) 0 := by
  simp_rw [w3]
  convert! ((dCoord x v a).mul (d2 x v b c)).sub
    (((dCoord x v c).const_mul (e a b)).add ((dCoord x v b).const_mul (e a c))) using 1
  simp [w2]
  ring

theorem d4 (a b c d) : HasDerivAt (fun t : ℝ => wick4 (x+t • v) (a, b, c, d))
    (v a * wick3 x (b, c, d) + v b * wick3 x (a, c, d) +
      v c * wick3 x (a, b, d) + v d * wick3 x (a, b, c)) 0 := by
  simp_rw [w4]
  convert! ((dCoord x v a).mul (d3 x v b c d)).sub
    ((((d2 x v c d).const_mul (e a b)).add ((d2 x v b d).const_mul (e a c))).add
      ((d2 x v b c).const_mul (e a d))) using 1
  simp [w3]
  ring

end

omit [Fintype I] [DecidableEq I] in
theorem delta1 (x v : I → ℝ) (a) :
    delta (fun x => wick1 x a) x v = v a :=
  Deg.delta_of_linear (.proj a) x v

omit [DecidableEq I] in
theorem valid1 : Valid 1 (I := I) wick1 := by
  classical
  have hd (a) : Deg 1 (fun x : I → ℝ => wick1 x a) := coord a
  have h (a b : I) : gram wick1 a b = e a b := by
    simpa [dot, delta1] using! (hd b).stein (e a)
  exact ⟨hd, fun a => by simp [h, e, apply_ite]⟩

def sw : Equiv.Perm (I × I × A) :=
  ⟨fun (a, b, c) => (b, a, c), fun (a, b, c) => (b, a, c), fun _ => rfl, fun _ => rfl⟩

def up (p : Equiv.Perm (I × A)) : Equiv.Perm (I × I × A) :=
  (Equiv.prodCongr (.refl _) p).trans sw

theorem valid2 : Valid 2 (I := I) wick2 := by
  refine step valid1 ?_ ![.refl _, .prodComm _ _] ?_
  · intro x i a
    rw [w2, delta1]
    rfl
  · rintro x v ⟨a, b⟩
    rw [Fin.sum_univ_two]
    exact d2 x v a b

theorem valid3 : Valid 3 (I := I) wick3 := by
  refine step valid2 ?_ ![.refl _, sw, up (.prodComm _ _)] ?_
  · rintro x i ⟨a, b⟩
    rw [w3, ((valid2.deg (a, b)).hasLineDerivAt x (e i)).unique (d2 x (e i) a b)]
  · rintro x v ⟨a, b, c⟩
    rw [Fin.sum_univ_three]
    exact d3 x v a b c

theorem valid4 : Valid 4 (I := I) wick4 := by
  refine step valid3 ?_ ![.refl _, sw, up sw, up (up (.prodComm _ _))] ?_
  · rintro x i ⟨a, b, c⟩
    rw [w4, ((valid3.deg (a, b, c)).hasLineDerivAt x (e i)).unique (d3 x (e i) a b c)]
  · rintro x v ⟨a, b, c, d⟩
    rw [Fin.sum_univ_four]
    exact d4 x v a b c d

end ladder

-- Schur bound by Gram row sums.

theorem moment (hw : Valid n w) (t : A → ℂ) :
    let q x := ‖∑ a, w x a • t a‖^2
    Deg (n+n) q ∧ ∫ x, q x ∂(gauss I) ≤ n.factorial * ∑ a, ‖t a‖^2 := by
  have hd (a b) : Deg (n+n) (fun x => w x a * w x b * inner ℝ (t a) (t b)) :=
    ((hw.deg a).mul (hw.deg b)).smul_const (inner ℝ (t a) (t b))
  intro q
  have e (x) : q x = ∑ a, ∑ b, w x a * w x b * inner ℝ (t a) (t b) := by
    unfold q
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  rw [funext e]
  refine ⟨Deg.sum _ (fun _ _ => Deg.sum _ (fun _ _ => hd _ _)), ?_⟩
  simp_rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => (hd _ _).gaussInt)),
    integral_finsetSum _ (fun _ _ => (hd _ _).gaussInt), integral_mul_const]
  have hs (a b) : |gram w a b| = |gram w b a| := by simp [gram, mul_comm]
  refine le_trans ?_ (schur_symm _ (by positivity) (fun _ _ => abs_nonneg _) hs
    (fun _ _ => hw.row _) (fun a => ‖t a‖))
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (abs_nonneg _)

-- A polynomial envelope for the squared output, simultaneous in the parameter:
-- the sum of squares of the tests on the raw feature columns.

theorem envelope (hw : Valid n w) {P : Type} {m : P → A → Unit → ℂ}
    {c : ℝ} (hm : WW c m) :
    ∃ q : (I → ℝ) → ℝ, Deg (n+n) q ∧ (∫ x, |q x| ∂(gauss I)) ≤ n.factorial * c^2 ∧
      ∀ x p, ‖∑ a, w x a * m p a ()‖^2 ≤ q x := by
  obtain ⟨J, _, u, T, hu, hT, he⟩ := hm
  let t j a := T (j, a) ()
  let v x j := ∑ a, w x a • t j a
  have hd (j) := moment hw (t j)
  refine ⟨fun x => ∑ j, ‖v x j‖^2, Deg.sum _ (fun j _ => (hd j).1), ?_, ?_⟩
  · have hv (x) : 0 ≤ ∑ j, ‖v x j‖^2 := by positivity
    simp_rw [abs_of_nonneg (hv _)]
    rw [integral_finsetSum _ (fun j _ => (hd j).1.gaussInt)]
    refine (Finset.sum_le_sum (fun j _ => (hd j).2)).trans ?_
    have h := pow_le_pow_left₀ (rss_nonneg _) ((rss_col T ()).trans hT) 2
    rw [rss_sq, Fintype.sum_prod_type] at h
    rw [← Finset.mul_sum]; gcongr
  · intro x p
    have e : (∑ a, w x a * m p a ()) = ∑ j, u p j * v x j := by
      simp_rw [he, v, t, Complex.real_smul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_left_comm]
    dsimp only
    rw [e, ← rss_sq]
    gcongr
    exact (norm_sum_mul_le ..).trans (mul_le_of_le_one_left (rss_nonneg _) (hu p))

end Chaos

section

variable {N : Scale} {d : ℝ} {I A : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Fintype A]

theorem safeEnvelope {P E : ℋ Type} [∀ [Cur], Norm E]
    (f : ℋ ((I → ℝ) → P → E)) {B : ℋ ℝ} (hB : N.Bd (2*d) B)
    (h : Ev (∃ q, Deg n q ∧ (∫ x, |q x| ∂(gauss I)) ≤ B ∧ ∀ x p, ‖f x p‖^2 ≤ q x)) :
    ∀ᶠ x : ℋ (I → ℝ) in safe N I, ∀ p : ℋ P, N.Bd d (f x p) := by
  obtain ⟨q, hq⟩ := Ev.exists_dep.mp h
  have hi : N.Bd (2*d) (∫ x, |q x| ∂(gauss I)) := by
    refine hB.mono_left ?_
    evt [hq]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    exact hq.2.1.trans (le_abs_self _)
  filter_upwards [Gaussian.safe_poly (hq.mono fun h => h.1) hi] with x hx
  intro p e he
  evt [hq, hx (e+e) (by linarith only [he])] with hq hx
  have hh := ((hq.2.2 x p).trans (le_abs_self _)).trans hx
  rw [Real.rpow_add N.pos, ← sq] at hh
  exact le_of_sq_le_sq hh (Real.rpow_nonneg N.pos.le e)

theorem Chaos.ok {w : ℋ ((I → ℝ) → A → ℝ)} (hw : ∀ [Cur], Chaos.Valid n w) : WickOK N w := by
  constructor
  intro P d m hm
  have hc := N.const_bd (n.factorial : ℝ)
  exact safeEnvelope (fun x p => ∑ a, w x a * m p a ())
    ((hc.mul ((N.pow_mag d).1.pow 2)).mono (by simp [mul_comm]))
    (hm.mono fun h => Chaos.envelope hw h)

end

-- end internal

public section

variable {N : Scale} {I : ℋ Type} [∀ [Cur], Fintype I]

theorem wick1_ok : WickOK N (ι := I) wick1 := /-impl-/ Chaos.ok Chaos.valid1

/-- Sup norm of all noise coordinates is subpower. -/
theorem safe_noise (h : Few N I) :
    ∀ᶠ x : ℋ (I → ℝ) in safe N I, N.Bd 0 x := /-impl-/
  wick1_ok.bd h

variable [∀ [Cur], DecidableEq I]

theorem wick2_ok : WickOK N (ι := I) wick2 := /-impl-/ Chaos.ok Chaos.valid2

theorem wick3_ok : WickOK N (ι := I) wick3 := /-impl-/ Chaos.ok Chaos.valid3

theorem wick4_ok : WickOK N (ι := I) wick4 := /-impl-/ Chaos.ok Chaos.valid4

end

-- begin internal

/-! ### Covariance and line concentration -/

-- Gaussian moments via integration by parts. `mean_pair` identifies them; `mixed` pays for
-- a *covariance* by one small cross pairing (and bounds ordinary moments as we go).

namespace Line

abbrev S := Set.Icc (0:ℝ) 1

section

variable {L : Type} (r s : L → I → ℝ)

def mono (l : List L) (x : I → ℝ) :=
  (l.map (fun i => r i ⬝ᵥ x)).prod

theorem mono_cons (i : L) (l) (x) :
    mono r (i::l) x = (r i ⬝ᵥ x) * mono r l x := by simp [mono]

theorem deg (l) : Deg l.length (mono r l) := by
  induction l with
  | nil => exact Deg.const 1
  | cons i l ih =>
    rw [funext (mono_cons r i l), List.length_cons, Nat.add_comm]
    exact (deg_dot _).mul ih

theorem derivative (l : List L) (x v : I → ℝ) :
    delta (mono r l) x v = ∑ j : Fin l.length, (v ⬝ᵥ r l[j]) * mono r (l.eraseIdx j) x := by
  induction l with
  | nil => simpa using! Deg.delta_const (1:ℝ) x v
  | cons i l ih =>
    rw [funext (mono_cons r i l), (deg_dot _).delta_mul (deg r l), delta_dot, ih]
    erw [Fin.sum_univ_succ (n := l.length)]
    simp [Finset.mul_sum, dotProduct_comm (r i) v, mono_cons, mul_left_comm]

def M (l u : List L) : ℝ :=
  ∫ x, mono r l x * mono s u x ∂(gauss I)

def mean (l : List L) : ℝ :=
  ∫ x, mono r l x ∂(gauss I)

theorem cons (i : L) (l u : List L) :
    M r s (i::l) u =
      (∑ j : Fin l.length, (r i ⬝ᵥ r l[j]) * M r s (l.eraseIdx j) u) +
      ∑ j : Fin u.length, (r i ⬝ᵥ s u[j]) * M r s l (u.eraseIdx j) := by
  unfold M
  simp_rw [mono_cons, mul_assoc, ((deg r l).mul (deg s u)).stein, (deg r l).delta_mul (deg s u)]
  rw [integral_add (((deg r l).delta_dir _).mul (deg s u)).gaussInt
    ((deg r l).mul ((deg s u).delta_dir _)).gaussInt]
  simp_rw [derivative, Finset.sum_mul, Finset.mul_sum, mul_assoc,
    mul_left_comm (mono r l _) (_ ⬝ᵥ _)]
  simp_rw [integral_finsetSum _ (fun _ _ => ((deg r _).mul (deg s _)).gaussInt.const_mul _),
    integral_const_mul]

theorem mean_cons (i) (l : List L) : mean r (i::l) =
    ∑ j : Fin l.length, (r i ⬝ᵥ r l[j]) * mean r (l.eraseIdx j) := by
  simpa [M, mono, mean] using cons r r i l []

theorem mean_nil : mean r [] = 1 := by simp [mean, mono]

theorem mean_pair (l : List L) :
    mean r l = PairMom (fun i j => r i ⬝ᵥ r j) l := by
  induction l using PairMom.induct with
  | case1 => rw [mean_nil, PairMom_nil]
  | case2 i l ih => simp_rw [mean_cons, PairMom_cons, ih]

def cov (l u : List L) := M r s l u - mean r l * mean s u

theorem cov_cons (i) (l u : List L) :
    cov r s (i::l) u =
      (∑ j : Fin l.length, (r i ⬝ᵥ r l[j]) * cov r s (l.eraseIdx j) u) +
      ∑ j : Fin u.length, (r i ⬝ᵥ s u[j]) * M r s l (u.eraseIdx j) := by
  unfold cov
  rw [cons, mean_cons, Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  abel

end

section
variable {N : Scale} {I : ℋ Type} [∀ [Cur], Fintype I] {L : Type}
  {r s : ℋ (L → I → ℝ)}

theorem mean_bd (hr : ∀ i j, N.Bd 0 (r i ⬝ᵥ r j))
    (l : List L) : N.Bd 0 (mean r l) := by
  induction l using PairMom.induct with
  | case1 => simpa only [mean_nil] using N.const_bd (1 : ℝ)
  | case2 i l ih =>
    simp only [mean_cons]
    exact Scale.Bd.sum _ (fun j _ => ((hr _ _).mul (ih j)).mono (by simp))

theorem mixed (hr : ∀ i j, N.Bd 0 (r i ⬝ᵥ r j))
    (hs : ∀ i j, N.Bd 0 (s i ⬝ᵥ s j)) (hx : ∀ i j, N.Bd 0 (r i ⬝ᵥ s j))
    {D : ℋ ℝ} (hc : ∀ i j, N.g.Dom (r i ⬝ᵥ s j) D)
    (l u : List L) : N.Bd 0 (M r s l u) ∧ N.g.Dom (cov r s l u) D := by
  induction l using (measure List.length).wf.induction generalizing u with
  | h l ih =>
    cases l with
    | nil =>
      have e : ∀ [Cur], M r s [] u = mean s u := by simp [M, mono, mean]
      simp only [cov, e, mean_nil, one_mul, sub_self]
      exact ⟨mean_bd hs u, Gauge.Dom.zero⟩
    | cons i l =>
      have ih₁ (j : Fin l.length) :=
        ih (l.eraseIdx j) (Nat.lt_succ_of_le (List.length_eraseIdx_le ..)) u
      have ih₂ := ih l (Nat.lt_succ_self _)
      constructor
      · simp only [cons]
        exact (Scale.Bd.sum _ (fun j _ => ((hr _ _).mul (ih₁ j).1).mono (by simp))).add
          (Scale.Bd.sum _ (fun _ _ => ((hx _ _).mul (ih₂ _).1).mono (by simp)))
      · simp only [cov_cons]
        refine (Gauge.Dom.sum _ (fun j _ => ?_)).add (Gauge.Dom.sum _ (fun j _ => ?_))
        · simpa only [Real.rpow_zero, one_mul] using (hr i l[j]).dom.mul (ih₁ j).2
        · simpa only [Real.rpow_zero, mul_one] using (hc i u[j]).mul (ih₂ (u.eraseIdx j)).1.dom

end

theorem comm_int (f : ℝ → (I → ℝ) → ℝ)
    (hd : ∀ t, Deg n (f t)) (hc : ∀ x, ContinuousOn (f · x) S) :
    ∫ x, ∫ t in (0:ℝ)..1, f t x ∂volume ∂(gauss I) =
      ∫ t in (0:ℝ)..1, ∫ x, f t x ∂(gauss I) := by
  classical
  have hi (x) : IntervalIntegrable (f · x) volume 0 1 :=
    (hc x).intervalIntegrable_of_Icc zero_le_one
  rw [(Deg.interval (fun t _ => hd t) hi).cubature]
  simp_rw [(hd _).cubature,
    intervalIntegral.integral_finsetSum (fun _ _ => (hi _).const_mul _),
    intervalIntegral.integral_const_mul]

theorem var (f : ℝ → (I → ℝ) → ℝ)
    (hd : ∀ t, Deg n (f t)) (hc : ∀ x, ContinuousOn (f · x) S) :
    let F x := ∫ t in (0:ℝ)..1, f t x
    Deg n F ∧ ∫ x, (F x)^2 ∂(gauss I) =
      ∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, ∫ x, f t x * f s x ∂(gauss I) := by
  intro F
  have hF : Deg n F := Deg.interval (fun t _ => hd t)
    (fun x => (hc x).intervalIntegrable_of_Icc zero_le_one)
  refine ⟨hF, ?_⟩
  have ei := comm_int _ (fun t => (hd t).mul hF) (fun x => (hc x).mul continuousOn_const)
  simp only [intervalIntegral.integral_mul_const] at ei
  simp only [sq]
  refine ei.trans (intervalIntegral.integral_congr fun t _ => ?_)
  simpa only [intervalIntegral.integral_const_mul] using
    comm_int _ (fun s => (hd t).mul (hd s)) (fun x => continuousOn_const.mul (hc x))

theorem err {L : Type} (r s : L → I → ℝ) (l : List L) (V : ℝ) :
    ∫ x, (mono r l x - V) * (mono s l x - V) ∂(gauss I) =
      cov r s l l + (mean r l - V) * (mean s l - V) := by
  have h₁ := ((deg r l).mul (deg s l)).gaussInt
  have h₂ := (deg r l).gaussInt.mul_const V
  have h₃ := (deg s l).gaussInt.const_mul V
  have h₄ : Integrable (fun _ => V*V) (gauss I) := integrable_const _
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub (h₁.sub' h₂) (h₃.sub' h₄), integral_sub h₁ h₂, integral_sub h₃ h₄]
  simp only [integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul,
    cov, M, mean]
  abel

variable {N : Scale} {d : ℝ}

/-- Charge an integral to a finite family of majorants with controlled L¹ costs. -/
theorem charge (f : ℋ (ℝ → ℝ)) (g : ℋ (J → ℝ → ℝ))
    (hg : Ev (∀ j, IntervalIntegrable (g j) volume 0 1))
    (hb : ∀ j, N.Bd d (∫ t in (0:ℝ)..1, |g j t|))
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ S) → ∀ D : ℋ ℝ, (∀ j, N.g.Dom (g j t) D) → N.g.Dom (f t) D) :
    N.Bd d (∫ t in (0:ℝ)..1, f t) := by
  apply Scale.Bd.of_dom
  refine Gauge.Dom.trans ?_ (Scale.Bd.sum Finset.univ (fun j _ => hb j)).dom
  let G : ℋ (ℝ → ℝ) := fun t => ∑ j, |g j t|
  intro e he
  have h : Ev (∀ t ∈ S, ‖f t‖ ≤ N.val ^ e * |G t|) := by
    refine Ev.forall_dep.mpr fun t => Ev.imp_iff.mpr fun ht => hf t ht _ (fun j => ?_) e he
    exact Gauge.Dom.of_le (Ev.all ((Finset.single_le_sum (f := fun i => |g i t|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (le_abs_self _)))
  evt [hg, h]
  have hi : IntervalIntegrable G volume 0 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ (fun j _ => (hg j).abs)
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    (hi.const_mul (N.val ^ e))).trans ?_
  · refine Eventually.of_forall fun t ht => ?_
    have : 0 ≤ G t := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    simpa [abs_of_nonneg this] using h t (Set.Ioc_subset_Icc_self ht)
  · unfold G
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun j _ => (hg j).abs)]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg N.pos.le _)

theorem line_var {I : ℋ Type} [∀ [Cur], Fintype I]
    (f : ℋ (ℝ → (I → ℝ) → ℝ))
    (hf : Ev ((∀ t, Deg n (f t)) ∧ ∀ x, ContinuousOn (f · x) S))
    (hb : ∀ t : ℋ ℝ, Ev (t ∈ S) →
      N.Bd (2*d) (∫ s in (0:ℝ)..1, ∫ x, f t x * f s x ∂(gauss I))) :
    ∀ᶠ x : ℋ (I → ℝ) in safe N I, N.Bd d (∫ t in (0:ℝ)..1, f t x) := by
  have h₂ : N.Bd (2*d) (∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, ∫ x, f t x * f s x ∂(gauss I)) :=
    charge _ (fun (_ : Unit) _ => N.val ^ (2*d))
      (Ev.all fun _ => intervalIntegrable_const)
      (fun _ => by simpa using (N.pow_mag (2*d)).1.norm)
      (fun t ht _ h => (hb t ht).dom.trans (h ()))
  refine (safeEnvelope (n := n*2) (fun x (_ : Unit) => ∫ t in (0:ℝ)..1, f t x)
    h₂ ?_).mono fun _ hx => hx ()
  evt [hf]
  obtain ⟨hd, he⟩ := var f hf.1 hf.2
  exact ⟨_, hd.pow 2, by simpa using he.le, by simp⟩

end Line

-- end internal

open Line in -- internal
/-- High-probability line-moment estimate. The line fields are linear in the noise.
We suppose all covariances are subpower (`hp`); with the first line point fixed and the
second varying, covariance is small in L¹ (`hcross`). Also, the moment predicted by
the same-point covariances is uniformly close to the target `V` (`hmean`).
Here “small” and “close” are for the intended use with `d` negative. -/
public theorem safe_line {N : Scale} {I : ℋ Type} [∀ [Cur], Fintype I] {k : ℕ}
    (R : ℋ (Fin k → ℝ → I → ℝ)) (V : ℋ ℝ) (d : ℝ)
    (hc : Ev (∀ i, ContinuousOn (R i) (Set.Icc 0 1)))
    (hp : ∀ (i j : Fin k) (t s : ℋ ℝ), Ev (t ∈ Set.Icc (0:ℝ) 1) → Ev (s ∈ Set.Icc (0:ℝ) 1) →
      N.Bd 0 (R i t ⬝ᵥ R j s))
    (hcross : ∀ (i j : Fin k) (t : ℋ ℝ), Ev (t ∈ Set.Icc (0:ℝ) 1) →
      N.Bd (2*d) (∫ s in (0:ℝ)..1, |R i t ⬝ᵥ R j s|))
    (hmean : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc (0:ℝ) 1) →
      N.Bd d (PairMom (fun i j => R i t ⬝ᵥ R j t) (List.finRange k) - V)) :
    ∀ᶠ x : ℋ (I → ℝ) in safe N I,
      N.Bd d ((∫ t in (0:ℝ)..1, ∏ i, (R i t ⬝ᵥ x)) - V) := /-impl-/ by
  let l := List.finRange k
  let r : ℋ (ℝ → Fin k → I → ℝ) := fun t i => R i t
  let m : ℋ (ℝ → (I → ℝ) → ℝ) := fun t => mono (r t) l
  have e : ∀ [Cur] t x, m t x = ∏ i, (R i t ⬝ᵥ x) := by
    simp [m, r, l, mono, List.finRange, List.prod_ofFn]
  have hm : Ev (∀ x, ContinuousOn (m · x) S) := by
    evt [hc]
    intro x
    simp_rw [e]; unfold dotProduct S; fun_prop
  refine (line_var (n := l.length) (N := N) (d := d) (fun t x => m t x - V)
    (hm.mono fun h => ⟨fun _ => (deg _ _).sub (.const _), fun x => (h x).sub continuousOn_const⟩)
    ?_).mono (fun x hx => hx.congr ?_)
  swap
  · evt [hm]
    rw [intervalIntegral.integral_sub ((hm x).intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const]
    simp [e]
  intro t ht
  -- Integrate in s, charging to cross pairings and to the constant.
  let g : ℋ (Option (Fin k × Fin k) → ℝ → ℝ) := fun p s =>
    p.elim (N.val ^ (2*d)) (fun q => R q.1 t ⬝ᵥ R q.2 s)
  refine charge _ g ?_ ?_ ?_
  · evt [hc]
    rintro (_ | p)
    · exact intervalIntegrable_const
    · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      simp only [g, Option.elim_some, dotProduct]
      fun_prop
  · rintro (_ | p)
    · simpa [g] using (N.pow_mag (2*d)).1.norm
    · exact hcross _ _ _ ht
  intro s hs D h
  unfold m
  simp_rw [err, mean_pair]
  apply Gauge.Dom.add
  · exact (mixed (fun i j => hp i j t t ht ht) (fun i j => hp i j s s hs hs)
      (fun i j => hp i j t s ht hs) (fun i j => h (some (i, j))) l l).2
  · exact (((hmean t ht).mul (hmean s hs)).mono (show d+d ≤ 2*d by rw [two_mul])).dom.trans
      (h none)

-- begin internal

/-! ### Continuous selection

Assign noises to all vertices of the integer lattice. In each cell we assume one can
use any noise tuple outside a bad set (probability sufficiently small depending only on
dimension); failures in nearby cells need not be independent, because the cells can
share vertices.

We use a local lemma (argue by conditional expectations). Assign one color class at
a time, the color of a vertex being its vector of coordinate parities. Each cell contains
just one vertex of each color. And each vertex sits in only a bounded number of cells;
assign its noise keeping conditional failure probabilities small in those cells.
-/

namespace Selection

open Gaussian

theorem slice {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set (X × Y)} {b : ℝ} (h : (μ.prod ν).real A < b) :
    ∃ x, ν.real (Prod.mk x ⁻¹' A) < b := by
  by_contra! hall
  apply h.not_ge
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [← measure_toMeasurable A, Measure.prod_apply (measurableSet_toMeasurable ..)]
  calc
    _ = ∫⁻ _, ENNReal.ofReal b ∂μ := by simp
    _ ≤ _ := lintegral_mono fun x => ((ENNReal.ofReal_le_iff_le_toReal
      (measure_ne_top _ _)).mpr (hall x)).trans
      (measure_mono (Set.preimage_mono (subset_toMeasurable _ _)))

def eta (J : Type) [Fintype J] (n : ℕ) : ℝ := (Fintype.card J : ℝ)⁻¹ ^ n

section

variable [Nonempty J]

/-- Fix a vertex. Index incident cells by the vertex's position j in the cell.
In the product of a single noise and a noise tuple, consider the union of bad events:
replacing slot j of the tuple by the single noise gives a bad tuple for cell j.
Pick a good slice y. We lose at most a factor equal to the number of colors. -/
theorem pick [DecidableEq J] {B : J → Set (J × I → ℝ)}
    (h : ∀ j, (gauss (J × I)).real (B j) < eta J (n+1)) :
    ∃ y, ∀ j, (gauss (J × I)).real {x | paste j (y, x) ∈ B j} < eta J n := by
  have hu : ((gauss I).prod (gauss (J × I))).real (⋃ j, paste j ⁻¹' B j) < eta J n := by
    calc
      _ ≤ _ := measureReal_iUnion_fintype_le _
      _ < ∑ _ : J, eta J (n+1) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
        (ENNReal.toReal_mono (measure_ne_top _ _) ((paste_mp j).measure_preimage_le _)).trans_lt
          (h j)
      _ = _ := by simp [eta, pow_succ', Fintype.card_ne_zero]
  obtain ⟨y, hy⟩ := slice hu
  refine ⟨y, fun j => lt_of_le_of_lt (measureReal_mono ?_) hy⟩
  exact fun _ hx => Set.mem_iUnion.mpr ⟨j, hx⟩

variable {V : Type} [AddCommGroup V] (s : J → V) (color : V → J)
  (hc : ∀ c, Function.Injective (fun j => color (c + s j)))

include hc

/-- Assign colors in T; in each cell there is *some* way to complete the remaining
colors to avoid the bad set for that cell. -/
theorem fill (T : Finset J) {B : V → Set (J × I → ℝ)}
    (h : ∀ c, (gauss (J × I)).real (B c) < eta J T.card) :
    ∃ a : V → I → ℝ, ∀ c, ∃ x ∉ B c, ∀ j, color (c + s j) ∈ T →
      ∀ i, x (j, i) = a (c + s j) i := by
  classical
  induction T using Finset.induction generalizing B with
  | empty =>
    refine ⟨0, fun c => ?_⟩
    have hne : B c ≠ Set.univ := by intro e; simpa [e, eta] using h c
    obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hne
    exact ⟨x, hx, by simp⟩
  | @insert d T hd ih =>
    simp_rw [Finset.card_insert_of_notMem hd] at h
    -- Assign y at vertices of color d; in each cell the remaining colors
    -- should now avoid the corresponding slice B'.
    choose y hy using fun v => pick (fun j => h (v - s j))
    choose k hk using fun c => (Finite.injective_iff_surjective.mp (hc c)) d
    let v c := c + s (k c)
    let B' c := {x | paste (k c) (y (v c), x) ∈ B c}
    obtain ⟨a, ha⟩ := ih (B := B') (fun c => by simpa [v] using hy (v c) (k c))
    refine ⟨fun w => if color w = d then y w else a w, fun c => ?_⟩
    obtain ⟨x, hx, hxa⟩ := ha c
    refine ⟨paste (k c) (y (v c), x), hx, fun j hj i => ?_⟩
    by_cases hjk : j = k c
    · simp [paste, hjk, hk, v]
    · have hne : color (c + s j) ≠ d := fun e => hjk (hc c (e.trans (hk c).symm))
      simp [paste, hjk, hne, hxa j ((Finset.mem_insert.mp hj).resolve_left hne)]

theorem assign {B : V → Set (J × I → ℝ)}
    (h : ∀ c, (gauss (J × I)).real (B c) < eta J (Fintype.card J)) :
    ∃ a : V → I → ℝ, ∀ c, (fun p => a (c + s p.1) p.2) ∉ B c := by
  obtain ⟨a, ha⟩ := fill s color hc Finset.univ h
  refine ⟨a, fun c => ?_⟩
  obtain ⟨x, hx, he⟩ := ha c
  convert hx using 2
  exact funext fun ⟨j, i⟩ => (he j (Finset.mem_univ _) i).symm

end

theorem uniform {Y : Type} [PseudoMetricSpace Y] [CompactSpace Y]
    {U : Set (Y × (I → ℝ))} (ho : IsOpen U) {b : ℝ} (hb : 0 < b)
    (hu : ∀ y, (gauss (J × I)).real {x | ∀ a ∈ weights J, (y, mix a x) ∈ U}ᶜ < b) :
    ∃ δ > (0:ℝ), ∀ T : Set Y, (∀ y ∈ T, ∀ z ∈ T, dist y z < δ) →
      (gauss (J × I)).real {x | ∀ y ∈ T, ∀ a ∈ weights J, (y, mix a x) ∈ U}ᶜ < b := by
  choose K hK hc hp using fun y => gauss_compact (hu y)
  have hop (z) : IsOpen {y | ∀ p ∈ weights J ×ˢ K z, (y, mix p.1 p.2) ∈ U} := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    exact ((compact_weights J).prod (hc z)).eventually_forall_of_forall_eventually
      (fun p h => (ho.preimage (continuous_fst.prodMk
        (continuous_mix.comp continuous_snd))).mem_nhds (hy p h))
  obtain ⟨δ, hd, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ hop
    (fun z _ => Set.mem_iUnion.mpr ⟨z, fun p h => hK z h.2 p.1 h.1⟩)
  refine ⟨δ, hd, fun T hT => ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simpa
  obtain ⟨w, hw⟩ := h z trivial
  refine lt_of_le_of_lt (measureReal_mono (Set.compl_subset_compl.mpr ?_)) (hp w)
  exact fun x hx y hy a ha => hw (hT y hy z hz) (a, x) ⟨ha, hx⟩

-- Geometry of the grid

abbrev X (d : ℕ) := Fin d → ℝ
abbrev Z (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

def cell (x : X d) : Z d := fun i => ⌊x i⌋
def point (v : Z d) : X d := fun i => v i
def shift (j : Corner d) : Z d := fun i => if j i then 1 else 0
def vertex (x : X d) (j : Corner d) : Z d := cell x + shift j
def color (v : Z d) : Corner d := fun i => decide (v i % 2 = 1)

set_option backward.isDefEq.respectTransparency.types false in
theorem colored (c : Z d) : Function.Injective (fun j => color (c + shift j)) := by
  intro j k e
  ext i
  have hi := congrFun e i
  simp only [color, Pi.add_apply, shift, decide_eq_decide] at hi
  revert hi
  cases j i <;> cases k i <;> simp <;> omega

theorem small {x y : X d} (h : cell x = cell y) : dist x y < 1 := by
  refine (dist_pi_lt_iff zero_lt_one).mpr fun i => ?_
  unfold cell at h
  have hx := Int.floor_eq_iff.mp (congrFun h i)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hx, Int.floor_le (y i), Int.lt_floor_add_one (y i)]

theorem identify {x : X d} {v : Z d} (h : dist x (point v) < 1) : ∃ j, vertex x j = v := by
  refine ⟨fun i => decide (⌊x i⌋ < v i), ?_⟩
  ext i
  have hi := (dist_pi_lt_iff zero_lt_one).mp h i
  simp only [point, Real.dist_eq, abs_lt] at hi
  have h₁ : ⌊x i⌋ < v i + 1 := Int.floor_lt.mpr (by push_cast; linarith only [hi])
  have h₂ : v i - 1 ≤ ⌊x i⌋ := Int.le_floor.mpr (by push_cast; linarith only [hi])
  simp only [vertex, Pi.add_apply, cell, shift, decide_eq_true_eq]
  split <;> omega

omit [Fintype I] in
/-- Interpolate by a spherical partition of unity on vertices of the grid. -/
theorem blend (a : Z d → I → ℝ) :
    ∃ f : X d → I → ℝ, Continuous f ∧ ∀ x, ∃ w ∈ weights (Corner d),
      f x = mix w (fun p => a (vertex x p.1) p.2) := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun v : Z d => Metric.ball (point v) 1) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨cell x, small (by ext; simp [cell, point])⟩)
  refine ⟨fun x i => ∑ᶠ v, Real.sqrt (ρ v x) * a v i, ?_, ?_⟩
  · refine continuous_pi fun i => continuous_finsum (fun v => by fun_prop) ?_
    exact ρ.locallyFinite.subset fun v x h e => h (by simp [e])
  intro x
  have sum (g : Z d → ℝ) (hg : ∀ v, ρ v x = 0 → g v = 0) :
      ∑ᶠ v, g v = ∑ j, g (vertex x j) := by
    have inj : Function.Injective (vertex x) := fun _ _ h => colored _ (congrArg color h)
    rw [← Finset.sum_image inj.injOn]
    apply finsum_eq_sum_of_support_subset
    intro v hv
    obtain ⟨j, e⟩ := identify (hρ v (subset_tsupport _ (show ρ v x ≠ 0 from mt (hg v) hv)))
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e⟩
  refine ⟨fun j => Real.sqrt (ρ (vertex x j) x), ?_, ?_⟩
  · simp only [weights, Set.mem_ofPred_eq, Real.sq_sqrt (ρ.nonneg _ _)]
    exact (sum _ (fun _ e => e)).symm.trans (ρ.sum_eq_one (Set.mem_univ x))
  · ext i; exact sum _ (fun _ e => by simp [e])

end Selection

-- end internal

open Selection in -- internal
/-- Continuous selection on compact S, if at each parameter a high-probability
event for a fixed number of noises allows every unit combination of them.
Openness only required relative to S; global continuous output. -/
public theorem selection (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧
    ∀ {I : Type} [Fintype I] {S : Set (Fin d → ℝ)}
      (U : Set ((Fin d → ℝ) × (I → ℝ))), IsCompact S →
      IsOpen {p : S × (I → ℝ) | (p.1.val, p.2) ∈ U} →
      (∀ y ∈ S, (gauss (Corner d × I)).real
        {x | ¬∀ a ∈ weights (Corner d), (y, mix a x) ∈ U} < η) →
      ∃ f : (Fin d → ℝ) → (I → ℝ), Continuous f ∧ ∀ y ∈ S, (y, f y) ∈ U := /-impl-/ by
  have hp : 0 < eta (Corner d) (Fintype.card (Corner d)) := by unfold eta; positivity
  refine ⟨_, hp, ?_⟩
  intro I _ S U hS ho hu
  let := isCompact_iff_compactSpace.mp hS
  obtain ⟨δ, hd, h⟩ := uniform ho hp (fun y => hu y y.2)
  let scale : X d → X d := (δ⁻¹ • ·)
  let patch (c : Z d) : Set S := {y | cell (scale y) = c}
  have hsmall (c : Z d) (y) (hy : y ∈ patch c) (z) (hz : z ∈ patch c) : dist y z < δ := by
    have hh := small (show cell (scale y) = cell (scale z) from Eq.trans hy (Eq.symm hz))
    simpa [Subtype.dist_eq, scale, dist_smul₀, abs_of_pos hd, inv_mul_lt_iff₀ hd] using hh
  obtain ⟨a, ha⟩ := assign shift color colored (fun c => h (patch c) (hsmall c))
  obtain ⟨f, hf, hm⟩ := blend a
  refine ⟨f ∘ scale, hf.comp (by unfold scale; fun_prop), fun y hy => ?_⟩
  obtain ⟨w, hw, e⟩ := hm (scale y)
  change (y, f (scale y)) ∈ U
  rw [e]
  exact not_not.mp (ha (cell (scale y))) ⟨y, hy⟩ rfl w hw

end First.Stat

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

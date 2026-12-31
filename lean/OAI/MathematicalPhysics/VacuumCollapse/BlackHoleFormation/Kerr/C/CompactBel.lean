module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactFrame
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Superenergy for higher curvature jets

This module gives the algebraic engine behind the compact-region currents
in the Kerr proof.

`bel n x y z u v` represents a bilinear pairing on covariant curvature
jets `u v : Tensor n` valued in symmetric tensors of rank 2n+4, tested
on copies of `x` and two additional vectors `y, z`. In particular:

* dominant property including strict timelike positivity;
* divergence ignores principal-part-good derivatives;
* Lorentz invariance, in the differentiated form used for
  divergence (strain only);
* growth/polarization estimate and recursion on product inputs,
  useful for estimating end fluxes.

Think of this as a symmetrized Senovilla-type generalization of Bel-Robinson.
We construct it by repeatedly adding one realified Weyl-spinor slot,
in a way that also handles adding a derivative index as a pair of slots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter

open SmoothBranching
open scoped SmoothBranching.RealArith

/-!
## Abstract superenergy generating functions

We first isolate positivity, divergence, covariance and growth
requirements for the diagonal polynomial, and develop polarization
and first-order identities generically.
-/

namespace Bel
open scoped SmoothBranching.TensorRing.Gen SmoothBranching.VRing

/-!
### From slope to growth

An elementary estimate for nonnegative energy polynomials. To avoid
combinatorial expansions, we give a closed class of functions with the
following property: large logarithmic derivative at 1 forces fast
forward growth. It suffices to start with nonnegative constants, then
iterate addition and multiplication by nonnegative constants and
by the identity.
-/

structure Ramp (f : ℝ → ℝ) : Prop where
  diff : DifferentiableAt ℝ f 1
  grow {z : ℝ} (hz : 2 ≤ z) (m j : ℕ) :
    z ^ m * ((j-m : ℝ) * f 1 + deriv f 1) ≤ z ^ j * f z

namespace Ramp

theorem pow_est {z : ℝ} (hz : 2 ≤ z) (m j : ℕ) :
    z ^ m * (j-m : ℝ) ≤ z ^ j := by
  have h0 : 0 ≤ z := by rarith [hz]
  rcases lt_or_ge j m with hj|hj
  · have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj.le
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 _) (by rarith [hj']))
      (pow_nonneg h0 _)
  induction j, hj using Nat.le_induction with
  | base => rarith [pow_nonneg h0 m]
  | succ j hj ih =>
    rw [pow_succ, Nat.cast_succ]
    have p := pow_le_pow_right₀ (by rarith [hz] : (1 : ℝ) ≤ z) hj
    rarith [ih, p, pow_nonneg h0 j * hz]

variable {f g : ℝ → ℝ}

theorem const {c : ℝ} (hc : 0 ≤ c) : Ramp fun _ => c where
  diff := differentiableAt_const _
  grow hz m j := by
    rw [deriv_const, add_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_est hz m j) hc

theorem add (hf : Ramp f) (hg : Ramp g) : Ramp fun z => f z + g z where
  diff := hf.diff.add hg.diff
  grow hz m j := by
    rw [deriv_fun_add hf.diff hg.diff]
    rarith [hf.grow hz m j, hg.grow hz m j]

theorem scale {c : ℝ} (hc : 0 ≤ c) (hf : Ramp f) : Ramp fun z => c * f z where
  diff := hf.diff.const_mul c
  grow hz m j := by
    rw [deriv_const_mul c hf.diff]
    rarith [hc * hf.grow hz m j]

theorem timesX (hf : Ramp f) : Ramp fun z => z * f z where
  diff := differentiableAt_id.mul hf.diff
  grow hz m j := by
    have h' : DifferentiableAt ℝ (fun y : ℝ => y) 1 := differentiableAt_id
    rw [deriv_fun_mul h' hf.diff, deriv_id'']
    have h := hf.grow hz m (j+1)
    rw [Nat.cast_add, Nat.cast_one, pow_succ] at h
    rarith [h]

end Ramp

/-!
### Generating function of the superenergy

We encode a symmetric degree-`k` tensor via its diagonal polynomial `q x`.
This avoids explicit symmetrization: we only need derivatives through order two.
-/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! #### A bit of directional calculus -/

def d (f : E → F) : E → E →L[ℝ] F := fderiv ℝ f
abbrev Smooth (f : E → F) := ContDiff ℝ ∞ f

theorem Smooth.step {f : E → F} (hf : Smooth f) : Smooth (d f) :=
  ContDiff.fderiv_right hf (by simp)

def Slope (x y : E) (f : E → F) (z : F) : Prop :=
  DifferentiableAt ℝ f x ∧ d f x y = z

theorem Smooth.test {f : E → F} (hf : Smooth f) (x y : E) :
    Slope x y f (d f x y) :=
  ⟨ContDiff.differentiable hf (by simp) x, rfl⟩

namespace Slope

variable {x y : E} {f g : E → F} {u v : F}

theorem unique (hf : Slope x y f u) (hg : Slope x y g v)
    (h : ∀ t, f t = g t) : u = v :=
  hf.2.symm.trans ((congrArg (d · x y) (funext h)).trans hg.2)

theorem add (hf : Slope x y f u) (hg : Slope x y g v) :
    Slope x y (fun t => f t + g t) (u + v) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [← hf.2, ← hg.2]
  exact congrArg (fun L : E →L[ℝ] F => L y) (fderiv_add hf.1 hg.1)

theorem scale (c : ℝ) (hf : Slope x y f u) : Slope x y (fun t => c • f t) (c • u) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  rw [← hf.2]
  exact congrArg (fun L : E →L[ℝ] F => L y) (fderiv_const_smul hf.1 c)

theorem const (w : F) : Slope x y (fun _ => w) 0 :=
  ⟨differentiableAt_const w, by simp [d]⟩

theorem linear (L : E →L[ℝ] F) : Slope x y L (L y) :=
  ⟨L.differentiableAt, by simp [d, L.fderiv]⟩

theorem id : Slope x y (fun t => t) y := linear (ContinuousLinearMap.id ℝ E)

variable {h : E → F →L[ℝ] G} {m : F →L[ℝ] G}

theorem app (hh : Slope x y h m) (hf : Slope x y f u) :
    Slope x y (fun t => h t (f t)) (h x u + m (f x)) := by
  refine ⟨hh.1.clm_apply hf.1, ?_⟩
  rw [← hf.2, ← hh.2]
  exact congrArg (fun L : E →L[ℝ] G => L y) (fderiv_clm_apply hh.1 hf.1)

theorem eval (hh : Slope x y h m) (w : F) :
    Slope x y (fun t => h t w) (m w) := by
  simpa only [map_zero, zero_add] using hh.app (const w)

theorem map (L : F →L[ℝ] G) (hf : Slope x y f u) : Slope x y (fun t => L (f t)) (L u) := by
  simpa only [zero_apply, add_zero] using (const L).app hf

theorem along (hf : Slope x y f u) {p : ℝ → E} {a : ℝ}
    (hp : HasDerivAt p y a) (ha : p a = x) :
    HasDerivAt (fun t => f (p t)) u a := by
  subst x
  rw [← hf.2]
  exact hf.1.hasFDerivAt.comp_hasDerivAt a hp

end Slope

/-! #### Generating function package -/

/-- A Lorentz action and allowed principal-part derivatives. -/
structure System (E : Type) where
  act : LorAlg → E → E
  ok : (Fin 4 → E) → Prop

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

def PSD (q : Form E) : Prop := ∀ u, 0 ≤ q u u
def PD (q : Form E) : Prop := ∀ u, u ≠ 0 → 0 < q u u

structure Potential (R : System E) (k : ℕ) where
  q : V 4 → Form E
  smooth : Smooth q
  sym : ∀ x u v, q x u v = q x v u
  scale : ∀ (a : ℝ) x, q (a • x) = (a ^ k) • q x
  inv : ∀ m x u v,
    d q x (lor m x) u v + q x (R.act m u) v + q x u (R.act m v) = 0
  div : ∀ x j, R.ok j → ∀ v, ∑ a, esgn a * d q x (e4 a) (j a) v = 0
  psd {x} : Causal x → PSD (q x)
  pd {x} : Timelike x → PD (q x)
  psd1 {x y} : Causal x → Causal y → PSD (d q x y)
  pd1 {x y} : 1 ≤ k → Timelike x → Timelike y → PD (d q x y)
  psd2 {x y z} : Causal x → Causal y → Causal z → PSD (d (d q) x y z)
  pd2 {x y z} : 2 ≤ k → Timelike x → Timelike y → Timelike z → PD (d (d q) x y z)
  ramp {x y} : Causal x → Causal y → ∀ u, Ramp (fun t => q (x+t•y) u u)

end

/-!
### Polarizing the generating function

Derive the forms needed in the superenergy currents and their properties,
by differentiating. We always normalize as a symmetric tensor; in particular
`b x x x = q x` (assuming degree ≥2, as for most results here).
-/

namespace Potential

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : System E} {k : ℕ} (p : Potential R k)

def b : V 4 → V 4 →L[ℝ] V 4 →L[ℝ] Form E :=
  fun x => (k * (k-1) : ℝ)⁻¹ • d (d p.q) x

theorem b_smooth : Smooth p.b :=
  ContDiff.const_smul _ p.smooth.step.step

theorem swap (x y z : V 4) :
    p.b x y z = p.b x z y := by
  have h : d (d p.q) x y z = d (d p.q) x z y :=
    (ContDiff.contDiffAt p.smooth).isSymmSndFDerivAt (by simp) y z
  simp only [b, smul_apply, h]

theorem symm (x y z : V 4) (u v : E) :
    p.b x y z u v = p.b x y z v u := by
  simp only [b, smul_apply]
  apply congrArg
  have h := (p.smooth.step.test x y).eval z
  refine ((h.eval u).eval v).unique ((h.eval v).eval u) (fun t => ?_)
  have g := p.smooth.test t z
  exact ((g.eval u).eval v).unique ((g.eval v).eval u) fun s => p.sym s u v

theorem dilation (x : V 4) :
    HasDerivAt (fun t : ℝ => t • x) x 1 := by
  simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const x

theorem euler (x : V 4) :
    d p.q x x = (k : ℝ) • p.q x := by
  have h := (p.smooth.test x x).along (dilation x) (one_smul ..)
  simp only [p.scale] at h
  refine h.unique ?_
  simpa only [one_pow, mul_one] using (hasDerivAt_pow k (1 : ℝ)).smul_const (p.q x)

variable (hk : 2 ≤ k)
include hk

theorem k1 : 0 < (k : ℝ)-1 := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rarith [h]

theorem k0 : 0 < (k : ℝ) := by rarith [k1 hk]
theorem wt : 0 < (k : ℝ)*(k-1) := mul_pos (k0 hk) (k1 hk)

theorem nonneg {x y z : V 4} (hx : Causal x) (hy : Causal y) (hz : Causal z) :
    PSD (p.b x y z) := by
  intro u
  simp only [b, smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_pos.mpr (wt hk)).le (p.psd2 hx hy hz u)

theorem pos {x y z : V 4} (hx : Timelike x) (hy : Timelike y) (hz : Timelike z) :
    PD (p.b x y z) := by
  intro u hu
  simp only [b, smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (wt hk)) (p.pd2 hk hx hy hz u hu)

theorem second (x y z : V 4) :
    d (d p.q) x y z = (k * (k-1) : ℝ) • p.b x y z := by
  simp only [b, smul_apply, smul_smul, mul_inv_cancel₀ (wt hk).ne', one_smul]

theorem first (x y : V 4) :
    d p.q x y = (k : ℝ) • p.b x y x := by
  have h := ((p.smooth.step.test x y).app Slope.id).unique
    ((p.smooth.test x y).scale (k : ℝ)) p.euler
  rw [p.second hk] at h
  apply smul_right_injective _ (k1 hk).ne'
  dsimp only
  rw [smul_smul, mul_comm ((k : ℝ)-1), sub_smul, one_smul]
  exact sub_eq_of_eq_add' h.symm

theorem diagonal (x : V 4) : p.b x x x = p.q x :=
  smul_right_injective _ (k0 hk).ne' ((p.first hk x x).symm.trans (p.euler x))

theorem ok (x : V 4) {j} (hj : R.ok j) (v : E) :
    ∑ a, esgn a * p.b x (e4 a) x (j a) v = 0 := by
  apply mul_left_cancel₀ (k0 hk).ne'
  rw [mul_zero, Finset.mul_sum, ← p.div x _ hj v]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [p.first hk, mul_left_comm]
  simp only [smul_apply, smul_eq_mul]

theorem invariant (m : LorAlg) (x y : V 4) (u v : E) :
    p.b x y x (R.act m u) v + p.b x y x u (R.act m v) +
      p.b x (lor m y) x u v + (k-1 : ℝ) * p.b x y (lor m x) u v = 0 := by
  have h := p.smooth.test x y
  have g := (p.smooth.step.test x y).app (Slope.linear (lor m))
  have r := ((((g.eval u).eval v).add ((h.eval (R.act m u)).eval v)).add
      ((h.eval u).eval (R.act m v))).unique (Slope.const 0) fun t => p.inv m t u v
  rw [p.second hk] at r
  simp only [p.first hk, add_apply, smul_apply, smul_eq_mul] at r
  apply mul_left_cancel₀ (k0 hk).ne'
  rarith [r]

theorem partial_b (x y z : V 4) (u v : E) :
    d p.b x z y x u v = (k-2 : ℝ) * p.b x y z u v := by
  have h := ((p.smooth.step.test x z).eval y).unique
    ((((p.b_smooth.test x z).eval y).app Slope.id).scale (k : ℝ))
    (fun t => p.first hk t y)
  rw [p.second hk, p.swap x z y] at h
  have r := congrArg (fun q : Form E => q u v) h
  simp only [smul_apply, add_apply, smul_eq_mul] at r
  apply mul_left_cancel₀ (k0 hk).ne'
  rarith [r]

omit hk in
theorem growth (hk' : 1200 ≤ k) {N L : V 4} (hN : Causal N) (hL : Causal L)
    (u : E) {z : ℝ} (hz : 2 ≤ z) :
    let x := N + L
    let y := N + z • L
    Causal x → Causal y →
    p.b x x x u u + 2 * p.b x (L-N) x u u ≤ 4 / z^300 * p.b y y y u u := by
  intro x y hx hy
  have hk : 2 ≤ k := by omega
  have g := ((p.smooth.test x L).eval u).eval u
  have h := (p.ramp hN hL u).grow hz 300 0
  rw [(g.along ((dilation L).const_add N) (by simp [x])).deriv, one_smul, p.first hk] at h
  simp only [smul_apply, smul_eq_mul, Nat.cast_zero, Nat.cast_ofNat, pow_zero] at h
  have big : (1200 : ℝ) ≤ k := by exact_mod_cast hk'
  have P : 0 < z ^ 300 := pow_pos (by rarith [hz]) _
  have eqn : L-N = L+L-x := by dsimp [x]; abel
  rw [eqn, map_sub, map_add _ L L, div_mul_eq_mul_div, le_div_iff₀ P]
  simp only [sub_apply, add_apply, p.diagonal hk]
  apply (mul_le_mul_iff_right₀ (k0 hk)).mp
  rarith [h, P * big * p.psd hx u, k1 hk * p.psd hy u]

end Potential

/-!
## Construction of the superenergy tower

Extend repeatedly by a spinor slot; start from a scalar, reach
curvature, then add slots in pairs for each derivative index.
-/

/-!
### Adding a single spinor slot: setup

Our slots are realified complex two-component spinors.
Combining slots by **real** rather than complex tensor product
makes positivity and the treatment of derivative indices especially easy.

`h x` is the soldering matrix acting on a slot;
`A m` the infinitesimal Lorentz action. `Slot` describes
a system which comes from extending another by one slot.
-/

section

/-- Transpose of σ, realified (ordering Re0, Im0, Re1, Im1). -/
def h (x : V 4) : Fin 4 → Fin 4 → ℝ :=
  row4
    (row4 (x 0+x 3) 0 (x 1) (-x 2))
    (row4 0 (x 0+x 3) (x 2) (x 1))
    (row4 (x 1) (x 2) (x 0-x 3) 0)
    (row4 (-x 2) (x 1) 0 (x 0-x 3))

/-- Contragredient action (negative transpose of H), realified. -/
def A (m : LorAlg) : Fin 4 → Fin 4 → ℝ :=
  let c := (-1/2 : ℝ) • Spin.axial m
  let a := c 2
  let b := c 0 + Spin.jC (c 1)
  let d := c 0 - Spin.jC (c 1)
  row4
    (row4 (a 0) (-a 1) (b 0) (-b 1))
    (row4 (a 1) (a 0) (b 1) (b 0))
    (row4 (d 0) (-d 1) (-a 0) (a 1))
    (row4 (d 1) (d 0) (-a 1) (-a 0))

theorem atTwo {X : Type} {f g : Fin 4 → Fin 4 → X} (hfg : f = g) :
    ∀ i j, f i j = g i j := by subst g; intros; rfl

theorem h_sym (x : V 4) : ∀ i j, h x i j = h x j i := by
  apply atTwo
  vring

theorem h_act (m : LorAlg) (x : V 4) : ∀ i j,
    h (lor m x) i j =
      -(∑ k, A m k i * h x k j) - (∑ k, A m k j * h x i k) := by
  simp only [Fin.sum_univ_four]
  apply atTwo
  vring

theorem h_cayley (x : V 4) : ∀ i j,
    2 * x 0 * h x i j =
      -mdot x x * (if i = j then 1 else 0) + ∑ k, h x k i * h x k j := by
  simp only [Fin.sum_univ_four]
  apply atTwo
  vring

theorem h_linear : IsLinearMap ℝ h := by
  constructor <;> intros <;> vring

/-- Positive decomposition, from Cayley-Hamilton. -/
theorem h_psd {x : V 4} (hx : Causal x) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (Timelike x → 0 < a) ∧ ∀ i j,
      h x i j =
        a * (if i = j then 1 else 0) + b * ∑ k, h x k i * h x k j := by
  rcases hx.1.eq_or_lt with ht|ht
  · refine ⟨0, 0, le_rfl, le_rfl, fun h' => (h'.1.ne ht).elim, fun i j => ?_⟩
    rw [zero_mul, zero_mul, add_zero]
    have H := h_cayley x j j
    rw [← ht, ite_eq_left rfl] at H
    have le : h x i j * h x i j ≤ ∑ k, h x k j * h x k j :=
      Finset.single_le_sum (f := fun k => h x k j * h x k j)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    apply sq_eq_zero_iff.mp
    rarith [H, le, hx.2, sq_nonneg (h x i j)]
  · have p : 0 < 2 * x 0 := by rarith [ht]
    have q := inv_pos.mpr p
    refine ⟨(2 * x 0)⁻¹ * -mdot x x, _, mul_nonneg q.le (neg_nonneg.mpr hx.2), q.le,
      fun h' => mul_pos q (neg_pos.mpr h'.2), fun i j => ?_⟩
    rarith [inv_mul_cancel₀ p.ne' * h x i j, h_cayley x i j * (2 * x 0)⁻¹]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Lowering operators at a single slot. Equivalently a co-system injection
`F → ℝ⁴ ⊗ E`. On good derivatives, the resulting slot must solve the Weyl
equation and each row must be good in system `R`. -/
structure Slot (R : System E) (S : System F) where
  L : Fin 4 → F →L[ℝ] E
  inj : ∀ u, (∀ i, L i u = 0) → u = 0
  act : ∀ m u i,
    L i (S.act m u) = R.act m (L i u) + ∑ j, A m i j • L j u
  ok : ∀ f, S.ok f → ∀ i, R.ok (fun a => L i (f a))
  weyl : ∀ f, S.ok f → ∀ j, ∑ a, ∑ i, (esgn a * h (e4 a) i j) • L i (f a) = 0

end

namespace Slot
section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {R : System E} {S : System F} (s : Slot R S)

open ContinuousLinearMap in
def pre (l k : F →L[ℝ] E) : Form E →L[ℝ] Form F :=
  (compL ℝ F (E →L[ℝ] ℝ) (F →L[ℝ] ℝ) ((compL ℝ F E ℝ).flip k)).comp
    ((compL ℝ F E (E →L[ℝ] ℝ)).flip l)

def coeff (i j : Fin 4) : V 4 →L[ℝ] ℝ :=
  toCL (fun x => h x i j) (by
    constructor
    · intro x y; rw [h_linear.map_add]; rfl
    · intro c x; rw [h_linear.map_smul]; rfl)

/-- Extend a form by `h x` on the extra slot. -/
def lift : V 4 →L[ℝ] Form E →L[ℝ] Form F :=
  ∑ i, ∑ j, (coeff i j).smulRight (pre (s.L i) (s.L j))

theorem lift_apply (x : V 4) (q : Form E) (u v : F) :
    s.lift x q u v = ∑ i, ∑ j, h x i j * q (s.L i u) (s.L j v) := by
  simp only [lift, sum_apply]
  rfl

theorem lift_psd {x : V 4} (hx : Causal x) (u : F) :
    ∃ (a b : ℝ) (w : Fin 4 → E), 0 ≤ a ∧ 0 ≤ b ∧ (Timelike x → 0 < a) ∧
      ∀ q : Form E, s.lift x q u u =
        a * (∑ i, q (s.L i u) (s.L i u)) + b * ∑ i, q (w i) (w i) := by
  obtain ⟨a, b, ha, hb, hp, eqn⟩ := h_psd hx
  refine ⟨a, b, fun i => ∑ j, h x i j • s.L j u, ha, hb, hp, fun q => ?_⟩
  rw [s.lift_apply]
  conv_lhs =>
    enter [2, i, 2, j]
    rw [eqn]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  tensor_ring

variable {x : V 4} {q : Form E}

theorem psd (hx : Causal x) (hq : PSD q) : PSD (s.lift x q) := by
  intro u
  obtain ⟨a, b, w, ha, hb, _, eqn⟩ := s.lift_psd hx u
  rw [eqn]
  exact add_nonneg (mul_nonneg ha (Finset.sum_nonneg fun _ _ => hq _))
    (mul_nonneg hb (Finset.sum_nonneg fun _ _ => hq _))

theorem pd (hx : Timelike x) (hq : PD q) : PD (s.lift x q) := by
  intro u hu
  obtain ⟨a, b, w, _, hb, hp, eqn⟩ := s.lift_psd (x := x) ⟨hx.1.le, hx.2.le⟩ u
  obtain ⟨i, hi⟩ := not_forall.mp (mt (s.inj u) hu)
  have nn : PSD q := by
    intro v
    by_cases hv : v = 0
    · rw [hv, map_zero]
    · exact (hq v hv).le
  rw [eqn]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (hp hx) (Finset.sum_pos' (fun _ _ => nn _) ⟨i, Finset.mem_univ _, hq _ hi⟩))
    (mul_nonneg hb (Finset.sum_nonneg fun _ _ => nn _))

theorem ramp_sum {f : Fin 4 → ℝ → ℝ} (hf : ∀ i, Ramp (f i)) :
    Ramp fun t => ∑ i, f i t := by
  simp only [Fin.sum_univ_four]
  exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

theorem ramp (hx : Causal x) {r : ℝ → Form E} (hr : ∀ v, Ramp fun t => r t v v) (u : F) :
    Ramp fun t => s.lift x (r t) u u := by
  obtain ⟨a, b, w, ha, hb, _, eqn⟩ := s.lift_psd hx u
  simp only [eqn]
  exact Ramp.add (Ramp.scale ha (ramp_sum fun _ => hr _)) (Ramp.scale hb (ramp_sum fun _ => hr _))

end

/-!
### Adding a single spinor slot: extending the potential

This is the heart of the construction. In particular:

* positivity (also of derivatives) and the slope-growth property pass up
  by the positive decomposition in `Slot`;
* in the divergence law, the term differentiating at our new slot drops
  out precisely by the Weyl equation there.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {R : System E} {S : System F} (s : Slot R S) {k : ℕ} (p : Potential R k)

def q' (x : V 4) := s.lift x (p.q x)

theorem smooth : Smooth (s.q' p) :=
  s.lift.contDiff.clm_apply p.smooth

theorem first (x y : V 4) :
    d (s.q' p) x y = s.lift x (d p.q x y) + s.lift y (p.q x) :=
  ((Slope.linear s.lift).app (p.smooth.test x y)).2

theorem second (x y z : V 4) :
    d (d (s.q' p)) x y z =
      s.lift x (d (d p.q) x y z) + s.lift y (d p.q x z) + s.lift z (d p.q x y) :=
  (((s.smooth p).step.test x y).eval z).unique
    (((Slope.linear s.lift).app ((p.smooth.step.test x y).eval z)).add
      ((p.smooth.test x y).map (s.lift z)))
    (fun t => s.first p t z)

theorem inv (m : LorAlg) (x : V 4) (u v : F) :
    d (s.q' p) x (lor m x) u v + s.q' p x (S.act m u) v + s.q' p x u (S.act m v) = 0 := by
  have eqn (w z : E) : d p.q x (lor m x) w z =
      -p.q x w (R.act m z) - p.q x (R.act m w) z :=
    eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left (p.inv m x w z))
  rw [s.first]
  simp only [q', add_apply, lift_apply, eqn, s.act, h_act, map_add, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul]
  tensor_ring

theorem divergence (x : V 4) (f : Fin 4 → F) (hf : S.ok f) (v : F) :
    ∑ a, esgn a * d (s.q' p) x (e4 a) (f a) v = 0 := by
  have low (i j : Fin 4) :
      ∑ a, esgn a * d p.q x (e4 a) (s.L i (f a)) (s.L j v) = 0 :=
    p.div x _ (s.ok f hf i) _
  have high (j : Fin 4) :
      ∑ a, ∑ i, esgn a * h (e4 a) i j * p.q x (s.L i (f a)) (s.L j v) = 0 := by
    have H := congrArg (fun w => p.q x w (s.L j v)) (s.weyl f hf j)
    simpa only [map_sum, map_zero, map_smul, sum_apply, smul_apply, smul_eq_mul, zero_apply] using H
  simp only [first, add_apply, lift_apply]
  tensor_ring [low, high]

theorem weak {x} (hx : Timelike x) : Causal x := ⟨hx.1.le, hx.2.le⟩

theorem both {q r : Form E} (hq : PSD q) (hr : PSD r) : PSD (q + r) :=
  fun u => add_nonneg (hq u) (hr u)

theorem strict {q r : Form E} (hq : PSD q) (hr : PD r) : PD (q + r) :=
  fun u hu => add_pos_of_nonneg_of_pos (hq u) (hr u hu)

/-- Extend the superenergy by one slot. -/
def step : Potential S (k+1) where
  q := s.q' p
  smooth := s.smooth p
  sym x u v := by
    simp only [q', lift_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [h_sym, p.sym]
  scale a x := by
    simp only [q', p.scale, map_smul, smul_apply, smul_smul, pow_succ]
  inv := s.inv p
  div := s.divergence p
  psd hx := s.psd hx (p.psd hx)
  pd hx := s.pd hx (p.pd hx)
  psd1 hx hy := by
    rw [s.first]
    exact both (s.psd hx (p.psd1 hx hy)) (s.psd hy (p.psd hx))
  pd1 _ hx hy := by
    rw [s.first]
    exact strict (s.psd (weak hx) (p.psd1 (weak hx) (weak hy))) (s.pd hy (p.pd hx))
  psd2 hx hy hz := by
    rw [s.second]
    exact both (both (s.psd hx (p.psd2 hx hy hz)) (s.psd hy (p.psd1 hx hz))) (s.psd hz (p.psd1 hx hy))
  pd2 hk hx hy hz := by
    rw [s.second]
    exact strict (both (s.psd (weak hx) (p.psd2 (weak hx) (weak hy) (weak hz)))
      (s.psd (weak hy) (p.psd1 (weak hx) (weak hz)))) (s.pd hz (p.pd1 (by omega) hx hy))
  ramp hx hy u := by
    simp only [q', map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    exact (s.ramp hx (p.ramp hx hy) u).add (s.ramp hy (p.ramp hx hy) u).timesX

theorem step_apply (x : V 4) (u v : F) :
    (s.step p).q x u v = ∑ i, ∑ j, h x i j * p.q x (s.L i u) (s.L j v) :=
  s.lift_apply x (p.q x) u v

end Slot

/-!
### Building the potential for curvature

We start with the standard Euclidean form on one complex number,
and add four slots successively within symmetric spinors.
All systems here have low rank; for the slot axioms
we use direct polynomial checks.
-/

/-- Curvature tower system. -/
def system (n : ℕ) : System (Tensor n) where
  act m := action n m
  ok f := pack f ∈ good n

namespace Sym

open Spin (row2 jC mulC axial)

abbrev K (n : ℕ) := Fin (n+1) → V 2

variable {n : ℕ}

def chain (f : Fin 4 → K n) (j : Fin n) : Fin 2 → V 2 :=
  row2
    (-f 0 j.castSucc + f 3 j.castSucc + f 1 j.succ + jC (f 2 j.succ))
    (f 1 j.castSucc - jC (f 2 j.castSucc) - f 0 j.succ - f 3 j.succ)

def count : ℕ → ℝ := Nat.rec 0 fun _ r => r + 1

def sym (n : ℕ) : System (K n) where
  act m u j :=
    let c := (1/2 : ℝ) • axial m
    let p := count j.val
    let q := count n - p
    (p-q) • mulC (c 2) (u j) -
      p • mulC (c 0 - jC (c 1)) (u (j-1)) -
      q • mulC (c 0 + jC (c 1)) (u (j+1))
  ok f := chain f = 0

/-- Split off the first index. Since our tensor product is realified,
an imaginary component is represented by multiplying the remaining
spinor by −i. -/
def slice (u : K (n+1)) (i : Fin 4) (j : Fin (n+1)) : V 2 :=
  row4 (u j.castSucc) (-jC (u j.castSucc)) (u j.succ) (-jC (u j.succ)) i

-- Reduce dimensions to literals after interval_cases (for vring).

theorem slice_lin (hn : n < 4) : IsLinearMap ℝ (@slice n) := by
  interval_cases n <;> dsimp only [K, sym, Nat.reduceAdd] at * <;> constructor <;> intros <;> vring

def L (hn : n < 4) (i : Fin 4) : K (n+1) →L[ℝ] K n :=
  (ContinuousLinearMap.proj (φ := fun _ => K n) i).comp (toCL slice (slice_lin hn))

theorem atOne {X : Type} {f g : Fin 4 → X} (hfg : f = g) :
    ∀ i, f i = g i := by subst g; intros; rfl

def cut (hn : n < 4) : Slot (sym n) (sym (n+1)) where
  L := L hn
  inj u hu := by
    interval_cases n <;> dsimp only [K, sym, Nat.reduceAdd] at * <;> vring_mod [hu 0, hu 2]
  act m u := by
    simp only [Fin.sum_univ_four]
    apply atOne
    interval_cases n <;> dsimp only [K, sym, Nat.reduceAdd] at * <;> vring
  ok f hf := by
    change ∀ i, chain (fun a => L hn i (f a)) = 0
    apply atOne
    interval_cases n <;> dsimp only [K, sym, Nat.reduceAdd] at * <;> vring_mod [hf]
  weyl f hf := by
    simp only [Fin.sum_univ_four]
    apply atOne
    interval_cases n <;> dsimp only [K, sym, Nat.reduceAdd] at * <;> vring_mod [hf]

def normForm : Form (K 0) :=
  toCB (fun u v => u 0 0 * v 0 0 + u 0 1 * v 0 1) (by constructor <;> intros <;> vring)

theorem normPSD : PSD normForm :=
  fun _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem normPD : PD normForm := by
  intro u hu
  change 0 < u 0 0 * u 0 0 + u 0 1 * u 0 1
  by_cases hr : u 0 0 = 0
  · by_cases hi : u 0 1 = 0
    · have e : @Eq (Fin 1 → V 2) u 0 := by vring_mod [hr, hi]
      exact (hu e).elim
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 hi)
  exact add_pos_of_pos_of_nonneg (mul_self_pos.2 hr) (mul_self_nonneg _)

theorem d_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E) :
    d (fun _ : V 4 => e) = fun _ => 0 := by
  funext
  simp [d]

def base : Potential (sym 0) 0 where
  q _ := normForm
  smooth := contDiff_const
  sym _ _ _ := by vring
  scale a _ := by rw [pow_zero, one_smul]
  inv m x u v := by
    have triv (w : K 0) : (sym 0).act m w = 0 := by
      dsimp only [K, Nat.reduceAdd]
      vring
    simp only [d_const, zero_apply, triv, map_zero, add_zero]
  div _ _ _ _ := by simp only [d_const, zero_apply, mul_zero, Finset.sum_const_zero]
  psd _ := normPSD
  pd _ := normPD
  psd1 _ _ := by rw [d_const]; exact fun _ => le_rfl
  pd1 hk _ _ := by omega
  psd2 _ _ _ := by rw [d_const, d_const]; exact fun _ => le_rfl
  pd2 hk _ _ _ := by omega
  ramp _ _ u := Ramp.const (normPSD u)

theorem four : system 0 = sym 4 := by
  have ha : (system 0).act = (sym 4).act := by
    funext m
    funext u
    change Spin.act m u = _
    vring
  exact congrArg (fun a => System.mk a (system 0).ok) ha

end Sym

open Bel.Sym in
def curvature : Potential (system 0) 4 := by
  rw [four]
  exact (cut (n := 3) (by decide)).step
    ((cut (n := 2) (by decide)).step
      ((cut (n := 1) (by decide)).step ((cut (n := 0) (by decide)).step base)))

/-!
### Building the potential for the entire tower

Each covector derivative index is realized as a **pair** of slots,
via the same soldering matrices as before (now acting dually).
Symmetry and tracefreeness in adjacent derivative indices
ensure both slots satisfy the Weyl equation.
-/

variable {n : ℕ}

/-- Intermediate stage: full tensor product with a single slot. -/
def half (n : ℕ) : System (Fin 4 → Tensor n) where
  act m u i := action n m (u i) + ∑ j, A m i j • u j
  ok f :=
    (∀ i, (system n).ok fun a => f a i) ∧
    ∀ j, ∑ a, ∑ i, (esgn a * h (e4 a) i j) • f a i = 0

def left (n : ℕ) : Slot (system n) (half n) where
  L i := ContinuousLinearMap.proj (φ := fun _ => Tensor n) i
  inj _ hu := funext hu
  act _ _ _ := rfl
  ok _ hf := hf.1
  weyl _ hf := hf.2

def entry (i j : Fin 4) : V 4 := fun a => h (e4 a) i j

theorem entry_sym (i j : Fin 4) : entry i j = entry j i :=
  funext fun _ => h_sym ..

theorem entry_act (m : LorAlg) : ∀ i j,
    -lor m (entry i j) =
      (∑ k, A m i k • entry k j) + ∑ k, A m j k • entry i k := by
  simp only [Fin.sum_univ_four]
  apply atTwo
  vring

theorem entry_eval (x : V 4) : ∀ i j, ∑ a, entry i j a * x a = h x i j := by
  simp only [Fin.sum_univ_four]
  apply atTwo
  vring

theorem entry_span (x : V 4) :
    x = ∑ i, ∑ j, (h x i j / 4) • entry i j := by
  simp only [Fin.sum_univ_four]
  vring

/-- Clifford relation contracted on a trace-free symmetric matrix `d`. -/
theorem clifford (d : Fin 4 → Fin 4 → ℝ) (hs : ∀ a b, d a b = d b a)
    (ht : -d 0 0 + d 1 1 + d 2 2 + d 3 3 = 0) :
    ∀ j k, ∑ a, ∑ i,
      esgn a * h (e4 a) i j * (∑ b, entry i k b * d a b) = 0 := by
  simp only [Fin.sum_univ_four]
  apply atTwo
  vring_mod [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, ht]

theorem separate {E : Type} [AddCommGroup E] [Module ℝ E] {x y : E}
    (he : ∀ l : E →ₗ[ℝ] ℝ, l x = l y) : x = y :=
  let b := Module.Free.chooseBasis ℝ E
  b.ext_elem fun i => he (b.coord i)

theorem entry_weyl (f : Fin 4 → Tensor (n+1)) (hf : pack f ∈ good (n+1)) (j k : Fin 4) :
    ∑ a, ∑ i, (esgn a * h (e4 a) i j) • evalSlot (entry i k) (f a) = 0 := by
  apply separate
  intro l
  simp only [evalSlot_apply, map_sum, map_smul, map_zero, smul_eq_mul]
  refine clifford (fun a b => l (row b (f a))) (fun a b => congrArg l (good_swap hf b a)) ?_ j k
  have H := congrArg l (good_trace hf)
  simpa only [map_add, map_neg, map_zero, row_pack] using H

/-- The other slot: identify a derivative-index extension as a subsystem. -/
def right (n : ℕ) : Slot (half n) (system (n+1)) where
  L i := ContinuousLinearMap.pi fun j => evalSlot (entry i j)
  inj u hu := by
    have hz (i j : Fin 4) : evalSlot (entry i j) u = 0 := congrFun (hu i) j
    refine row_ext fun a => ?_
    rw [map_zero, ← evalSlot_e4, entry_span (e4 a)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, hz, smul_zero, Finset.sum_const_zero]
  act m u i := by
    funext j
    rw [Pi.add_apply, Finset.sum_apply]
    change evalSlot (entry i j) (action _ m u) =
      action n m (evalSlot (entry i j) u) +
        (∑ k, A m j k • evalSlot (entry i k) u) + (∑ k, A m i k • evalSlot (entry k j) u)
    rw [evalSlot_action, sub_eq_add_neg, ← neg_apply, ← map_neg, entry_act]
    simp only [map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply]
    abel
  ok f hf i := by
    change pack f ∈ good (n+1) at hf
    constructor
    · intro j
      change pack (fun a => evalSlot (entry i j) (f a)) ∈ good n
      have e : pack (fun a => evalSlot (entry i j) (f a)) = evalSlot (entry i j) (pack f) :=
        row_ext fun a => (row_slot (good_swap hf) a _).symm
      rw [e]
      exact good_slot hf _
    · intro j
      change ∑ a, ∑ k, (esgn a * h (e4 a) k j) • evalSlot (entry i k) (f a) = 0
      simp only [entry_sym i]
      exact entry_weyl f hf j i
  weyl f hf j := by
    funext k
    simp only [Finset.sum_apply]
    exact entry_weyl f hf j k

theorem pure_L (a : V 4) (u : Tensor n) (i j : Fin 4) :
    (left n).L j ((right n).L i (pack fun b => a b • u)) = h a i j • u := by
  change evalSlot (entry i j) (pack fun b => a b • u) = _
  rw [← entry_eval, Finset.sum_smul, evalSlot_apply]
  simp only [row_pack, smul_smul]

theorem pure_factor (x a : V 4) :
    ∑ i, ∑ j, ∑ k, ∑ l, h x i j * h x k l * h a i k * h a j l =
      8 * mdot (flat a) x ^ 2 - 4 * mdot a a * mdot x x := by
  simp only [Fin.sum_univ_four]
  vring

def tower : ∀ n, Potential (system n) (4+2*n) :=
  Nat.rec curvature fun n p => (right n).step ((left n).step p)

theorem pure_q (x a : V 4) (u : Tensor n) :
    (tower (n+1)).q x (pack fun i => a i • u) (pack fun i => a i • u) =
      (8 * mdot (flat a) x ^ 2 - 4 * mdot a a * mdot x x) * (tower n).q x u u := by
  have e : tower (n+1) = (right n).step ((left n).step (tower n)) := rfl
  rw [e]
  simp only [Slot.step_apply, pure_L, map_smul, smul_apply, smul_eq_mul]
  rw [← pure_factor]
  tensor_ring

end Bel

/-! ## Superenergy interface -/

open Bel

public section

def bel (n : ℕ) :
    V 4 → V 4 →L[ℝ] V 4 →L[ℝ] Tensor n →L[ℝ] Tensor n →L[ℝ] ℝ :=
  (tower n).b

theorem bel_smooth (n : ℕ) : ContDiff ℝ ∞ (bel n) :=
  (tower n).b_smooth

private theorem degree (n : ℕ) : 2 ≤ 4+2*n := by omega

private theorem diag (n : ℕ) (x : V 4) : bel n x x x = (tower n).q x :=
  (tower n).diagonal (degree n) x

theorem bel_scale (n : ℕ) (a : ℝ) (x : V 4) :
    bel n (a • x) (a • x) (a • x) = a^(4+2*n) • bel n x x x := by
  rw [diag, diag]
  exact (tower n).scale a x

variable {n : ℕ}

theorem bel_symm (x y z : V 4) (u v : Tensor n) :
    bel n x y z u v = bel n x y z v u :=
  (tower n).symm x y z u v

theorem bel_swap (n : ℕ) (x y z : V 4) :
    bel n x y z = bel n x z y :=
  (tower n).swap x y z

theorem bel_nonneg {x y z : V 4} (hx : Causal x) (hy : Causal y) (hz : Causal z)
    (u : Tensor n) : 0 ≤ bel n x y z u u :=
  (tower n).nonneg (degree n) hx hy hz u

theorem bel_pos {x y z : V 4} (hx : Timelike x) (hy : Timelike y) (hz : Timelike z)
    {u : Tensor n} (hu : u ≠ 0) : 0 < bel n x y z u u :=
  (tower n).pos (degree n) hx hy hz u hu

theorem bel_good (x : V 4) {u : Tensor (n+1)} (hu : u ∈ good n) (v : Tensor n) :
    ∑ a, esgn a * bel n x (e4 a) x (row a u) v = 0 :=
  (tower n).ok (degree n) x (j := fun a => row a u) hu v

theorem bel_lor (m : LorAlg) (x : V 4) (u v : Tensor n) (y : V 4) :
    bel n x y x (action n m u) v + bel n x y x u (action n m v) +
      bel n x (lor m y) x u v + (2*(n:ℝ)+3) * bel n x y (lor m x) u v = 0 := by
  have e : 2*(n:ℝ)+3 = ((4+2*n : ℕ) : ℝ) - 1 := by push_cast; rarith
  rw [e]
  exact (tower n).invariant (degree n) m x y u v

theorem bel_fderiv (x z : V 4) (u v : Tensor n) (y : V 4) :
    fderiv ℝ (bel n) x z y x u v = (2*(n:ℝ)+2) * bel n x y z u v := by
  have e : 2*(n:ℝ)+2 = ((4+2*n : ℕ) : ℝ) - 2 := by push_cast; rarith
  rw [e]
  exact (tower n).partial_b (degree n) x y z u v

theorem bel_pure (x a : V 4) (u : Tensor n) :
    bel (n+1) x x x (pack fun i => a i • u) (pack fun i => a i • u) =
      (8 * mdot (flat a) x ^ 2 - 4 * mdot a a * mdot x x) * bel n x x x u u := by
  rw [diag, diag]
  exact pure_q x a u

theorem bel_growth (hn : 999 ≤ n) {N L : V 4} (hN : Causal N) (hL : Causal L)
    (u : Tensor n) {z : ℝ} (hz : 2 ≤ z) :
    let x := N + L
    let y := N + z • L
    bel n x x x u u + 2 * bel n x (L-N) x u u ≤
      4 / z^300 * bel n y y y u u :=
  (tower n).growth (by omega) hN hL u hz (hN.add hL) (hN.add (hL.smul (by rarith [hz])))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C

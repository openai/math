module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.Damping
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BiPer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateAuxiliaryRamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.GateBulk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Bulk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Quad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Stress current identities and exterior damping

Two parts:
1. Implementation of `StressAPI` for the basic stress current.
2. Implementation of `Aux.DampingAPI`: an application to the twisted stress current.

## Basic identities

See `Gate.Stress` for context. Here we prove `StressAPI`.

* Divergence: separate the cancellation of Hessian cross terms from
  the differential calculus.
* Dominant energy and rigidity: diagonalize the fiber metric and
  complete squares for each resulting scalar flux.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

open SmoothBranching.Extensions
open scoped RealArith

set_option autoImplicit false

open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Euclidean divergence identity -/

private theorem sub_swap {ι : Type} [Fintype ι] (F : ι → ι → ℝ) :
    (∑ i, ∑ j, (F i j - F j i)) = 0 := by
  simp only [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr Finset.sum_comm

/-- Hessian cancellation. Two coboundaries vanish: one by swapping
gradients, one by swapping Hessian indices. -/
private theorem hessian_cancel {g : Mat 4 4} (hg : g.IsSymm)
    {B : Fiber E} (hB : PosFiber B)
    (p : Fin 4 → E) (h : Fin 4 → Fin 4 → E) (hs : ∀ a i, h a i = h i a) :
    (∑ a, ∑ i, ∑ j,
      stressCoeff g a i j * (B (h a i) (p j) + B (p i) (h a j))) =
    2 * B (∑ j, g 0 j • p j) (∑ a, ∑ i, g a i • h a i) := by
  let F a i j := 2 * (g a i * (g 0 j * B (h a i) (p j)))
  let R a i j := -2 * g 0 a * g i j * B (h a i) (p j)
  let S a i j := stressCoeff g a i j * B (h a j) (p i)
  have point a i j :
      stressCoeff g a i j * (B (h a i) (p j) + B (p i) (h a j)) =
        F a i j + (R a i j - R i a j) + (S a i j - S a j i) := by
    dsimp only [F, R, S, stressCoeff]
    rw [hs i a, hB.symm (p i), hg.apply i j]
    rarith
  have swap : (∑ a, ∑ i, ∑ j, (R a i j - R i a j)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr Finset.sum_comm
  simp only [point, Finset.sum_add_distrib, sub_swap, add_zero, swap]
  -- Expand the Hessian sum first, then use symmetry to put the
  -- gradient sum second.
  simp only [map_sum (B _), map_smul (B _), smul_eq_mul]
  simp only [hB.symm (∑ j, g 0 j • p j)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, F]

/-- Differentiate the a-component, along one coordinate line. -/
private theorem along {g : ℝ → Mat 4 4} {dg : Mat 4 4}
    {B : ℝ → Fiber E} {dB : Fiber E}
    {u : ℝ → E} {p : ℝ → Fin 4 → E} {H : Fin 4 → E}
    (a : Fin 4) (hg : HasDerivAt g dg 0) (hB : HasDerivAt B dB 0)
    (hu : HasDerivAt u (p 0 a) 0)
    (hp : ∀ i, HasDerivAt (fun t => p t i) (H i) 0) (hs : PosFiber (B 0)) :
    HasDerivAt (fun t => stress (g t) (B t) (u t, p t) a)
      (freeTerm (g 0) dg (B 0) dB (u 0, p 0) a +
        ∑ i, ∑ j, stressCoeff (g 0) a i j *
          (B 0 (H i) (p 0 j) + B 0 (p 0 i) (H j))) 0 := by
  have hg' i j : HasDerivAt (fun t => g t i j) (dg i j) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hg i) j
  have hc i j : HasDerivAt (fun t => stressCoeff (g t) a i j)
      (dStressCoeff (g 0) dg a i j) 0 :=
    (((hg' a i).const_mul 2).mul (hg' 0 j)).sub ((hg' 0 a).mul (hg' i j))
  simp only [stress, freeTerm]
  rw [sub_add_eq_add_sub]
  simp only [← Finset.sum_add_distrib]
  apply HasDerivAt.sub
  · refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    refine ((hc i j).mul ((hB.clm_apply (hp i)).clm_apply (hp j))).congr_deriv ?_
    simp only [add_apply, add_assoc, mul_add]
  · refine ((hg' 0 a).mul ((hB.clm_apply hu).clm_apply hu)).congr_deriv ?_
    rw [add_apply, hs.symm (u 0) (p 0 a), two_mul, add_assoc]

private theorem stress_divergence
    {g : V 4 → Mat 4 4} {B : V 4 → Fiber E} {u : V 4 → E} {x : V 4}
    (hg : ContDiffAt ℝ 1 g x) (hB : ContDiffAt ℝ 1 B x) (hu : ContDiffAt ℝ 2 u x)
    (hgx : GoodWave (g x)) (hBx : PosFiber (B x)) :
    currentDiv (fun y => stress (g y) (B y) (u y, grad u y)) x =
      rawbulk (g x) (grad g x) (B x) (grad B x) (u x, grad u x) (wavePrincipal (g x) u x) := by
  have hu' := hu.of_le (show (1 : ℕ∞ω) ≤ 2 from by decide)
  have hp i : ContDiffAt ℝ 1 (pd i u) x := hu.pd i (by decide)
  have hs a i : pd a (pd i u) x = pd i (pd a u) x := pd_comm hu a i
  have hJ : ContDiffAt ℝ 1 (fun y => stress (g y) (B y) (u y, grad u y)) x :=
    contDiffAt_stress hg hB (hu'.prodMk (contDiffAt_pi.mpr hp))
  unfold rawbulk freebulk wavePrincipal currentDiv
  rw [← hessian_cancel hgx.1.isSymm hBx _ (fun a i => pd a (pd i u) x) hs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  -- Compute this partial derivative along a line with parameter zero
  -- at x. Use c abstractly to simplify chain rule rewriting.
  obtain ⟨c, rfl, hc⟩ : ∃ c : ℝ → V 4, c 0 = x ∧ HasDerivAt c (Pi.single a 1) 0 := by
    refine ⟨fun t => x + t • Pi.single a 1, by simp only [zero_smul, add_zero], ?_⟩
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single a (1 : ℝ))).const_add x
  have pull {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V 4 → F}
      (hf : ContDiffAt ℝ 1 f (c 0)) :
      HasDerivAt (fun t => f (c t)) (pd a f (c 0)) 0 :=
    (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ hc
  exact (pull (contDiffAt_pi.mp hJ a)).unique
    (along (p := fun t => grad u (c t)) a (pull hg) (pull hB) (pull hu') (fun i => pull (hp i)) hBx)

/-! ### Positivity -/

open Module

private theorem fiber_exists [FiniteDimensional ℝ E] : ∃ B : Fiber E, PosFiber B := by
  let b := Module.finBasis ℝ E
  let c i := LinearMap.toContinuousLinearMap (b.coord i)
  let B : Fiber E := ∑ i, (c i).smulRight (c i)
  have eval x y : B x y = ∑ i, c i x * c i y := by
    simp only [B, sum_apply]
    rfl
  refine ⟨B, ?_, ?_⟩
  · intro x y
    rw [eval, eval]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro x hx
    have h : ∃ i, c i x ≠ 0 := by
      contrapose! hx
      refine b.ext_elem fun i => ?_
      rw [map_zero]
      exact hx i
    obtain ⟨i, hi⟩ := h
    rw [eval]
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i,
      mul_self_pos.mpr hi⟩

/-- Decompose the fiber metric in an orthogonal basis. -/
private theorem diagonalize [FiniteDimensional ℝ E] {B : Fiber E} (hB : PosFiber B) :
    ∃ (b : Basis (Fin (finrank ℝ E)) ℝ E) (w : Fin (finrank ℝ E) → ℝ),
      (∀ i, 0 < w i) ∧ ∀ x y, B x y = ∑ i, w i * (b.repr x i * b.repr y i) := by
  let B' := (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap
  have hs : B'.IsSymm := ⟨hB.symm⟩
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  refine ⟨b, fun i => B (b i) (b i), fun i => hB.pos _ (b.ne_zero i), ?_⟩
  have eval x y : B x y = ∑ i, b.repr y i * B x (b i) := by
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul]
  intro x y
  rw [eval]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hB.symm x, eval, Finset.sum_eq_single_of_mem i hi]
  · rarith
  · intro j _ h
    rw [show B (b i) (b j) = 0 from hb h.symm, mul_zero]

private noncomputable def scalarStress (g : Mat 4 4) (u : ℝ) (p : V 4) : V 4 :=
  fun a => (∑ i, ∑ j, stressCoeff g a i j * (p i * p j)) - g 0 a * (u * u)

private theorem scalarStress_eq (g : Mat 4 4) (u : ℝ) (p : V 4) (a : Fin 4) :
    scalarStress g u p a =
      2 * (g *ᵥ p) a * (g *ᵥ p) 0 - g 0 a * (bil g p p + u ^ 2) := by
  have e i j : stressCoeff g a i j * (p i * p j) =
      (2 * (g a i * p i)) * (g 0 j * p j) - g 0 a * (p i * (g i j * p j)) := by
    unfold stressCoeff
    rarith
  simp only [scalarStress, e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    bil, Matrix.mulVec, dotProduct, mul_add, sq, ← sub_sub]

private theorem scalar_pair (g : Mat 4 4) (u : ℝ) (p k : V 4) :
    k ⬝ᵥ scalarStress g u p =
      2 * (g *ᵥ p) 0 * bil g k p - (g *ᵥ k) 0 * (bil g p p + u ^ 2) := by
  have e a : k a * scalarStress g u p a =
      (2 * (g *ᵥ p) 0) * (k a * (g *ᵥ p) a)
        - (g 0 a * k a) * (bil g p p + u ^ 2) := by
    rw [scalarStress_eq]
    rarith
  simp only [dotProduct, e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

private theorem stress_pure {g : Mat 4 4} (B : Fiber E) {k : V 4}
    (hnull : bil g k k = 0) (v : E) :
    stress g B (pureJet k v) = (2 * (g *ᵥ k) 0 * B v v) • (g *ᵥ k) := by
  funext a
  have pair i j : B (k i • v) (k j • v) = k i * k j * B v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    rarith
  calc
    _ = scalarStress g 0 k a * B v v := by
      simp only [stress, pureJet, scalarStress, pair, map_zero, mul_zero,
        sub_zero, ← mul_assoc, ← Finset.sum_mul]
    _ = _ := by
      rw [scalarStress_eq, hnull, Pi.smul_apply, smul_eq_mul]
      rarith

private theorem stress_diagonal {ι : Type} [Fintype ι]
    {B : Fiber E} (b : Basis ι ℝ E) (w : ι → ℝ)
    (hb : ∀ x y, B x y = ∑ l, w l * (b.repr x l * b.repr y l))
    (g : Mat 4 4) (h : Jet1 E) :
    stress g B h = ∑ l, w l • scalarStress g (b.repr h.1 l) (fun i => b.repr (h.2 i) l) := by
  funext a
  have e c x y : c * B x y = ∑ l, w l * (c * (b.repr x l * b.repr y l)) := by
    rw [hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have swap (F : Fin 4 → Fin 4 → ι → ℝ) :
      (∑ i, ∑ j, ∑ l, F i j l) = ∑ l, ∑ i, ∑ j, F i j l := by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [stress, e, swap, ← Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_sub,
    scalarStress, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem time_neg {g : Mat 4 4} (hg : GoodWave g) :
    bil g (Pi.single 0 1) (Pi.single 0 1) < 0 := by
  rw [bil_single]
  exact hg.2

/-- Completed squares for the flux of a scalar jet through a non-spacelike
covector. We express it as minus the time component of the raised covector
times a nonnegative factor d, tracking the equality case. -/
private theorem scalar_nonneg {g : Mat 4 4} (hg : GoodWave g) {k : V 4}
    (hk : bil g k k ≤ 0) (ht : (g *ᵥ k) 0 ≠ 0) (u : ℝ) (p : V 4) :
    ∃ d : ℝ, 0 ≤ d ∧ k ⬝ᵥ scalarStress g u p = -(g *ᵥ k) 0 * d ∧
      (d = 0 → ∃ r : ℝ, u = 0 ∧ p = r • k ∧ (bil g k k < 0 → r = 0)) := by
  -- Project p parallel to k onto the spacelike hyperplane.
  let r := (g *ᵥ p) 0 / (g *ᵥ k) 0
  let q := p - r • k
  have hr : (g *ᵥ p) 0 = r * (g *ᵥ k) 0 := (div_mul_cancel₀ _ ht).symm
  have orth : bil g (Pi.single 0 1) q = 0 := by
    simp only [q, bil_single_left, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hr, sub_self]
  have strict := hg.1.perp_pos (time_neg hg) orth
  have hq : 0 ≤ bil g q q := by
    by_cases h : q = 0
    · rw [h, bil_zero_left]
    exact (strict h).le
  have hn := mul_nonneg (sq_nonneg r) (neg_nonneg.mpr hk)
  have hs := add_nonneg hq (sq_nonneg u)
  refine ⟨bil g q q + u ^ 2 + r ^ 2 * (-bil g k k), add_nonneg hs hn, ?_, ?_⟩
  · rw [scalar_pair, hr]
    simp only [q, bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right,
      bil_comm hg.1.isSymm p k]
    rarith
  intro hz
  obtain ⟨hs', hn'⟩ := (add_eq_zero_iff_of_nonneg hs hn).mp hz
  obtain ⟨hq', hu⟩ := (add_eq_zero_iff_of_nonneg hq (sq_nonneg u)).mp hs'
  have hq0 : q = 0 := by
    by_contra h
    exact (strict h).ne' hq'
  refine ⟨r, sq_eq_zero_iff.mp hu, sub_eq_zero.mp hq0, fun h => ?_⟩
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hn').resolve_right (neg_pos.mpr h).ne')

/-- Vector-valued version of scalar_nonneg, by diagonalizing B.
Equality for the sum implies equality in each fiber coordinate. -/
private theorem stress_nonneg [FiniteDimensional ℝ E] {g : Mat 4 4} (hg : GoodWave g)
    {B : Fiber E} (hB : PosFiber B) (h : Jet1 E) {k : V 4}
    (hk : bil g k k ≤ 0) (ht : (g *ᵥ k) 0 ≠ 0) :
    ∃ d : ℝ, 0 ≤ d ∧ k ⬝ᵥ stress g B h = -(g *ᵥ k) 0 * d ∧
      (d = 0 → ∃ v, h = pureJet k v ∧ (bil g k k < 0 → v = 0)) := by
  obtain ⟨b, w, hw, hb⟩ := diagonalize hB
  choose d hd eq hzero using fun l =>
    scalar_nonneg hg hk ht (b.repr h.1 l) (fun i => b.repr (h.2 i) l)
  have hterms l := mul_nonneg (hw l).le (hd l)
  refine ⟨∑ l, w l * d l, Finset.sum_nonneg (fun l _ => hterms l), ?_, ?_⟩
  · rw [stress_diagonal b w hb g h, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dotProduct_smul, eq, smul_eq_mul, mul_left_comm]
  intro hz
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hterms l)).mp hz
  choose r hu hp hr using fun l =>
    hzero l (eq_zero_of_ne_zero_of_mul_left_eq_zero (hw l).ne' (hz' l (Finset.mem_univ l)))
  obtain ⟨v, hv⟩ := b.equivFun.surjective r
  refine ⟨v, Prod.ext ?_ ?_, ?_⟩
  · change h.1 = 0
    apply b.equivFun.injective
    rw [map_zero]
    exact funext hu
  · funext i
    change h.2 i = k i • v
    apply b.equivFun.injective
    rw [map_smul, hv]
    funext l
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    exact congrFun (hp l) i
  · intro hk'
    apply b.equivFun.injective
    rw [map_zero, hv]
    exact funext fun l => hr l hk'

private theorem positive [FiniteDimensional ℝ E]
    {g : Mat 4 4} {B : Fiber E} (hg : GoodWave g) (hB : PosFiber B)
    {h : Jet1 E} (hn : h ≠ 0) :
    0 < stress g B h 0 := by
  have ht := time_neg hg
  rw [bil_single_left] at ht
  obtain ⟨d, hd, eq, hz⟩ := stress_nonneg hg hB h (time_neg hg).le ht.ne
  rw [single_dotProduct, one_mul] at eq
  rw [eq]
  refine mul_pos (neg_pos.mpr ht) (hd.lt_of_ne ?_)
  intro hzero
  obtain ⟨v, hv, hv0⟩ := hz hzero.symm
  apply hn
  rw [hv, hv0 (time_neg hg)]
  exact Prod.ext rfl (funext fun i => smul_zero _)

private theorem null_pure [FiniteDimensional ℝ E]
    {g : Mat 4 4} {B : Fiber E} (hg : GoodWave g) (hB : PosFiber B)
    {k : V 4} (hnull : bil g k k = 0) (hk : k ≠ 0)
    {h : Jet1 E} (hzero : k ⬝ᵥ stress g B h = 0) :
    ∃ v, h = pureJet k v := by
  have ht : (g *ᵥ k) 0 ≠ 0 := by
    intro hz
    have orth : bil g (Pi.single 0 1) k = 0 := by rw [bil_single_left, hz]
    exact (hg.1.perp_pos (time_neg hg) orth hk).ne' hnull
  obtain ⟨d, _, eq, hz⟩ := stress_nonneg hg hB h hnull.le ht
  rw [eq] at hzero
  obtain ⟨v, hv, _⟩ := hz ((mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr ht))
  exact ⟨v, hv⟩

private theorem goodWave_iff {g : Mat 4 4} : GoodWave g ↔ Sliced g⁻¹ := by
  constructor
  · rintro ⟨hl, ht⟩
    exact ⟨hl.inv, by rwa [hl.inv_inv]⟩
  · rintro ⟨hl, ht⟩
    have hg := lorentz_inv_iff.mp hl
    rw [hg.inv_inv] at ht
    exact ⟨hg, ht⟩

private theorem causal [FiniteDimensional ℝ E]
    {g : Mat 4 4} {B : Fiber E} (hg : GoodWave g) (hB : PosFiber B) (h : Jet1 E) :
    (waveCone g).causal (stress g B h) := by
  have hd := hg.1.det_ne
  have good : (waveCone g).Good := (goodWave_iff.mp hg).good
  apply good.causal_iff_forall_time.mpr
  change ∀ u, _ → bil g⁻¹ u _ ≤ 0
  intro u hu
  have hk : bil g (g⁻¹ *ᵥ u) (g⁻¹ *ᵥ u) ≤ 0 := by
    rw [bil_raise hg.1.isSymm hd]
    exact hu.1.le
  have ht : 0 < (g *ᵥ g⁻¹ *ᵥ u) 0 := by
    rw [mulVec_inv_mulVec₀ hd]
    exact hu.2
  obtain ⟨d, hd', eq, _⟩ := stress_nonneg hg hB h hk ht.ne'
  rw [bil_eq_dot hg.1.isSymm.inv, eq]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hd'

public theorem makeStressAPI : StressAPI where
  exists_posFiber _ _ _ _ := fiber_exists
  goodWave_iff := goodWave_iff
  good hg := (goodWave_iff.mp hg).good
  causal := causal
  positive := positive
  null_pure := null_pure
  pure := stress_pure
  divergence := stress_divergence

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.makeStressAPI

/-!
## Constructing the exterior damping

Given the strict core certificate:

1. Choose a large positive twist. With no scalar multiplier, this
   gives strict dissipation on the kernel of the twisted normal
   derivative, just by compactness (recall `kickBulk_kernel`).
2. Bring in the scalar multiplier yielding strict dissipation on the
   core and hence some collar thereof.
3. Use a ramp to blend between this weight and no weight, adding a
   large multiple of a function of the ramp itself. The derivative of
   the ramp has a favorable sign on kernel fluxes. Thus keep strict
   dissipation on the core; and have strict dissipation globally when
   tested on the kernel.
4. Add a large multiple of the damping (masked off towards the core).
   Another compactness gives strict dissipation globally.
5. This is an open condition with respect to the coefficients.
-/

section
namespace Auxiliary
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Function PDE
open scoped Topology

sb_fix_matrix

/-! ### Ramps on a periodic annulus -/

section Annulus

variable {P : ℝ} {Γ : RadGraph} {g : V 4 → Mat 4 4}

open RadGraph

private lemma past_neg (reg : Γ.Reg 1 univ) (slice : ∀ x, Sliced (g x))
    (outflow : Γ.Outflow g univ) {x : V 4} (hx : Γ.gap x = 0) :
    fderiv ℝ Γ.gap x ((g x)⁻¹ 0) < 0 := by
  have h := slice x
  have repr (v) : grad Γ.gap x ⬝ᵥ v = fderiv ℝ Γ.gap x v := by
    rw [dotProduct_comm, fderiv_apply_eq_sum_pd]
    rfl
  have hm : (Cone.ofSlice (g x)).mono (grad Γ.gap x) := by
    intro v hv
    rw [repr]
    exact outflow trivial hx hv
  have hn : grad Γ.gap x ≠ 0 := by
    have hr := fderiv_gap_ray (reg.sp_ne trivial hx)
      ((reg.cd_gap_zero trivial hx).differentiableAt one_ne_zero)
    intro hz
    rw [← repr, hz, zero_dotProduct] at hr
    exact zero_ne_one hr
  have hp := h.good.mono_dot_pos hm hn h.inv_col_time
  have eq : (g x)⁻¹.col 0 = (g x)⁻¹ 0 := funext fun _ => h.isSymm.inv.apply _ _
  rwa [eq, repr, map_neg, neg_pos] at hp

private lemma ramp_width (hP : 0 < P) (reg : Γ.Reg 1 univ)
    (per : Periodic Γ.gap (tx P 0))
    (pg : BiPer P g) (cg : Continuous g) (slice : ∀ x, Sliced (g x))
    (outflow : Γ.Outflow g univ) :
    ∃ δ > (0 : ℝ), ∀ {a b : ℝ}, -δ ≤ a → b ≤ δ →
      ∀ {f}, Γ.IsRamp 1 P a b f →
      ∀ x, fderiv ℝ f x ((g x)⁻¹ 0) ≤ 0 := by
  let q x := fderiv ℝ Γ.gap x ((g x)⁻¹ 0) < 0
  have pq : Periodic q (tx P 0) := by
    intro x
    unfold q
    rw [← fderiv_comp_add_right, funext per, pg.time]
  have hq (x) (hx : Γ.gap x = 0) : ∀ᶠ y in 𝓝 x, q y := by
    have cd := (reg.cd_gap_zero trivial hx).continuousAt_fderiv one_ne_zero
    have cn : Continuous (fun y => (g y)⁻¹ 0) :=
      (continuous_apply _).comp (cg.matrix_inv fun y => (slice y).det_ne)
    exact (cd.clm_apply cn.continuousAt).eventually_lt continuousAt_const
      (past_neg reg slice outflow hx)
  obtain ⟨δ, hd, h⟩ := reg.uniform_collar hP per pq hq
  refine ⟨δ, hd, fun {a b} ha hb {f} hf x => ?_⟩
  by_cases hx : Γ.gap x ∈ Ioo a b
  · obtain ⟨c, hc, e⟩ := hf.deriv hx
    rw [e, smul_apply]
    exact mul_nonpos_of_nonneg_of_nonpos hc
      (h x (abs_le.mpr ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩)).le
  simp [hf.fderiv_zero hx]

open Metric

/-- Periodize a ramp constant off a smaller cube; equality up to the
boundary of the fundamental spatial cube. -/
private lemma periodize_ramp {f : V 4 → ℝ} (pf : Periodic f (tx P 0))
    (cf : ContDiff ℝ 1 f) {z s : ℝ} (hs : s < 1 / 2)
    (hz : ∀ x, s < ‖sp x‖ → f x = z) :
    ∃ F, BiPer P F ∧ ContDiff ℝ 1 F ∧ ∀ x, ‖sp x‖ ≤ 1 / 2 →
      F x = f x ∧ fderiv ℝ F x = fderiv ℝ f x := by
  have c := contDiff_periodize4 cf hs hz
  refine ⟨_, ⟨?_, perOn_periodize4 _⟩, c, ?_⟩
  · intro x
    simpa only [periodize4, reduce4, Pi.add_apply, tx_zero, sp_add, sp_tx,
      ← tx_add, add_zero] using pf (reduce4 x)
  intro x hx
  have closed := (isClosed_eq c.continuous cf.continuous).inter
    (isClosed_eq (c.continuous_fderiv one_ne_zero) (cf.continuous_fderiv one_ne_zero))
  have cx : x ∈ closure {y | ‖sp y‖ < 1 / 2} := by
    have : sp x ∈ closure (ball 0 (1 / 2)) := by
      rwa [closure_ball _ (by norm_num), mem_closedBall_zero_iff]
    have m : MapsTo (tx (x 0)) (ball (0 : V 3) (1 / 2)) {y | ‖sp y‖ < 1 / 2} := by
      intro y hy
      rwa [mem_ofPred_eq, sp_tx, ← mem_ball_zero_iff]
    simpa only [tx_sp] using m.closure (continuous_const.tx continuous_id) this
  refine closure_minimal ?_ closed cx
  intro y hy
  have e : periodize4 f =ᶠ[𝓝 y] f :=
    (continuous_sp.norm.continuousAt.eventually_lt continuousAt_const hy).mono
      fun _ h => periodize4_eq _ h
  exact ⟨e.eq_of_nhds, e.fderiv_eq⟩

private lemma annulus {P r s : ℝ} {Γ : RadGraph} {g : V 4 → Mat 4 4}
    (hP : 0 < P) (hr : 0 < r) (hs : s < 1 / 2)
    (reg : Γ.Reg 1 univ)
    (per : Function.Periodic Γ.gap (tx P 0))
    (bounds : ∀ t v, rad v = 1 → Γ.r (t, v) ∈ Icc r s)
    (pg : BiPer P g) (cg : Continuous g) (sliced : ∀ x, Sliced (g x))
    (inflow : ∀ x, rad (sp x) = r →
      (Cone.ofSlice (g x)).temporal (grad (fun y => rad (sp y)) x))
    (outflow : Γ.Outflow g univ) :
    Ramps P {x | r ≤ rad (sp x) ∧ Γ.gap x ≤ 0} (fun x => (g x)⁻¹) := by
  let K := {x | r ≤ rad (sp x) ∧ Γ.gap x ≤ 0}
  have base_bounds x : Γ.r (base x) ∈ Icc r s := bounds _ _ (rad_angle _)
  have fit (x) (hx : x ∈ K) : ‖sp x‖ ≤ s :=
    (norm_le_rad _).trans ((sub_nonpos.mp hx.2).trans (base_bounds x).2)
  refine ⟨?_, ?_, ⟨s, hs, fit⟩, ?_⟩
  · have closed : IsClosed {x : V 4 | r ≤ rad (sp x)} :=
      isClosed_le continuous_const (continuous_rad.comp continuous_sp)
    have c : ContinuousOn Γ.gap {x | r ≤ rad (sp x)} := by
      intro x hx
      have h := hr.trans_le hx
      have nz : sp x ≠ 0 := fun hz => by simp [hz] at h
      exact (reg.cd_gap trivial nz).continuousAt.continuousWithinAt
    exact closed.isClosed_le c continuousOn_const
  · intro x
    simp only [mem_ofPred_eq, per x, sp_add, sp_tx, add_zero]
  intro w hw
  -- choose matching widths
  obtain ⟨i, hi, di⟩ := ramp_width hP (reg_const hr) (periodic_gap_const P r)
    pg cg sliced (outflow_const inflow)
  obtain ⟨j, hj, dj⟩ := ramp_width hP reg per pg cg sliced outflow
  obtain ⟨δ, hd, h⟩ := exists_between (lt_min (lt_min hi hj)
    (lt_min (lt_min hw hr) (sub_pos.mpr hs)))
  simp only [lt_min_iff] at h
  obtain ⟨⟨hi', hj'⟩, ⟨hw', hr'⟩, hs'⟩ := h
  obtain ⟨a, ha⟩ := (reg_const hr).exists_ramp one_ne_zero (by simp)
    (periodic_gap_const P r) (neg_neg_of_pos hd) (fun _ _ _ => by rw [neg_neg]; exact hr')
  obtain ⟨b, hb⟩ := reg.exists_ramp one_ne_zero (by simp) per hd
    (fun t z hz => by rw [neg_zero]; exact hr.trans_le (bounds t z hz).1)
  -- Build a function increasing along the past-directed slice normal.
  let f x := 1 - a x - b x
  have a_one {x} (hx : r ≤ rad (sp x)) : a x = 1 :=
    ha.one (sub_nonneg.mpr hx)
  have post {x} (hx : δ ≤ Γ.gap x) : f x = -1 := by
    have high := (base_bounds x).1.trans (sub_nonneg.mp (hd.le.trans hx))
    simp [f, a_one high, hb.one hx]
  have ext (x) (hx : s + δ < ‖sp x‖) : f x = -1 := by
    apply post
    unfold gap
    rarith [hx, (base_bounds x).2, norm_le_rad (sp x)]
  have pf : Periodic f (tx P 0) := fun x => by simp only [f, ha.per x, hb.per x]
  obtain ⟨χ, pχ, cχ, eq⟩ := periodize_ramp pf
    ((contDiff_const.sub ha.cd).sub hb.cd) (by rarith [hs']) ext
  refine ⟨χ, pχ, cχ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [(eq x ((fit x hx).trans hs.le)).1]
    simp [f, a_one hx.1, hb.zero hx.2]
  · refine (pχ.space.comp (fun u => |u| ≤ 1)).forall_half ?_
    intro x hx
    rw [(eq x hx).1, abs_le]
    unfold f
    exact ⟨by rarith [ha.le_one x, hb.le_one x], by rarith [ha.nonneg x, hb.nonneg x]⟩
  · refine (pχ.fderiv.space.comp₂ pg.space (fun L m => 0 ≤ L (m⁻¹ 0))).forall_half ?_
    intro x hx
    rw [(eq x hx).2]
    unfold f
    have ca := ha.cd.differentiable one_ne_zero x
    have cb := hb.cd.differentiable one_ne_zero x
    rw [fderiv_fun_sub (ca.const_sub _) cb, fderiv_const_sub]
    exact sub_nonneg.mpr ((dj (neg_nonpos.mpr hj.le) hj'.le hb x).trans
      (neg_nonneg.mpr (di (neg_le_neg hi'.le) hi.le ha x)))
  · intro x hx far
    rw [(eq x hx).1]
    rcases le_or_gt δ (Γ.gap x) with ho | ho
    · rw [post ho, abs_neg, abs_one]
    have low : δ ≤ r - rad (sp x) := by
      by_contra! hn
      exact far (reg.mem_thickening hr (fun t z hz => (bounds t z hz).1)
        hw (hn.trans hw') (ho.trans hw'))
    have hz : a x = 0 := ha.zero (by rw [gap_const]; rarith [low])
    have hout : Γ.gap x ≤ 0 := by
      unfold gap
      rarith [low, hd, (base_bounds x).1]
    simp [f, hz, hb.zero hout]

end Annulus

/-! ### Constructing the off-core damping -/

section Bulk

variable {P : ℝ} {K : Set (V 4)}

open Metric

private noncomputable abbrev cell (P : ℝ) := slabReps (Icc 0 P)

private lemma compact_cell : IsCompact (cell P) := isCompact_slabReps isCompact_Icc

private lemma collar {q : V 4 → Prop}
    (hc : IsClosed K) (ho : IsOpen {x | q x})
    (h : ∀ x ∈ cell P, x ∈ K → q x) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ x ∈ cell P, x ∈ thickening w K → q x := by
  have hs := compact_cell (P := P) |>.diff ho
  obtain ⟨w, hw, he⟩ := hs.exists_thickening_subset_open hc.isOpen_compl
    fun x hx hxK => hx.2 (h x hx.1 hxK)
  filter_upwards [Ioo_mem_nhdsGT hw] with r hr x hx hxr
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hxr
  by_contra hf
  rw [dist_comm] at hxy
  exact he (mem_thickening_iff.mpr ⟨_, ⟨hx, hf⟩, hxy.trans hr.2⟩) hy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Put the core multipliers onto the torus. -/
private lemma Ramps.globalize {g : V 4 → Mat 4 4} (hR : Ramps P K g)
    {f : V 4 → E} (cf : ContDiff ℝ 1 f) (pf : Periodic f (tx P 0)) :
    ∃ F, BiPer P F ∧ ContDiff ℝ 1 F ∧ (∀ x ∈ K, F =ᶠ[𝓝 x] f) ∧ range F ⊆ range f := by
  obtain ⟨r, hr, fit⟩ := hR.fit
  obtain ⟨s, hrs, hs⟩ := exists_between hr
  obtain ⟨u, pu, cu, -, hu⟩ := exists_contDiff_periodic_local_id_ball
    0 hs (by norm_num) hs
  refine ⟨fun x => f (tx (x 0) (u (sp x))), ⟨?_, ?_⟩, ?_, ?_, range_comp_subset_range ..⟩
  · intro x
    simp only [sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero]
    simpa only [← tx_add, add_zero] using pf (tx (x 0) (u (sp x)))
  · refine PerOn.mk fun x _ n => ?_
    rw [time_add_latt4, sp_add_latt4, pu.add_latt]
  · exact cf.comp ((contDiff_apply ℝ ℝ 0).tx
      ((cu.of_le (by simp)).comp contDiff_sp))
  · intro x hx
    have hm : ∀ᶠ y in 𝓝 x, ‖sp y‖ < s :=
      continuous_sp.norm.continuousAt.eventually_lt continuousAt_const ((fit x hx).trans_lt hrs)
    filter_upwards [hm] with y hy
    have hb : u (sp y) = sp y := hu (mem_closedBall_zero_iff.mpr hy.le)
    rw [hb, tx_sp]

private lemma penalty [FiniteDimensional ℝ E]
    {F G : V 4 → E → ℝ} {S : Set E}
    (hS : ClosedConic S) (hF : Quad F) (hG : Quad G)
    (h : ∀ x ∈ cell P, ∀ w ∈ S, w ≠ 0 → 0 ≤ G x w ∧ (G x w = 0 → F x w < 0)) :
    ∀ᶠ L : ℝ in atTop, ∀ x ∈ cell P, ∀ w ∈ S, w ≠ 0 → F x w - L * G x w < 0 := by
  have : CompactSpace (cell P) := isCompact_iff_compactSpace.mp compact_cell
  have c : Continuous ((↑) : cell P → V 4) := continuous_subtype_val
  filter_upwards [hS.penalty (hF.pull c) (hG.pull c) Quad.zero (fun x => h _ x.prop)]
    with L hL x hx w hw hn
  simpa only [mul_zero, add_zero, sub_neg] using hL ⟨x, hx⟩ w hw hn

variable {m : ℕ} {p : V 4 → Coeff E} {B : V 4 → Fiber E}

private lemma cont_grad (cB : ContDiff ℝ 1 B) : Continuous (grad B) :=
  continuous_pi fun _ => (cB.continuous_fderiv one_ne_zero).clm_apply continuous_const

open Bulk

variable {b : ℝ} {f : V 4 → ℝ}

/-- Total bulk with log-weight derivative. -/
private noncomputable def rate (b : ℝ) (p : V 4 → Coeff E)
    (B : V 4 → Fiber E) (f : V 4 → ℝ)
    (x : V 4) (w : Word m → Jet1 E) : ℝ :=
  Bulk.div b (p x) (B x) (grad B x) w 0 + fderiv ℝ f x (flux b (p x).1 (B x) w)

private lemma open_strict [FiniteDimensional ℝ E] (b : ℝ) (m : ℕ)
    (cp : Continuous p) (cB : ContDiff ℝ 1 B) (cf : ContDiff ℝ 1 f) :
    IsOpen {x | Strict b (p x) (B x) (grad B x) (fderiv ℝ f x) m} := by
  exact isOpen_strict b m cp cB.continuous (cont_grad cB) (cf.continuous_fderiv one_ne_zero)

/-! #### Large twist and blending -/

-- With unit weight, on the damping kernel the raw bulk is `F - b G`,
-- in variables already twisted. G is positive definite.

private lemma large_twist [StressAPI] [FiniteDimensional ℝ E] (P : ℝ) (m : ℕ)
    (cp : Continuous p) (hg : ∀ x, GoodWave (p x).1)
    (cB : ContDiff ℝ 1 B) (hB : ∀ x, PosFiber (B x)) :
    ∀ᶠ b in atTop, ∀ x ∈ cell P, ∀ w : Word m → Jet1 E,
      w ≠ 0 → (∀ i, damp b (p x).1 (w i) = 0) → ∀ s : Word m → E,
      ∑ i, kickBulk b (p x).1 (p x).2.1 (B x) (grad B x) (w i) (s i) < 0 := by
  let F x h := rawbulk (p x).1 (p x).2.1 (B x) (grad B x) h 0
  let G x h := 2 * stress (p x).1 (B x) h 0
  have hF : Quad F := by
    constructor
    · exact continuous_rawbulk (cp.fst.comp continuous_fst) (cp.snd.fst.comp continuous_fst)
        (cB.continuous.comp continuous_fst) ((cont_grad cB).comp continuous_fst)
        continuous_snd continuous_const
    · intro x r h
      simpa only [smul_zero, smul_eq_mul] using
        rawbulk_smul (p x).1 (p x).2.1 (B x) (grad B x) r h 0
  have hG : Quad G := by
    have : Quad (fun x => stress (p x).1 (B x)) :=
      ⟨continuous_stress (cp.fst.comp continuous_fst) (cB.continuous.comp continuous_fst)
        continuous_snd, fun _ => stress_smul _ _⟩
    exact (this.coord 0).scale continuous_const
  have hpos (x h) (hn : h ≠ 0) : 0 < G x h :=
    mul_pos two_pos (StressAPI.positive (hg x) (hB x) hn)
  filter_upwards [penalty (P := P) ClosedConic.whole hF hG (fun x _ h _ hn =>
    ⟨(hpos x h hn).le, fun hz => ((hpos x h hn).ne' hz).elim⟩)] with b hb x hx w hn hk s
  simp only [kickBulk_kernel _ _ _ _ _ _ (hk _), mul_comm 2 b, mul_assoc]
  change ∑ i, (F x (kick b (w i)) - b * G x (kick b (w i))) < 0
  apply Finset.sum_neg'
  · intro i _
    rcases eq_or_ne (kick b (w i)) 0 with hz | hz
    · simp [hz, hF.at_zero, hG.at_zero]
    exact (hb x hx _ trivial hz).le
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact ⟨i, Finset.mem_univ _, hb x hx _ trivial (kick_ne_zero b hi)⟩

private noncomputable def blend (C : ℝ) (χ f : V 4 → ℝ) (x : V 4) :=
  (1 - χ x ^ 4) * f x + C * χ x ^ 3

/-- Numerical blending step. D denotes raw divergence, v denotes flux.
The first alternative of `hk` handles the core, the second handles
the damping kernel (using that v is proportional to the slice normal). -/
private theorem blend_strict
    {χ f : V 4 → ℝ} {x v : V 4} {D C : ℝ}
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x)
    (ha : |χ x| ≤ 1) (hC : 2 * |f x| ≤ C)
    (hk : χ x = 0 ∨ (D < 0 ∧ fderiv ℝ χ x v ≤ 0))
    (h : |χ x| ≠ 1 → D + fderiv ℝ f x v < 0) :
    D + fderiv ℝ (blend C χ f) x v < 0 := by
  have he : D + fderiv ℝ (blend C χ f) x v =
      χ x ^ 4 * D + (1 - χ x ^ 4) * (D + fderiv ℝ f x v) +
        χ x ^ 2 * (3 * C - 4 * (χ x * f x)) * fderiv ℝ χ x v := by
    have hd := (((hχ.hasFDerivAt.pow 4).const_sub 1).mul hf.hasFDerivAt).add
      ((hχ.hasFDerivAt.pow 3).const_mul C)
    change HasFDerivAt (blend C χ f) _ x at hd
    rw [hd.fderiv]
    simp
    rarith
  rw [he]
  by_cases hz : χ x = 0
  · simpa [hz] using h (by simp [hz])
  obtain ⟨hD, hd⟩ := hk.resolve_left hz
  have hc : 0 ≤ 3 * C - 4 * (χ x * f x) := by
    have hcf : χ x * f x ≤ |f x| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ha
    rarith [hcf, hC, abs_nonneg (f x)]
  apply add_neg_of_neg_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg _) hc) hd)
  rw [← Even.pow_abs (by decide : Even 4)]
  apply add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (pow_pos (abs_pos.mpr hz) _) hD)
  by_cases he : |χ x| = 1
  · simp [he]
  exact mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (pow_le_one₀ (abs_nonneg _) ha)) (h he).le

/-- Insert the weight from the core test, reshaping it outside the core.
We retain strictness there on the damping kernel (which is what was
prepared with a sufficiently large twist before inserting this weight). -/
private lemma enrich [FiniteDimensional ℝ E] [StressAPI]
    (cp : Continuous p) (hg : ∀ x, GoodWave (p x).1)
    (hR : Ramps P K (fun x => (p x).1)) (hc : Core P K p m) :
    ∀ᶠ b in atTop, ∃ (B : V 4 → Fiber E) (f : V 4 → ℝ),
      BiPer P B ∧ ContDiff ℝ 1 B ∧ (∀ x, PosFiber (B x)) ∧
      BiPer P f ∧ ContDiff ℝ 1 f ∧
      (∀ x ∈ cell P, x ∈ K → Strict b (p x) (B x) (grad B x) (fderiv ℝ f x) m) ∧
      ∀ x ∈ cell P, ∀ w : Word m → Jet1 E, Stencil (fun i => (w i).2) → w ≠ 0 →
        (∀ i, damp b (p x).1 (w i) = 0) → rate b p B f x w < 0 := by
  obtain ⟨B₀, pB₀, cB₀, pos, test⟩ := hc
  obtain ⟨B, pB, cB, eqB, sub⟩ := hR.globalize cB₀ pB₀
  have hB (x) : PosFiber (B x) := by
    obtain ⟨y, hy⟩ := sub (mem_range_self x)
    exact hy ▸ pos y
  filter_upwards [large_twist P m cp hg cB hB] with b hb
  obtain ⟨f₀, pf₀, cf₀, strict₀⟩ := test b
  obtain ⟨f, pf, cf, eqf, -⟩ := hR.globalize cf₀ pf₀
  have strict : ∀ x ∈ K, Strict b (p x) (B x) (grad B x) (fderiv ℝ f x) m := by
    intro x hx
    rw [(eqB x hx).eq_of_nhds, grad_congr (eqB x hx), (eqf x hx).fderiv_eq]
    exact strict₀ x hx
  obtain ⟨d, hd, hd'⟩ := (eventually_mem_nhdsWithin.and
    (collar hR.closed (open_strict b m cp cB cf) (fun x _ => strict x))).exists
  obtain ⟨χ, pχ, cχ, zero, size, slope, ext⟩ := hR.ramps d hd
  obtain ⟨C, hC⟩ := (compact_cell (P := P) |>.image
    (continuous_const.mul cf.continuous.abs : Continuous (fun x => 2 * |f x|))).bddAbove
  have use_at {x} (hx : x ∈ cell P) {w : Word m → Jet1 E}
      (hw : Stencil (fun i => (w i).2)) (hn : w ≠ 0)
      (either : x ∈ K ∨ (∀ i, damp b (p x).1 (w i) = 0)) :
      rate b p B (blend C χ f) x w < 0 := by
    refine blend_strict (cχ.differentiable one_ne_zero x) (cf.differentiable one_ne_zero x)
      (size x) (hC ⟨x, hx, rfl⟩) ?_ ?_
    · rcases either with h | h
      · exact .inl (zero x h)
      refine .inr ⟨hb x hx w hn h _, ?_⟩
      rw [flux, map_sum]
      exact Finset.sum_nonpos fun i _ => stress_kernel (hg x) (hB x) (h i) (slope x)
    · intro ne
      exact hd' x hx (of_not_not fun h => ne (ext x hx.2 h)) w hw hn
  refine ⟨B, blend C χ f, pB, cB, hB, ?_, ?_,
    fun x hx h w hw hn => use_at hx hw hn (.inl h),
    fun x hx w hw hn h => use_at hx hw hn (.inr h)⟩
  · exact pχ.comp₂ pf (fun s t => (1 - s ^ 4) * t + C * s ^ 3)
  · exact ((contDiff_const.sub (cχ.pow _)).mul cf).add (contDiff_const.mul (cχ.pow _))

/-! #### Artificial damping -/

/-- Strictness purchased by unit damping. -/
private noncomputable def gain (b : ℝ) (g : Mat 4 4) (B : Fiber E)
    (w : Word m → Jet1 E) : ℝ :=
  2 * ∑ i, B (damp b g (w i)) (damp b g (w i))

private lemma gain_pos {B : Fiber E} (hB : PosFiber B)
    (b : ℝ) (g : Mat 4 4) (w : Word m → Jet1 E) :
    0 ≤ gain b g B w ∧ (gain b g B w = 0 → ∀ i, damp b g (w i) = 0) := by
  have nn (z) : 0 ≤ B z z := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    exact (hB.pos z hz).le
  refine ⟨mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => nn _), fun h i => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => nn _)).mp
    ((mul_eq_zero.mp h).resolve_left two_ne_zero) i (Finset.mem_univ _)
  exact of_not_not fun hi => (hB.pos _ hi).ne' this

private lemma quad_gain (b : ℝ) (m : ℕ)
    {g : V 4 → Mat 4 4} (cg : Continuous g) (cB : Continuous B) :
    Quad (fun x => gain (m := m) b (g x) (B x)) where
  cont := by
    have d (i : Word m) : Continuous
        (fun p : V 4 × (Word m → Jet1 E) => damp b (g p.1) (p.2 i)) :=
      ((continuous_damp b).comp (cg.comp continuous_fst)).clm_apply
        ((continuous_apply i).comp continuous_snd)
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((cB.comp continuous_fst).clm_apply (d i)).clm_apply (d i))
  smul x c w := by
    simp only [gain, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul,
      ← Finset.mul_sum, mul_left_comm 2 c, sq, mul_assoc]

private lemma div_damped (b L s : ℝ) (q : Coeff E) (B : Fiber E) (dB : Fin 4 → Fiber E)
    (w : Word m → Jet1 E) :
    Bulk.div b (dampCoeff b (L * s) q) B dB w 0 =
      Bulk.div b q B dB w 0 - L * (s * gain b q.1 B w) := by
  simp only [Bulk.div, Pi.zero_apply, add_zero, gain, Finset.mul_sum,
    ← Finset.sum_sub_distrib, dampCoeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_apply, smul_apply,
    sub_right_comm, sub_eq_add_neg _ (_ • _), kickBulk_add, map_neg, map_smul, smul_eq_mul]
  rarith

/-! #### Stability -/

variable [FiniteDimensional ℝ E]

/-- Reserve a compact set of good coefficients for the bulk robustness theorem. -/
private lemma reserve (hP : 0 < P) (hp : BiPer P p)
    (cp : Continuous p) (hg : ∀ x, GoodWave (p x).1) :
    ∃ (C : Set (Coeff E)) (ε : ℝ), IsCompact C ∧ (∀ q ∈ C, GoodWave q.1) ∧
      0 < ε ∧ ∀ x q, GoodWave q.1 → dist q (p x) < ε → q ∈ C := by
  have h := hp.isCompact_range hP cp
  have ho : IsOpen {q : Coeff E | (q.1.IsSymm → Lorentz q.1) ∧ q.1 0 0 < 0} :=
    (isOpen_lorentz.preimage continuous_fst).inter
      (isOpen_lt (by fun_prop : Continuous (fun q : Coeff E => q.1 0 0)) continuous_const)
  obtain ⟨ε, he, sub⟩ := h.exists_cthickening_subset_open ho (by
    rintro _ ⟨x, rfl⟩
    exact ⟨fun _ => (hg x).1, (hg x).2⟩)
  refine ⟨_, ε,
    (h.cthickening (r := ε)).inter_right (isClosed_isSymm.preimage continuous_fst),
    fun _ hq => ⟨(sub hq.1).1 hq.2, (sub hq.1).2⟩, he, fun x q hq d => ⟨?_, hq.1.isSymm⟩⟩
  exact mem_cthickening_of_dist_le _ _ _ _ (mem_range_self x) d.le

private lemma stable [StressAPI] (hP : 0 < P)
    (pp : BiPer P p) (cp : Continuous p) (hg : ∀ x, GoodWave (p x).1)
    (pB : BiPer P B) (cB : ContDiff ℝ 1 B) (hB : ∀ x, PosFiber (B x))
    (pf : BiPer P f) (cf : ContDiff ℝ 1 f)
    (hs : ∀ x ∈ cell P, Strict b (p x) (B x) (grad B x) (fderiv ℝ f x) m) :
    Stable p m := by
  obtain ⟨C, r, hC, hgC, hr, near⟩ := reserve hP pp cp hg
  have rep : ∀ x ∈ univ, ∃ z, x + z ∈ cell P ∧ Function.Periodic p z ∧
      Function.Periodic B z ∧ Function.Periodic f z := by
    intro x _
    obtain ⟨k, n, h⟩ := BiPer.repr hP x
    rw [add_assoc] at h
    exact ⟨_, h,
      fun y => by rw [← add_assoc, pp.shift],
      fun y => by rw [← add_assoc, pB.shift],
      fun y => by rw [← add_assoc, pf.shift]⟩
  obtain ⟨K, δ, ε, hK, hδ, hε, H⟩ :=
    current_bounds hB cB cf rep compact_cell cp.continuousOn hs hC hgC
  refine ⟨K, δ, min r ε, fun x G w => Real.exp (f x) • flux b G (B x) w,
    hK, hδ, lt_min hr hε, ?_, ?_⟩
  · exact (pf.comp₂ pB fun v y => (fun G w => Real.exp v • flux (m := m) b G y w :
      Mat 4 4 → (Word m → Jet1 E) → V 4)).space
  intro g A U x good d cg cU st
  obtain ⟨dr, de⟩ := lt_min_iff.mp d
  have hb := (H (mem_univ _) (near x (_, _, A) good dr) cg cU st).1
  rw [eq_true de.le] at hb
  exact hb

/-! #### Simultaneous choice; conclusion -/

/-- One parameter choice works simultaneously through order M.
Take b large, then the support collar narrow, then the damping multiple large. -/
private lemma collect {g : V 4 → Mat 4 4} (hR : Ramps P K g) (M : ℕ)
    (works : ℝ → (V 4 → ℝ) → ℕ → Prop)
    (h : ∀ m ≤ M, ∀ᶠ b in atTop, ∀ᶠ w in 𝓝[>] (0 : ℝ),
      ∀ σ, BiPer P σ → Continuous σ → (∀ x, 0 ≤ σ x) →
      (∀ x ∈ cell P, σ x = 0 → x ∈ thickening w K) →
      ∀ᶠ L in atTop, works b (fun x => L * σ x) m) :
    ∃ (b : ℝ) (σ : V 4 → ℝ) (w : ℝ), BiPer P σ ∧ ContDiff ℝ ∞ σ ∧
      0 < w ∧ (∀ x ∈ thickening w K, σ x = 0) ∧ ∀ m ≤ M, works b σ m := by
  obtain ⟨b, hb⟩ := ((eventually_all_finite (finite_Iic M)).mpr h).exists
  obtain ⟨w, hw, hw0, mask, pm, cm, h1, h0⟩ :=
    (((eventually_all_finite (finite_Iic M)).mpr hb).and
      (eventually_mem_nhdsWithin.and (BiPer.mask K hR.periodic hR.fit))).exists
  let σ (x) := (1 - mask x)^2
  have pσ : BiPer P σ := pm.comp (fun t => (1 - t)^2)
  have cσ : ContDiff ℝ ∞ σ := (contDiff_const.sub cm).pow 2
  have hz (x) (hx : x ∈ cell P) (he : σ x = 0) : x ∈ thickening w K := by
    by_contra hc
    simp [σ, (h0 x hx.2 hc).eq_of_nhds] at he
  obtain ⟨L, hL⟩ := ((eventually_all_finite (finite_Iic M)).mpr (fun m hm =>
    hw m hm σ pσ cσ.continuous (fun _ => sq_nonneg _) hz)).exists
  exact ⟨b, fun x => L * σ x, w / 2, pσ.comp _, contDiff_const.mul cσ, half_pos hw0,
    fun x hx => by simp [σ, h1 x hx], hL⟩

private lemma exterior [StressAPI] {M : ℕ} (hP : 0 < P)
    (pp : BiPer P p) (cp : Continuous p) (hg : ∀ x, GoodWave (p x).1)
    (hR : Ramps P K (fun x => (p x).1))
    (hc : ∀ m ≤ M, Core P K p m) :
    ∃ (b : ℝ) (σ : V 4 → ℝ) (w : ℝ), BiPer P σ ∧ ContDiff ℝ ∞ σ ∧
      0 < w ∧ (∀ x ∈ thickening w K, σ x = 0) ∧
      ∀ m ≤ M, Stable (fun x => dampCoeff b (σ x) (p x)) m := by
  refine collect hR M (fun b σ => Stable (fun x => dampCoeff b (σ x) (p x))) ?_
  intro m hm
  filter_upwards [enrich cp hg hR (hc m hm)] with b h
  obtain ⟨B, f, pB, cB, hB, pf, cf, core, ker⟩ := h
  filter_upwards [collar hR.closed (open_strict b m cp cB cf) core]
    with d hd σ pσ cσ nn loc

  -- Final penalty, using the damping wherever the collar does not give strictness.
  let S := {w : Word m → Jet1 E | Stencil (fun i => (w i).2)}
  have hS : ClosedConic S := stencil_conic m
  have hF : Quad (rate (m := m) b p B f) :=
    (div_zero_quad b m cp cB.continuous (cont_grad cB)).add
      ((flux_quad b m cp.fst cB.continuous).map (cf.continuous_fderiv one_ne_zero))
  let G x w := σ x * gain (m := m) b (p x).1 (B x) w
  have hG : Quad G := (quad_gain b m cp.fst cB.continuous).scale cσ
  have strict (x) (hx : x ∈ cell P) (w) (hw : w ∈ S) (hn : w ≠ 0) :
      0 ≤ G x w ∧ (G x w = 0 → rate b p B f x w < 0) := by
    obtain ⟨pos, hz⟩ := gain_pos (hB x) b (p x).1 w
    refine ⟨mul_nonneg (nn x) pos, fun he => ?_⟩
    rcases mul_eq_zero.mp he with e | e
    · exact hd x hx (loc x hx e) w hw hn
    · exact ker x hx w hw hn (hz e)
  filter_upwards [penalty hS hF hG strict] with L hL
  refine stable (b := b) hP (pσ.comp₂ pp (fun s => dampCoeff b (L * s)))
    (continuous_dampCoeff b (continuous_const.mul cσ) cp) hg pB cB hB pf cf ?_
  intro x hx w hw hn
  rw [div_damped, sub_add_eq_add_sub]
  exact hL x hx w hw hn

end Bulk

public theorem makeDampingAPI [StressAPI] : DampingAPI where
  exterior := exterior
  ramps_annulus := annulus

end Auxiliary
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.Auxiliary.makeDampingAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

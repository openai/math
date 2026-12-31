module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalVariationAPI
import Mathlib.Analysis.Calculus.Deriv.CompMul
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorProjection

/-!
# Excluding compact immersed spacelike solids too

Paper VI trap barrier definition (JG3c): a solid has weakly outer
trapped boundary if there the outward future null expansion is ≤ 0.
Here is a local formulation, to avoid any need for a global manifold-
with-boundary formalism; we exclude even more sets. We test a compact
image by asking for just *one* local sheet at each point of it: self-
intersections cause no difficulty.

For clarity on the geometric conventions:

* Take any C² immersion of a nonempty compact spacelike three-manifold
  with boundary. Through every point of its image take a parametrization
  of one sheet by a ball (at an interior point) or a half-ball (at a
  boundary point; coordinate 0 nonnegative). As usual for manifolds with
  boundary take C² up to and including the boundary, i.e. with local C²
  extensions there. (If defined by derivatives continuous up to the
  boundary, extensions follow as usual in coordinates, e.g. by defining
  on the other side a linear combination of reflections with transverse
  factors −1,−2,−3, coefficients chosen by Vandermonde to match derivatives
  through order two.)
* At the center we normalize parameters so induced metric there is identity;
  this convention applies in particular to the boundary sheet (orthonormalize
  tangent coordinates first, then choose inward unit normal to them in the
  solid tangent 3-space).
* For any outward future null normal k of the boundary surface at the center,
  the null expansion there is
  `-∑ i, g(k,accel(boundary coordinate curve i))`.
  This is the traced null second form; equivalently the sum of
  `g(∇_{eᵢ} k,eᵢ)` for a local field of such normals by metric compatibility
  (differentiate orthogonality along each of the two coordinate curves).
  We use this acceleration formula. Outward is tested by strict negative
  pairing with the inward coordinate direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Matrix ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {M : Mfd 4} (g : Lor M)

@[expose] public section

/-- A boundary condition required of a solid sheet if it is not interior:
outward future null expansion ≤ 0 at its center. -/
def WeakBoundary (p : M) (f : V 3 → M) : Prop :=
  ∀ k, g.causal p k → k ≠ 0 → bil (g.mat p) k k = 0 →
    (∀ i : Fin 2, bil (g.mat p) k ((jac (flat 3) M f 0).col i.succ) = 0) →
    bil (g.mat p) k ((jac (flat 3) M f 0).col 0) < 0 →
    0 ≤ ∑ i : Fin 2, bil (g.mat p) k
      (M.accel g.mat (fun t ↦ f (t • Pi.single i.succ 1)) 0)

structure SolidSheet (S : Set M) (p : M) (f : V 3 → M) : Prop where
  cd : CdAt (flat 3) M 2 f 0
  base : f 0 = p
  orth : pull (g.mat p) (jac (flat 3) M f 0) = 1
  half : ∀ᶠ x in 𝓝 (0 : V 3), 0 ≤ x 0 → f x ∈ S
  condition : (∀ᶠ x in 𝓝 (0 : V 3), f x ∈ S) ∨ g.WeakBoundary p f

/-- In particular excludes a C² immersed compact spacelike solid with
nonempty, weakly outer trapped boundary; see the module documentation. -/
def NoWeakSolid (U : Set M) : Prop :=
  ¬ ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ S ⊆ U ∧
    ∀ p ∈ S, ∃ f, g.SolidSheet S p f

end

variable {g} {U S : Set M}

lemma SolidSheet.paths {p : M} {f : V 3 → M} (h : g.SolidSheet S p f)
    (hd : (g.mat p).det ≠ 0) :
    ∃ c, g.OuterPaths S p c := by
  -- Test curves
  let A := jac (flat 3) M f 0
  let a (v : V 3) (t : ℝ) := t • v
  let e (i : Fin 3) : V 3 := Pi.single i 1
  let c v := f ∘ a v
  have z v : a v 0 = 0 := zero_smul ℝ _
  have cd v : CdAt line (flat 3) 2 (a v) 0 :=
    (cdAt_iff_contDiffAt line (flat 3)).mpr (contDiffAt_id.smul contDiffAt_const)
  have cont v : Tendsto (a v) (𝓝 0) (𝓝 0) := z v ▸ (cd v).continuousAt
  have cc v : CdAt line M 2 (c v) 0 := by
    apply CdAt.comp 0 _ (cd v)
    rw [z]; exact h.cd
  have b v : c v 0 = p := by simp only [c, Function.comp_apply, z, h.base]
  have vel₀ v : vel M (c v) 0 = A *ᵥ v := by
    have hj : HasJacAt (flat 3) M f A (a v 0) := by rw [z]; exact h.cd.hasJacAt (by decide)
    have hv : HasVelAt (flat 3) (a v) v 0 := hasVelAt_flat_iff.mpr
      (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v)
    exact (hj.comp_hasVelAt _ hv).vel
  have vel' i : vel M (c (e i)) 0 = A.col i := by rw [vel₀]; exact A.mulVec_single_one i
  refine ⟨fun i ↦ c (e i.succ), fun _ ↦ cc _, fun _ ↦ b _, fun i ↦ ?_, fun i j ↦ ?_, ?_⟩
  · filter_upwards [(cont (e i.succ)).eventually h.half] with t ht
    exact ht (by simp [a, e, (Fin.succ_ne_zero i).symm])
  · rw [vel', vel', ← pull_apply, h.orth, Matrix.one_apply]
    simp only [Fin.succ_inj]
  intro k tk kn kz sk ok
  simp only [vel'] at ok
  -- k can't be orthogonal to the inward coordinate direction too.
  have nz : bil (g.mat p) k (A.col 0) ≠ 0 := by
    intro hz
    have all : ∀ i, bil (g.mat p) k (A.col i) = 0 := Fin.cases hz ok
    have pos : (pull (g.mat p) A).PosDef := by rw [h.orth]; exact Matrix.PosDef.one
    apply kn; apply ext_bil_left hd
    intro v
    obtain ⟨r, w, rfl⟩ := prependCol_surjective (transversality_of_spacelike pos kz.le kn) v
    have eq : A *ᵥ w = ∑ i, w i • A.col i := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.col, Finset.sum_apply, mul_comm]
    rw [bil_zero_left, eq]
    simp [bil_add_right, bil_sum_right, bil_smul_right, all, kz]
  -- By the support property, k must therefore point strictly outward.
  have out : bil (g.mat p) k (A.col 0) < 0 := by
    refine lt_of_le_of_ne ?_ nz
    rw [← vel']
    apply sk _ (cc _) (b _)
    filter_upwards [((cont (e 0)).eventually h.half).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht (ht' : 0 < t)
    exact ht (by simp [a, e, ht'.le])
  rcases h.condition with hin | hb
  · have hin' := sk _ (cc (-e 0)) (b _)
      (((cont _).eventually hin).filter_mono nhdsWithin_le_nhds)
    rw [vel₀, Matrix.mulVec_neg, ← vel₀, vel', bil_neg_right, neg_nonpos] at hin'
    exact (out.not_ge hin').elim
  · exact hb k tk kn kz ok out

/-- Conclusion excluding both types of traps. -/
public lemma NoOuterTrapSet.exclusions [Cau.VarAPI] (h : g.NoOuterTrapSet U)
    (hv : g.Vacuum ∞ U) : g.NoWeakTrap U ∧ g.NoWeakSolid U := by
  constructor
  · apply Cau.VarAPI.noWeakTrap hv
    rintro ⟨S, hS⟩
    exact h ⟨S, hS.outer⟩
  · rintro ⟨S, n, c, s, hs⟩
    refine h ⟨S, c, n, s, fun p hp ↦ ?_⟩
    obtain ⟨_, hf⟩ := hs p hp
    exact hf.paths (hv.isMetricAt (s hp)).det_ne

/-! ## Constant rescaling -/

lemma vel_mul_left (c : ℝ → M) (a t : ℝ) :
    vel M (fun s ↦ c (a * s)) t = a • vel M c (a * t) := by
  rw [vel_eq_deriv_chart, vel_eq_deriv_chart]
  exact deriv_comp_mul_left a (M.chart (c (a * t)) ∘ c) t

lemma accel_mul_left (G : M → Mat 4 4) (c : ℝ → M) (a t : ℝ) :
    M.accel G (fun s ↦ c (a * s)) t = a ^ 2 • M.accel G c (a * t) := by
  let v s := jac M (flat 4) (M.chart (c (a * t))) (c s) *ᵥ vel M c s
  simp only [Mfd.accel, Mfd.covAlong, vel_mul_left, Mfd.pchrist, Matrix.mulVec_smul,
    Coord.christApply_smul_left, Coord.christApply_smul_right, sq, mul_smul, smul_add]
  rw [deriv_fun_const_smul_field, deriv_comp_mul_left a v]

lemma accel_scale (g : Lor M) {r : ℝ} (hr : r ≠ 0) (c : ℝ → M) (t : ℝ) :
    M.accel (g.scale r).mat c t = M.accel g.mat c t := by
  rw [g.scale_mat]
  simp only [Mfd.accel, Mfd.covAlong, Mfd.pchrist, Mfd.inChart_smul, Coord.christApply_smul hr]

public lemma NoOuterTrapSet.scale (h : g.NoOuterTrapSet U) {r : ℝ} (hr : 0 < r) :
    (g.scale r).NoOuterTrapSet U := by
  rintro ⟨S, H⟩
  apply h
  refine ⟨S, H.compact, H.nonempty, H.subset, fun x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := H.paths x hx
  let a := Real.sqrt r
  have aa : a ^ 2 = r := Real.sq_sqrt hr.le
  have cd : CdAt line line 2 (fun t ↦ a * t) 0 :=
    (cdAt_iff_contDiffAt line line).mpr (contDiffAt_const.mul contDiffAt_id)
  have ct : Tendsto (fun t ↦ a * t) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using!
      (show Continuous (fun t ↦ a * t) from continuous_const.mul continuous_id').tendsto (0 : ℝ)
  have gb u v : bil ((g.scale r).mat x) u v = r * bil (g.mat x) u v :=
    smul_bil ..
  refine ⟨fun i t ↦ c i (a * t), fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ct.eventually (hc.mem i),
    fun i j ↦ ?_, ?_⟩
  · exact CdAt.comp (g := c i) 0 (by rw [mul_zero]; exact hc.cd i) cd
  · rw [mul_zero]; exact hc.base i
  · rw [vel_mul_left, vel_mul_left, mul_zero, bil_smul_left, bil_smul_right, ← mul_assoc,
      ← sq, aa, ← gb]
    exact hc.orth ..
  · intro k ck kn kz sk ok
    have sk' : (g.scale r).Supports S x k := by
      intro d hd b m
      rw [gb]
      exact mul_nonpos_of_nonneg_of_nonpos hr.le (sk d hd b m)
    have ok' i : bil ((g.scale r).mat x) k (vel M (c i) 0) = 0 := by
      have ho := ok i
      rw [vel_mul_left, mul_zero, bil_smul_right] at ho
      rw [gb, ← aa, sq, mul_assoc, ho, mul_zero]
    have ht := hc.trap k ((g.scale_causal hr).mpr ck) kn
      (by rw [gb, kz, mul_zero]) sk' ok'
    simpa only [accel_mul_left, aa, mul_zero, bil_smul_right, accel_scale g hr.ne', gb] using ht

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

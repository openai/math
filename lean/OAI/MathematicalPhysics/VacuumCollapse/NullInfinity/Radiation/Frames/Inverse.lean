module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The inverse of a face parametrization

First remove the angular diffeomorphism to get a triangular map
`p ↦ (z(p)₀, sp p)`. The inverse function theorem gives its local
inverse; since the spatial component is unchanged, this local inverse
can be used to prove smoothness of the global inverse to `z`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Inverse

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching.News SmoothBranching.NP Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open SmoothBranching SmoothBranching.Extensions

def move (z : V 4 → V 4) (p : V 4) := tx (z p 0) (sp p)

variable {z : V 4 → V 4} {p : V 4}

lemma sp_move (z : V 4 → V 4) (p : V 4) : sp (move z p) = sp p := sp_tx ..

lemma inj (hz : Parametrizes z) : InjOn (move z) cyl := by
  obtain ⟨ψ, _, hψ⟩ := hz.angle
  intro p hp q hq he
  have es : sp p = sp q := by rw [← sp_move z p, he, sp_move]
  have et : z p 0 = z q 0 := congrFun he 0
  apply hz.bij.injOn hp hq
  rw [← tx_sp (z p), hψ p hp, et, es, ← hψ q hq, tx_sp]

lemma germ (hz : Parametrizes z) (hp : p ∈ cyl) :
    ∃ g, ContDiffAt ℝ ∞ g (move z p) ∧ ∀ᶠ y in 𝓝 (move z p), move z (g y) = y := by
  have hc : ContDiffAt ℝ ∞ (move z) p :=
    (contDiffAt_pi.mp (hz.cd p hp) 0).tx contDiff_sp.contDiffAt
  have hd := hc.differentiableAt infinity
  have k : Function.Injective (fderiv ℝ (move z) p) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hs : sp x = 0 := by
      change spCLM 3 x = 0
      have e : spCLM 3 ∘ move z = spCLM 3 := funext (sp_move z)
      have d := fderiv_comp p (spCLM 3).differentiableAt hd
      rw [e, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at d
      rw [d, ContinuousLinearMap.comp_apply, hx, map_zero]
    have et : pd 0 (move z) p 0 = pd 0 z p 0 := by
      rw [← pd_apply hd, ← pd_apply ((hz.cd p hp).differentiableAt infinity)]
      rfl
    have he : x 0 * pd 0 z p 0 = 0 := by
      rw [fderiv_tangent _ (by rw [hs, dotProduct_zero]), hs] at hx
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hx
      rw [← et]
      exact congrFun hx 0
    rw [← tx_sp x, hs, (mul_eq_zero.mp he).resolve_right (hz.decreasing p hp).ne, tx_zero_zero]
  let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ (move z) p).toLinearMap k).toContinuousLinearEquiv
  have d : HasFDerivAt (move z) (A : _ →L[ℝ] _) p := hd.hasFDerivAt
  exact ⟨_, hc.to_localInverse d infinity,
    (hc.hasStrictFDerivAt' d infinity).eventually_right_inverse⟩

lemma sp_ne {x} (hx : x ∈ scri \ {0}) : sp x ≠ 0 := by
  intro h
  exact hx.2 (show x = 0 by rw [← tx_sp x, ← hx.1.1, h, rad_zero, tx_zero_zero])

public lemma marking (hz : Parametrizes z) :
    ∃ h, ∀ x ∈ scri \ {0}, h x ∈ cyl ∧ z (h x) = x ∧ ContDiffAt ℝ ∞ h x := by
  obtain ⟨ψ, ⟨_, _, χ, m, c, l, _⟩, e⟩ := hz.angle
  let k := fun x : V 4 => tx (x 0) (χ (dir (sp x)))
  let r := Function.invFunOn (move z) cyl
  refine ⟨r ∘ k, fun x hx => ?_⟩
  have ne := sp_ne hx
  have ck : ContDiffAt ℝ ∞ k x :=
    (contDiff_apply ℝ ℝ 0).contDiffAt.tx
      ((c _ (rad_dir ne)).comp x ((contDiffAt_dir ne).comp x contDiff_sp.contDiffAt))
  obtain ⟨p, hp, rfl⟩ := hz.bij.surjOn hx
  have ed : dir (sp (z p)) = ψ (sp p) := by
    have nz : z p 0 ≠ 0 := hx.1.1 ▸ mt rad_eq_zero.mp ne
    rw [dir, hx.1.1, e p hp, inv_smul_smul₀ nz]
  have ek : k (z p) = move z p := by dsimp only [k]; rw [ed, l hp]; rfl
  have er : (r ∘ k) (z p) = p := by
    rw [Function.comp_apply, ek]
    exact (inj hz).leftInvOn_invFunOn hp
  refine ⟨by rwa [er], by rw [er], ?_⟩
  obtain ⟨g, cg, hg⟩ := germ hz hp
  rw [← ek] at cg hg
  apply (cg.comp _ ck).congr_of_eventuallyEq
  filter_upwards [ck.continuousAt.eventually hg, continuous_sp.continuousAt.eventually_ne ne]
    with y he hy
  have h : g (k y) ∈ cyl := by
    change sp _ ∈ sky
    rw [← sp_move z, he]
    dsimp only [k]
    rw [sp_tx]
    exact m (rad_dir hy)
  exact (congrArg r he.symm).trans ((inj hz).leftInvOn_invFunOn h)

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Inverse

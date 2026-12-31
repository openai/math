module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.SwitchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# The induced degenerate metric on the cylinder

Compatibility with angular slots and with relabeling.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.News SmoothBranching.NP Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

lemma q_dot {p : V 4} {v : V 3} (h : sp p ⬝ᵥ v = 0) : q p *ᵥ v = v := by
  rw [q, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, h, Matrix.one_mulVec,
      MulOpposite.op_zero, zero_smul, sub_zero]

variable {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {z v : V 4 → V 4} {w : V 4 → ℝ} {p : V 4}

structure BasedAt (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (z : V 4 → V 4)
    (w : V 4 → ℝ) (p : V 4) : Prop extends WeakAt g Ω z w p where
  on_cyl : p ∈ cyl
  symm : (g (z p)).IsSymm
  ll : bil (g (z p)) (pd 0 z p) (pd 0 z p) = 0
  le : ∀ i, bil (g (z p)) (pd 0 z p) (da i z p) = 0

lemma weak_of_round (hz : Parametrizes z) (hr : Round g Ω z w v) (hp : p ∈ cyl) :
    WeakAt g Ω z w p := by
  have h := hr p hp
  exact ⟨hz.bij.mapsTo hp, hz.cd p hp, h.positive, h.cut, h.gradient⟩

lemma da_comp' {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {f : V 4 → E} {k : E → F}
    (hk : DifferentiableAt ℝ k (f p)) (hf : DifferentiableAt ℝ f p) (i : Fin 3) :
    da i (k ∘ f) p = fderiv ℝ k (f p) (da i f p) := by
  rw [da, fderiv_comp p hk hf]; rfl

lemma based (hf : OnFace g Ω) (hp : p ∈ cyl) (hm : ∀ᶠ y in 𝓝[cyl] p, WeakAt g Ω z w y) :
    BasedAt g Ω z w p := by
  have h := hm.self_of_nhdsWithin hp
  have dz := h.cd.differentiableAt infinity
  have dΩ := hf.diff _ h.mem
  have e : Ω ∘ z =ᶠ[𝓝[cyl] p] (fun _ => 0) := hm.mono fun _ hy => hf.zero _ hy.mem
  refine ⟨h, hp, hf.symm _ h.mem, ?_, fun i => ?_⟩
  · apply (mul_eq_zero.mp ?_).resolve_left h.positive.ne'
    rw [← h.gradient, ← pd_comp dΩ dz, pd0_congr hp e (dΩ.comp _ dz) (differentiableAt_const _),
        pd_const]
  · apply (mul_eq_zero.mp ?_).resolve_left h.positive.ne'
    rw [← h.gradient, ← da_comp' dΩ dz, da_congr hp e (dΩ.comp _ dz) (differentiableAt_const _),
        da, fderiv_fun_const]; rfl

lemma based_of_round (hf : OnFace g Ω) (hz : Parametrizes z) (hr : Round g Ω z w v) (hp : p ∈ cyl) :
    BasedAt g Ω z w p :=
  based hf hp (mem_of_superset self_mem_nhdsWithin fun _ => weak_of_round hz hr)

lemma BasedAt.metric (h : BasedAt g Ω z w p)
    {x y : V 4} (hx : sp p ⬝ᵥ sp x = 0) (hy : sp p ⬝ᵥ sp y = 0) :
    w p ^ 2 * bil (g (z p)) (fderiv ℝ z p x) (fderiv ℝ z p y) = sp x ⬝ᵥ sp y := by
  let G := w p ^ 2 • g (z p)
  have he i j : bil G (da i z p) (da j z p) = q p i j := (smul_bil ..).trans (h.cut i j)
  have ht : bil G (pd 0 z p) (fderiv ℝ z p y) = 0 := by
    dsimp only [G]
    rw [smul_bil, fderiv_tangent _ hy]
    simp only [bil_add_right, bil_smul_right, bil_sum_right, h.ll, h.le,
      mul_zero, Finset.sum_const_zero, add_zero]
  have ha i : bil G (da i z p) (fderiv ℝ z p y) = sp y i := by
    have hz : bil G (da i z p) (pd 0 z p) = 0 := by
      dsimp only [G]
      rw [smul_bil, bil_comm h.symm, h.le, mul_zero]
    rw [fderiv_tangent _ hy, bil_add_right, bil_smul_right, hz, mul_zero, zero_add, bil_sum_right]
    simp only [bil_smul_right, he]
    exact (dotProduct_comm ..).trans (congrFun (q_dot hy) i)
  rw [← smul_bil]
  change bil G _ _ = _
  rw [fderiv_tangent _ hx, bil_add_left, bil_smul_left, ht, mul_zero, zero_add, bil_sum_left]
  simp only [bil_smul_left, ha]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames

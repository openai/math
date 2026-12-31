module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.ClassicalProblem

/-!
# Parabolic scaling of the classical periodic problem

Scaling space by r and time by r² preserves viscosity. Velocity is
multiplied by r and pressure by r².
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set

open Function
open scoped ContDiff

theorem cubicLattice_smul {L M r : ℝ} (eq : r * L = M) (g : cubicLattice L) :
    r • (g : R3) ∈ cubicLattice M := by
  intro i
  obtain ⟨n, h⟩ := g.2 i
  exact ⟨n, by simp only [PiLp.smul_apply, smul_eq_mul, h, ← eq]; ring⟩

variable {Γ Λ : AddSubgroup R3} {r : ℝ}
  (maps : ∀ g : Λ, r • (g : R3) ∈ Γ)
include maps

lemma periodic_scale {E : Type} [SMul ℝ E] {a : R3 → E}
    (per : ∀ k : Γ, Periodic a (k : R3)) (s : ℝ) (g : Λ) :
    Periodic (fun x => s • a (r • x)) (g : R3) := by
  intro x
  simp only [smul_add, per ⟨_, maps g⟩ (r • x)]

theorem SolvesPeriodically.scale {ν T : ℝ} (hr : 0 < r)
    {a : R3 → R3} {u : ℝ → R3 → R3} {p : ℝ → R3 → ℝ}
    (h : SolvesPeriodically Γ ν (r ^ 2 * T) a u p) :
    SolvesPeriodically Λ ν T (fun x => r • a (r • x))
      (fun t x => r • u (r ^ 2 * t) (r • x))
      (fun t x => r ^ 2 • p (r ^ 2 * t) (r • x)) := by
  have sq := sq_pos_of_pos hr
  have times {s} (hs : s ∈ Icc 0 T) : r ^ 2 * s ∈ Icc 0 (r ^ 2 * T) :=
    ⟨mul_nonneg sq.le hs.1, mul_le_mul_of_nonneg_left hs.2 sq.le⟩
  have inside {s} (hs : s ∈ Ioo 0 T) : r ^ 2 * s ∈ Ioo 0 (r ^ 2 * T) :=
    ⟨mul_pos sq hs.1, mul_lt_mul_of_pos_left hs.2 sq⟩
  let d (z : ℝ × R3) := (r ^ 2 * z.1, r • z.2)
  have smooth : ContDiff ℝ ∞ d := by fun_prop
  have openMap : MapsTo d (Ioo 0 T ×ˢ univ) (Ioo 0 (r ^ 2 * T) ×ˢ univ) :=
    fun _ hz => ⟨inside hz.1, trivial⟩
  have closedMap : MapsTo d (Icc 0 T ×ˢ univ) (Icc 0 (r ^ 2 * T) ×ˢ univ) :=
    fun _ hz => ⟨times hz.1, trivial⟩
  refine ⟨by simp [h.init], (h.cont.comp smooth.continuous.continuousOn closedMap).const_smul r,
    (h.smooth.comp smooth.contDiffOn openMap).const_smul r,
    (h.smooth_p.comp smooth.contDiffOn openMap).const_smul (r ^ 2),
    fun _ ht => periodic_scale maps (h.periodic _ (times ht)) r,
    fun _ ht => periodic_scale maps (h.periodic_p _ (inside ht)) (r ^ 2), ?_, ?_⟩
  · intro t ht x
    simp only [coordDivergence_op.const_smul, coordDivergence_op.comp_smul,
      h.solenoidal _ (inside ht), smul_zero]
  · intro t ht x
    have der := ((h.equation _ (inside ht) (r • x)).scomp t
      ((hasDerivAt_id' t).const_mul (r ^ 2))).const_smul r
    refine der.congr_deriv ?_
    simp only [coordLaplacian_const_smul, coordLaplacian_comp_smul,
      advect_smul_left, advect_const_smul_right, advect_comp_smul,
      grad_op.const_smul, grad_op.comp_smul]
    module

end OAI.MathematicalPhysics.NavierStokes.Periodization

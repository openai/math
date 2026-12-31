module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.Echo
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Force
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.Canopy

/-!
# Projecting the Jordan defect

We use a smooth ramp rising before time zero and represent
the deck difference of the resulting force in terms of the
flux pairing calculation.

This module handles the end of the argument, assuming a
successful construction of forces (`Launch`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra SmoothBranching.Distr Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Play.Ray
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open scoped ContDiff Matrix

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "M" => V 4

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

variable [Cal.SiteCore] [Tracks]

structure Launch (c : Canopy b) (z : ℂ) (y : Cx (Song e.θ)) where
  f : ℂ → M → G
  flow : ∀ s, c.Flow (f s)
  linear : IsLinearMap ℝ f
  shift : ∀ s x, f s (x + tx b.P 0) = f (s*z) x
  T : ℝ
  g : ℂ → Ground G
  brief : ∀ s, Brief (g s)
  eqn : ∀ s, EqOn (g s).uncurry (cover (spanCut b.P T) • f s) b.closedInside

  /-- The ramped forcing to realize the Jordan force over the seam. -/
  F : ℂ → Ground G
  F_linear : IsLinearMap ℝ F
  ret : ∀ s, RetForce (F s)
  seam : ∀ s, ∀ x ∈ b.closedInside, 0 ≤ x 0 →
    (F s).uncurry x = (y s).force.uncurry x
  defect : ∀ s, let d := shiftForce b.P (F s) - F (s*z)
    Future 0 d ∧ b.B d = b.B (g (s*z))

variable [Stage] [StateAPI]
    {c : Canopy b} {u : Cx (V n)} {y : Cx (Song e.θ)} {z : ℂ}

lemma project
    (ok : b.OK) (sup : b.Support) (m : b.Macros)
    (link : Link b.τ c.mold z (Cx.map b.mode u) y)
    (l : c.Launch z y) :
    ∃ h : Cx (V n), ∀ q, u q = b.A (h q) - h (q*z) + b.B (l.g (q*z)) := by
  let project := b.f.get.comp (b.τ.slice 0)
  let r : Cx (Song e.θ) := (show ℂ →ₗ[ℝ] Song e.θ from y) - b.ret.comp (l.F_linear.mk' _)
  refine ⟨Cx.map project r, fun q => ?_⟩
  let d := shiftForce b.P (l.F q) - l.F (q*z)
  have h₁ := ((l.ret q).shift b.P).sub (l.ret (q*z))
  have hd : Brief d := ⟨h₁.1, h₁.2, 0, (l.defect q).1⟩
  have step : Song.shift b.P 1 (r q) = b.mode (u q) + r (q*z) - b.ret d := by
    have hy : Song.shift b.P 1 (y q) = b.mode (u q) + y (q*z) :=
      sub_eq_iff_eq_add.mp (link.defect q)
    change Song.shift b.P 1 (y q - b.ret (l.F q)) =
      _ + (y (q*z) - b.ret (l.F (q*z))) - b.ret (_ - _)
    rw [map_sub, hy, m.ret_shift (l.ret q), Int.cast_one, one_mul, map_sub]
    abel
  have plays q : b.τ.Plays (r q) := (link.plays q).sub (m.ret (l.ret q)).plays
  have next : project (Song.shift b.P 1 (r q)) = b.A (project (r q)) := by
    have dr : (r q).drive = (y q).drive - Drive.accel (l.F q) :=
      (map_sub _ _ _).trans (congrArg _ (m.ret (l.ret q)).drive)
    refine sup.next (plays q) ?_ ?_ ?_ ?_
    · rw [step]
      exact ((m.mode _).plays.add (plays _)).sub (m.ret hd.ret).plays
    · rw [Song.tape, dr, map_sub]
      exact sub_eq_zero.mpr (link.tape q)
    · rw [Song.rates, dr, map_sub]
      exact sub_eq_zero.mpr (link.rates q)
    · intro x hx ht
      rw [Song.force, dr, map_sub]
      exact sub_eq_zero.mpr (l.seam q x hx ht.1).symm
  have mode : project (b.mode (u q)) = u q :=
    (congrArg b.f.get (m.mode_slice _)).trans (ok.frame.left _)
  have ret : project (b.ret d) = b.B (l.g (q*z)) :=
    (m.B_future hd (l.defect q).1).symm.trans (l.defect q).2
  rw [Cx.map_apply, Cx.map_apply, ← next, step, map_sub, map_add, mode, ret]
  abel

lemma annihilate [MoldStencilAPI] [Transport] [Tent.API]
    (ok : b.OK) (sup : b.Support) (m : b.Macros)
    (link : Link b.τ c.mold z (Cx.map b.mode u) y)
    (l : c.Launch z y)
    {v : Cx (V n)} (eigen : ∀ w a, b.A a ⬝ᵥ v w = a ⬝ᵥ v (w * z))
    {X : Sq (Cx (M → M))}
    (rear : ∀ s, Rear b (v s) (X s))
    (echo : ∀ s, ∀ x ∈ b.punctured,
      (fun y => X (s*z) (y + tx b.P 0)) =ᵈ[x] Real.exp (2 * b.P) • X s) :
    u.re ⬝ᵥ v.re = u.im ⬝ᵥ v.im := by
  obtain ⟨h, hh⟩ := project ok sup m link l
  rw [Cx.re, Cx.im, Cx.re, Cx.im, hh, hh]
  simp only [add_dotProduct, sub_dotProduct, eigen]
  refine congrArg₂ _ (balance (p := fun s q => h q ⬝ᵥ v s) ?_ ?_ z)
    (c.balance_flux rear echo l.flow l.linear l.shift l.brief l.eqn)
  · intro q; constructor
    · simp [dotProduct_add]
    · intro _ _; simp only [map_smul, dotProduct_smul]
  · intro s; constructor
    · simp [add_dotProduct]
    · intro _ _; simp only [map_smul, smul_dotProduct]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.Canopy

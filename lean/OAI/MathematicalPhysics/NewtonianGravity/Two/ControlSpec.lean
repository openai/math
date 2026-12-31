module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.HoloSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.R.Cone
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Outcomes

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Station

open Loss.Hol

/-- A crossed passage depending on the actual spin. -/
abbrev SpinPass (S : Station) (F : ℝ → Cross 2) (l : Filter (ℝ × Port 2)) : Prop :=
  Cross.Realizes S.main S.main (fun _ => S.m) (fun _ => S.h) id 1 F l

structure Reads (S : Station) (M : Pair → Mat) (F : ℝ → Cross 2) : Prop where
  passes : S.SpinPass F (𝓝 0)
  fix : ∀ᶠ b in 𝓝 (0 : Pair), (F 0 (0, b)).1 = 0
  reads : ∀ᶠ b in 𝓝 (0 : Pair), ∀ v : Tri,
    fderiv ℝ (fun z : Tri => (F z.1 (z.2, b)).1) 0 v = (act (M b) v).2

/-- Collinear holonomy input. -/
structure Collinear (S : Station) (P : Dock) : Prop where
  dock : IsDock P
  rich : Rich P
  reads : ∀ f, P.valid f 0 → ∃ F, S.Reads (fun b => (f b).2) F

end OAI.MathematicalPhysics.NewtonianGravity.Two.Station

/-! ## Control -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open scoped Pair

/-- Chain of regular passages with zero bindings (possibly empty). -/
abbrev Station.Chain (S : Station) (j : ℝ) : Pair → Pair → Prop :=
  Relation.ReflTransGen (S.Step j)

namespace R

structure Control (S : Station) : Prop where
  net : Access S.Chain
  /-- Given an entrance cone, we have a target cone such that for any point
  there and any tangent, we can reach that point using two passages with zero
  bindings and the joining-binding velocity is transverse to the tangent. -/
  dial : ∀ C, IsCone C → ∃ D, IsCone D ∧ ∀ y ∈ D, ∀ t : Pair, t ≠ 0 →
    ∃ (P Q : ℝ → Cross 2), ∃ x ∈ C,
      S.SpinPass P (𝓝 (0, x, 0)) ∧
      S.SpinPass Q (𝓝 (0, (P 0 (x, 0)).1, 0)) ∧
      ((P 0).product (Q 0) (x, 0) 0).1 = y ∧
      Pair.area t (deriv (fun b => ((P 0).product (Q 0) (x, 0) b).1) 0) ≠ 0

end R
end OAI.MathematicalPhysics.NewtonianGravity.Two

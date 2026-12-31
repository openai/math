module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad

/-!
# Tame distances for secant quadruples

Lipschitz estimates transport small differences (`Pace`) between
quadruple vertices. We often have such estimates at some high order
and additionally want first-order dependence at a lower order or in
the interior of the domain (`Calm`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra

variable (θ : Quad) {E F : Type*}

/-- An admissible distance bound: positive infinitesimal,
and on the same side at most a constant times the secant scale. -/
structure Pace (a b : Four) (d : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  small : d ≺ 1
  same : a.1 = b.1 → d ≲ θ.ε

/-- All distances are controlled; `R x y d` means "distance ≤ d". -/
def Tame (R : E → E → ℝ → Prop) (q : Hy (Four → E)) : Prop :=
  ∀ a b, ∃ d : Hy ℝ, θ.Pace a b d ∧ Ev (R (q a) (q b) d)

/-- Zero secant defect at each point of interest. -/
def Calm [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Set E) (q : Hy (Four → E → F)) : Prop :=
  ∀ z ∈ D, θ.Smooth (fun a => q a z)

lemma pace_ε (a b) : θ.Pace a b θ.ε :=
  ⟨θ.pos, θ.small, fun _ => .rfl⟩

variable {θ} {a b : Four} {d d' : Hy ℝ} {C : ℝ}

lemma Pace.add (h : θ.Pace a b d) (h' : θ.Pace a b d') :
    θ.Pace a b (d + d') :=
  ⟨(h.pos.and h'.pos).mono fun p => add_pos p.1 p.2,
   h.small.add h'.small, fun e => (h.same e).add (h'.same e)⟩

lemma Pace.const_mul (hc : 0 < C) (h : θ.Pace a b d) :
    θ.Pace a b (C * d) :=
  have hd : C * d ≲ d := Bound.const_mul _ .rfl
  ⟨h.pos.mono fun p => mul_pos hc p,
   hd.trans_strict h.small, fun e => hd.trans (h.same e)⟩

lemma Tame.map {R : E → E → ℝ → Prop} {S : F → F → ℝ → Prop}
    {q : Hy (Four → E)} {r : Hy (Four → F)} (h : θ.Tame R q)
    (hc : 0 < C)
    (hlip : Ev (∀ a b d, 0 < d → R (q a) (q b) d → S (r a) (r b) (C*d))) :
    θ.Tame S r := by
  intro a b
  obtain ⟨d, hd, h⟩ := h a b
  exact ⟨_, hd.const_mul hc,
    (hlip.and (hd.pos.and h)).mono fun p => p.1 a b _ p.2.1 p.2.2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad

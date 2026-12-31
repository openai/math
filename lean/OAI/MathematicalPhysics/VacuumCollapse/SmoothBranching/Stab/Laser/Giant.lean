module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs

/-!
# A local hypothesis to handle giant potentials

This will be used in a low energy wellposedness estimate. On each halo,
the potential is bounded or we have a model local parametrix. A variant
allows the hypothesis just inside a spacelike boundary when the potential
is tapered outside (possibly with a thin strip of slower growth).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Giant

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open Set WJ Ultra

sb_fix_matrix

variable {I : Type} [Fintype I]

/-- Potential bounded on the part of the halo in the domain. -/
def Bounded (p : V 4) (D : Hy (Set (V 4))) (P : Hy (V 4 → LC I ℝ)) : Prop :=
  ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (x ∈ D) → ‖(P x).c‖ ≲ 1

/-- Model operator on the halo. -/
structure Model (s : Scale) (p : V 4) (a : Mat 4 4) (Q : Hy (V 4 → LC I ℝ)) : Prop where
  cd : ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (ContDiffAt ℝ 1 Q x)
  symm : ∀ x : Hy (V 4), Near (𝓝 p) x → Ev ((Q x).a.IsSymm)
  near : ∀ x : Hy (V 4), Near (𝓝 p) x → ‖(Q x).a - a‖ ≺ 1
  para : Parametrix s p Q

def Local (s : Scale) (p : V 4) (D : Hy (Set (V 4))) (a : Mat 4 4)
    (P : Hy (V 4 → LC I ℝ)) : Prop :=
  Bounded p D P ∨ ∃ Q : Hy (V 4 → LC I ℝ), Model s p a Q ∧
    ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (x ∈ D) → ‖P x - Q x‖ ≺[s.poly] 1

structure Taper (s : Scale) (p : V 4) (D : Hy (Set (V 4))) (a : Mat 4 4)
    (P : Hy (V 4 → LC I ℝ)) (ρ : V 4 → ℝ) (δ : Hy ℝ) : Prop where
  cd : ContDiffAt ℝ 1 ρ p
  temporal : (Cone.ofSlice a⁻¹).temporal (grad ρ p)
  space : sp (grad ρ p) ≠ 0
  pos : Ev (0 < δ)
  small : δ ≺ 1
  inside : Local s p (D ∩ {x | ρ x < 0}) a P
  strip : ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (x ∈ D) →
    Ev (ρ x ∈ Icc 0 δ) → ‖(P x).c‖ ^ 2 ≲ δ⁻¹
  outside : Bounded p (D ∩ {x | δ < ρ x}) P

def Criterion (s : Scale) (p : V 4) (D : Hy (Set (V 4))) (a : Mat 4 4)
    (P : Hy (V 4 → LC I ℝ)) : Prop :=
  Local s p D a P ∨ ∃ ρ, ∃ δ : Hy ℝ, Taper s p D a P ρ δ

variable {s : Scale} {p : V 4} {D D' : Hy (Set (V 4))} {a : Mat 4 4}
  {P P' : Hy (V 4 → LC I ℝ)}

theorem Local.transfer (h : Local s p D a P)
    (he : ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (x ∈ D') →
      Ev (x ∈ D) ∧ ‖P' x - P x‖ ≺[s.poly] 1) :
    Local s p D' a P' := by
  rcases h with b | ⟨Q,m,d⟩
  · left
    intro x hx dx
    obtain ⟨dx', e⟩ := he x hx dx
    have e₁ : Ev (‖(P' x).c‖ ≤ ‖P' x - P x‖ + ‖(P x).c‖) :=
      .of_forall ((norm_le_norm_sub_add _ _).trans (add_le_add_left
        ((norm_snd_le (P' x - P x).snd).trans (norm_snd_le (P' x - P x))) _))
    ugrow [e₁, b x hx dx', e]
  · right
    refine ⟨Q,m,?_⟩
    intro x hx dx
    obtain ⟨dx', e⟩ := he x hx dx
    have e₁ : Ev (‖P' x - Q x‖ ≤ ‖P' x - P x‖ + ‖P x - Q x‖) :=
      .of_forall (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    ugrow [e₁, d x hx dx', e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Giant

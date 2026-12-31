module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Profile

/-!
# Crossing without lasers: uniformity

At the base station we can travel along a passage, in particular with
launch site and cotangent, chosen independently of the high-frequency scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Filter Topology Ultra WJ Port.HJ Wedge Profile
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {ι : Type} [Fintype ι]

/-- `RedCriterion` with scale allowed to vary. -/
def UniformRedCriterion (Ω : Set Scale) (A : Principal) (n : ℕ)
    (D : Hy (Set (V 4))) (e : Hy (V 4 → LC ι ℂ)) (y : V 4)
    (Z₀ : V 4 → V 4) (Z : Hy (V 4 → V 4)) (S : Sector) (quiet : Bool) : Prop :=
  ∀ (p : V 4) (σ : ℝ), (σ = 1 ∨ σ = -1) →
    0 < σ * ((jacmat Z₀ y) *ᵥ (A y *ᵥ p)) 1 →
    ∀ δ : ℝ, 0 < δ →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ P : Passage,
      P.Good ∧ Trajectory A σ P.x P.p (Set.Icc 0 h) ∧
      P.σ = σ ∧ P.H = 2 * h ∧ P.x h = y ∧ P.p h = p ∧
      (∀ s ∈ Set.Icc 0 P.H, dist (P.x s) y < δ ∧ dist (P.p s) p < δ) ∧
      Z₀ (P.x 0) ∈ S.lower ∧
      (∀ x : Hy (V 4), ‖x - P.x P.H‖ ≺ 1 → Ev (x ∉ D)) ∧
      ∀ ω ∈ Ω, ∀ (b : Hy ℝ) (q : Hy (V 4)) (c : Hy (V 4 → ι → ℂ)),
        Mid ω b →
        ‖q - P.p 0‖ ≺ 1 →
        Kick ω.sub (P.x 0) c →
        ∃ w, Shard ω P false {n} D e b (fun x => q ⬝ᵥ x) c w ∧
          (∀ z : Hy (V 5), P.Here z → Ev (sp (Z (sp z)) = 0) → Clean ω w z) ∧
          (quiet = true → QuietExtras ω P n Z S y w)

theorem UniformRedCriterion.at_scale {Ω A n D} {e : Hy (V 4 → LC ι ℂ)}
    {y Z₀ Z S quiet ω}
    (h : UniformRedCriterion Ω A n D e y Z₀ Z S quiet) (hω : ω ∈ Ω) :
    RedCriterion ω A n D e y Z₀ Z S quiet := by
  intro p σ s v δ d
  refine (h p σ s v δ d).mono fun _ h => ?_
  obtain ⟨P, a, b, c, f, g, i, j, k, l, h⟩ := h
  exact ⟨P, a, b, c, f, g, i, j, k, l, h ω hω⟩

class UniformAPI : Prop where
  base {E ι : Type} [Fintype ι] [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {n a : ℕ} {F : QForm E ι} {p : V 4 → E} {g : V 4 → ι → ℝ} {y : V 4}
      {s : ℝ → Frame.Slot a} {S : Sector} {t b : ℝ}
      {A : V 4 → Mat 4 4} {D : Set (V 4)} {e : V 4 → LC ι ℂ}
      (h : Base F p g y s S t b A D e)
      (hb : (n : ℝ) + 5 ≤ b) :
    UniformRedCriterion Set.univ A n D e y (Frame.unchart s) (Frame.unchart s) S true

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.SlabDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Extension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Solver

-- internal

/-!
# Box-wave lemmas in smooth geometry

Applied to pre/post shutter windows and to deep boxes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab

set_option autoImplicit false

public section
noncomputable section

/-- Extend eikonal phase. From a section Z=z₀ in the box; if requested,
match also an eikonal given through earlier Z. -/
theorem extend (s : Scales)
    (a : ℋ (X 4 → Tensor2)) (z₀ : ℋ ℝ) (g : ℋ (X 4 → ℝ)) (pre : Prop)
    (ca : ∀ y : ℋ (X 4), Ev (y ∈ s.big) → Principal s a y)
    (cz : Ev (|z₀| ≤ 0.35))
    (cs : ∀ y : ℋ (X 4), Ev (y ∈ s.big ∧ y 0 = z₀) → Seed s g y)
    (cp : pre → ∀ y : ℋ (X 4), Ev (y ∈ s.big ∧ y 0 ≤ z₀) →
      Low s g y ∧ ordinary.Dom (pd 0 g y) (s.β ^ 2) ∧ Ev (defect a g y = 0)) :
    ∃ φ : ℋ (X 4 → ℝ),
      (∀ y : ℋ (X 4), Ev (y ∈ s.med) → Phase s a φ y) ∧
      Ev (∀ y ∈ s.med, y 0 = z₀ → φ y = g y) ∧
      (pre → Ev (∀ y ∈ s.med, y 0 ≤ z₀ → φ y = g y)) := /-impl-/ by
  let d : Extension := ⟨s, a, g, z₀, ca, cz, cs⟩
  exact ⟨d.extension, d.phase, d.trace, fun h => d.pre (cp h)⟩

/-- Physical WKB wave with trace and source. Input phase φ, source and
trace amplitudes f and g of size w. Output amplitude u of possibly larger
size, matching g on the trace, with
`P (exp(i M φ) u) = exp(i M φ) f`
modulo null errors. Option `late`: if g zero at trace and f zero up
through trace, obtain u zero up through trace. -/
theorem solve (s : Scales) {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ℋ (Pair ι)) (φ : ℋ (X 4 → ℝ))
    (z₀ w width : ℋ ℝ) (g f : ℋ (Field ι)) (late : Prop)
    (cP : ∀ y : ℋ (X 4), Ev (y ∈ s.med) → Coeffs s P y)
    (cp : ∀ y : ℋ (X 4), Ev (y ∈ s.med) → Phase s P.a φ y)
    (cz : Ev (|z₀| ≤ 0.35))
    (cm : ∃ b, s.K.Mag b w)
    (cw : Ev (s.r ^ 120 ≤ width ∧ width ≤ s.r ^ 101))
    (cg : ∀ y : ℋ (X 4), Ev (y ∈ s.med ∧ y 0 = z₀) → Local s w width g y)
    (cf : ∀ y : ℋ (X 4), Ev (y ∈ s.med) → Local s w width f y)
    (cl : late → Ev (∀ y ∈ s.med, (y 0 = z₀ → g y = 0) ∧ (y 0 ≤ z₀ → f y = 0))) :
    ∃ u : ℋ (Field ι),
      (∀ y : ℋ (X 4), Ev (y ∈ s.box) → Local s (size s w) (2 * width) u y) ∧
      Ev (∀ y ∈ s.box, y 0 = z₀ → u y = g y) ∧
      (late → Ev (∀ y ∈ s.box, y 0 ≤ z₀ → u y = 0)) ∧
      (View.of s.K s.box).Null (P.act (osc s.M φ u) - osc s.M φ f) := /-impl-/ by
  let d : WaveData ι := ⟨s, P, φ, z₀, width, late, cP, cp, cz, cw⟩
  obtain ⟨_, hw⟩ := cm
  exact d.solve w g f ⟨_, hw.1⟩ cg cf cl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab

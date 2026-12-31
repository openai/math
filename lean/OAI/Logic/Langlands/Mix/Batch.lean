module

public import OAI.Logic.Langlands.Mix.Tray
public import OAI.NumberTheory.Langlands.LocalRecipe.Recipe

@[expose] public section

noncomputable section

namespace OAI.Logic.Langlands.Mix

open NumberTheory.Langlands

open _root_.MeasureTheory Filter Depths
open scoped Topology

universe u v

variable {I : Type u} {J : I → Type v} [∀ i, Fintype (J i)]

/-- Inputs for the finite mixture limit. -/
structure Batch (C : ∀ i, J i → Ac.{v})
    [∀ i j, Abel (C i j)] [∀ i j, TauDepth (C i j)]
    [∀ i j, Measured (C i j)] [∀ i j, LocalCore (C i j)] where
  p : ∀ i, Weights (J i)
  law : ∀ i j, Measure (Eval (C i j))
  prob : ∀ i j, IsProbabilityMeasure (law i j)

attribute [instance] Batch.prob

namespace Batch

variable {C : ∀ i, J i → Ac.{v}}
variable [∀ i j, Abel (C i j)] [∀ i j, TauDepth (C i j)]
variable [∀ i j, Measured (C i j)] [∀ i j, LocalCore (C i j)]
variable [∀ i, Nonempty (J i)]
variable (B : Batch C) (U : UFrame I)

/-- Objects at a stage are tuples; law and weights are specified by B. -/
def recipe : LocalRecipe U (fun i => tray (C i)) where
  depth _ d := d
  positive _ := zero_lt_one
  depth_eq _ _ := (one_mul _).symm
  law i := (B.p i).mix (B.law i)
  prob i :=
    (inferInstance : IsProbabilityMeasure ((B.p i).mix (B.law i)))

theorem ae (i) (P : Eval (tray (C i)) → Prop) :
    (∀ᵐ x ∂(B.recipe U).law i, P x) ↔
    ∀ j, (B.p i).w j ≠ 0 → ∀ᵐ e ∂B.law i j, P (tray.pick j e) :=
  (B.p i).ae (B.law i) P

theorem moderate (x : ∀ i, tray (C i)) :
    (B.recipe U).Moderate x ↔
    (∃ d, ∀ᶠ i in U.f, ∀ j, Killed d (tray.get j (x i))) ∧
    (∃ b, ∀ᶠ i in U.f, ∀ j, (B.p i).w j ≠ 0 →
      ∀ᵐ e ∂B.law i j, (evlen e).profile (tray.get j (x i)) 0 ≤ b) := by
  simp only [LocalRecipe.Moderate, LocalRecipe.Thin, LocalRecipe.Budget,
    B.ae, tray.profile, tray.killed]
  rfl

theorem expectation (i) {f : Eval (tray (C i)) → ℝ} (hf : Continuous f) :
    ∫ e, f e ∂(B.recipe U).law i =
      ∑ j, ((B.p i).w j : ℝ) * ∫ e, f (tray.pick j e) ∂B.law i j :=
  (B.p i).expectation (B.law i) hf

theorem scale (i) (X : tray (C i)) (j) (e) :
    (B.recipe U).scale i (tray.pick j e) X = evlen e (tray.get j X) :=
  div_one _

theorem mean (i) (X : tray (C i)) :
    (B.recipe U).mean i X =
      ∑ j, ((B.p i).w j : ℝ) * ∫ e, evlen e (tray.get j X) ∂B.law i j := by
  rw [LocalRecipe.mean_apply, B.expectation U _ ((B.recipe U).continuous_scale i X)]
  simp only [B.scale]

theorem regular (i) [∀ j, (B.law i j).Regular] :
    ((B.recipe U).law i).Regular :=
  (inferInstance : ((B.p i).mix (B.law i)).Regular)

end Batch

end OAI.Logic.Langlands.Mix

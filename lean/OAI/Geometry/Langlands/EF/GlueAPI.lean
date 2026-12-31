module

public import OAI.Geometry.Langlands.EF.Cheap
public import OAI.Geometry.Langlands.EF.Precision
public import OAI.Geometry.Langlands.EF.TemplateAPI

/-!
# Interface to EF core

In a world admitting the dyadic substitution templates, finite rank
leads to arithmetic substitution equations violating any price on a
maximal Euclidean flat. This is the target of the core argument
(Tag, Shrink, Assembly, diagonal).
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.Geometry.Langlands.EF

open Classical in
/-- Identity tensor in k directions. -/
def frameId {k} {A : Type} (a : Axis k → A) : ℚ :=
  if ∀ i, a (i,false) = a (i,true) then 1 else 0

/-- Arbitrarily precise approximation of frame identity for unbounded
widths, cheap with a fixed cost gap, controlled dyadic heights. -/
def Violation (k : ℕ) : Prop :=
  ∃ (d : ℕ) (δ : ℝ), 0 < δ ∧ ∀ c : ℕ, ∃ᶠ e : ℕ in atTop,
    (∃ n : ℕ, e = 2^n) ∧ ∃ (A : Type) (_ : Finite A), Nat.card A = 2^e ∧
      ∃ t : (Axis k → A) → ℚ, Cheap ((2 * (k : ℝ) - δ) * e) t ∧
        (∀ a, Tame ((e : ℤ)^d) (t a)) ∧ (∀ a, Noise ((c : ℤ)*e) (frameId a - t a))

/-- The target of EF core. -/
def GlueTheorem : Prop :=
  ∀ (W : World) (k : ℕ), 0 < k → W.RankLE k → TemplatePrinciple (@W.Has) → Violation k

end OAI.Geometry.Langlands.EF

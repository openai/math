module

public import OAI.NumberTheory.Langlands.FieldContact
public import OAI.NumberTheory.Langlands.CompactBasic

/-!
# Finite-place tail property
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Filter
open scoped ENNReal

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- In a bounded time window the finite contacts are finite (and almost all zero)
off the kernel of a fixed Lie projection. A consequence of local parameters. -/
class FiniteContactTail : Prop where
  finite {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v)
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [IsLie G]
    (f : KF K ι →ₜ* G) (T : ℝ) :
    P.fieldContact {z | |z.1.toAdd| ≤ T ∧ TimeGroup.map f z ≠ 1} < ∞
  eventually_zero {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [IsLie G]
    (f : KF K ι →ₜ* G) (T : ℝ) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ P : Prolong K ι v,
      P.fieldContact {z | |z.1.toAdd| ≤ T ∧ TimeGroup.map f z ≠ 1} = 0

end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.BSD.C06.Split.Defs

/-!
# Splitting through a monoidal functor

Minimal predicate used at interfaces between C06 and C08. We need every
object of the source stage, not just a finite list.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.BSD

variable {C D : Stage} [C.Full] [D.Full] [C.Tensor] [D.Tensor]
variable {K : Type*} [Group K] [MeasurableSpace K]

/-- A split edge label is a coboundary. -/
def OAI.NumberTheory.BSD.Label.IsSplit {X : C.Obj} (z : Label (X ⊗ₒ X).Cut K) : Prop :=
  ∃ u : Label X.Cut K, u.coboundary = z

/-- Every source cocycle becomes split.

Used with volume-preserving exact monoidal functors, tensor flatness
and tensor volume in both stages, and K a compact metrizable group. -/
def OAI.NumberTheory.ShaFiniteness.Stage.AddFun.MapsSplit (F : AddFun C D) [F.Monoidal]
    (K : Type*) [Group K] [MeasurableSpace K] : Prop :=
  ∀ (X : C.Obj) (z : Label (X ⊗ₒ X).Cut K), z.IsCocycle →
    (((F.root X).tens (F.root X)).label z).IsSplit

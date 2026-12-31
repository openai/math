module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Absolute
public import OAI.NumberTheory.Langlands.LocalAssembly.Result
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.GlobalAssembly.Result
import OAI.NumberTheory.Langlands.GlobalClosure
import OAI.NumberTheory.Langlands.CFT.LocalClosure
import OAI.NumberTheory.Langlands.CFT.GlobalClosure
import OAI.NumberTheory.Langlands.PNT.ClosureIndex

/-!
# Authentication of the chosen Weil groups

The relative class condition is a theorem, not a normalization
assumed. This file is supplementary; simple corollaries to facilitate
review of the absolute group choices.
-/

public section

namespace OAI.NumberTheory.Langlands

open Langlands

attribute [local instance]
  CFT.localFormation localReciprocity CFT.globalFormation PNT.indexBound

open Langlands.LocalWeil Langlands.GlobalAssembly _root_.Topology

theorem LocalWeil.relative {K L : Type} [NontriviallyNormedField K] [LocalFld K]
    [NontriviallyNormedField L] [LocalFld L] (f : ClosureHom K L)
    (hf : Continuous f.base) (hg : f.base.IsGalois) :
    ∃ R : Relative
      ((f.res (f.base.finite_of_continuous_local hf) hg).comp (toGalois K).toMonoidHom)
      (CFT.unitAct f.base),
      R.cls = CFT.localFund f.base ∧ (∀ x, R.ψ (map f hf x) = classArith L x) ∧
      ∀ x, R.trace x = Units.map f.base.toMonoidHom (classArith K x) := by
  exact LocalAssembly.relative f hf hg

theorem GW.relative : RelativeLaws GW.family := by
  exact GlobalAssembly.relative (@GlobalWeilLaws.model globalWeilLaws)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] {X : ClassFamily K}

/-- Uniqueness in the axioms `IsTate`, as a topological group over
Galois with its arithmetic class maps at all positioned fields. -/
theorem IsTate.unique (h : IsTate X) :
    ∃ p : MotionHom K GlobalWeilCompact, IsHomeomorph p.hom ∧
      ∀ (F : Type) [Field F] [NumberField F] (i : ClosureHom ℚ F) (x),
        GW.classArith i (p.homF i x) = X.cl i x := by
  exact GlobalAssembly.unique h (@GlobalWeilLaws.model globalWeilLaws)

end OAI.NumberTheory.Langlands

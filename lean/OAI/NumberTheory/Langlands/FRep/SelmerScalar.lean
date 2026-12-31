module

public import OAI.NumberTheory.Langlands.FRep.BaseChangePair
public import OAI.NumberTheory.Langlands.FRep.ScalarRestrict
public import OAI.NumberTheory.Langlands.ResScalar
public import OAI.NumberTheory.Langlands.SelmerGlobal
import OAI.NumberTheory.Langlands.FRep.Changes.GlobalChanges
import OAI.NumberTheory.Langlands.FRep.ChangesPair

/-!
# Selmer groups and change of coefficients
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings]
    (p : ℕ) [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {F : Type} [Field F] [NumberField F]

section Extension

variable {E : Type} [NontriviallyNormedField E]
    (L : Type) [NormedField L] [NormedAlgebra E L]
    [Algebra ℚ_[p] E] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] E L]

lemma baseChangePair_localCondition (X : FRep E (AbsGal K)) (b) :
    BaseChangePair (X.localCondition p b) ((X.baseChange L).localCondition p b) :=
  baseChangePair_of_changes (fun h => (h.restrict _).mem_localCondition)
    (fun h => (h.restrict _).mem_localCondition)

lemma baseChangePair_selmerBy (X : FRep E (AbsGal F)) (b) :
    BaseChangePair (X.selmerBy p b) ((X.baseChange L).selmerBy p b) :=
  baseChangePair_of_changes (fun h => (h.restrict _).mem_selmerBy)
    (fun h => (h.restrict _).mem_selmerBy)

lemma baseChangePair_selmerOver (X : FRep E (AbsGal F)) (T) :
    BaseChangePair (X.selmerOver p T) ((X.baseChange L).selmerOver p T) :=
  X.baseChangePair_selmerBy p L _

end Extension

section Restriction

variable (k : Type) [NontriviallyNormedField k] [CompleteSpace k]
    {E : Type} [NormedField E] [NormedAlgebra k E] [FiniteDimensional k E]
    {G : Type} [Group G] [TopologicalSpace G]

variable {k} in
/-- Subspaces corresponding by restriction of scalars. -/
@[expose] def RestorePair
    {X : FRep E G} (m : Submodule k (X.restrictScalars k).H1) (n : Submodule E X.H1) : Prop :=
  ∀ z, z ∈ m ↔ X.restoreH1 k z ∈ n

variable {k} in
@[expose] def RestorePair.equiv {X : FRep E G}
    {m : Submodule k (X.restrictScalars k).H1} {n : Submodule E X.H1}
    (h : RestorePair m n) : m ≃ₗ[k] ResScalar k E n :=
  ResScalar.restrictEquivSubmodule (X.scalarRestrictH1 k) h

omit [PeriodRings] in
private lemma changes_restore (X : FRep E G) (c : (X.restrictScalars k).Z1) :
    Changes k c (X.restoreZ1 k c) ∧ Changes k (X.restoreZ1 k c) c :=
  ⟨⟨AddMonoidHom.id X, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩,
    ⟨AddMonoidHom.id X, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩⟩

variable [Algebra ℚ_[p] k] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] k E]

lemma restorePair_localCondition (X : FRep E (AbsGal K)) (b) :
    RestorePair ((X.restrictScalars k).localCondition p b) (X.localCondition p b) := by
  intro z
  induction z using H1.inductionOn with
  | mk c =>
    rw [restoreH1_mkH1]
    obtain ⟨h,h'⟩ := changes_restore k X c
    exact ⟨(h.restrict _).mem_localCondition, (h'.restrict _).mem_localCondition⟩

lemma restorePair_selmerBy (X : FRep E (AbsGal F)) (b) :
    RestorePair ((X.restrictScalars k).selmerBy p b) (X.selmerBy p b) := by
  intro z
  induction z using H1.inductionOn with
  | mk c =>
    rw [restoreH1_mkH1]
    obtain ⟨h,h'⟩ := changes_restore k X c
    exact ⟨(h.restrict _).mem_selmerBy, (h'.restrict _).mem_selmerBy⟩

lemma restorePair_selmerOver (X : FRep E (AbsGal F)) (T) :
    RestorePair ((X.restrictScalars k).selmerOver p T) (X.selmerOver p T) :=
  X.restorePair_selmerBy p k _

end Restriction

end OAI.NumberTheory.Langlands.FRep

module

public import OAI.NumberTheory.Langlands.Duality.Bridge
public import OAI.NumberTheory.Langlands.SelmerGlobal
import OAI.NumberTheory.Langlands.FRep.SelmerScalar
import OAI.NumberTheory.Langlands.FRep.IsContinuous.FiniteCocyclesBaire
import OAI.NumberTheory.Langlands.GlobalMap

/-!
# Cohomology dimensions along the bridge
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open Module

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {X : FRep (QpBar p) G} {Y : FRep ℚ_[p] G}
variable {d : ℕ}

local instance complete (E : IntermediateField ℚ_[p] (QpBar p)) [FiniteDimensional ℚ_[p] E] :
    CompleteSpace E :=
  FiniteDimensional.complete ℚ_[p] _

noncomputable local instance normed (E : IntermediateField ℚ_[p] (QpBar p)) :
    NormedAlgebra E (QpBar p) :=
  ⟨fun r x => (norm_mul r.val x).le⟩

local instance closed (E : IntermediateField ℚ_[p] (QpBar p)) :
    IsAlgClosure E (QpBar p) := ⟨inferInstance,inferInstance⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
private theorem span (h : Bridge d X Y) (hc : X.IsContinuous) :
    ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : CompleteSpace E)
      (_ : NormedAlgebra E (QpBar p)) (_ : NormedAlgebra ℚ_[p] E)
      (_ : IsUltrametricDist E) (_ : CharZero E) (_ : IsAlgClosure E (QpBar p))
      (_ : IsScalarTower ℚ_[p] E (QpBar p)) (_ : FiniteDimensional ℚ_[p] E)
      (Z : FRep E G), finrank ℚ_[p] E = d ∧ (Z.baseChange (QpBar p)).Iso X ∧
        (Z.restrictScalars ℚ_[p]).Iso Y ∧ Z.IsContinuous := by
  obtain ⟨E,hE,Z,rfl,i,j⟩ := h
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,hE,Z,rfl,i,j,cont_model hc i⟩

theorem Bridge.h1 (h : Bridge d X Y) (hc : X.IsContinuous) :
    Ratio p d X.H1 Y.H1 := by
  obtain ⟨E,_,_,_,_,_,_,_,_,_,Z,rfl,⟨i⟩,⟨j⟩,hz⟩ := span h hc
  have hf := hz.finiteCocycles (QpBar p)
  exact Ratio.make (hf.equivH1.trans i.congrH1) (j.congrH1.symm.trans (Z.scalarRestrictH1 ℚ_[p]))

omit [IsTopologicalGroup G] [CompactSpace G] in
private theorem subspaces
    {m : (X : FRep (QpBar p) G) → Submodule (QpBar p) X.H1}
    {n : (Y : FRep ℚ_[p] G) → Submodule ℚ_[p] Y.H1}
    (hm : FRep.H1Functorial m) (hn : FRep.H1Functorial n)
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E]
    [NormedAlgebra E (QpBar p)] [NormedAlgebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    {Z : FRep E G}
    (i : (Z.baseChange (QpBar p)).Iso X) (j : (Z.restrictScalars ℚ_[p]).Iso Y)
    (hf : Z.FiniteCocycles (QpBar p)) {l}
    (he : FRep.BaseChangePair l (m (Z.baseChange (QpBar p))))
    (hr : FRep.RestorePair (n (Z.restrictScalars ℚ_[p])) l) :
    Ratio p (finrank ℚ_[p] E) (m X) (n Y) := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  exact Ratio.make ((he.equiv hf).trans (hm.congr i)) ((hn.congr j).symm.trans hr.equiv)

variable [PeriodRings]

theorem Bridge.condition {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} {Y : FRep ℚ_[p] (AbsGal K)}
    (h : Bridge d X Y) (hc : X.IsContinuous) (b : BK) :
    Ratio p d (X.localCondition p b) (Y.localCondition p b) := by
  obtain ⟨E,_,_,_,_,_,_,_,_,_,Z,rfl,i,j,hz⟩ := span h hc
  exact subspaces (FRep.localCondition_functorial p b) (FRep.localCondition_functorial p b)
    (E := E) (Z := Z) i j (hz.finiteCocycles _) (Z.baseChangePair_localCondition p (QpBar p) b)
    (Z.restorePair_localCondition p ℚ_[p] b)

variable {F : Type} [Field F] [NumberField F]
variable {V : FRep (QpBar p) (AbsGal F)} {W : FRep ℚ_[p] (AbsGal F)}

theorem Bridge.selmerBy (h : Bridge d V W) (hc : V.IsContinuous) (b : FinPlace F → BK) :
    Ratio p d (V.selmerBy p b) (W.selmerBy p b) := by
  obtain ⟨E,_,_,_,_,_,_,_,_,_,Z,rfl,i,j,hz⟩ := span h hc
  exact subspaces (FRep.selmerBy_functorial p b) (FRep.selmerBy_functorial p b)
    (E := E) (Z := Z) i j (hz.finiteCocycles _) (Z.baseChangePair_selmerBy p (QpBar p) b)
    (Z.restorePair_selmerBy p ℚ_[p] b)

end OAI.NumberTheory.Langlands.Duality

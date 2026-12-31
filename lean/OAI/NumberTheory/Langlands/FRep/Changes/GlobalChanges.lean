module

public import OAI.NumberTheory.Langlands.FRep.Changes
public import OAI.NumberTheory.Langlands.SelmerGlobal

/-!
# Selmer conditions after changing coefficients
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
    {E L : Type} [Field E] [Field L] [TopologicalSpace E] [TopologicalSpace L]
    [IsTopologicalRing E] [IsTopologicalRing L]
    [Algebra ℚ_[p] E] [Algebra ℚ_[p] L]

lemma Changes.mem_localCondition
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep E (AbsGal K)} {Y : FRep L (AbsGal K)}
    {c : X.Z1} {d : Y.Z1} (h : Changes ℚ_[p] c d) {b} :
    X.mkH1 c ∈ X.localCondition p b → Y.mkH1 d ∈ Y.localCondition p b := by
  unfold localCondition
  split
  · exact h.mem_pCondition
  · exact h.mem_awayCondition

lemma Changes.mem_selmerBy
    {F : Type} [Field F] [NumberField F]
    {X : FRep E (AbsGal F)} {Y : FRep L (AbsGal F)}
    {c : X.Z1} {d : Y.Z1} (h : Changes ℚ_[p] c d) {b} :
    X.mkH1 c ∈ X.selmerBy p b → Y.mkH1 d ∈ Y.selmerBy p b := by
  simp only [FRep.mem_selmerBy, locH1_mkH1]
  intro hc v
  have h' : Changes ℚ_[p] (X.locZ1 v c) (Y.locZ1 v d) :=
    h.res v.loc.galMap.toMonoidHom v.loc.galMap.continuous
  exact h'.mem_localCondition (hc v)

end OAI.NumberTheory.Langlands.FRep

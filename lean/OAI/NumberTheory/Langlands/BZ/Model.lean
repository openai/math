module

public import OAI.RepresentationTheory.Langlands.GK.API
public import OAI.NumberTheory.Langlands.WhBasic

/-!
# Surjectivity onto Whittaker model
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BZ

open RepresentationTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocallyCompactSpace K]
  [IsUltrametricDist K] {n : ℕ} [GK.Theory]
  {ψ : AddCharacter K} {π : SmRep (MGL n K)}

lemma whFn_range_gk (h : π.Irred) (a : π.Admissible) (hψ : ψ ≠ 1)
    {L : wh ψ π} (hn : L ≠ 0) :
    (whFn L).range = Whittaker ψ π := by
  apply whFn_range
  intro M
  obtain ⟨c,hc⟩ := GK.Theory.wh_unique h a hψ L.property
    (fun e => hn (Subtype.ext e)) M.property
  exact ⟨c,Subtype.ext hc⟩

lemma exists_whFn (h : π.Irred) (a : π.Admissible) (hψ : ψ ≠ 1)
    {L : wh ψ π} (hn : L ≠ 0)
    {W} (hw : W ∈ Whittaker ψ π) : ∃ v, whFn L v = W := by
  rwa [← whFn_range_gk h a hψ hn] at hw

end OAI.NumberTheory.Langlands.BZ

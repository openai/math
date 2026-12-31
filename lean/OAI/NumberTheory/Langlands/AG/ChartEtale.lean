module

public import OAI.NumberTheory.Langlands.AG.ChowChart
public import OAI.NumberTheory.Langlands.AG.LocalEtale
import OAI.NumberTheory.Langlands.AG.Op.Rescale

/-! Chart comparison with étale orientations. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [Good (pt k)]
  {X Y : Space k} [Good X] [Good Y]
  {f : X ⟶ Y} {x : pt k ⟶ X}

lemma ChartAt.scalar {a b c} (h : ChartAt f x a b)
    {d} (hb : b.Strong d) (hc : c.CleanAt x)
    {cst : ℚ} (e : b.thenAs c (end_pt f) = cst • a) :
    cst = 1 := by
  obtain ⟨v,rfl,w⟩ := h
  rw [← Op.thenAs_smul] at e
  rw [hb.cancel (.of_good _) _ e] at hc
  have g := hc.degree
  simp only [Op.localDegree,Op.smul_act,LinearMap.smul_apply,map_smul] at g
  change cst * v.localDegree x = 1 at g
  rwa [w.degree,mul_one] at g

lemma clean_etale [LocalDegreeAPI k] [FlatBasic k]
    (hf : Etale f) (h : BFlat f 0) (x : pt k ⟶ X) :
    (flatOp f).CleanAt x :=
  ⟨isolatedAt_etale hf _,localDegree_etale_one hf h _⟩

end OAI.NumberTheory.Langlands.AG


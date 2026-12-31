module

public import OAI.NumberTheory.Langlands.DG.Audible
public import OAI.NumberTheory.Langlands.DG.DGCat.Equiv

/-! # Audibility through equivalence -/

public section
namespace OAI.NumberTheory.Langlands.DG
open _root_.CategoryTheory
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {C D E : DGCat.{0}} [Stable C] [Stable D] [Stable E] {Q : Graph}
  [MoritaLaw]

lemma Audible.post {X : Q.Rep C.Obj} {P : Enh C E → Prop} (a : Audible X P)
    (i : Enh C D) [i.h.IsEquivalence]
    {R : Enh D E → Prop} (p : ∀ F, R F → P (F.comp i)) :
    Audible (X.post i.h) R := by
  have h := i.pre_of_isEquivalence (D := E)
  have bij {F G} : Function.Bijective ((i.pre E).h.map (X := F) (Y := G)) := h.1.bijective _ _
  constructor
  · intro F G f g u v e
    apply bij.1
    apply a.ext (p F f) (p G g)
    intro j
    rw [atV_pre,atV_pre]
    exact e j
  · intro F G f g t
    have n {j k} (e : Q.edge j k) :
        (F.comp i).h.map (X.map e) ≫ t.app k = t.app j ≫ (G.comp i).h.map (X.map e) := by
      rw [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map]
      exact t.naturality e
    obtain ⟨u,k⟩ := a.lift (p F f) (p G g) ⟨t.app, n⟩
    obtain ⟨v,rfl⟩ := (bij (F := F) (G := G)).2 u
    exact ⟨v, fun j => (atV_pre i v _).symm.trans (k j)⟩

end OAI.NumberTheory.Langlands.DG

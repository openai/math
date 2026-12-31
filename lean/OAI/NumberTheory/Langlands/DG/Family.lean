module

public import OAI.NumberTheory.Langlands.DG.CurryNat
public import OAI.NumberTheory.Langlands.DG.Enh

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u

namespace Family

variable {K L : Shape} {C : DGCat.{0}}

/-- Given a K-family of L-diagrams in C, compose to get a strict functor
from enhanced functors to K-families of L-diagrams in D. -/
def comp (s : Diag K (L ⤇ C)) (D : DGCat) :
    Strict (C ⇉ D) (K ⤇ L ⤇ D) :=
  (curry K L D).comp (((uncurry K L C).obj s).pre D)

theorem vert_comp (s : Diag K (L ⤇ C)) (D : DGCat) (i : K.Obj) :
    (vert (L ⤇ D) i).comp (comp s D) = (s.ob i).pre D := by
  rw [comp, ← Strict.comp_assoc,vert_curry, ← DGCat.Obj.pull_pre,
    ← Strict.comp_obj,inr_uncurry]
  rfl

theorem post_vert_comp (s : Diag K (L ⤇ C)) (D : DGCat) (j : L.Obj) :
    ((vert D j).post K).comp (comp s D) = (((vert C j).post K).obj s).pre D := by
  rw [comp, ← Strict.comp_assoc, post_vert_curry,
    ← DGCat.Obj.pull_pre, ← Strict.comp_obj,inl_uncurry]

theorem uncurry_comp (s : Diag K (L ⤇ C)) (D : DGCat) :
    (uncurry K L D).comp (comp s D) = ((uncurry K L C).obj s).pre D := by
  rw [comp, ← Strict.comp_assoc, uncurry_curry, Strict.id_comp]

theorem left_comp {M : Shape} (r : M.Hom K) (s : Diag K (L ⤇ C)) (D : DGCat) :
    (r.pull (L ⤇ D)).comp (comp s D) = comp ((r.pull (L ⤇ C)).obj s) D := by
  rw [comp, ← Strict.comp_assoc, ← curry_pull_left, Strict.comp_assoc, ← DGCat.Obj.pull_pre,
    ← Strict.comp_obj, ← uncurry_pull_left, Strict.comp_obj]
  rfl

theorem right_comp {M : Shape} (r : M.Hom L) (s : Diag K (L ⤇ C)) (D : DGCat) :
    ((r.pull D).post K).comp (comp s D) = comp (((r.pull C).post K).obj s) D := by
  rw [comp, ← Strict.comp_assoc, ← curry_pull_right, Strict.comp_assoc, ← DGCat.Obj.pull_pre,
    ← Strict.comp_obj, ← uncurry_pull_right, Strict.comp_obj]
  rfl

end Family
end OAI.NumberTheory.Langlands.DG

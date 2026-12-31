module

public import OAI.NumberTheory.Langlands.AG.MiniEtale.MiniEtaleCycle
public import OAI.NumberTheory.Langlands.AG.TopAPI
public import OAI.NumberTheory.Langlands.AG.Op.Composition
import OAI.NumberTheory.Langlands.AG.ECy.Cap

/-!
# Dimension and bivariant cap compatibility for MiniEtale
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace MiniEtale

variable {k : Type} [Field k] {X Y U V : Space k}
variable [ChartDimAPI k] {f : X ⟶ Y}

lemma dimCl_eq (hf : MiniEtale f) (hx : Charted X) (hy : Charted Y) (x : X.Pt) :
    dimCl (ptMap f x) = dimCl x := by
  obtain ⟨_,u,hu,hs⟩ := hx.atlas
  obtain ⟨x,rfl⟩ := hs x
  rw [← ptMap_comp,
    hu.domain.charted.dimCl_etale hy (hf hu).etale,
    hu.domain.charted.dimCl_etale hx hu.etale]

lemma dimLE (hf : MiniEtale f) (hx : Charted X) (hy : Charted Y)
    {n : ℤ} (hd : DimLE Y n) : DimLE X n := by
  obtain ⟨_,u,hu,hs⟩ := hx.atlas
  exact hu.domain.charted.dimLE_dense hx hs.denseRange
    (hu.domain.charted.dimLE_etale hy (hf hu).etale hd)

variable [BM (Space k)] [Biv (Space k)] [ChartChow k] [ECyAPI k]

open ECy

lemma pull_cap {m n : ℤ} {f : Y ⟶ X} {u : U ⟶ X} {v : V ⟶ Y} {g : V ⟶ U}
    (hu : MiniEtale u) (hv : MiniEtale v) (hx : Charted X) (hy : Charted Y)
    (hU : Charted U) (hV : Charted V)
    (hf : PQPRep f) (hd : DimLE Y m)
    {α : Op f} (hα : α.HasDegree (n - m))
    (s : IsPullback v g f u) (x : ECy X n) :
    pull v (cap α m x) = cap (α.base s) m (pull u x) := by
  have hd' := hv.dimLE hV hy hd
  refine ext_above hU hV (hf.base s) hd' ?_
  intro _ _ _ a b c ha t
  rw [hv.eval_pull (ha.base (hf.base s) t),
    eval_cap hx hy hf hd hα (hu ha) (t.paste_horiz s),
    eval_cap hU hV (hf.base s) hd' (hα.base s) ha t,
    hu.eval_pull ha, Op.base_act]

end MiniEtale
end OAI.NumberTheory.Langlands.AG

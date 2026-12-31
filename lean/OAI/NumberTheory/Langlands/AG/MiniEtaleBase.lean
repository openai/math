module

public import OAI.NumberTheory.Langlands.AG.MiniEtale
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Chartwise étaleness and base change
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

/-- Descent for testing a chart. -/
class MiniEtaleAPI (k : Type) [Field k] : Prop where
  test {U X V : Space k} (hx : Charted X) (hu : PerfectQP U) (u : U ⟶ X)
    {v : V ⟶ U} (hv : PQPChart v) (hs : Function.Surjective (ptMap v))
    (he : Etale (v ≫ u)) : PQPChart u

namespace MiniEtale

open Langlands

variable {k : Type} [Field k] {X Y Z W : Space k} {f : X ⟶ Y}

private lemma surj {a : W ⟶ X} {b : W ⟶ Z} {g : Z ⟶ Y}
    (s : IsPullback a b f g) (hs : Function.Surjective (ptMap f)) :
    Function.Surjective (ptMap b) := by
  intro z
  obtain ⟨x,e⟩ := hs (ptMap g z)
  obtain ⟨w,-,hw⟩ := s.exists_pt x z e
  exact ⟨w,hw⟩

variable [ChartedAPI k] [MiniEtaleAPI k]

/-- Detect above a surjective étale cover. -/
lemma detect (hx : Charted X) (hy : Charted Y) (hz : Charted Z)
    {g : Z ⟶ X} (hg : Etale g) (hs : Function.Surjective (ptMap g))
    (h : MiniEtale (g ≫ f)) : MiniEtale f := by
  intro U u hu
  have s := pb.isPullback g u
  obtain ⟨_,v,hv,hvs⟩ := (hz.pullback hu.domain.charted hx s).atlas
  refine MiniEtaleAPI.test hy hu.domain _
    (hv.comp (ChartedAPI.etale_base hg s)) ?_ ?_
  · intro x
    obtain ⟨y,rfl⟩ := surj s hs x
    obtain ⟨z,rfl⟩ := hvs y
    exact ⟨z,ptMap_comp ..⟩
  · rw [Category.assoc, ← Category.assoc (pb.snd _ _), ← s.w,
      Category.assoc (pb.fst _ _), ← Category.assoc]
    exact (h (hv.comp (ChartedAPI.etale_base hu.etale s.flip))).etale

lemma base (hf : MiniEtale f) (hx : Charted X) (hy : Charted Y) (hz : Charted Z)
    {a : W ⟶ X} {b : W ⟶ Z} {g : Z ⟶ Y} (s : IsPullback a b f g) : MiniEtale b := by
  obtain ⟨_,v,hv,hvs⟩ := hx.atlas
  have hw := hx.pullback hz hy s
  have t := pb.isPullback v a
  exact detect hw hz (hv.domain.charted.pullback hw hx t)
    (ChartedAPI.etale_base hv.etale t) (surj t hvs)
    (.of_etale (ChartedAPI.etale_base (hf hv).etale (t.paste_vert s)))


lemma of_comp {g : Y ⟶ Z} (h : MiniEtale (f ≫ g)) (hg : MiniEtale g)
    (hy : Charted Y) : MiniEtale f := by
  intro U u hu
  obtain ⟨_,v,hv,hvs⟩ := hy.atlas
  have s := pb.isPullback v (u ≫ f)
  have ha : PQPChart (pb.snd v (u ≫ f)) :=
    ⟨hv.domain.pullback hu.domain hy s, ChartedAPI.etale_base hv.etale s⟩
  refine MiniEtaleAPI.test hy hu.domain _ ha (surj s hvs) ?_
  rw [← s.w]
  refine ChartedAPI.etale_comp ((h (ha.comp hu.etale)).etale_of (hg hv) ?_) hv.etale
  rw [← Category.assoc, s.w, Category.assoc, Category.assoc, Category.assoc]

end MiniEtale
end OAI.NumberTheory.Langlands.AG

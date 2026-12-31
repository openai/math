module
public import OAI.NumberTheory.Langlands.DG.Db.IntegerPin
public import OAI.NumberTheory.Langlands.Cuts.Chute
import OAI.NumberTheory.Langlands.Cuts.CohExact

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Db.Sent
open scoped Ac

open _root_.CategoryTheory
variable [Law] {A : Ac.{0}} [QLinear A] [Abel A] [Measured A]
  {D : DGCat.{0}} [Stable D] {Q : Cuts D.triCat} {q : ℝ}
  {L : (Db A).Obj ⥤ D.Obj} (s : Sent Q q L)

include s in
lemma heart ⦃X⦄ (h : (price A).Ioc (-1/2) (-1/2+1) X) :
    Q.Ioc q (q+1) (L.obj X) := by
  obtain ⟨Y, ⟨e⟩⟩ := (unit_equiv A).essSurj ⟨X, h⟩
  exact ⟨Q.high_iso (s Y).1 (L.mapIso e.unheart),
    Q.low_iso (s Y).2 (L.mapIso e.unheart)⟩

@[expose] def post [L.Additive] : AF A (Q.heart q) :=
  (unit A).seq (Cuts.heartAF L s.heart)

lemma post_exact [L.Additive] (h : TriCat.Exact (C := (Db A).triCat) (D := D.triCat) L) :
    s.post.Exact :=
  (unit_exact A).seq (Cuts.heartAF_exact h s.heart)

include s in
lemma chute (h : TriCat.Exact (C := (Db A).triCat) (D := D.triCat) L)
    {X Y Z : A} {f : Mor X Y} {g : Mor Y Z} (a : ExactA f g) (b : g.Epic) :
    Q.Chute q (L.map ((up A).map f.cat)) (L.map ((up A).map g.cat)) := by
  have : L.Additive := h.additive
  exact .of_heart ((s.post_exact h).map_exact a) ((s.post_exact h).map_epic b)

end OAI.NumberTheory.Langlands.DG.Db.Sent

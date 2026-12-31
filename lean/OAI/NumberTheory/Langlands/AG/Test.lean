module

public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.Pullback

/-!
# Ordinary tests in Chow theory
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable (k : Type) [Field k] [BM (Space k)]

/-- Good tests over a QP can themselves be compared with QP tests
by spans of universal equivalences. -/
class ChowTestAPI : Prop extends ChowModelAPI k where
  span {X T : Space k} [QP X] [Good T] (u : T ⟶ X) :
    ∃ (W S : Space k) (_ : Good W) (_ : QP S) (a : W ⟶ T) (b : W ⟶ S) (v : S ⟶ X),
      BEquiv a ∧ BEquiv b ∧ a ≫ u = b ≫ v

namespace Op

variable {k} [Biv (Space k)] [ChowTestAPI k] {X Y : Space k} [QP X] {f : Y ⟶ X}

/-- Equality over an ordinary target can be tested over ordinary spaces. -/
lemma ext_qp (hf : BRep f) {α β : Op f}
    (h : ∀ (T U : Space k) [QP T] (u : T ⟶ X) (v : U ⟶ Y) (g : U ⟶ T)
      (s : IsPullback v g f u) (x : CH T), α.act s x = β.act s x) :
    α = β := by
  apply ext
  intro T U _ u v g s x
  obtain ⟨W,S,_,_,a,b,u',ha,hb,e⟩ := ChowTestAPI.span u
  obtain ⟨x,rfl⟩ := (ha.bijective (.id_horiz a)).2 x
  obtain ⟨_,_,_,l⟩ := obtain_pb g a
  obtain ⟨_,_,_,t⟩ := obtain_pb f u'
  have := hf t
  have r := l.paste_horiz s
  rw [α.natural r s ha.proper rfl rfl l.w, β.natural r s ha.proper rfl rfl l.w]
  obtain ⟨_,q,eq⟩ := map_pb r t e.symm
  congr 1
  apply (hb.bijective q.flip).1
  rw [← α.natural r t hb.proper e.symm eq q.w,
    ← β.natural r t hb.proper e.symm eq q.w, h]

lemma degree_qp (hf : BRep f) {α : Op f} {d : ℤ}
    (h : ∀ (T U : Space k) [QP T] (u : T ⟶ X) (v : U ⟶ Y) (g : U ⟶ T)
      (s : IsPullback v g f u) (i : ℤ) (x : CH T),
      x ∈ grade T i → α.act s x ∈ grade U (i-d)) :
    α.HasDegree d := by
  intro T U _ u v g s i x hx
  obtain ⟨W,S,_,_,a,b,u',ha,hb,e⟩ := ChowTestAPI.span u
  obtain ⟨x,rfl⟩ := (ha.bijective (.id_horiz a)).2 x
  obtain ⟨_,_,_,l⟩ := obtain_pb g a
  obtain ⟨_,_,_,t⟩ := obtain_pb f u'
  have r := l.paste_horiz s
  have := hf s
  have := hf t
  have := hf r
  rw [α.natural r s ha.proper rfl rfl l.w]
  obtain ⟨_,q,eq⟩ := map_pb r t e.symm
  refine push_grade (ha.proper.base l.flip) (hb.reflect q.flip ?_)
  rw [← α.natural r t hb.proper e.symm eq q.w]
  exact h _ _ _ _ _ t i _ (push_grade hb.proper (ha.reflect (.id_horiz a) hx))

end Op
end OAI.NumberTheory.Langlands.AG

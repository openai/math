module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Raw
public import OAI.NumberTheory.Langlands.AG.Test

/-!
# Checking commutation over ordinary tests
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k] [ChowField k]

local notation "p" => ringChar k

variable {X Y Z S T U : Space k}

variable [BM (Space k)]

lemma testAPI [Refinement k] [ChowModelAPI k] : ChowTestAPI k where
  span u := by
    obtain ⟨W,S,_,_,a,b,v,ha,hb,e⟩ := exists_span u
    exact ⟨W,S,inferInstance,inferInstance,a,b,v,bequiv_of_model ha,bequiv_of_model hb,e⟩

section

omit [ChowField k]

variable {L : Space k} {f : Y ⟶ X} {g : L ⟶ Z} {α : Raw f} {β : Raw g}
  {V W : Space k}

private def At [Good T] [Good U] [Good V]
    {u : T ⟶ X} {v : U ⟶ Y} {i : U ⟶ T}
    {d : T ⟶ Z} {e : V ⟶ L} {j : V ⟶ T}
    {a : W ⟶ U} {b : W ⟶ V}
    (α : Raw f) (β : Raw g)
    (s : IsPullback v i f u) (t : IsPullback e j g d) (l : IsPullback a b i j) : Prop :=
  ∀ x, α.act (l.paste_horiz s) (β.act t x) = β.act (l.flip.paste_horiz t) (α.act s x)

private lemma at_transport [BMLaws (Space k)]
    (na : α.Natural) (nb : β.Natural) (hf : BRep f)
    [Good T] [Good U] [Good V]
    {u : T ⟶ X} {v : U ⟶ Y} {i : U ⟶ T}
    {d : T ⟶ Z} {e : V ⟶ L} {j : V ⟶ T}
    {a : W ⟶ U} {b : W ⟶ V}
    (s : IsPullback v i f u) (t : IsPullback e j g d) (l : IsPullback a b i j)
    {T' U' V' W' : Space k}
    [Good T'] [Good U'] [Good V']
    {u' : T' ⟶ X} {v' : U' ⟶ Y} {i' : U' ⟶ T'}
    {d' : T' ⟶ Z} {e' : V' ⟶ L} {j' : V' ⟶ T'}
    {a' : W' ⟶ U'} {b' : W' ⟶ V'}
    (s' : IsPullback v' i' f u') (t' : IsPullback e' j' g d') (l' : IsPullback a' b' i' j')
    {r : T ⟶ T'} (hr : BEquiv r) (hu : r ≫ u' = u) (hd : r ≫ d' = d) :
    At α β s t l ↔ At α β s' t' l' := by
  obtain ⟨h,A,ev⟩ := map_pb s s' hu
  obtain ⟨k',B,ee⟩ := map_pb t t' hd
  obtain ⟨m,ma,mb⟩ := l'.exists_lift (a ≫ h) (b ≫ k')
    (by simp only [Category.assoc, A.w, B.w]; exact l.w_assoc _)
  have L := l.paste_horiz s
  have L' := l'.paste_horiz s'
  have R := l.flip.paste_horiz t
  have R' := l'.flip.paste_horiz t'
  have va : m ≫ a' ≫ v' = a ≫ v := by rw [← Category.assoc, ma, Category.assoc, ev]
  have eb : m ≫ b' ≫ e' = b ≫ e := by rw [← Category.assoc, mb, Category.assoc, ee]
  have ju : k' ≫ j' ≫ u' = j ≫ u := by rw [← Category.assoc, B.w, Category.assoc, hu]
  have id : h ≫ i' ≫ d' = i ≫ d := by rw [← Category.assoc, A.w, Category.assoc, hd]
  have pb : IsPullback m b b' k' :=
    .of_right (by rw [va,ju]; exact L) mb L'
  have := hf L'
  have hm := ((hr.base B.flip).bijective pb.flip).1
  unfold At
  rw [(hr.bijective (.id_horiz r)).2.forall]
  apply forall_congr'
  intro x
  rw [nb t t' hr.proper hd ee B.w, na s s' hr.proper hu ev A.w,
    na L L' (hr.proper.base B.flip) ju va mb, nb R R' (hr.proper.base A.flip) id eb ma,
    hm.eq_iff]

end

lemma commute_qp
    [Refinement k] [BMLaws (Space k)] [ChowModelAPI k]
    {L : Space k} [QP X] [QP Y] [QP Z] [QP L] {f : Y ⟶ X} {g : L ⟶ Z}
    {α : Raw f} {β : Raw g} (na : α.Natural) (nb : β.Natural)
    (h : ∀ (T U V W : Space k) [QP T] [QP U] [QP V] [QP W]
      (u : T ⟶ X) (v : U ⟶ Y) (i : U ⟶ T)
      (d : T ⟶ Z) (e : V ⟶ L) (j : V ⟶ T)
      (a : W ⟶ U) (b : W ⟶ V)
      (s : IsPullback v i f u) (t : IsPullback e j g d) (l : IsPullback a b i j)
      (x : CH T),
      α.act (l.paste_horiz s) (β.act t x) = β.act (l.flip.paste_horiz t) (α.act s x)) :
    α.Commutes β := by
  have : ChowTestAPI k := testAPI
  intro T U V W _ _ _ u v i d e j a b s t l
  have hf := BRep.of_good f
  obtain ⟨A,B,_,_,r,q,z,hr,hq,w⟩ := ChowTestAPI.span (Space.prod.lift u d)
  obtain ⟨_,_,i₁,s₁⟩ := obtain_pb f (r ≫ u)
  obtain ⟨_,_,j₁,t₁⟩ := obtain_pb g (r ≫ d)
  obtain ⟨_,_,_,l₁⟩ := obtain_pb i₁ j₁
  obtain ⟨_,_,i₂,s₂⟩ := obtain_pb f (z ≫ Space.prod.fst)
  obtain ⟨_,_,j₂,t₂⟩ := obtain_pb g (z ≫ Space.prod.snd)
  obtain ⟨_,_,_,l₂⟩ := obtain_pb i₂ j₂
  have := hf s₁
  have := BRep.of_good g t₁
  have := Refinement.pullback s₂
  have := Refinement.pullback t₂
  have := Refinement.pullback l₂
  apply (at_transport na nb hf s₁ t₁ l₁ s t l hr rfl rfl).mp
  apply (at_transport na nb hf s₁ t₁ l₁ s₂ t₂ l₂ hq
    (by rw [← Category.assoc, ← w]; rfl)
    (by rw [← Category.assoc, ← w]; rfl)).mpr
  exact h _ _ _ _ _ _ _ _ _ _ _ _ s₂ t₂ l₂

end ChowBuild
end OAI.NumberTheory.Langlands.AG

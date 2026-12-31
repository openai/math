module

public import OAI.NumberTheory.Langlands.AG.BuildModel
public import OAI.NumberTheory.Langlands.AG.Test.Intertwine

/-!
# Extending natural operations from ordinary tests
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

variable (k) in
/-- Minor geometry input: properness descends along perfect equivalences. -/
class ProperPE : Prop where
  cancel {X Y Z : Space k} [Good X] [Good Y] [Good Z] {f : X ⟶ Y} {g : Y ⟶ Z} :
    PerfectEquiv p f → BProper (f ≫ g) → BProper g

section
variable [ChowModelAPI k]

lemma nice_model (X : Space k) [Good X] : Nice X := by
  obtain ⟨S,h,m,e⟩ := good_model p X
  exact ⟨ChowModelAPI.zariski X, ⟨S,h,m,e⟩⟩

lemma exists_span [Refinement k] [QP X] [Good T] (u : T ⟶ X) :
    ∃ (W S : Space k) (_ : Good W) (_ : QP S) (a : W ⟶ T) (b : W ⟶ S) (v : S ⟶ X),
      PerfectEquiv p a ∧ PerfectEquiv p b ∧ a ≫ u = b ≫ v := by
  obtain ⟨M,v,h⟩ := ModelArrow.exists_lift (nice_model T) (.self X) u
  exact ⟨_,M.S,inferInstance,inferInstance,M.m,_,v,M.pe,.proj p _,h⟩

end

open Test

/-- An operation on ordinary tests. -/
def Ordinary (f : Y ⟶ X) := ∀ s : Test f, QP s.T → s.Action

namespace Ordinary

attribute [local instance] Test.good

variable {f : Y ⟶ X} (op : Ordinary f)

def Natural : Prop :=
  ∀ (s t : Test f) (hs : QP s.T) (ht : QP t.T) (a : s.T ⟶ t.T),
    BProper a → a ≫ t.u = s.u → Inter a (op s hs) (op t ht)

private def FromSpan (s : Test f) (m : s.Action) : Prop :=
  ∃ (w t : Test f) (n : w.Action) (ht : QP t.T) (a : w.T ⟶ s.T) (b : w.T ⟶ t.T),
    PerfectEquiv p a ∧ PerfectEquiv p b ∧ Inter a n m ∧ Inter b n (op t ht)

private abbrev test {T : Space k} [h : Good T] (f : Y ⟶ X) (u : T ⟶ X) : Test f :=
  ⟨T, _, h, u, _, _, pb.isPullback _ _⟩

variable [Refinement k] [ChowModelAPI k] [QP X] (hf : BRep f)
include hf

private lemma exists_span_value (s : Test f) :
    ∃ m : s.Action, FromSpan op s m := by
  obtain ⟨W,S,_,h,a,b,v,ha,hb,e⟩ := exists_span s.u
  let t := test f v
  let w := test f (a ≫ s.u)
  obtain ⟨n,hb'⟩ := Inter.exists_pull hf (s := w) (bequiv_of_model hb) e.symm (op t h)
  obtain ⟨m,ha'⟩ := Inter.exists_push (t := s) (bequiv_of_model ha) rfl n
  exact ⟨m,w,t,n,h,a,b,ha,hb,ha',hb'⟩

variable [BMLaws (Space k)] [ProperPE k] (hn : op.Natural)
include hn

omit [Refinement k] [QP X] in
private lemma compare
    {w t z r : Test f} {n : w.Action} {q : z.Action}
    (ht : QP t.T) (hr : QP r.T)
    {b : w.T ⟶ t.T} {d : z.T ⟶ r.T}
    (hb : PerfectEquiv p b) (hd : PerfectEquiv p d)
    (ib : Inter b n (op t ht)) (id : Inter d q (op r hr))
    {i : z.T ⟶ w.T} {l : r.T ⟶ t.T}
    (hi : BProper i) (el : l ≫ t.u = r.u) (e : i ≫ b = d ≫ l) :
    Inter i q n := by
  have hl : BProper l := ProperPE.cancel hd (e ▸ hi.comp ib.proper)
  refine Inter.cancelRight hf hi ?_ (bequiv_of_model hb) ib ?_
  · rw [← ib.w, ← Category.assoc, e, Category.assoc, el, id.w]
  · rw [e]
    exact Inter.comp hf id (hn _ _ _ _ _ hl el)

private lemma span_natural
    {s s' : Test f} {g : s.T ⟶ s'.T} (hg : BProper g) (eg : g ≫ s'.u = s.u)
    {m : s.Action} {m' : s'.Action}
    (h : FromSpan op s m) (h' : FromSpan op s' m') :
    Inter g m m' := by
  obtain ⟨w,t,n,ht,a,b,ha,hb,ia,ib⟩ := h
  obtain ⟨w',t',n',ht',a',b',ha',hb',ia',ib'⟩ := h'
  obtain ⟨P,i,j,W⟩ := obtain_pb (a ≫ g) a'
  have := ia'.proper.rep W.flip
  obtain ⟨L,proj,proj',H⟩ := obtain_pb t.u t'.u
  have := Refinement.pullback H
  have e : (i ≫ b) ≫ t.u = (j ≫ b') ≫ t'.u := by
    simpa only [Category.assoc,ib.w,ib'.w,eg,ia.w,ia'.w] using W.w_assoc s'.u
  obtain ⟨v,hv,hv'⟩ := H.exists_lift _ _ e
  obtain ⟨A,B,_,hB,c,d,l,hc,hd,E⟩ := exists_span v
  let r := test f (l ≫ proj ≫ t.u)
  let z := test f (d ≫ r.u)
  obtain ⟨q,hq⟩ := Inter.exists_pull hf (s := z) (bequiv_of_model hd) rfl (op r hB)
  have hi := hc.comp (ha'.base W.flip)
  have hj := (bequiv_of_model hc).proper.comp ((ia.proper.comp hg).base W)
  have cmp : Inter (c ≫ i) q n :=
    compare op hf hn ht _ hb hd ib hq (bequiv_of_model hi).proper
      (Category.assoc l proj _) (by
        rw [Category.assoc, ← hv, ← Category.assoc, E, Category.assoc])
  have cmp' : Inter (c ≫ j) q n' :=
    compare op hf hn ht' _ hb' hd ib' hq (l := l ≫ proj') hj
      (by rw [Category.assoc, ← H.w])
      (by rw [Category.assoc, ← hv', ← Category.assoc, E, Category.assoc])
  refine Inter.cancelLeft hf (bequiv_of_model (hi.comp ha)) hg eg (Inter.comp hf cmp ia) ?_
  rw [Category.assoc, Category.assoc, W.w, ← Category.assoc]
  exact Inter.comp hf cmp' ia'

/-- Extension to all tests. -/
lemma exists_extension :
    ∃ α : Raw f, α.Natural ∧ ∀ s hs, α s = op s hs := by
  choose m hm using exists_span_value op hf
  refine ⟨m,?_,?_⟩
  · intro T U T' U' ht ht' u v g u' v' g' s t a b ha eu ev ep
    exact (span_natural op hf hn ha eu (hm ⟨_,_,ht,_,_,_,s⟩) (hm ⟨_,_,ht',_,_,_,t⟩)).eq ev ep
  · intro s hs
    have h : FromSpan op s (op s hs) :=
      ⟨s,s,_,hs,𝟙 _,𝟙 _,.of_isIso p _,.of_isIso p _,Inter.id hf _,Inter.id hf _⟩
    have e := span_natural op hf hn (.id _) (Category.id_comp _) h (hm s)
    have := s.goodU hf
    exact LinearMap.ext fun x => by
      simpa only [push_id] using e.eq (Category.id_comp _) (by simp) x

end Ordinary

variable {f : Y ⟶ X}

/-- Extension when action depends only on bottom or other arrows. -/
lemma raw_extend
    [Refinement k] [ChowModelAPI k] [BMLaws (Space k)] [ProperPE k]
    [QP X] (hf : BRep f) (γ : Raw f)
    (h : ∀ (T U T' U' : Space k) [QP T] [QP T']
      (u : T ⟶ X) (v : U ⟶ Y) (g : U ⟶ T)
      (u' : T' ⟶ X) (v' : U' ⟶ Y) (g' : U' ⟶ T')
      (s : IsPullback v g f u) (t : IsPullback v' g' f u') (a : T ⟶ T') (b : U ⟶ U'),
      Proper a → a ≫ u' = u → b ≫ v' = v → IsPullback b g g' a →
      ∀ x, γ.act t (push a x) = push b (γ.act s x)) :
    ∃ α : Raw f, α.Natural ∧
      ∀ (T U : Space k) [QP T] (u : T ⟶ X) (v : U ⟶ Y) (g : U ⟶ T)
        (s : IsPullback v g f u), α.act s = γ.act s := by
  let op : Ordinary f := fun s _ => γ s
  have hn : op.Natural := by
    intro s t hs ht a ha e
    obtain ⟨b,l,r⟩ := map_pb s.pb t.pb e
    exact ⟨ha,e,b,r,l.w,h _ _ _ _ _ _ _ _ _ _ s.pb t.pb a b ha.proper e r l⟩
  obtain ⟨α,n,i⟩ := op.exists_extension hf hn
  exact ⟨α,n,fun _ _ ht _ _ _ s => i ⟨_,_,_,_,_,_,s⟩ ht⟩

end ChowBuild
end OAI.NumberTheory.Langlands.AG

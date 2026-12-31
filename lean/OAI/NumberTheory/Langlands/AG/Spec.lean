module

public import OAI.NumberTheory.Langlands.AG.BivHomotopy
public import OAI.NumberTheory.Langlands.AG.Glue

/-!
# Gluing operations on a cofinal class of tests
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]
variable {X Y : C} {f : Y ⟶ X}

/-- A basis of tests: every good test admits a map from P via
which operations can be descended by homotopy invariance. -/
def TestBasis [HasPullbacks C] (P : C → Prop) : Prop :=
  ∀ (T : C) [Good T], ∃ (U : C) (a : U ⟶ T), P U ∧ BHomotopy a

namespace Op

/-- Specification of an operation over f. Says what the allowed
operations are after base change. Typically, one allowed operation over
a test in some cofinal class; no allowed operations elsewhere. -/
def Spec (f : Y ⟶ X) : Type 1 :=
  ∀ ⦃T U : C⦄ ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄,
    IsPullback v p f u → Op p → Prop

namespace Spec

/-- Solution: matches every allowed value. -/
def Solution (S : Spec f) (α : Op f) : Prop :=
  ∀ ⦃T U : C⦄ ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
    (s : IsPullback v p f u) ⦃β : Op p⦄,
    S s β → α.base s = β

/-- Attempt to solve the specification. -/
def glue (S : Spec f) : Op f := Classical.epsilon S.Solution

variable {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}

lemma change (S : Spec f) {u' : T ⟶ X} {v' : U ⟶ Y}
    {s : IsPullback v p f u} {s' : IsPullback v' p f u'}
    {β : Op p} (hs : S s β) (eu : u = u') (ev : v = v') : S s' β := by
  subst u'; subst v'; exact hs

/-- This allowed value extends all others along arrows. -/
def Valid (S : Spec f) (s : IsPullback v p f u) (β : Op p) : Prop :=
  S s β ∧
    ∀ ⦃L M : C⦄ ⦃i : L ⟶ X⦄ ⦃j : M ⟶ Y⦄ ⦃q : M ⟶ L⦄
      (t : IsPullback j q f i)
      ⦃a : T ⟶ L⦄ ⦃b : U ⟶ M⦄
      (l : IsPullback b p q a),
      a ≫ i = u → b ≫ j = v →
      ∀ ⦃δ : Op q⦄, S t δ → δ.base l = β

/-- Usual coherence condition. -/
def Compatible (S : Spec f) : Prop :=
  ∀ ⦃T U L M : C⦄ ⦃i : L ⟶ X⦄ ⦃j : M ⟶ Y⦄ ⦃q : M ⟶ L⦄
    (t : IsPullback j q f i)
    ⦃a : T ⟶ L⦄ ⦃b : U ⟶ M⦄ ⦃p : U ⟶ T⦄ (l : IsPullback b p q a)
    ⦃β : Op p⦄ ⦃δ : Op q⦄,
    S t δ → S (l.paste_horiz t) β → δ.base l = β

lemma Compatible.valid {S : Spec f} (h : S.Compatible)
    (s : IsPullback v p f u) {β : Op p} (hs : S s β) :
    S.Valid s β := by
  refine ⟨hs,?_⟩
  rintro _ _ _ _ _ t _ _ l rfl rfl _ ht
  exact h t l ht hs

variable [HasPullbacks C] {S : Spec f}

/-- Enough valid values. Every good test admits a homotopy cover
with a valid value. -/
def Enough (S : Spec f) : Prop :=
  ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
    (s : IsPullback v p f u),
    ∃ (L M : C) (a : L ⟶ T) (b : M ⟶ U) (q : M ⟶ L)
      (l : IsPullback b q p a) (δ : Op q),
      BHomotopy a ∧ S.Valid (l.paste_horiz s) δ

lemma enough_of_basis {P : C → Prop} (h : TestBasis P)
    (ex : ∀ (T U : C) (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), P T → ∃ β, S.Valid s β) : S.Enough := by
  intro T U _ u v p s
  obtain ⟨L,a,hL,ha⟩ := h T
  obtain ⟨M,b,q,l⟩ := obtain_pb p a
  obtain ⟨δ,hd⟩ := ex _ _ _ _ _ (l.paste_horiz s) hL
  exact ⟨_,_,_,_,_,l,δ,ha,hd⟩

lemma Compatible.enough (h : S.Compatible) {P : C → Prop} (hP : TestBasis P)
    (ex : ∀ (T U : C) (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), P T → ∃ β, S s β) : S.Enough :=
  enough_of_basis hP (fun _ _ _ _ _ s p => (ex _ _ _ _ _ s p).imp fun _ => h.valid s)

namespace Enough

private def PartialSol (S : Spec f) (s : IsPullback v p f u) (β : Op p) : Prop :=
  ∀ ⦃L M : C⦄ [Good L] ⦃a : L ⟶ T⦄ ⦃b : M ⟶ U⦄ ⦃q : M ⟶ L⦄
    (l : IsPullback b q p a)
    ⦃δ : Op q⦄, S (l.paste_horiz s) δ → β.base l = δ

private lemma partialSol_ex (h : S.Enough) (hf : BRep f)
    [Good T] (s : IsPullback v p f u) :
    ∃ β, PartialSol S s β := by
  obtain ⟨L,M,a,b,q,l,δ,ha,hd⟩ := h s
  obtain ⟨β,rfl⟩ := (ha.bijective (hf.base s) l).surjective δ
  refine ⟨β,?_⟩
  intro R D _ c d r t γ hγ
  obtain ⟨R',i,j,w⟩ := obtain_pb a c
  have hj := ha.base w
  have := hj.rep.source
  obtain ⟨D',k,r',t'⟩ := obtain_pb r j
  obtain ⟨A,B,m,n,r'',t'',δ,hm,hd'⟩ := h ((t'.paste_horiz t).paste_horiz s)
  apply ((hm.comp hj).bijective (hf.base (t.paste_horiz s)) (t''.paste_horiz t')).injective
  beta_reduce
  rw [hd'.2 (t.paste_horiz s) (t''.paste_horiz t')
    (by simp only [Category.assoc]) (by simp only [Category.assoc]) hγ]
  obtain ⟨g,gpb,eg⟩ := map_pb ((t''.paste_horiz t').paste_horiz t) l
    (show (m ≫ i) ≫ a = _ by rw [Category.assoc, w.w, Category.assoc])
  have eq := hd'.2 (l.paste_horiz s) gpb
    (by rw [Category.assoc, ← Category.assoc i, w.w])
    (by rw [← Category.assoc, eg]; simp only [Category.assoc]) hd.1
  simpa only [base_base, eg, Category.assoc,
    show (i ≫ a) = _ from w.w] using eq

private lemma partial_coherent (h : S.Enough) (hf : BRep f) (F : Family f)
    (e : ∀ (T U : C) [Good T] (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), PartialSol S s (F s)) : F.Coherent := by
  intro T U L M _ _ u v p a b q s l
  obtain ⟨R,D,c,d,r,t,δ,hc,hd⟩ := h (l.paste_horiz s)
  have := hc.rep.source
  apply (hc.bijective (hf.base (l.paste_horiz s)) t).injective
  beta_reduce
  rw [e _ _ _ _ _ (l.paste_horiz s) t hd.1, base_base]
  symm
  apply e _ _ _ _ _ s (t.paste_horiz l)
  apply S.change hd.1 <;> rw [Category.assoc]

lemma solution (h : S.Enough) (hf : BRep f) : S.Solution S.glue := by
  apply Classical.epsilon_spec
  let F : Family f := fun _ _ _ _ _ _ s => (h.partialSol_ex hf s).choose
  have c := partial_coherent h hf F (fun _ _ _ _ _ _ s => (h.partialSol_ex hf s).choose_spec)
  refine ⟨F.glue,?_⟩
  intro T U u v p s β hb
  apply Op.ext
  intro L M _ a b q l x
  suffices e : (F.glue.base s).base l = β.base l by
    simpa only [base_eval] using congrArg (fun α => α.eval x) e
  rw [base_base, c.glue_base]
  obtain ⟨R,D,g,j,r,t,δ,hg,hd⟩ := h (l.paste_horiz s)
  have := hg.rep.source
  apply (hg.bijective (hf.base (l.paste_horiz s)) t).injective
  beta_reduce
  rw [base_base, hd.2 s (t.paste_horiz l) (Category.assoc ..) (Category.assoc ..) hb]
  exact (h.partialSol_ex hf (l.paste_horiz s)).choose_spec t hd.1

end Enough
end Spec
end Op
end OAI.NumberTheory.Langlands.AG

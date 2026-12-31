module

public import OAI.NumberTheory.Langlands.AG.StrongIso
public import OAI.NumberTheory.Langlands.AG.Grading

/-!
# Homotopy invariance via strong orientations
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] {X Y Z : C}

namespace Op

/-- An operation universally bijective on homology. -/
def UniversalIso {f : Y ⟶ X} (α : Op f) : Prop :=
  ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
    (s : IsPullback v p f u), Function.Bijective (α.act s)

namespace UniversalIso

variable {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X} {α : Op f} {β : Op g}

lemma eval (ha : α.UniversalIso) [Good X] : Function.Bijective α.eval := ha _

lemma base (ha : α.UniversalIso) {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u) : (α.base s).UniversalIso := by
  intro _ _ _ _ _ _ t
  rw [base_act]
  exact ha _

variable [HasPullbacks C]

lemma thenAs (ha : α.UniversalIso) (hb : β.UniversalIso)
    (hf : BRep f) (hg : BRep g) (e : g ≫ f = h) :
    (α.thenAs β e).UniversalIso := by
  subst h
  intro T V _ u w r l
  obtain ⟨U,v,p,s⟩ := obtain_pb f u
  obtain ⟨q,t,rfl⟩ := split_pb l s
  have := hf s
  have h : ⇑((α.thenAs β rfl).act l) = β.act t ∘ α.act s :=
    funext (thenOp_act α β hf hg s t)
  rw [h]
  exact (hb t).comp (ha s)

lemma right_injective (hb : β.UniversalIso) (hf : BRep f) (hg : BRep g)
    (e : g ≫ f = h) :
    Function.Injective (fun α : Op f => α.thenAs β e) := by
  subst h
  intro α α' h
  apply ext
  intro T U _ u v p s x
  obtain ⟨V,w,q,t⟩ := obtain_pb g v
  have := hf s
  apply (hb t).injective
  rw [← thenOp_act _ _ hf hg, ← thenOp_act _ _ hf hg]
  exact congrArg (fun a => a.act (t.paste_vert s) x) h

lemma right_bijective (hb : β.UniversalIso) (hf : BRep f) (hg : BRep g)
    (e : g ≫ f = h) :
    Function.Bijective (fun α : Op f => α.thenAs β e) := by
  subst h
  refine ⟨hb.right_injective hf hg _, fun γ => ?_⟩
  let P : Raw.Rule f := fun {T U} _ {u v p} s m =>
    ∃ (V : C) (w : V ⟶ Z) (q : V ⟶ U) (t : IsPullback w q g v),
      letI := hf s
      ∀ x, γ.act (t.paste_vert s) x = β.act t (m x)
  have fam {T U V : C} [Good T] {u : T ⟶ X} {v : U ⟶ Y} {p} (s : IsPullback v p f (u : T ⟶ X))
      {w : V ⟶ Z} {q : V ⟶ U} (t : IsPullback w q g v) :
      letI := hf s
      ∃ m, P s m ∧ ∀ x, γ.act (t.paste_vert s) x = β.act t (m x) := by
    have := hf s
    let b := LinearEquiv.ofBijective _ (hb t)
    let m := b.symm.toLinearMap.comp (γ.act (t.paste_vert s))
    have e (x) : γ.act (t.paste_vert s) x = β.act t (m x) := (b.apply_symm_apply _).symm
    exact ⟨m, ⟨V,w,q,t,e⟩, e⟩
  obtain ⟨a,n,eq⟩ := P.exists_natural hf (by
    intro T U _ u v p s
    obtain ⟨V,w,q,t⟩ := obtain_pb g v
    exact (fam s t).imp fun _ h => h.1) (by
      rintro T U T' U' _ _ u v p u' v' p' s s' a b ha eu ev ep m m'
        ⟨V,w,q,t,e⟩ ⟨V',w',q',t',e'⟩ x
      have := hf s
      have := hf s'
      have l : IsPullback b p p' a := .of_right (by rw [ev, eu]; exact s) ep s'
      obtain ⟨c,L,ew⟩ := map_pb t t' ev
      apply (hb t').injective
      rw [← e', β.natural t t' (ha.base l.flip) ev ew L.w, ← e]
      exact γ.natural _ _ ha eu ew (L.paste_vert l).w _)
  have e {T U V : C} [Good T] [Good U] {u : T ⟶ X} {v : U ⟶ Y} {p}
      (s : IsPullback v p f u)
      {w : V ⟶ Z} {q} (t : IsPullback w q g v) (x) :
      β.act t (a.act s x) = γ.act (t.paste_vert s) x := by
    obtain ⟨m,p,e⟩ := fam s t
    rw [eq p]
    exact (e x).symm
  have valid : a.Valid := by
    refine ⟨n, ?_⟩
    intro _ _ _ δ r n c T U T' U' _ _ _ u v p i j b a' p' s l S x
    obtain ⟨V,w,q,t⟩ := obtain_pb g v
    obtain ⟨V',z,q',Q⟩ := obtain_pb q a'
    have := hf (S.paste_horiz s)
    have := hg t
    apply (hb (Q.paste_horiz t)).injective
    have rhs : β.act (Q.paste_horiz t) (δ.act (S.flip.paste_horiz l) (a.act s x)) =
        δ.act (Q.flip.paste_horiz (S.flip.paste_horiz l)) (β.act t (a.act s x)) :=
      β.valid.central r n c t _ Q _
    rw [rhs, e s t, e]
    simpa only [Category.assoc, act] using
      γ.valid.central r n c (t.paste_vert s) l (Q.paste_vert S) x
  refine ⟨mk a valid, ext_comp hf ?_⟩
  intro T U V _ _ u v w p q s t x
  rw [thenAs_act _ _ hf hg s t rfl]
  simpa only [act, raw_mk] using e s t x

end UniversalIso
end Op
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

/-- Split grading on good spaces. -/
class GradeLaw (C : Type 1) [Category.{1} C] [BM C] : Prop where
  split (X : C) [Good X] : SplitGrading (grade X)

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [HasPullbacks C]
variable {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y} {d : ℤ}

namespace Op

/-- Strong orientation inducing isomorphisms in homology. -/
structure Homotopy (α : Op f) (d : ℤ) : Prop extends Strong α d where
  bijective : α.UniversalIso

variable {α : Op f}

lemma Homotopy.base (ha : α.Homotopy d)
    {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u) :
    (α.base s).Homotopy d :=
  ⟨ha.toStrong.base s, ha.bijective.base s⟩

lemma Homotopy.thenAs (ha : α.Homotopy d)
    {β : Op g} {e : ℤ} (hb : β.Homotopy e) {h : Z ⟶ X} (w : g ≫ f = h) :
    (α.thenAs β w).Homotopy (d+e) :=
  ⟨ha.toStrong.thenAs hb.toStrong w,
    ha.bijective.thenAs hb.bijective ha.rep hb.rep w⟩

omit [HasPullbacks C] in
lemma equiv_universal (h : BEquiv f) : h.op.UniversalIso := by
  intro _ _ _ _ _ _ s
  exact ⟨Function.LeftInverse.injective (h.push_op s), fun y => ⟨_,h.op_push s y⟩⟩

lemma Homotopy.unit (X : C) :
    (Op.unit X).Homotopy 0 := by
  refine ⟨Strong.unit _, ?_⟩
  exact equiv_universal (BEquiv.iso _)

lemma Homotopy.reflect [GradeLaw C] (ha : α.Homotopy d)
    {T U : C} [Good T] {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u)
    {i : ℤ} {x : CH T} (h : α.act s x ∈ grade U (i-d)) :
    x ∈ grade T i := by
  have := ha.rep s
  have e := (GradeLaw.split T).map_proj' (GradeLaw.split U) _ (· - d)
    (by intro a b h; dsimp at h; omega) (ha.degree s) i x
  rw [(GradeLaw.split U).proj_self h] at e
  rw [← (ha.bijective s).injective e]
  exact (GradeLaw.split T).proj_mem _ _

end Op

/-- A map with a homotopy-invariance orientation in some degree. -/
def BHomotopy (f : Y ⟶ X) : Prop := ∃ (α : Op f) (d : ℤ), α.Homotopy d

lemma Op.Homotopy.bhomotopy {α : Op f} (ha : α.Homotopy d) : BHomotopy f :=
  ⟨_,_,ha⟩

namespace BHomotopy

lemma rep (hf : BHomotopy f) : BRep f := by
  obtain ⟨_,_,ha⟩ := hf
  exact ha.rep

lemma base (hf : BHomotopy f) {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u) : BHomotopy p := by
  obtain ⟨_,_,ha⟩ := hf
  exact (ha.base s).bhomotopy

lemma comp (hg : BHomotopy g) (hf : BHomotopy f) : BHomotopy (g ≫ f) := by
  obtain ⟨_,_,ha⟩ := hf
  obtain ⟨_,_,hb⟩ := hg
  exact (ha.thenAs hb rfl).bhomotopy

lemma id (X : C) : BHomotopy (𝟙 X) := (Op.Homotopy.unit X).bhomotopy

variable {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}

open Op

lemma bijective (hu : BHomotopy u) (hf : BRep f)
    (s : IsPullback v p f u) : Function.Bijective (fun α : Op f => α.base s) := by
  obtain ⟨β,d,hb⟩ := hu
  have e := (hb.base s.flip).bijective.right_bijective hf (hb.rep.base s.flip) s.w
  have l := hb.toStrong.bijective (hf.base s) rfl
  rwa [← Function.Bijective.of_comp_iff' l, Function.comp_def,
    show (fun α : Op f => β.thenAs (α.base s) rfl) =
      fun α => α.thenAs (β.base s.flip) s.w from funext (fun α =>
        interchange α β hf hb.rep s _ _)]

lemma degree [GradeLaw C] (hu : BHomotopy u) (hf : BRep f)
    (s : IsPullback v p f u)
    {α : Op f} (ha : (α.base s).HasDegree d) : α.HasDegree d := by
  obtain ⟨β,e,hb⟩ := hu
  have b := hb.base s.flip
  have l := hb.degree.thenAs ha rfl
  rw [interchange α β hf hb.rep s s.w] at l
  intro A B _ i j q t k x hx
  obtain ⟨_,_,_,r⟩ := obtain_pb v j
  have := hf t
  apply b.reflect r
  rw [← thenAs_act _ _ (e := s.w) hf b.rep t r rfl
    (s.w ▸ r.paste_vert t), show k-d-e = k-(e+d) by omega]
  exact l _ hx

end BHomotopy
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [HasPullbacks C]
variable {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y}

namespace BEquiv

lemma then_equiv (hf : BEquiv f) (hg : BEquiv g)
    {h : Z ⟶ X} (hh : BEquiv h) (w : g ≫ f = h) :
    hf.op.thenAs hg.op w = hh.op := by
  subst h
  apply Op.ext_comp hf.proper.rep
  intro T U V _ _ u v w p q s t x
  have := hg.proper.rep t
  apply (hh.bijective (t.paste_vert s)).injective
  rw [Op.thenAs_act _ _ hf.proper.rep hg.proper.rep s t rfl, push_op,
    push_comp (hg.proper.base t) (hf.proper.base s), push_op, push_op]

lemma homotopy_of_diagonal (hf : BEquiv f)
    {p₁ p₂ : Z ⟶ Y} (s : IsPullback p₁ p₂ f f)
    {diag : Y ⟶ Z} (hd : BEquiv diag)
    (e₁ : diag ≫ p₁ = 𝟙 Y) (e₂ : diag ≫ p₂ = 𝟙 Y) :
    hf.op.Homotopy 0 := by
  refine ⟨.of_diagonal hf.proper.rep hf.op_degree s e₁ e₂ (δ := hd.op) ?_ ?_,
    Op.equiv_universal hf⟩
  · rw [neg_zero]; exact hd.op_degree
  · rw [op_base]
    exact then_equiv _ _ (iso _) _

lemma homotopy_iso (f : Y ⟶ X) [IsIso f] : (iso f).op.Homotopy 0 :=
  ⟨strong_iso f, Op.equiv_universal _⟩

end BEquiv

lemma BHomotopy.iso (f : Y ⟶ X) [IsIso f] : BHomotopy f :=
  (BEquiv.homotopy_iso f).bhomotopy

end OAI.NumberTheory.Langlands.AG

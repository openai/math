module

public import OAI.NumberTheory.Langlands.AG.Spec

/-!
# Detection of operations and strong orientation via test bases
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [HasPullbacks C]
variable {X Y : C} {f : Y ⟶ X} {P : C → Prop}

namespace Op

/-- A cofinal condition on base changes of f. -/
def Cofinal {f : Y ⟶ X}
    (R : ∀ {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T},
      IsPullback v p f u → Prop) : Prop :=
  ∀ (T : C) [Good T] (u : T ⟶ X),
    ∃ (L : C) (a : L ⟶ T), BHomotopy a ∧
      ∀ (M : C) (w : M ⟶ Y) (q : M ⟶ L)
        (l : IsPullback w q f (a ≫ u)), R l

variable {α β : Op f} {d : ℤ}

lemma Cofinal.of_basis {R : ∀ {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T},
    IsPullback v p f u → Prop} (hp : TestBasis P)
    (h : ∀ (T U : C) (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), P T → R s) :
    Cofinal (f := f) R := by
  intro T _ u
  obtain ⟨L,a,hL,ha⟩ := hp T
  exact ⟨L,a,ha,fun _ _ _ l => h _ _ _ _ _ l hL⟩

lemma of_cofinal_eq (hf : BRep f)
    (h : Cofinal fun s => α.base s = β.base s) : α = β := by
  apply ext
  intro T U _ u v p s x
  obtain ⟨L,a,ha,e⟩ := h T u
  obtain ⟨M,b,q,l⟩ := obtain_pb p a
  have eq : α.base s = β.base s := by
    apply (ha.bijective (hf.base s) l).injective
    simpa only [base_base] using e _ _ _ (l.paste_horiz s)
  rw [← base_eval, ← base_eval, eq]

lemma of_cofinal_degree [GradeLaw C] (hf : BRep f)
    (h : Cofinal fun s => (α.base s).HasDegree d) :
    α.HasDegree d := by
  intro T U _ u v p s i x hx
  obtain ⟨L,a,ha,e⟩ := h T u
  obtain ⟨M,b,q,l⟩ := obtain_pb p a
  rw [← base_eval]
  apply HasDegree.eval _ hx
  apply ha.degree (hf.base s) l
  rw [base_base]
  exact e _ _ _ _

lemma of_cofinal_universalIso (hf : BRep f)
    (h : Cofinal fun s => (α.base s).UniversalIso) :
    α.UniversalIso := by
  intro T U _ u v p s
  obtain ⟨L,a,⟨γ,_,hg⟩,e⟩ := h T u
  obtain ⟨M,b,q,l⟩ := obtain_pb p a
  have := hg.rep.source
  have := hf s
  have d := (e _ _ _ (l.paste_horiz s)).eval
  rw [base_eval] at d
  have eq : γ.act l.flip ∘ α.act s = α.act (l.paste_horiz s) ∘ γ.eval := by
    funext x
    simpa only [Function.comp_apply, eval, Category.comp_id] using
      (α.comm γ hg.rep s (.id_horiz a) l x).symm
  rw [← Function.Bijective.of_comp_iff' (hg.bijective l.flip), eq]
  exact d.comp hg.bijective.eval

lemma Cofinal.base {R : ∀ {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T},
    IsPullback v p f u → Prop} (h : Cofinal (f := f) R)
    {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} (s : IsPullback v p f u) :
    Cofinal (f := p) fun t => R (t.paste_horiz s) := by
  intro L _ i
  obtain ⟨L',a,ha,e⟩ := h L (i ≫ u)
  refine ⟨L',a,ha, fun _ _ _ t => ?_⟩
  rw [← Category.assoc] at e
  exact e _ _ _ _

lemma Cofinal.mono {R S : ∀ {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T},
    IsPullback v p f u → Prop} (h : Cofinal (f := f) R)
    (e : ∀ (T U : C) (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), R s → S s) :
    Cofinal (f := f) S := by
  intro T _ u
  obtain ⟨L,a,ha,r⟩ := h T u
  exact ⟨L,a,ha,fun _ _ _ l => e _ _ _ _ _ l (r _ _ _ l)⟩

end Op
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [HasPullbacks C]
variable {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y} {d : ℤ}

namespace Op

private def divSpec (α : Op f) (γ : Op (g ≫ f)) : Spec g :=
  fun {R D} {i j r} _ δ =>
    ∃ (T U V : C) (u : T ⟶ X) (v : U ⟶ Y) (w : V ⟶ Z)
      (p : U ⟶ T) (q : V ⟶ U)
      (s : IsPullback v p f u) (t : IsPullback w q g v)
      (a : R ⟶ U) (b : D ⟶ V) (l : IsPullback b r q a)
      (β : Op q),
      a ≫ v = i ∧ b ≫ w = j ∧
      (α.base s).thenAs β rfl = γ.base (t.paste_vert s) ∧
      δ = β.base l

variable {α : Op f} {γ : Op (g ≫ f)}
variable {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}

private lemma valid_div (hf : BRep f) (hg : BRep g)
    (s : IsPullback v p f u) (hs : (α.base s).Strong d)
    {V : C} {w : V ⟶ Z} {q : V ⟶ U} (t : IsPullback w q g v)
    {D : C} {i : T ⟶ Y} {j : D ⟶ Z} {r : D ⟶ T}
    (k : IsPullback j r g i)
    {a : T ⟶ U} {b : D ⟶ V} (l : IsPullback b r q a)
    (ei : a ≫ v = i) (ej : b ≫ w = j) (ea : a ≫ p = 𝟙 T)
    {β : Op q} (hb : (α.base s).thenAs β rfl = γ.base (t.paste_vert s)) :
    (divSpec α γ).Valid k (β.base l) := by
  refine ⟨⟨_,_,_,_,_,_,_,_,s,t,_,_,l,_,ei,ej,hb,rfl⟩, ?_⟩
  rintro R D' _ _ r' _ c d L e1 e2 _
    ⟨T',U',V',u',v',w',p',q',s',t',a',b',l',β',rfl,rfl,hb',rfl⟩
  let m := c ≫ a' ≫ p'
  have em : m ≫ u' = u := by
    unfold m
    rw [Category.assoc, Category.assoc, ← s'.w, ← Category.assoc a',
      ← Category.assoc, e1, ← ei, Category.assoc, s.w, ← Category.assoc, ea,
      Category.id_comp]
  obtain ⟨n,S,en⟩ := map_pb s s' em
  obtain ⟨o,B,eo⟩ := map_pb t t' en
  have eq : β'.base B = β := by
    apply hs.cancel (hg.base t) rfl
    have h := thenAs_base (α.base s') β' (e := rfl) (hf.base s') (hg.base t')
      S B rfl (B.paste_vert S)
    rw [hb'] at h
    rw [hb]
    simpa only [base_base, em, en, eo] using h.symm
  have ea' : a ≫ n = c ≫ a' := by
    apply s'.hom_ext
    · rw [Category.assoc, en, ei, Category.assoc c, e1]
    · rw [Category.assoc, S.w, ← Category.assoc, ea, Category.id_comp,
        Category.assoc]
  have eb' : b ≫ o = d ≫ b' := by
    apply t'.hom_ext
    · rw [Category.assoc, eo, ej, Category.assoc d, e2]
    · rw [Category.assoc, B.w, ← Category.assoc, l.w, Category.assoc, ea']
      exact (L.paste_horiz l').w.symm
  simp only [← eq, base_base, ea', eb']

private lemma enough_div (hf : BRep f) (hg : BRep g)
    (h : Cofinal fun s => (α.base s).Strong d) (γ : Op (g ≫ f)) :
    (divSpec α γ).Enough := by
  intro R D _ i j r k
  obtain ⟨T,c,hc,e⟩ := h R (i ≫ f)
  obtain ⟨D',d',r',L⟩ := obtain_pb r c
  obtain ⟨U,v,p,s⟩ := obtain_pb f (c ≫ i ≫ f)
  have hs := e _ _ _ s
  obtain ⟨V,w,q,t⟩ := obtain_pb g v
  obtain ⟨a,ei,ea⟩ := s.exists_lift (c ≫ i) (𝟙 T)
    (by rw [Category.id_comp, Category.assoc])
  obtain ⟨b,l,ej⟩ := map_pb (L.paste_horiz k) t ei
  obtain ⟨β,hb⟩ := (hs.bijective (hg.base t) rfl).surjective (γ.base (t.paste_vert s))
  exact ⟨_,_,_,_,_,L,_,hc,valid_div hf hg s hs t _ l ei ej ea hb⟩

private lemma local_div [GradeLaw C] (hf : BRep f) (hg : BRep g)
    (h : Cofinal fun s => (α.base s).Strong d)
    {k : Z ⟶ X} (w : g ≫ f = k)
    {γ : Op k} {e : ℤ} (he : γ.HasDegree e) :
    ∃ β : Op g, β.HasDegree (e-d) ∧ α.thenAs β w = γ := by
  subst k
  let β := (divSpec α γ).glue
  have sol := (enough_div hf hg h γ).solution hg
  refine ⟨β, ?_, ?_⟩
  · apply of_cofinal_degree hg
    intro R _ i
    obtain ⟨T,c,hc,h⟩ := h R (i ≫ f)
    refine ⟨T,c,hc,?_⟩
    intro D j r k
    obtain ⟨U,v,p,s⟩ := obtain_pb f (c ≫ i ≫ f)
    obtain ⟨V,w,q,t⟩ := obtain_pb g v
    obtain ⟨a,ei,ea⟩ := s.exists_lift (c ≫ i) (𝟙 T)
      (by rw [Category.id_comp, Category.assoc])
    obtain ⟨b,l,ej⟩ := map_pb k t ei
    obtain ⟨δ,hd,deg⟩ := (h _ _ _ s).exists_divide (hg.base t) rfl
      (γ.base (t.paste_vert s))
    have eq : β.base k = δ.base l :=
      sol k ⟨_,_,_,_,_,_,_,_,s,t,_,_,l,δ,ei,ej,hd,rfl⟩
    exact eq.symm ▸ (deg _ (he.base _)).base l
  · apply of_cofinal_eq (hg.comp hf)
    intro R _ i
    obtain ⟨T,c,hc,h⟩ := h R i
    refine ⟨T,c,hc,?_⟩
    intro V w r l
    obtain ⟨U,v,p,s⟩ := obtain_pb f (c ≫ i)
    obtain ⟨q,t,rfl⟩ := split_pb l s
    obtain ⟨δ,hd⟩ := ((h _ _ _ s).bijective (hg.base t) rfl).surjective (γ.base l)
    have eq : β.base t = δ :=
      sol t ⟨_,_,_,_,_,_,_,_,s,t,_,_,.id_horiz q,δ,
        Category.id_comp _, Category.id_comp _, hd, (base_id _).symm⟩
    rw [thenAs_base α β hf hg s t rfl, eq]
    exact hd

lemma of_cofinal_strong [GradeLaw C] (hf : BRep f)
    (h : Cofinal fun s => (α.base s).Strong d) : α.Strong d := by
  refine ⟨hf, of_cofinal_degree hf (h.mono fun _ _ _ _ _ _ ha => ha.degree), ?_⟩
  intro T U u v p s k e
  have hp := hf.base s
  rw [← zero_sub]
  exact local_div hp (hp.of_section e)
    ((h.base s).mono fun _ _ _ _ _ _ ha => by rw [base_base]; exact ha)
    e (unit_degree T)

lemma of_cofinal_homotopy [GradeLaw C] (hf : BRep f)
    (h : Cofinal fun s => (α.base s).Homotopy d) : α.Homotopy d :=
  ⟨of_cofinal_strong hf (h.mono fun _ _ _ _ _ _ ha => ha.toStrong),
    of_cofinal_universalIso hf (h.mono fun _ _ _ _ _ _ ha => ha.bijective)⟩

end Op
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [HasPullbacks C]
variable {X Y : C} {f : Y ⟶ X} {α : Op f} {d : ℤ}

namespace TestBasis

variable {P : C → Prop}

lemma good : TestBasis (Good (C := C)) :=
  fun T _ => ⟨T, 𝟙 T, inferInstance, .id _⟩

lemma trans (h : TestBasis P) {Q : C → Prop}
    (e : ∀ (T : C) [Good T], P T → ∃ (U : C) (a : U ⟶ T), Q U ∧ BHomotopy a) :
    TestBasis Q := by
  intro T _
  obtain ⟨L,a,hL,ha⟩ := h T
  have := ha.rep.source
  obtain ⟨U,b,hU,hb⟩ := e L hL
  exact ⟨U,b ≫ a,hU,hb.comp ha⟩

lemma ext (h : TestBasis P) (hf : BRep f) {β : Op f}
    (e : ∀ (T U : C) (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), P T → α.base s = β.base s) : α = β :=
  Op.of_cofinal_eq hf (.of_basis h e)

variable [GradeLaw C]

lemma degree (h : TestBasis P) (hf : BRep f)
    (e : ∀ (T U : C) (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), P T → (α.base s).HasDegree d) : α.HasDegree d :=
  Op.of_cofinal_degree hf (.of_basis h e)

lemma strong (h : TestBasis P) (hf : BRep f)
    (e : ∀ (T U : C) (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), P T → (α.base s).Strong d) : α.Strong d :=
  Op.of_cofinal_strong hf (.of_basis h e)

lemma homotopy (h : TestBasis P) (hf : BRep f)
    (e : ∀ (T U : C) (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), P T → (α.base s).Homotopy d) : α.Homotopy d :=
  Op.of_cofinal_homotopy hf (.of_basis h e)

end TestBasis

namespace BHomotopy

variable [GradeLaw C]
variable {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}

lemma strong (hu : BHomotopy u) (hf : BRep f)
    (s : IsPullback v p f u) (ha : (α.base s).Strong d) : α.Strong d := by
  apply Op.of_cofinal_strong hf
  intro R _ i
  obtain ⟨L,b,a,w⟩ := obtain_pb u i
  refine ⟨L,a,hu.base w,?_⟩
  rw [← w.w]
  intro M j q l
  obtain ⟨m,t,e⟩ := map_pb l s (show b ≫ u = _ from rfl)
  simpa only [Op.base_base, e] using ha.base t

lemma homotopy (hu : BHomotopy u) (hf : BRep f)
    (s : IsPullback v p f u) (ha : (α.base s).Homotopy d) : α.Homotopy d := by
  apply Op.of_cofinal_homotopy hf
  intro R _ i
  obtain ⟨L,b,a,w⟩ := obtain_pb u i
  refine ⟨L,a,hu.base w,?_⟩
  rw [← w.w]
  intro M j q l
  obtain ⟨m,t,e⟩ := map_pb l s (show b ≫ u = _ from rfl)
  simpa only [Op.base_base, e] using ha.base t

end BHomotopy
end OAI.NumberTheory.Langlands.AG

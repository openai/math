module

public import OAI.NumberTheory.Langlands.AG.Op.Rebase

/-!
# Operationally acyclic morphisms

Not required to be representable. Bivariant cohomology is universally invariant
under base change.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG
open Op

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]
  {X X' X'' Y T U : C}

/-- Universally induces a bijection on operations, graded. -/
@[expose] def BAcyclic (φ : X' ⟶ X) : Prop :=
  ∀ ⦃S T : C⦄ ⦃r : S ⟶ X⦄ ⦃r' : T ⟶ X'⦄ ⦃u : T ⟶ S⦄,
    IsPullback r' u φ r →
    ∀ ⦃Y U : C⦄ ⦃f : Y ⟶ S⦄, BRep f →
    ∀ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄ (s : IsPullback v p f u) d, BijBase s d

namespace BAcyclic

variable {φ : X' ⟶ X} {ψ : X'' ⟶ X'}
  {f : Y ⟶ X} {v : U ⟶ Y} {p : U ⟶ X'}

lemma base (h : BAcyclic φ) {S : C} {r : S ⟶ X} {r' : T ⟶ X'} {u : T ⟶ S}
    (s : IsPullback r' u φ r) : BAcyclic u :=
  fun _ _ _ _ _ t => h (t.paste_horiz s)

lemma bijBase (h : BAcyclic φ) (hf : BRep f) (s : IsPullback v p f φ) (d) :
    BijBase s d := h (.id_horiz φ) hf s d


lemma bijective (h : BAcyclic φ) (hf : BRep f) (s : IsPullback v p f φ) :
    Function.Bijective (baseₗ s) := by
  simpa [BijBase] using h.bijBase hf s ∅

lemma degree_iff (h : BAcyclic φ) (hf : BRep f) (s : IsPullback v p f φ) (α : Op f) (i) :
    (α.base s).HasDegree i ↔ α.HasDegree i := by
  rw [← mem_piece_singleton, ← mem_piece_singleton]
  refine ⟨fun ha => ?_, fun ha => mapsTo_base s _ ha⟩
  obtain ⟨β,hb,e⟩ := (h.bijBase hf s _).2.2 ha
  exact (h.bijective hf s).1 e ▸ hb

lemma of_iso (φ : X' ⟶ X) [IsIso φ] : BAcyclic φ := by
  intro _ _ _ _ _ s _ _ _ _ _ _ t d
  have := s.isIso_snd_of_isIso
  exact bijBase_of_iso ..

variable [HasPullbacks C]

lemma comp (h' : BAcyclic ψ) (h : BAcyclic φ) : BAcyclic (ψ ≫ φ) := by
  intro S T r r' u s Y U f hf v p t d
  obtain ⟨_, _, a, t₁⟩ := obtain_pb φ r
  obtain ⟨b, t₂, rfl⟩ := split_pb s t₁
  obtain ⟨_, _, _, s₁⟩ := obtain_pb f a
  obtain ⟨_, s₂, rfl⟩ := map_pb t s₁ rfl
  exact (h' t₂ (hf.base s₁) s₂ d).hcomp (h t₁ hf s₁ d)


lemma of_comp (h' : BAcyclic ψ) (h : BAcyclic (ψ ≫ φ)) : BAcyclic φ := by
  intro S T r r' u s Y U f hf v p t d
  obtain ⟨_, _, a, s₁⟩ := obtain_pb ψ r'
  obtain ⟨_, _, _, t₁⟩ := obtain_pb p a
  exact (h' s₁ (hf.base t) t₁ d).of_hcomp (h (s₁.paste_vert s) hf _ d)

lemma of_test (h : ∀ ⦃S T : C⦄ [Good S] ⦃r : S ⟶ X⦄ ⦃r' : T ⟶ X'⦄ ⦃u : T ⟶ S⦄,
    IsPullback r' u φ r →
    ∀ ⦃Y U : C⦄ ⦃f : Y ⟶ S⦄, BRep f →
    ∀ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄ (s : IsPullback v p f u) d, BijBase s d) :
    BAcyclic φ := by
  intro _ _ _ _ _ s _ _ _ hf _ _ t d
  apply bijBase_of_test
  intro _ _ _ _ _ _ _ _ t' _ _ s' _ _ t''
  exact h (s'.paste_horiz s) (hf.base t') t'' d

end BAcyclic


/-- Linked by a homotopy in the fibers, possibly after acyclic base change.
`a` is the base change; `b` is the homotopy parameter space. -/
@[expose] def BLinked (φ : X' ⟶ X) (i j : T ⟶ X') : Prop :=
  ∃ (A B : C) (a : A ⟶ T) (b : B ⟶ A) (ib jb : A ⟶ B) (k : B ⟶ X'),
    BAcyclic a ∧ BAcyclic b ∧ ib ≫ b = 𝟙 A ∧ jb ≫ b = 𝟙 A ∧
    ib ≫ k = a ≫ i ∧ jb ≫ k = a ≫ j ∧ k ≫ φ = b ≫ a ≫ i ≫ φ

namespace BLinked

variable {φ : X' ⟶ X} {i j : T ⟶ X'}

lemma pb {S S' : C} {r : S ⟶ X} {r' : S' ⟶ X'} {u : S' ⟶ S}
    (s : IsPullback r' u φ r) {i j : T ⟶ S'} (e : i ≫ u = j ≫ u)
    (h : BLinked φ (i ≫ r') (j ≫ r')) : BLinked u i j := by
  obtain ⟨A,B,a,b,ib,jb,k,ha,hb,e₁,e₂,e₃,e₄,e₅⟩ := h
  obtain ⟨k', ek, eu⟩ := s.exists_lift k (b ≫ a ≫ i ≫ u) (by simp [e₅, s.w])
  refine ⟨_,_,_,_,_,_,_,ha,hb,e₁,e₂,s.hom_ext ?_ ?_,s.hom_ext ?_ ?_,eu⟩

  · simp [ek,e₃]
  · rw [Category.assoc, eu, ← Category.assoc, e₁]; simp
  · simp [ek,e₄]
  · rw [Category.assoc, eu, ← Category.assoc, e₂]; simp [e]

variable [HasPullbacks C]
  {f : Y ⟶ X} {v : U ⟶ Y} {p : U ⟶ X'}

lemma rebase_eq_of_link (h : BLinked φ i j) (hf : BRep f)
    (s : IsPullback v p f φ) {u : T ⟶ X}
    (ei : i ≫ φ = u) (ej : j ≫ φ = u)
    {R : C} {v' : R ⟶ Y} {p' : R ⟶ T}
    (s' : IsPullback v' p' f u) (α : Op p) :
    rebase s' s ei α = rebase s' s ej α := by
  obtain ⟨A,B,a,b,ib,jb,k,ha,hb,e₁,e₂,e₃,e₄,e₅⟩ := h
  rw [ei] at e₅
  obtain ⟨_,_,q,t⟩ := obtain_pb p' a
  obtain ⟨_,_,_,r⟩ := obtain_pb q b
  have sa := t.paste_horiz s'
  obtain ⟨β,eβ⟩ := (hb.bijective (hf.base sa) r).2 (rebase (r.paste_horiz sa) s e₅ α)
  have claim (l : T ⟶ X') (el : l ≫ φ = u)
      (lb : A ⟶ B) (elb : lb ≫ b = 𝟙 A) (elk : lb ≫ k = a ≫ l) :
      baseₗ t (rebase s' s el α) = β := by

    rw [← rebase_eq sa s' rfl t rfl, rebase_rebase]
    rw [← rebase_eq (r.paste_horiz sa) sa rfl r rfl] at eβ
    apply_fun rebase sa (r.paste_horiz sa) (a := lb) (show lb ≫ b ≫ _ = a ≫ u by
      rw [← Category.assoc, elb, Category.id_comp]) at eβ
    simpa only [rebase_rebase, elb, rebase_id, elk] using eβ.symm
  apply (ha.bijective (hf.base s') t).1
  rw [claim i ei ib e₁ e₃, claim j ej jb e₂ e₄]


lemma bijBase_split
    (h : ∀ ⦃T : C⦄ [Good T] ⦃i j : T ⟶ X'⦄, i ≫ φ = j ≫ φ → BLinked φ i j)
    {σ : X ⟶ X'} (e : σ ≫ φ = 𝟙 _) (hf : BRep f)
    (s : IsPullback v p f φ) (d) : BijBase s d := by
  have r := IsPullback.id_horiz f
  refine ⟨mapsTo_base .., ?_, ?_⟩
  · intro α _ β _ eq
    apply_fun rebase r s e at eq
    simpa [r] using eq
  · intro α ha
    refine ⟨_,mapsTo_rebase r s e d ha,?_⟩
    rw [← rebase_eq s r (Category.comp_id φ) s (Category.comp_id v), rebase_rebase]
    apply Op.ext
    intro _ _ _ a _ _ t x
    rw [← base_eval, ← α.base_eval]
    simp only [← baseₗ_apply, ← rebase_eq (t.paste_horiz s) s rfl t rfl, rebase_rebase]
    rw [(h (i := a ≫ φ ≫ σ) (j := a) (by simp [e])).rebase_eq_of_link hf s _ rfl]

end BLinked


lemma BAcyclic.of_link [HasPullbacks C] {φ : X' ⟶ X}
    (lift : ∀ ⦃T : C⦄ [Good T] (r : T ⟶ X),
      ∃ (A : C) (a : A ⟶ T) (k : A ⟶ X'), BAcyclic a ∧ k ≫ φ = a ≫ r)
    (link : ∀ ⦃T : C⦄ [Good T] ⦃i j : T ⟶ X'⦄, i ≫ φ = j ≫ φ → BLinked φ i j) :
    BAcyclic φ := by
  apply of_test
  intro S T _ r r' u s Y U f hf v p t d
  obtain ⟨_,a,k,ha,e⟩ := lift r
  obtain ⟨_,_,q,t'⟩ := obtain_pb f a
  obtain ⟨_,_,b,s'⟩ := obtain_pb u a
  obtain ⟨_,_,_,t''⟩ := obtain_pb q b
  refine bijBase_of_square (t' := t'') s'.w (ha.bijBase hf t' d) ?_
    (fun _ t₁ => (ha.base s'.flip).bijBase (hf.base t) t₁ d)
  have S := s'.paste_horiz s
  obtain ⟨_,_,e'⟩ := S.exists_lift k (𝟙 _) (by simpa using e)
  apply BLinked.bijBase_split _ e' (hf.base t')
  intro _ _ i j e
  exact BLinked.pb S e (link (by
    rw [Category.assoc, Category.assoc j, S.w, ← Category.assoc, e, Category.assoc]))

end OAI.NumberTheory.Langlands.AG


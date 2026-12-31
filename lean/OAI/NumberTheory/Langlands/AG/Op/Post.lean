module

public import OAI.NumberTheory.Langlands.AG.Units

/-!
# Proper push of bivariant operations
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [HasPullbacks C]

namespace Op

variable {X Y Z : C} {f : Y ⟶ X} {k : Z ⟶ Y}

/-- Specification for proper push along `k`. -/
@[expose] def IsPost (α : Op (k ≫ f)) (β : Raw f) : Prop :=
  ∀ ⦃T U V : C⦄ [Good T]
    ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃w : V ⟶ Z⦄ ⦃p : U ⟶ T⦄ ⦃q : V ⟶ U⦄
    (s : IsPullback v p f u) (t : IsPullback w q k v) (x : CH T),
    β.act s x = push q (α.act (t.paste_vert s) x)

private lemma exists_post_nat (α : Op (k ≫ f)) (hk : BProper k) (hf : BRep f) :
    ∃ β, IsPost α β ∧ β.Natural := by
  let P : Raw.Rule f := fun {T U} _ {u v p} s m =>
    ∃ (V : C) (w : V ⟶ Z) (q : V ⟶ U) (t : IsPullback w q k v),
      m = (push q).comp (α.act (t.paste_vert s))
  refine Exists.imp ?_ (P.exists_natural hf ?_ ?_)
  · rintro β ⟨n, e⟩
    refine ⟨?_, n⟩
    intro T U V _ u v w p q s t x
    have h : P s ((push q).comp (α.act (t.paste_vert s))) := ⟨V, w, q, t, rfl⟩
    rw [e h]
    rfl
  · intro T U _ u v p s
    obtain ⟨V, w, q, t⟩ := obtain_pb k v
    exact ⟨_, V, w, q, t, rfl⟩
  · rintro T U T' U' _ _ u v p u' v' p' s s' a b ha eu ev ep _ _
      ⟨V, w, q, t, rfl⟩ ⟨V', w', q', t', rfl⟩ x
    obtain ⟨c, S, ew⟩ := map_pb t t' ev
    have R : IsPullback b p p' a := .of_right (by rw [eu, ev]; exact s) ep s'
    have hb := ha.base R.flip
    have hc := hb.base S.flip
    have := hf s
    have := hf s'
    have := hk.rep t
    have := hk.rep t'
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      α.natural (t.paste_vert s) (t'.paste_vert s') ha eu ew ?_,
      push_push_eq hc (hk.base t') S.w,
      push_comp (hk.base t) hb]
    rw [← Category.assoc, S.w, Category.assoc, ep, Category.assoc]

lemma exists_post (α : Op (k ≫ f)) (hk : BProper k) (hf : BRep f) :
    ∃ β : Op f, IsPost α β.raw := by
  obtain ⟨β, e, n⟩ := exists_post_nat α hk hf
  suffices β.Valid from ⟨mk β this, by rw [raw_mk]; exact e⟩
  refine ⟨n, ?_⟩
  intro _ _ _ δ rδ nδ cδ T U T' U' _ _ _ u v p i j a b p' s l S x
  obtain ⟨V, w, q, t⟩ := obtain_pb k v
  obtain ⟨V', c, q', Q⟩ := obtain_pb q b
  have := hk.rep t
  have comm := α.valid.central rδ nδ cδ (t.paste_vert s) l (Q.paste_vert S) x
  rw [e s t, e (S.paste_horiz s) (Q.paste_horiz t),
    nδ ((Q.paste_vert S).flip.paste_horiz l) (S.flip.paste_horiz l) (hk.base t)
      (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm Q.w.symm]
  exact congrArg (push q') comm

variable {g : Z ⟶ X} {T U V : C} {u : T ⟶ X} {v : U ⟶ Y}
  {w : V ⟶ Z} {p : U ⟶ T} {q : V ⟶ U}

open Classical in
/-- Postcompose an operation with proper push. -/
def post (α : Op g) (k : Z ⟶ Y) (e : k ≫ f = g) : Op f :=
  if h : BProper k ∧ BRep f then
    (exists_post (α.cast e.symm) h.1 h.2).choose
  else 0

lemma post_act [Good T] (α : Op g) {e : k ≫ f = g} (hk : BProper k) (hf : BRep f)
    (s : IsPullback v p f u) (t : IsPullback w q k v)
    {r : V ⟶ T} (hr : q ≫ p = r)
    (h : IsPullback w r g u) (x : CH T) :
    (α.post k e).act s x = push q (α.act h x) := by
  subst g; subst r
  rw [post, dite_eq_left ⟨hk, hf⟩]
  exact (exists_post α hk hf).choose_spec s t x

lemma post_eval [Good X] (α : Op g) {e : k ≫ f = g} (hk : BProper k) (hf : BRep f)
    (x : CH X) : (α.post k e).eval x = push k (α.eval x) :=
  post_act α hk hf (.id_horiz _) (.id_horiz _) e _ x

lemma post_base (α : Op g) {e : k ≫ f = g} (hk : BProper k) (hf : BRep f)
    (s : IsPullback v p f u) (t : IsPullback w q k v)
    {r : V ⟶ T} (hr : q ≫ p = r)
    (h : IsPullback w r g u) :
    (α.post k e).base s = (α.base h).post q hr := by
  subst g; subst r
  apply ext
  intro T' U' _ a b p' S x
  obtain ⟨V', c, q', Q⟩ := obtain_pb q b
  have H := (Q.paste_vert S).paste_horiz h
  rw [base_act, post_act α hk hf _ (Q.paste_horiz t) rfl H,
    post_act _ (hk.base t) (hf.base s) _ Q rfl (Q.paste_vert S),
    base_act]

lemma post_default (h : ¬ (BProper k ∧ BRep f)) (α : Op g) (e : k ≫ f = g) :
    α.post k e = 0 := by rw [post, dite_eq_right h]

lemma HasDegree.post {α : Op g} {i : ℤ} (ha : α.HasDegree i) (e : k ≫ f = g) :
    (α.post k e).HasDegree i := by
  subst g
  by_cases h : BProper k ∧ BRep f
  · intro T U _ u v p s j x hx
    obtain ⟨V, w, q, t⟩ := obtain_pb k v
    have := h.2 s
    have := h.1.rep t
    rw [post_act _ h.1 h.2 _ t rfl (t.paste_vert s)]
    exact push_grade (h.1.base t) (ha _ hx)
  · rw [post_default h]
    exact mem_graded.mp (Submodule.zero_mem _)

/-- Proper push as a linear map on operations. -/
@[expose] def postₗ (k : Z ⟶ Y) (e : k ≫ f = g) : Op g →ₗ[ℚ] Op f := by
  refine { toFun := (·.post k e), map_add' := ?_, map_smul' := ?_ }
  all_goals
    subst g
    intro a b
    by_cases h : BProper k ∧ BRep f
    · apply ext
      intro T U _ u v p s x
      obtain ⟨V, w, q, t⟩ := obtain_pb k v
      simp [post_act _ h.1 h.2 s t rfl (t.paste_vert s)]
    · simp [post_default h]

@[simp] lemma postₗ_apply (α : Op g) (e : k ≫ f = g) : postₗ k e α = α.post k e := rfl

lemma post_id (α : Op f) (hf : BRep f) :
    α.post (𝟙 Y) (Category.id_comp f) = α := by
  apply ext
  intro T U _ u v p s x
  have := hf s
  rw [post_act α (.id Y) hf s (.id_vert v) (Category.id_comp _) s, push_id]

lemma post_post {L : C} {j : L ⟶ Z} {h : L ⟶ X} (α : Op h)
    (hj : BProper j) (hk : BProper k) (hf : BRep f)
    (ej : j ≫ g = h) (ek : k ≫ f = g)
    (e : (j ≫ k) ≫ f = h) :
    (α.post j ej).post k ek = α.post (j ≫ k) e := by
  subst ej; subst ek
  apply ext
  intro T U _ u v p s x
  obtain ⟨V, w, q, t⟩ := obtain_pb k v
  obtain ⟨S, z, r, R⟩ := obtain_pb j w
  have := hf s
  have := hk.rep t
  have := hj.rep R
  have H := R.paste_vert (t.paste_vert s)
  rw [post_act _ hk hf s t rfl (t.paste_vert s),
    post_act α hj (hk.rep.comp hf) _ R rfl H,
    post_act α (hj.comp hk) hf s (R.paste_vert t) (Category.assoc _ _ _) H,
    push_comp (hj.base R) (hk.base t)]

lemma thenAs_post {L : C} {a : X ⟶ L} {b : Y ⟶ L} {c : Z ⟶ L}
    (α : Op a) (β : Op g)
    (ha : BRep a) (hk : BProper k) (hf : BRep f)
    (e : k ≫ f = g) (eb : f ≫ a = b) (ec : g ≫ a = c) (ek : k ≫ b = c) :
    α.thenAs (β.post k e) eb = (α.thenAs β ec).post k ek := by
  subst ec; subst e; subst eb
  apply ext_comp ha
  intro T T' U _ _ i u v j p l s x
  obtain ⟨V, w, q, t⟩ := obtain_pb k v
  rw [thenAs_act _ _ ha hf l s rfl,
    post_act β hk hf s t rfl (t.paste_vert s),
    post_act _ hk (hf.comp ha) _ t (Category.assoc q p j).symm
      ((t.paste_vert s).paste_vert l),
    thenAs_act _ _ ha (hk.rep.comp hf) l (t.paste_vert s) rfl]

/-- Projection formula. -/
lemma post_thenAs {W L : C} {h : W ⟶ Y} {a : L ⟶ Z} {b : L ⟶ W}
    {c : W ⟶ X} {d : L ⟶ X} (α : Op g) (β : Op h)
    (hk : BProper k) (hf : BRep f) (hh : BRep h)
    (R : IsPullback b a h k) (e : k ≫ f = g) (ec : h ≫ f = c)
    (ed : a ≫ g = d) (eb : b ≫ c = d) :
    (α.post k e).thenAs β ec = (α.thenAs (β.base R) ed).post b eb := by
  subst ed; subst e; subst ec
  apply ext_comp hf
  intro T U S _ _ u v i p r s l x
  obtain ⟨V, w, q, t⟩ := obtain_pb k v
  obtain ⟨D, z, j, P⟩ := obtain_pb b i
  obtain ⟨m, Q, em⟩ := split_pb (R.w ▸ P.paste_vert l) t
  have H := Q.paste_vert (t.paste_vert s)
  have := hk.rep t
  have ej : j ≫ r ≫ p = m ≫ q ≫ p := by rw [← Category.assoc, ← em, Category.assoc]
  rw [thenAs_act _ _ hf hh s l rfl, post_act α hk hf s t rfl (t.paste_vert s),
    post_act _ (hk.base R.flip) (hh.comp hf) _ P ej H,
    thenAs_act _ _ (hk.rep.comp hf) (hh.base R) (t.paste_vert s) Q rfl, base_act,
    β.natural (Q.paste_horiz R) l (hk.base t) t.w.symm P.w.symm em.symm]

end Op
end OAI.NumberTheory.Langlands.AG

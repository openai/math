module

public import OAI.NumberTheory.Langlands.AG.Op.Composition

/-!
# Units and equivalences
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C]
  {X Y T U : C} {f : Y ⟶ X} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}

/-- A proper morphism for which push is universally a graded isomorphism. -/
structure BEquiv (f : Y ⟶ X) : Prop where
  proper : BProper f
  bijective : ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄,
    IsPullback v p f u → Function.Bijective (push p)
  reflect : ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄,
    IsPullback v p f u → ∀ ⦃i : ℤ⦄ ⦃x : CH U⦄, push p x ∈ grade T i → x ∈ grade U i

namespace BEquiv

section

variable [BMLaws C]

lemma base (h : BEquiv f) (s : IsPullback v p f u) : BEquiv p :=
  ⟨h.proper.base s,
   fun _ _ _ _ _ _ t => h.bijective (t.paste_horiz s),
   fun _ _ _ _ _ _ t => h.reflect (t.paste_horiz s)⟩

lemma iso (f : Y ⟶ X) [IsIso f] : BEquiv f where
  proper := .iso _
  bijective := by
    intro T U _ u v p s
    have := s.isIso_snd_of_isIso
    have := BRep.iso f s
    exact push_bijective p
  reflect := by
    intro T U _ u v p s i x hx
    have := s.isIso_snd_of_isIso
    have := BRep.iso f s
    simpa only [push_inv] using push_grade (.iso (inv p)) hx

end

def raw (h : BEquiv f) : Raw f :=
  fun s =>
    letI := s.good
    (LinearEquiv.ofBijective _ (h.bijective s.pb)).symm.toLinearMap

lemma raw_push [Good T] (h : BEquiv f) (s : IsPullback v p f u) (x : CH T) :
    push p (h.raw.act s x) = x :=
  (LinearEquiv.ofBijective _ (h.bijective s)).apply_symm_apply x

lemma raw_natural [BMLaws C] (h : BEquiv f) : h.raw.Natural := by
  intro T U T' U' _ _ u v p u' v' p' s t a b ha eu ev ep x
  have sq : IsPullback b p p' a :=
    .of_right (by rw [eu, ev]; exact s) ep t
  have := h.proper.rep s
  have := h.proper.rep t
  apply (h.bijective t).1
  rw [raw_push, push_push_eq (ha.base sq.flip) (h.proper.base t) ep,
    push_comp (h.proper.base s) ha, raw_push]

lemma raw_commutes [BMLaws C] (h : BEquiv f) {Z L : C} {g : L ⟶ Z} {β : Raw g}
    (n : β.Natural) : h.raw.Commutes β := by
  intro T U V W _ _ _ u v p u' v' q a b s t l x
  apply (h.bijective (l.paste_horiz s)).1
  rw [raw_push, ← n (l.flip.paste_horiz t) t (h.proper.base s) rfl rfl l.w.symm, raw_push]

variable [Biv C]

/-- Operation inverse to push. -/
def op (h : BEquiv f) : Op f :=
  Op.mk h.raw ⟨h.raw_natural, fun _ _ _ _ _ n _ => h.raw_commutes n⟩

lemma push_op [Good T] (h : BEquiv f) (s : IsPullback v p f u) (x : CH T) :
    push p (h.op.act s x) = x := by
  rw [op, Op.mk_act]; exact h.raw_push s x

lemma op_push [Good T] (h : BEquiv f) (s : IsPullback v p f u) (x : CH U) :
    h.op.act s (push p x) = x :=
  (h.bijective s).1 (h.push_op s _)

lemma op_degree (h : BEquiv f) : h.op.HasDegree 0 := by
  intro T U _ u v p s j x hx
  exact h.reflect s (by rw [push_op, sub_zero]; exact hx)

lemma op_base (h : BEquiv f) (s : IsPullback v p f u) :
    h.op.base s = (h.base s).op := by
  apply Op.ext
  intro _ _ _ _ _ _ t x
  apply ((h.base s).bijective t).1
  rw [Op.base_act, push_op, push_op]

end BEquiv

namespace Op

variable [Biv C]

/-- Unit operation. -/
def unit (X : C) : Op (𝟙 X) := (BEquiv.iso _).op

@[simp] lemma unit_act [Good T] (u : T ⟶ X) (x : CH T) :
    (unit X).act (.id_vert u) x = x :=
  (push_id _).symm.trans ((BEquiv.iso _).push_op (.id_vert u) x)

lemma unit_degree (X : C) : (unit X).HasDegree 0 := (BEquiv.iso _).op_degree

@[simp] lemma unit_eval [Good X] (x : CH X) : (unit X).eval x = x :=
  unit_act (𝟙 X) x

lemma unit_base (u : T ⟶ X) : (unit X).base (.id_vert u) = unit T :=
  (BEquiv.iso _).op_base (.id_vert u)

variable [HasPullbacks C]

lemma unit_thenAs (α : Op f) (hf : BRep f) :
    (unit X).thenAs α (Category.comp_id f) = α := by
  apply ext
  intro T U _ u v p s x
  rw [thenAs_act _ _ (.id X) hf (.id_vert u) s (Category.comp_id p), unit_act]

lemma thenAs_unit (α : Op f) (hf : BRep f) :
    α.thenAs (unit Y) (Category.id_comp f) = α := by
  apply ext
  intro T U _ u v p s x
  have := hf s
  rw [thenAs_act _ _ hf (.id Y) s (.id_vert v) (Category.id_comp p), unit_act]

end Op
end OAI.NumberTheory.Langlands.AG

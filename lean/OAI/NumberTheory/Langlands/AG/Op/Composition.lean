module

public import Mathlib.LinearAlgebra.BilinearMap

public import OAI.NumberTheory.Langlands.AG.BivBasic

/-!
# Composition of bivariant operations
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C]
  {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y}

namespace Op

section Construction

variable [Biv C]

/-- Specification: composition acts by composing the actions
whenever the square is decomposed vertically. -/
@[expose] def IsComposition (α : Op f) (β : Op g) (γ : Raw (g ≫ f)) : Prop :=
  ∀ ⦃T U V : C⦄ [Good T] [Good U]
    ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃w : V ⟶ Z⦄ ⦃p : U ⟶ T⦄ ⦃q : V ⟶ U⦄
    (s : IsPullback v p f u) (t : IsPullback w q g v) (x : CH T),
    γ.act (t.paste_vert s) x = β.act t (α.act s x)

variable [HasPullbacks C]

private lemma exists_composition_nat (α : Op f) (β : Op g) (hf : BRep f) (hg : BRep g) :
    ∃ γ, IsComposition α β γ ∧ γ.Natural := by
  let P : Raw.Rule (g ≫ f) := fun {T V} _ {u w r} _ m =>
    ∃ (U : C) (_ : Good U) (v : U ⟶ Y) (p : U ⟶ T) (q : V ⟶ U)
      (s : IsPullback v p f u) (t : IsPullback w q g v),
      q ≫ p = r ∧ m = (β.act t).comp (α.act s)
  refine Exists.imp ?_ (P.exists_natural (hg.comp hf) ?_ ?_)
  · rintro γ ⟨n, e⟩
    refine ⟨?_, n⟩
    intro T U V _ _ u v w p q s t x
    have h : P (t.paste_vert s) ((β.act t).comp (α.act s)) :=
      ⟨U, hf s, v, p, q, s, t, rfl, rfl⟩
    rw [e h]
    rfl
  · intro T V _ u w r h
    obtain ⟨U, v, p, s⟩ := obtain_pb f u
    obtain ⟨q, t, e⟩ := split_pb h s
    exact ⟨_, U, hf s, v, p, q, s, t, e, rfl⟩
  · rintro T V T' V' _ _ u w r u' w' r' _ _ a c ha eu ew er _ _
      ⟨U, _, v, p, q, s, t, rfl, rfl⟩ ⟨U', _, v', p', q', s', t', rfl, rfl⟩ x
    obtain ⟨b, bpb, ev⟩ := map_pb s s' eu
    have hb : BProper b := ha.base bpb.flip
    have eq : c ≫ q' = q ≫ b := by
      apply s'.hom_ext
      · rw [Category.assoc, ← t'.w, ← Category.assoc, ew, t.w, Category.assoc, ev]
      · rw [Category.assoc, er, Category.assoc, Category.assoc, bpb.w]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, α.natural s s' ha eu ev bpb.w,
      β.natural t t' hb ev ew eq]

lemma exists_composition (α : Op f) (β : Op g) (hf : BRep f) (hg : BRep g) :
    ∃ γ : Op (g ≫ f), IsComposition α β γ.raw := by
  obtain ⟨γ, e, n⟩ := exists_composition_nat α β hf hg
  suffices γ.Valid from ⟨mk γ this, by rw [raw_mk]; exact e⟩
  refine ⟨n, ?_⟩
  intro _ _ _ δ rδ nδ cδ T V T' V' _ _ _ u w r i j a c r' h l R x
  obtain ⟨U, v, p, s⟩ := obtain_pb f u
  obtain ⟨q, t, rfl⟩ := split_pb h s
  obtain ⟨U', b, p', S⟩ := obtain_pb p a
  obtain ⟨q', Q, rfl⟩ := split_pb R S
  have := hf s
  have := hf (S.paste_horiz s)
  have m : α.act (S.paste_horiz s) (δ.act l x) = δ.act (S.flip.paste_horiz l) (α.act s x) :=
    α.valid.central rδ nδ cδ s l S x
  rw [e (S.paste_horiz s) (Q.paste_horiz t), e s t, m]
  simpa only [Category.assoc, act] using
    β.valid.central rδ nδ cδ t (S.flip.paste_horiz l) Q (α.act s x)

end Construction

variable [Biv C] {T U V : C} {u : T ⟶ X} {v : U ⟶ Y} {w : V ⟶ Z}
  {p : U ⟶ T} {q : V ⟶ U} {k : Z ⟶ X}

section

variable [HasPullbacks C]

open Classical in
/-- Vertical composition: apply `α` then `β`. Defaults to zero
if one of the morphisms isn't representable. -/
def thenAs (α : Op f) (β : Op g) (e : g ≫ f = k) : Op k :=
  if h : BRep f ∧ BRep g then
    (exists_composition α β h.1 h.2).choose.cast e
  else 0

/-- Vertical composition (`thenAs` with explicit composite). -/
abbrev thenOp (α : Op f) (β : Op g) : Op (g ≫ f) := α.thenAs β rfl

/-- Action of vertical composition, for decomposed squares.
Here `s` is the first square (bottom), `t` the second (top),
`h` the combined square (any proof). -/
lemma thenAs_act [Good T] [Good U] (α : Op f) (β : Op g) {e : g ≫ f = k}
    (hf : BRep f) (hg : BRep g)
    (s : IsPullback v p f u) (t : IsPullback w q g v)
    {r : V ⟶ T} (hr : q ≫ p = r)
    (h : IsPullback w r k u) (x : CH T) :
    (α.thenAs β e).act h x = β.act t (α.act s x) := by
  subst k; subst r
  rw [thenAs, dite_eq_left ⟨hf, hg⟩, cast_rfl]
  exact (exists_composition α β hf hg).choose_spec s t x

lemma thenOp_act [Good T] [Good U] (α : Op f) (β : Op g)
    (hf : BRep f) (hg : BRep g)
    (s : IsPullback v p f u) (t : IsPullback w q g v) (x : CH T) :
    (α.thenOp β).act (t.paste_vert s) x = β.act t (α.act s x) :=
  thenAs_act α β hf hg s t rfl _ x

lemma thenAs_eval [Good X] [Good Y] (α : Op f) (β : Op g) (e : g ≫ f = k)
    (hg : BRep g) (x : CH X) :
    (α.thenAs β e).eval x = β.eval (α.eval x) :=
  thenAs_act α β (.of_good _) hg (.id_horiz f) (.id_horiz g) e _ x

lemma thenAs_base (α : Op f) (β : Op g) {e : g ≫ f = k}
    (hf : BRep f) (hg : BRep g)
    (s : IsPullback v p f u) (t : IsPullback w q g v)
    {r : V ⟶ T} (hr : q ≫ p = r)
    (h : IsPullback w r k u) :
    (α.thenAs β e).base h = (α.base s).thenAs (β.base t) hr := by
  subst r
  apply ext
  intro T' V' _ a c r' h' x
  obtain ⟨U', b, p', S⟩ := obtain_pb p a
  obtain ⟨q', Q, rfl⟩ := split_pb h' S
  have := (hf.base s) S
  rw [base_act, thenAs_act _ _ hf hg (S.paste_horiz s) (Q.paste_horiz t) rfl,
    thenAs_act _ _ (hf.base s) (hg.base t) S Q rfl, base_act, base_act]

lemma HasDegree.thenAs {α : Op f} {β : Op g} {i j : ℤ}
    (ha : α.HasDegree i) (hb : β.HasDegree j) (e : g ≫ f = k) :
    (α.thenAs β e).HasDegree (i + j) := by
  by_cases h : BRep f ∧ BRep g
  · subst k
    intro T V _ u w r l d x hx
    obtain ⟨U, v, p, s⟩ := obtain_pb f u
    obtain ⟨q, t, rfl⟩ := split_pb l s
    have := h.1 s
    rw [thenAs_act _ _ h.1 h.2 s t rfl, ← sub_sub]
    exact hb t (ha s hx)
  · rw [Op.thenAs, dite_eq_right h]
    exact mem_graded.mp (Submodule.zero_mem _)

/-- Extensionality using vertically decomposed squares. -/
lemma ext_comp (hf : BRep f) {α β : Op (g ≫ f)}
    (h : ∀ (T U V : C) [Good T] [Good U]
      (u : T ⟶ X) (v : U ⟶ Y) (w : V ⟶ Z) (p : U ⟶ T) (q : V ⟶ U)
      (s : IsPullback v p f u) (t : IsPullback w q g v) (x : CH T),
      α.act (t.paste_vert s) x = β.act (t.paste_vert s) x) :
    α = β := by
  apply ext
  intro T V _ u w r l x
  obtain ⟨U, v, p, s⟩ := obtain_pb f u
  obtain ⟨q, t, rfl⟩ := split_pb l s
  have := hf s
  exact h _ _ _ _ _ _ _ _ s t x

lemma thenAs_default (h : ¬ (BRep f ∧ BRep g)) (α : Op f) (β : Op g)
    (e : g ≫ f = k) : α.thenAs β e = 0 := by rw [thenAs, dite_eq_right h]

/-- Composition as a bilinear map. -/
@[expose] def thenAsₗ (e : g ≫ f = k) : Op f →ₗ[ℚ] Op g →ₗ[ℚ] Op k := by
  refine LinearMap.mk₂ ℚ (fun α β => α.thenAs β e) ?_ ?_ ?_ ?_
  all_goals
    intro a b c
    subst k
    by_cases h : BRep f ∧ BRep g
    · apply ext_comp h.1
      intro T U V _ _ u v w p q s t x
      simp [thenAs_act _ _ h.1 h.2 s t rfl]
    · simp [thenAs_default h]

@[simp] lemma thenAsₗ_apply (α : Op f) (β : Op g) (e : g ≫ f = k) :
    thenAsₗ e α β = α.thenAs β e := rfl

lemma assoc {L : C} {h : L ⟶ Z} {k' : L ⟶ Y} {l : L ⟶ X}
    (α : Op f) (β : Op g) (γ : Op h)
    (hf : BRep f) (hg : BRep g) (hh : BRep h)
    (e : g ≫ f = k) (w : h ≫ k = l)
    (e' : h ≫ g = k') (w' : k' ≫ f = l) :
    (α.thenAs β e).thenAs γ w = α.thenAs (β.thenAs γ e') w' := by
  subst k; subst k'; subst l
  apply ext_comp (hg.comp hf)
  intro T V S _ _ u z a r b j t x
  obtain ⟨U, v, p, s⟩ := obtain_pb f u
  obtain ⟨q, qpb, rfl⟩ := split_pb j s
  have := hf s
  rw [thenAs_act _ _ (hg.comp hf) hh j t rfl, thenAs_act _ _ hf hg s qpb rfl,
    thenAs_act _ _ hf (hh.comp hg) s (t.paste_vert qpb) (Category.assoc b q p),
    thenAs_act _ _ hg hh qpb t rfl]

end

/-- Interchange for compositions as operations. -/
lemma interchange [HasPullbacks C] {W : C} {g : Z ⟶ X}
    {a : W ⟶ Y} {b : W ⟶ Z} {k : W ⟶ X}
    (α : Op f) (β : Op g) (hf : BRep f) (hg : BRep g)
    (R : IsPullback a b f g) (ea : a ≫ f = k) (eb : b ≫ g = k) :
    β.thenAs (α.base R) eb = α.thenAs (β.base R.flip) ea := by
  subst k
  apply ext_comp hf
  intro T U S _ _ u v z p i s l x
  obtain ⟨V, w, q, t⟩ := obtain_pb g u
  obtain ⟨j, m, ej⟩ := split_pb (eb.symm ▸ (l.paste_vert s)) t
  have := hg t
  have c : IsPullback i j p q :=
    .of_right (by rw [← l.w, ← t.w]; exact m.paste_horiz R) ej.symm s
  rw [thenAs_act _ _ hg (hf.base R) t m ej,
    thenAs_act _ _ hf (hg.base R.flip) s l rfl, base_act, base_act]
  simpa only [l.w, m.w, s.w, t.w] using α.comm β hg s t c x

end Op
end OAI.NumberTheory.Langlands.AG

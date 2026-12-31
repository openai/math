module

public import OAI.NumberTheory.Langlands.AG.BivBasic

/-!
# Gluing bivariant operations from their restrictions to tests
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] {X Y : C} {f : Y ⟶ X}

lemma Raw.Valid.of_local {α : Raw f}
    (h : ∀ (T U : C) [Good T] (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), (α.base s).Valid) :
    α.Valid := by
  constructor
  · intro T U T' U' _ _ u v p u' v' p' s s' a b ha eu ev ep x
    have S : IsPullback b p p' a :=
      .of_right (by rw [eu, ev]; exact s) ep s'
    have n := (h _ _ _ _ _ s').natural S (.id_horiz p') ha
      (Category.comp_id _) (Category.comp_id _) ep x
    simpa only [base_act, eu, ev, Category.id_comp] using n
  · intro _ _ _ _ r n c T U V W _ _ _ u v p i j q a b s t S x
    have e := (h _ _ _ _ _ s).central r n c (.id_horiz p) t S x
    simpa only [base_act, Category.comp_id, Category.id_comp] using e

namespace Op

/-- An operation over each pullback to a good test. -/
@[expose] def Family (f : Y ⟶ X) : Type 1 :=
  ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄,
    IsPullback v p f u → Op p

/-- Compatibility on further pullbacks. -/
@[expose] def Family.Coherent (F : Family f) : Prop :=
  ∀ ⦃T U S R : C⦄ [Good T] [Good S]
    ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
    ⦃a : S ⟶ T⦄ ⦃b : R ⟶ U⦄ ⦃q : R ⟶ S⦄
    (s : IsPullback v p f u) (t : IsPullback b q p a),
    F (t.paste_horiz s) = (F s).base t

open Classical in
/-- Glue a coherent family. -/
def Family.glue (F : Family f) : Op f :=
  epsilon fun α => ∀ (T U : C) [Good T] (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
    (s : IsPullback v p f u), α.base s = F s

lemma Family.Coherent.glue_base {F : Family f} (h : F.Coherent)
    {T U : C} [Good T] {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u) :
    F.glue.base s = F s := by
  let α : Raw f := fun r => letI := r.good; (F r.pb).eval
  have hbase : ∀ (T U : C) [Good T] (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), α.base s = (F s).raw := by
    intro T U _ u v p s
    funext r
    have := r.good
    change (F (r.pb.paste_horiz s)).eval = (F s).act r.pb
    rw [h, base_eval]
  have hv : α.Valid := by
    apply Raw.Valid.of_local
    intro T U _ u v p s
    rw [hbase]
    exact valid _
  have he : ∃ β : Op f, ∀ (T U : C) [Good T] (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), β.base s = F s := by
    refine ⟨mk α hv, ?_⟩
    intro T U _ u v p s
    apply equivValid.injective
    apply Subtype.ext
    change ((mk α hv).base s).raw = (F s).raw
    rw [base, raw_mk, raw_mk, hbase]
  exact Classical.epsilon_spec he _ _ _ _ _ s

end Op
end OAI.NumberTheory.Langlands.AG

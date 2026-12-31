module

import OAI.NumberTheory.Langlands.AG.Glue
public import OAI.NumberTheory.Langlands.AG.Op.Calibration
public import OAI.NumberTheory.Langlands.AG.Op.Rebase

/-! # Checking calibrated isomorphism on tests -/

public section
noncomputable section

open CategoryTheory Limits
namespace OAI.NumberTheory.Langlands.AG.Op

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]
  {X Y X' Y' P : C} {f : Y ⟶ X} {f' : Y' ⟶ X'}
variable [HasPullbacks C]
variable {a : X' ⟶ X} {b : P ⟶ Y} {p : P ⟶ X'} {j : Y' ⟶ P}
  (s : IsPullback b p f a) (θ : Op j) (e : j ≫ p = f')


variable {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {g : U ⟶ T}
  (t : IsPullback v g f u)
variable {T' Q U' : C} {x : T' ⟶ T} {u' : T' ⟶ X'}
  {z : Q ⟶ P} {q : Q ⟶ T'} (r : IsPullback z q p u')
  {v' : U' ⟶ Y'} {k : U' ⟶ Q} (l : IsPullback v' k j z)

include r in
lemma calibrate_base (hf : BRep f) (hj : BRep j)
    {c : Q ⟶ U} (s' : IsPullback c q g x)
    (ex : x ≫ u = u' ≫ a) (ec : c ≫ v = z ≫ b)
    {g' : U' ⟶ T'} (d : k ≫ q = g') (t' : IsPullback v' g' f' u')
    (α : Op f) :
    (calibrate s θ e α).base t' =
      calibrate s' (θ.base l) d (α.base t) := by
  rw [calibrate_apply, calibrate_apply, thenAs_base _ _ (hf.base s) hj r l d]
  simp only [base_base, ex, ec]


namespace calibrate

omit [BM C] [Biv C] [HasPullbacks C] in
private lemma sq (e : j ≫ p = f') (r : IsPullback z q p u') (l : IsPullback v' k j z) :
    IsPullback v' (k ≫ q) f' u' := e ▸ l.paste_vert r

private def Lift (α : Op g) (β : Op f') : Prop :=
  ∀ ⦃T' Q U' : C⦄ ⦃x : T' ⟶ T⦄ ⦃u' : T' ⟶ X'⦄ (ex : x ≫ u = u' ≫ a)
    ⦃z : Q ⟶ P⦄ ⦃q : Q ⟶ T'⦄ (r : IsPullback z q p u')
    ⦃v' : U' ⟶ Y'⦄ ⦃k : U' ⟶ Q⦄ (l : IsPullback v' k j z),
    (rebase (r.paste_horiz s) t ex α).thenOp (θ.base l) = β.base (sq e r l)

-- Pulling back the calibration once is enough.

private lemma lift_of_pb (hf : BRep f) (hj : BRep j)
    (w : IsPullback x u' u a)
    (α : Op g) (β : Op f')
    (h : (rebase (r.paste_horiz s) t w.w α).thenOp (θ.base l) = β.base (sq e r l)) :
    Lift s θ e t α β := by
  intro T₂ Q₂ U₂ x₂ u₂ ex z₂ q₂ r₂ v₂ k₂ l₂
  obtain ⟨m, em, em'⟩ := w.exists_lift x₂ u₂ ex
  subst x₂; subst u₂
  obtain ⟨n, hn, en⟩ := map_pb r₂ r rfl
  obtain ⟨o, ho, eo⟩ := map_pb l₂ l en

  subst z₂; subst v₂
  have H := rebase_rebase (r₂.paste_horiz s) (r.paste_horiz s) t
    (Category.assoc m u' a).symm w.w α
  rw [rebase_eq _ _ _ hn (Category.assoc n z b).symm, baseₗ_apply] at H
  rw [← H]
  have H' := congrArg (fun γ => γ.base (ho.paste_vert hn)) h
  dsimp only [thenOp] at H'
  rw [thenAs_base _ _ (hf.base (r.paste_horiz s)) (hj.base l) hn ho rfl, base_base,
    base_base] at H'
  exact H'


variable {s θ e t}

private lemma Lift.base {α : Op g} {β : Op f'} (h : Lift s θ e t α β)
    {S R : C} {m : S ⟶ T} {n : R ⟶ U} {g₂ : R ⟶ S} (d : IsPullback n g₂ g m) :
    Lift s θ e (d.paste_horiz t) (α.base d) β := by
  intro T' Q U' x u' ex z q r v' k l
  have H := rebase_rebase (r.paste_horiz s) (d.paste_horiz t) t ex (show m ≫ u = _ from rfl) α
  rw [rebase_eq _ _ _ d rfl, baseₗ_apply] at H
  rw [H]
  exact h _ r l

variable (s θ e t)

private lemma lift_calibrate (hf : BRep f) (hj : BRep j) (α : Op f) :
    Lift s θ e t (α.base t) (calibrate s θ e α) := by
  intro T' Q U' x u' ex z q r v' k l
  rw [rebase_base, calibrate_apply, thenAs_base _ _ (hf.base s) hj r l rfl, base_base]



private lemma global {d : ℤ} (hd : θ.HasDegree d) (hf : BRep f) (hj : BRep j)
    (h : ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃g : U ⟶ T⦄
      (t : IsPullback v g f u) (β : Op f'),
      (∃! α, Lift s θ e t α β) ∧
      ∀ α, Lift s θ e t α β → ∀ i, β.HasDegree (i + d) → α.HasDegree i) :
    GradedIso (calibrate s θ e) d := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro α α' eq
    refine ext fun _ _ _ _ _ _ t x => ?_
    have l := lift_calibrate s θ e t hf hj α
    rw [eq] at l
    rw [← base_eval, ← base_eval, (h t _).1.unique l (lift_calibrate s θ e t hf hj α')]
  · intro β
    let F : Family f := @fun _ _ _ _ _ _ t => (h t β).1.exists.choose
    have hl : ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃g : U ⟶ T⦄
      (t : IsPullback v g f u), Lift s θ e t (F t) β :=
      @fun _ _ _ _ _ _ t => (h t β).1.exists.choose_spec
    have hc : F.Coherent :=
      @fun _ _ _ _ _ _ _ _ _ _ _ _ t d => (h _ _).1.unique (hl _) ((hl t).base d)
    refine ⟨F.glue, ext_of_exists fun T _ y => ?_⟩
    obtain ⟨Q,z,q,r⟩ := obtain_pb p y
    obtain ⟨U',v',k,l⟩ := obtain_pb j z
    have lift := hl (r.paste_horiz s)
    rw [← hc.glue_base] at lift

    have h₁ := lift (Category.id_comp _) r l
    have h₂ := lift_calibrate s θ e (r.paste_horiz s) hf hj F.glue (Category.id_comp _) r l
    refine ⟨_, _, _, sq e r l, fun x => ?_⟩
    rw [← base_eval, ← base_eval, ← h₂, h₁]
  · intro α i
    refine ⟨fun hα => ?_, fun ha => ha.calibrate s θ e hd⟩
    intro _ _ _ _ _ _ t _ _ hx
    rw [← base_eval]
    exact ((h t _).2 _ (lift_calibrate s θ e t hf hj α) _ hα).eval hx


/-- Check a calibrated isomorphism after pullback to tests. -/
lemma gradedIso_of_test {d : ℤ} (hd : θ.HasDegree d) (hf : BRep f) (hj : BRep j)
    (h : ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃g : U ⟶ T⦄
      (_t : IsPullback v g f u)
      ⦃T' Q U' : C⦄ ⦃x : T' ⟶ T⦄ ⦃u' : T' ⟶ X'⦄ (_w : IsPullback x u' u a)
      ⦃z : Q ⟶ P⦄ ⦃q : Q ⟶ T'⦄ (_r : IsPullback z q p u')
      ⦃v' : U' ⟶ Y'⦄ ⦃k : U' ⟶ Q⦄ (l : IsPullback v' k j z)
      ⦃c : Q ⟶ U⦄ (s' : IsPullback c q g x), c ≫ v = z ≫ b →
      GradedIso (calibrate s' (θ.base l) rfl) d) :
    GradedIso (calibrate s θ e) d := by
  apply global s θ e hd hf hj
  intro T U _ u v g t β
  obtain ⟨T',x,u',w⟩ := obtain_pb u a
  obtain ⟨Q,z,q,r⟩ := obtain_pb p u'
  obtain ⟨U',v',k,l⟩ := obtain_pb j z
  obtain ⟨c,s',ec⟩ := map_pb (r.paste_horiz s) t w.w
  have H := h t w r l s' ec

  have hl : ∀ α, Lift s θ e t α β →
      calibrate s' (θ.base l) rfl α = β.base (sq e r l) := by
    intro α ha
    have := ha w.w r l
    rw [rebase_eq _ _ _ s' ec] at this
    exact this
  obtain ⟨α, hα⟩ := H.bijective.surjective (β.base (sq e r l))
  refine ⟨⟨α, ?_, fun γ hγ => H.bijective.injective ((hl γ hγ).trans hα.symm)⟩, ?_⟩
  · apply lift_of_pb s θ e t r l hf hj w
    rw [rebase_eq _ _ _ s' ec]
    exact hα
  · intro α ha i hb
    rw [← H.degree, hl α ha]
    exact hb.base _

end calibrate
end OAI.NumberTheory.Langlands.AG.Op
